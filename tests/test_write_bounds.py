import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from write_checks import diagnose

TOOL = Path(__file__).resolve().parents[1] / "build/size-bounds"


class WriteBoundsTests(unittest.TestCase):
    def test_compiler_format_policy_is_independent_of_size_warnings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            for ext in ("c","cpp"):
                with self.subTest(ext=ext):
                    source=root/("logger."+ext)
                    source.write_text('#include <stdio.h>\nvoid log_message(const char *s){\n'
                                      'printf(s);\nprintf("%s",s);\nputs(s);\n}\n')
                    report=diagnose(source,[],root)
                    self.assertEqual(report["status"],"compiled")
                    self.assertEqual(report["format_security"],[[str(source),3,"-Wformat-security"]])
                    self.assertEqual(report["warnings"],[])

    def check(self, body, filename="sample.c", mode="--write-bounds"):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / filename
            src.write_text('#include <stdio.h>\n#include <string.h>\n' + body)
            p = subprocess.run([str(TOOL), mode, str(src)],
                               capture_output=True, check=True, text=True)
            return [json.loads(line) for line in p.stdout.splitlines()]

    def test_closest_subobject_offset_and_terminator(self):
        calls = self.check('void f(void){struct {char a[8], other[32];} s;\n'
                           'sprintf(s.a+5,"%s","ab");\n'
                           'sprintf(s.a+5,"%s","abc");\n'
                           'strncpy(s.a,"",9);\n}')
        self.assertEqual([(s['remaining_bytes'], int(s['min_write']), s['status']) for s in calls],
                         [(3,3,'fits_capacity'), (3,4,'exceeds_capacity'), (8,9,'exceeds_capacity')])

    def test_branch_length_interval_is_not_an_exact_length(self):
        for filename in ("test.c","test.cpp"):
            calls=self.check('void f(char *s){char d[8];if(strlen(s)>=8)return;'
                             'sprintf(d,"%s",s);}',filename,"--compare-length-intervals")
            a,b=calls
            self.assertEqual((a["status"],b["status"]),("length_unresolved","fits_capacity"))
            self.assertEqual((b["min_write"],b["max_write"]),("1","8"))
            self.assertTrue(b["cfg_string_interval"])

    def test_lower_count_at_true_edge_and_caller_upper(self):
        mode="--compare-length-intervals"
        body='void f(char *s){char d[8];if(8<=strlen(s)){memcpy(d,s,strlen(s)+1);}}'
        r=self.check(body,mode=mode)[-1]
        self.assertEqual((r["status"],r["min_write"]),("exceeds_capacity","9"))
        body=('static void emit(char *s){char d[6];strcpy(d,s);}'
              'void f(char *s){if(strlen(s)>5)return;emit(s);}')
        a,b=self.check(body,mode=mode)
        self.assertNotIn("fits_capacity",a["under_direct_call"])
        self.assertEqual(b["under_direct_call"]["fits_capacity"],1)
        self.assertEqual(b["status"],"length_unresolved")

    def test_unknown_mutation_join_cast_and_unterminated_array_abstain(self):
        for setup in ("if(strlen(s)>7)return;edit(q);", "if(strlen(q)>7)return;",
                      "if((unsigned char)strlen(s)>7)return;", "if(strlen(s)<8){(void)0;}",
                      "s[7]=0;q[7]=1;","s[7]=0;s=q;"):
            body='void edit(char*);void f(char*s,char*q){char d[8];'+setup+'strcpy(d,s);}'
            with self.subTest(setup=setup):
                self.assertEqual(self.check(body,mode="--compare-length-intervals")[-1]["status"],"length_unresolved")
        body='void f(char*s){char d[8];s[7]=0;strcpy(d,s);}'
        r=self.check(body,mode="--compare-length-intervals")[-1]
        self.assertEqual((r["min_write"],r["max_write"]),("1","8"))

    def test_format_width_precision_and_size_limit(self):
        calls = self.check('void f(const char *s,unsigned long n){char d[8];\n'
                           'sprintf(d,"%s",s);\nsprintf(d,"%.3s",s);\nsprintf(d,"%8s",s);\n'
                           'snprintf(d,0,"%s",s);\nsnprintf(d,10,"%s","x");\n'
                           'snprintf(d,n,"%s",s);\nsprintf(d,"%*s",4,s);\n}')
        self.assertEqual([r['status'] for r in calls],
                         ['length_unresolved','fits_capacity','exceeds_capacity','fits_capacity',
                          'fits_capacity','length_unresolved','unsupported_format'])
        self.assertEqual([calls[i]['max_write'] for i in (1,3,4)], ['4','0','2'])

    def test_unknown_pointer_and_unrelated_symbol(self):
        calls = self.check('void my_sprintf(char *,char *);\n'
                           'void f(char *d){sprintf(d,"x");my_sprintf(d,"x");}')
        self.assertEqual([r['status'] for r in calls], ['unknown_capacity'])

    def test_numeric_and_embedded_nul(self):
        calls = self.check('void f(int x){char d[8]; const char msg[]="ok\\0ignored";\n'
                           'strcpy(d,msg);sprintf(d,"%i",-15);sprintf(d,"%d",x);}')
        self.assertEqual([(r['min_write'],r['max_write']) for r in calls],
                         [('3','3'),('4','4'),('2','12')])

    def test_cfg_tracks_fill_terminator_and_runtime_limit(self):
        calls = self.check('void f(void){char s[9],d[5];char *p=s;\n'
                           'memset(p,42,8);p[8]=0;{int unused=1;snprintf(d,strlen(p),"%s",p);}}\n'
                           'void g(void){char s[9],d[5];memset(s,42,4);s[4]=0;snprintf(d,strlen(s),"%s",s);}')
        bad,good=[r for r in calls if r["api"]=="snprintf"]
        self.assertEqual((bad["status"],bad["min_write"],bad.get("cfg_strlen_count")),
                         ("exceeds_capacity","8",True))
        self.assertEqual((good["status"],good["max_write"],good.get("cfg_string_length")),
                         ("fits_capacity","4",True))

    def test_unknown_call_alias_and_conflicting_branches_invalidate(self):
        for between in ('edit(s);','if(cond) s[1]=0;','char *alias=s; alias[2]=0;'):
            with self.subTest(between=between):
                calls=self.check('void edit(char*);void f(int cond){char s[9],d[5];\n'
                                 'memset(s,1,8);s[8]=0;'+between+'sprintf(d,"%s",s);}')
                self.assertEqual(calls[-1]["status"],"length_unresolved")
        calls=self.check('int edit(char*);void f(void){char s[9],d[5];'
                         'memset(s,1,8);s[8]=0;sprintf(d,"%s%d",s,edit(s));}')
        self.assertNotIn("cfg_string_length",calls[-1])

    def test_fill_holes_mutable_literal_and_narrowing(self):
        calls=self.check('void f(void){char s[9],d[5];memset(s,1,2);s[8]=0;sprintf(d,"%s",s);}\n'
                         'void g(void){char s[]="abc";char d[4];sprintf(d,"%s",s);}\n'
                         'void h(void){char s[301],d[50];memset(s,1,300);s[300]=0;'
                         'snprintf(d,(unsigned char)strlen(s),"%s",s);}')
        a,b,c=[r for r in calls if r["api"] in ("sprintf","snprintf")]
        self.assertEqual(a["status"],"length_unresolved")
        self.assertEqual((b["max_write"],b["status"]),("4","fits_capacity"))
        self.assertNotIn("cfg_strlen_count",c)
        self.assertNotEqual(c["status"],"exceeds_capacity")

    def test_capacity_follows_array_pointer_but_not_reassignment_or_join(self):
        calls=self.check('void f(void){char s[9],d[5];char *p=d;p[0]=0;memset(s,1,8);'
                         's[8]=0;snprintf(p,9,"%s",s);}\n'
                         'void g(int x,char *q){char d[5];char *p=d;if(x)p=q;strcpy(p,"abcd");}')
        a,b=[r for r in calls if r["api"] in ("strcpy","snprintf")]
        self.assertEqual((a["remaining_bytes"],a["status"]),(5,"exceeds_capacity"))
        self.assertEqual(b["status"],"unknown_capacity")

    def test_size_arithmetic_uses_byte_count_not_a_string_terminator(self):
        for expression,expected in [('strlen(s)*sizeof(char)','fits_capacity'),
                                    ('strlen(s)+1','exceeds_capacity'),
                                    ('strlen(s)-10','length_unresolved'),
                                    ('strlen(s)*((size_t)-1)','length_unresolved')]:
            with self.subTest(expression=expression):
                r=self.check('void f(void){char s[6],d[5];memset(s,1,5);s[5]=0;'
                             'memmove(d,s,'+expression+');}')[-1]
                self.assertEqual(r["status"],expected)

    def test_heap_capacity_requires_live_use_and_no_release(self):
        code=('#include <stdlib.h>\nvoid f(void){char *p=(char*)malloc(4); ACTION strcpy(p,"abcd");}')
        for action,expect in [('p[0]=0;','exceeds_capacity'),('','unknown_capacity'),
                              ('p[0]=0; free(p);','unknown_capacity')]:
            r=self.check(code.replace('ACTION',action))[-1]
            if expect=="unknown_capacity":
                # Clang itself may supply an object-size estimate; never attribute
                # it to the local allocation proof for these controls.
                self.assertNotIn("cfg_local_capacity",r)
            else:
                self.assertEqual(r["status"],expect)

    def test_open_string_forms_are_descriptive_not_bounds(self):
        r=self.check('void f(char *p){char d[5];sprintf(d,"%s%.2s",p,p);}')[-1]
        self.assertEqual((r["unbounded_string_input_forms"],r["status"]),(["parameter"],"length_unresolved"))

    def test_jump_can_bypass_fill_and_destructor_can_modify_input(self):
        r=self.check('void f(int k){char d[5],s[9];if(k)goto skip;memset(s,1,8);'
                     'skip:s[8]=0;sprintf(d,"%s",s);}')[-1]
        self.assertEqual(r["status"],"length_unresolved")
        r=self.check('struct Reset{char *s;~Reset(){s[0]=0;}};'
                     'void f(){char d[5],s[9];{Reset v={s};memset(s,1,8);s[8]=0;}sprintf(d,"%s",s);}',
                     'sample.cpp')[-1]
        self.assertEqual(r["status"],"length_unresolved")

    def test_caller_contexts_are_independent_and_do_not_replace_base_status(self):
        calls=self.check('static void copy(char *d,const char *s){strcpy(d,s);}\n'
                         'void f(void){char x[8];copy(x,"hi");}\n'
                         'void g(void){char y[2];copy(y,"hi");}\n'
                         'void unknown(char *p,const char *q){copy(p,q);}')
        r=calls[0]
        self.assertEqual(r["status"],"unknown_capacity")
        e=r["under_direct_call"]
        self.assertEqual((e["direct_sites"],e["sites_with_actuals"],e["exceeds_capacity"],e["fits_capacity"]),
                         (3,2,1,1))

    def test_caller_length_used_for_strlen_after_passing_local_buffer(self):
        r=self.check('static void copy(char *s){char d[5];memcpy(d,s,strlen(s));}\n'
                     'void f(void){char s[9];memset(s,1,8);s[8]=0;copy(s);}')[0]
        self.assertEqual(r["status"],"length_unresolved")
        self.assertEqual(r["under_direct_call"]["exceeds_capacity"],1)

    def test_callee_guard_mutation_and_nonlocal_calls_abstain(self):
        for declaration,body in [('static','if(strlen(s)<4){strcpy(d,s);}'),
                                 ('static','edit(s);strcpy(d,s);'),
                                 ('','strcpy(d,s);')]:
            r=self.check('void edit(char*);'+declaration+' void copy(char *s){char d[4];'+body+'}\n'
                         'void f(void){char a[]="hello";copy(a);}')[-1]
            self.assertEqual(r.get("under_direct_call",{}).get("exceeds_capacity",0),0)

    def test_no_cross_product_of_actual_lengths_and_capacities(self):
        r=self.check('static void copy(char *d,const char *s){strcpy(d,s);}\n'
                     'void a(void){char d[2];copy(d,"x");}\n'
                     'void b(void){char d[8];copy(d,"world");}')[0]
        self.assertEqual(r["under_direct_call"]["fits_capacity"],2)
        self.assertNotIn("exceeds_capacity",r["under_direct_call"])

    def test_immutable_return_bounds_include_both_alternatives_and_nul(self):
        body=('static const char *label(int x){return x?"abc":"abcdef";}\n'
              'static const char *empty(void){return "\\0ignored";}\n'
              'void f(int x){char a[2],b[5],c[7];sprintf(a,"%s",label(x));'
              'sprintf(b,"%s",label(x));sprintf(c,"%s",label(x));strcpy(a,empty());}')
        for ext in ("c","cpp"):
            calls=self.check(body,"source."+ext)
            self.assertEqual([r["status"] for r in calls],
                             ["exceeds_capacity","length_unresolved","fits_capacity","fits_capacity"])
            self.assertEqual([(r["min_write"],r["max_write"]) for r in calls],
                             [("4","7")]*3+[("1","1")])

    def test_mutating_return_needs_exact_parameter_terminator_and_room(self):
        code=('static char *init(char *s,char *q){memset(s,65,8);s[8]=0;return s;}\n'
              'void f(char *q){char a[9], d[5];char *p=a;p=init(p,q);strcpy(d,p);}')
        self.assertEqual(self.check(code)[-1]["min_write"],"9")
        for old,new in [('a[9]','a[8]'),('return s','return q'),('s[8]=0','s[8]=1'),
                        ('s[8]=0','s[9]=0'),('p=a','p=q'),('static char *init','char *init'),
                        ('strcpy(d,p)','q[0]=0;strcpy(d,p)')]:
            with self.subTest(old=old,new=new):
                self.assertEqual(self.check(code.replace(old,new))[-1]["status"],"length_unresolved")

    def test_returns_from_unavailable_or_partially_known_bodies_are_unknown(self):
        code=('const char *ext(void);const char *global(void){return "hello";}\n'
              'static const char *partial(int x){return x?"hello":ext();}\n'
              'void f(int x){char d[3];strcpy(d,ext());strcpy(d,global());strcpy(d,partial(x));}')
        self.assertEqual([r["status"] for r in self.check(code)],["length_unresolved"]*3)

    def test_returned_heap_fact_requires_capacity_of_live_object_before_call(self):
        code=('#include <stdlib.h>\n'
              'static char *init(char *p){memset(p,65,8);p[8]=0;return p;}\n'
              'void f(void){char d[5];char *p=malloc(9);char *q=p;'
              'q=init(q);strcpy(d,q);}')
        self.assertEqual(self.check(code)[-1]["status"],"exceeds_capacity")
        for old,new in [('malloc(9)','malloc(8)'),('q=init(q)','free(p);q=init(q)'),
                        ('q=init(q)','q=p+1;q=init(q)'),('q=init(q)','q=0;q=init(q)'),
                        ('strcpy(d,q)','free(p);strcpy(d,q)')]:
            with self.subTest(old=old,new=new):
                self.assertEqual(self.check(code.replace(old,new))[-1]["status"],"length_unresolved")

    def test_return_ab_preserves_existing_local_facts_and_explains_unknown_body(self):
        body=('const char *ext(void);static const char *literal(void){return "abcdef";}\n'
              'void f(void){char d[3],s[]="abcd";sprintf(d,"%s",s);'
              'sprintf(d,"%s",literal());sprintf(d,"%s",ext());}')
        calls=self.check(body,mode="--compare-return-bounds")
        a,b=([r for r in calls if r["policy"]==arm] for arm in ("baseline","returned"))
        self.assertEqual([r["status"] for r in a],["exceeds_capacity","length_unresolved","length_unresolved"])
        self.assertEqual([r["status"] for r in b],["exceeds_capacity","exceeds_capacity","length_unresolved"])
        self.assertEqual(b[-1]["unbounded_return_forms"], ["declaration_only"])
