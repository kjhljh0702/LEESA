"""The cloned AST checker (build/size-bounds-joins): dead arms and the subobject policy."""
from pathlib import Path
import tempfile
import unittest

from call_extents_joins import AST, TOOL, check, facts, inspect

H=('#include <string.h>\n#include <stdio.h>\n#include <stddef.h>\n#include <stdint.h>\nextern int flag;\n'
   'static const char T[64]="t";\nstatic const unsigned char W[64]={1,2,3};\n')


def sites(body,suffix=".c"):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(H+body)
        report=inspect((str(Path(tmp)/("a"+suffix)),[],tmp))
        if "error" in report: raise AssertionError(report)
        return report["sites"]


def full(body,suffix=".c"):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/("a"+suffix)).write_text(H+body)
        row=check(["a"+suffix],[],tmp,with_sites=True,combined_counts=True,loops=True)
        if row["status"]!="checked": raise AssertionError(row)
        return row


def writes(body,suffix=".c"):
    return sorted((s["status"],int(s.get("min_write",-1))) for s in sites(body,suffix))


def tiers(row):
    return sorted({(f["kind"],f["tier"]) for f in facts(row)})


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"build/size-bounds-joins not built")
class DeadArmTests(unittest.TestCase):
    N='int f(void){char n[8];%s return n[0];}'

    def test_folded_if_arms_are_not_sites(self):
        for arm in ('static const int ext=0;if(ext)memcpy(n,T,12);',
                    'if(0)memcpy(n,T,32);',
                    'if(sizeof n>=16)memcpy(n,T,16);',
                    'if(sizeof n<16){}else memcpy(n,T,16);',
                    'if(!(sizeof n>=16)){}else{memcpy(n,T,16);}'):
            with self.subTest(arm=arm):
                self.assertEqual(writes(self.N%arm),[])
        self.assertEqual(writes(self.N%'if(sizeof n>=16)memcpy(n,T,16);else memcpy(n,T,sizeof n);'),[("fits_capacity",8)])

    def test_runtime_conditions_keep_both_arms(self):
        self.assertEqual(writes(self.N%'if(flag)memcpy(n,T,12);else memcpy(n,T,8);'),[("exceeds_capacity",12),("fits_capacity",8)])
        # A non-const local is not folded by the front end; the IR decides (see ConstantBranchTests).
        self.assertEqual(writes(self.N%'size_t c=sizeof n;if(c>=16)memcpy(n,T,16);'),[("exceeds_capacity",16)])

    def test_label_in_the_dead_arm_keeps_it(self):
        self.assertEqual(writes('int f(void){char n[8];if(flag)goto in;if(0){in:memcpy(n,T,12);}return n[0];}'),[("exceeds_capacity",12)])

    def test_conditional_operator_and_short_circuit(self):
        self.assertEqual(writes(self.N%'(void)(sizeof n>=16?memcpy(n,T,16):memcpy(n,T,8));'),[("fits_capacity",8)])
        self.assertEqual(writes(self.N%'(void)(flag?memcpy(n,T,16):memcpy(n,T,8));'),[("exceeds_capacity",16),("fits_capacity",8)])
        self.assertEqual(writes(self.N%'if(0 && memcpy(n,T,12)){}'),[])
        self.assertEqual(writes(self.N%'if(1 || memcpy(n,T,12)){}'),[])
        self.assertEqual(writes(self.N%'if(1 && memcpy(n,T,12)){}'),[("exceeds_capacity",12)])
        self.assertEqual(writes(self.N%'if(0 || memcpy(n,T,12)){}'),[("exceeds_capacity",12)])
        self.assertEqual(writes(self.N%'if(flag && memcpy(n,T,12)){}'),[("exceeds_capacity",12)])

    def test_constant_switch_keeps_the_selected_run_only(self):
        self.assertEqual(writes(self.N%'switch(2){case 1:memcpy(n,T,12);break;case 2:memcpy(n,T,8);break;default:memcpy(n,T,16);}'),
                         [("fits_capacity",8)])
        self.assertEqual(writes(self.N%'switch(7){case 1:memcpy(n,T,12);break;default:memcpy(n,T,16);break;case 2:memcpy(n,T,8);}'),
                         [("exceeds_capacity",16)])
        self.assertEqual(writes(self.N%'switch(7){case 1:memcpy(n,T,12);break;case 2:memcpy(n,T,8);}'),[])
        # Fall-through keeps everything up to the first top-level jump.
        self.assertEqual(writes(self.N%'switch(1){case 1:case 2:memcpy(n,T,12);default:memcpy(n,T,16);break;case 3:memcpy(n,T,20);}'),
                         [("exceeds_capacity",12),("exceeds_capacity",16)])
        # A break nested in a statement does not end the run.
        self.assertEqual(writes(self.N%'switch(1){case 1:if(flag)break;case 2:memcpy(n,T,12);}'),[("exceeds_capacity",12)])
        self.assertEqual(writes(self.N%'switch(flag){case 1:memcpy(n,T,12);break;default:memcpy(n,T,8);}'),
                         [("exceeds_capacity",12),("fits_capacity",8)])

    def test_switch_shapes_that_are_left_alone(self):
        # A label a goto can reach, and a case nested below the top level.
        self.assertEqual(writes('int f(void){char n[8];if(flag)goto in;switch(2){case 1:in:memcpy(n,T,12);break;case 2:break;}return n[0];}'),
                         [("exceeds_capacity",12)])
        self.assertEqual(writes(self.N%'switch(2){case 1:memcpy(n,T,12);if(flag){case 2:memcpy(n,T,16);}}'),
                         [("exceeds_capacity",12),("exceeds_capacity",16)])

    def test_loops_with_a_false_condition(self):
        self.assertEqual(writes(self.N%'while(0)memcpy(n,T,12);'),[])
        self.assertEqual(writes(self.N%'for(;0;)memcpy(n,T,12);'),[])
        self.assertEqual(writes(self.N%'do{memcpy(n,T,12);}while(0);'),[("exceeds_capacity",12)])
        self.assertEqual(writes(self.N%'while(flag)memcpy(n,T,12);'),[("exceeds_capacity",12)])

    def test_call_in_a_dead_arm_is_no_caller_context(self):
        put='static void put(char *d){memcpy(d,T,12);}\n'
        live=sites(put+'void u(void){char s[8];put(s);}')
        self.assertEqual(live[0]["under_direct_call"]["exceeds_capacity"],1)
        self.assertEqual([c[1] for c in live[0]["under_direct_call"]["callers"]["exceeds_capacity"]],[9])
        self.assertEqual(sites(put+'void u(void){char s[8];if(flag){put(s);}}')[0]["under_direct_call"]["exceeds_capacity"],1)
        self.assertNotIn("under_direct_call",sites(put+'void u(void){char s[8];if(0){put(s);}}')[0])
        self.assertNotIn("under_direct_call",sites(put+'void u(void){char s[8];if(sizeof s>=12){put(s);}}')[0])
        self.assertEqual(sites(put+'void u(void){char s[8];switch(flag){case 2:{put(s);}break;default:break;}}')[0]["under_direct_call"]["exceeds_capacity"],1)
        self.assertNotIn("under_direct_call",sites(put+'void u(void){char s[8];switch(1){case 2:{put(s);}break;default:break;}}')[0])

    def test_caller_the_ir_folds_away_is_discounted(self):
        put='static void put(char *d){memcpy(d,T,12);}\n'
        row=full(put+'void u(void){char s[8];size_t cap=sizeof s;if(cap>=12){put(s);}}')
        under=row["sites"][0]["under_direct_call"]
        self.assertEqual((under["exceeds_capacity"],under["live"]["exceeds_capacity"]),(1,0))
        self.assertEqual(facts(row),[])
        row=full(put+'void u(size_t cap){char s[8];if(cap>=12){put(s);}}')
        self.assertIn(("ast_under_direct_call","must"),tiers(row))


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"build/size-bounds-joins not built")
class UnreachableStatementTests(unittest.TestCase):
    """Statements control cannot fall into are not sites; a label revives them."""
    N='extern void die(void) __attribute__((noreturn));extern int ext(void);\nint f(void){char n[8];n[0]=0;%s return n[0];}'
    OVER=[("exceeds_capacity",16)]

    def gone(self,*bodies,suffix=".c"):
        for body in bodies:
            with self.subTest(body=body): self.assertEqual(writes(self.N%body,suffix),[])

    def kept(self,*bodies,expect=None,suffix=".c"):
        for body in bodies:
            with self.subTest(body=body): self.assertEqual(writes(self.N%body,suffix),expect or self.OVER)

    def test_after_a_folded_early_exit(self):
        self.gone('if(sizeof n<16)return 0;memcpy(n,T,16);',
                  'if(sizeof(int)<8)return 4;memcpy(n,T,16);',
                  'if(sizeof n>=16){}else{return 0;}memset(n,0,16);',
                  'do{if(sizeof n<16)break;memcpy(n,T,16);}while(0);',
                  'if(sizeof n<16)goto out;strcpy(n,"0123456789abcdef");out:;',
                  'do{if(!(sizeof n>=16))return 0;}while(0);memcpy(n,T,16);')
        # The same exits under a run-time condition leave the site reachable.
        self.kept('if(flag)return 0;memcpy(n,T,16);',
                  'do{if(flag)break;memcpy(n,T,16);}while(0);',
                  'do{if(flag)return 0;}while(0);memcpy(n,T,16);',
                  'if(sizeof n>=16)return 0;memcpy(n,T,16);')
        self.kept('if(flag)goto out;strcpy(n,"0123456789abcdef");out:;',expect=[("exceeds_capacity",17)])

    def test_after_an_unconditional_jump(self):
        self.gone('return n[0];strcpy(n,"0123456789abcdef");',
                  'goto out;memcpy(n,T,16);out:;',
                  'for(int i=0;i<3;i++){continue;memcpy(n,T,16);}',
                  'for(int i=0;i<3;i++){break;memcpy(n,T,16);}',
                  '{{return 0;}}memcpy(n,T,16);',
                  'return 0;char *p=memcpy(n,T,16);(void)p;',
                  'return 0;if(memcpy(n,T,16)){}',
                  'die();memcpy(n,T,16);',
                  'if(flag)exit(1);else abort();memcpy(n,T,16);')
        self.kept('for(int i=0;i<3;i++){break;}memcpy(n,T,16);',
                  'if(flag)die();memcpy(n,T,16);',
                  'ext();memcpy(n,T,16);')

    def test_after_an_if_whose_arms_all_leave(self):
        self.gone('if(flag)return 1;else return 2;memcpy(n,T,16);',
                  'if(flag){n[0]=1;return 1;}else{n[0]=2;goto out;}memcpy(n,T,16);out:;',
                  'if(flag){if(ext())return 1;else return 3;}else return 2;memcpy(n,T,16);')
        self.kept('if(flag)return 1;else n[0]=1;memcpy(n,T,16);',
                  'if(flag)return 1;memcpy(n,T,16);',
                  'if(flag){if(ext())return 1;}else return 2;memcpy(n,T,16);')

    def test_a_label_revives_the_code_after_it(self):
        self.kept('if(flag)goto in;return 0;in:memcpy(n,T,16);',
                  'if(flag)goto in;return 0;memcpy(n,T,12);in:memcpy(n,T,16);',
                  'if(flag)goto in;return 0;{n[1]=0;in:memcpy(n,T,16);}',
                  # A label inside the statement keeps the whole statement (as clang CodeGen does).
                  'if(flag)goto in;return 0;if(ext()){in:n[1]=0;}else memcpy(n,T,16);',
                  'void *to=&&in;goto *to;memcpy(n,T,12);in:memcpy(n,T,16);')
        # Code after the revived statement is live again, unless that statement leaves too.
        self.kept('if(flag)goto in;return 0;in:n[1]=0;memcpy(n,T,16);')
        self.gone('if(flag)goto in;n[1]=1;in:return 0;memcpy(n,T,16);')

    def test_after_a_loop_that_never_exits(self):
        self.gone('while(1){if(flag)return 0;}memcpy(n,T,16);',
                  'for(;;){if(flag)return 1;}memcpy(n,T,16);',
                  'do{if(flag)return 1;}while(1);memcpy(n,T,16);',
                  # The break belongs to the inner loop, or to the switch.
                  'while(1){while(flag){break;}}memcpy(n,T,16);',
                  'while(1){switch(flag){case 1:break;}}memcpy(n,T,16);',
                  'do{n[0]=1;return 0;}while(flag);memcpy(n,T,16);')
        self.kept('while(1){if(flag)break;}memcpy(n,T,16);',
                  'for(;;){if(flag)break;}memcpy(n,T,16);',
                  'for(;flag;){return 1;}memcpy(n,T,16);',
                  'while(flag){return 1;}memcpy(n,T,16);',
                  'while(0){return 0;}memcpy(n,T,16);',
                  'do{if(flag)break;return 0;}while(1);memcpy(n,T,16);',
                  # `continue` reaches the condition, which ends the loop.
                  'do{if(flag)continue;return 0;}while(0);memcpy(n,T,16);',
                  'while(1){switch(flag){case 1:continue;}break;}memcpy(n,T,16);')

    def test_switch_bodies(self):
        self.kept('switch(flag){case 1:return 1;memcpy(n,T,12);case 2:memcpy(n,T,16);}',
                  'switch(flag){memcpy(n,T,12);case 2:memcpy(n,T,16);}',
                  'switch(flag){case 0:return 0;{memcpy(n,T,16);case 1:n[1]=0;}}',
                  'switch(flag){case 0:return 0;switch(ext()){case 1:memcpy(n,T,12);}case 3:memcpy(n,T,16);}')
        self.gone('switch(flag){case 1:return 1;default:return 2;}memcpy(n,T,16);',
                  'switch(flag){case 1:n[0]=1;default:return 2;}memcpy(n,T,16);')
        self.kept('switch(flag){case 1:return 1;case 2:return 2;}memcpy(n,T,16);',
                  'switch(flag){case 1:break;default:return 2;}memcpy(n,T,16);',
                  'switch(flag){case 1:if(ext())break;return 0;default:return 2;}memcpy(n,T,16);',
                  'switch(flag){case 1:return 1;default:n[0]=0;}memcpy(n,T,16);')

    def test_cpp_throw_and_try(self):
        T16='memcpy(n,(const char*)T,16);'
        self.gone('throw 1;'+T16,'try{return 1;}catch(...){return 2;}'+T16,'if constexpr(sizeof n<16)return 0;'+T16,suffix=".cpp")
        self.kept('try{ext();}catch(...){return 2;}'+T16,'try{return ext();}catch(...){n[0]=1;}'+T16,suffix=".cpp")

    def test_dead_call_is_no_caller_context(self):
        put='static void put(char *d){memcpy(d,T,12);}\n'
        self.assertNotIn("under_direct_call",sites(put+'int u(void){char s[8];s[0]=0;if(sizeof s<12)return 0;put(s);return s[0];}')[0])
        self.assertNotIn("under_direct_call",sites(put+'int u(void){char s[8];s[0]=0;return s[0];put(s);}')[0])
        self.assertEqual(sites(put+'int u(void){char s[8];s[0]=0;if(flag)return 0;put(s);return s[0];}')[0]["under_direct_call"]["exceeds_capacity"],1)


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"build/size-bounds-joins not built")
class UnevaluatedOperandTests(unittest.TestCase):
    N='extern int ext(void);\nint f(void){char n[8];n[0]=0;%s return n[0];}'

    def test_operands_that_are_never_evaluated(self):
        for body in ('return (int)sizeof(memcpy(n,T,16));',
                     'n[0]=(char)_Alignof(memcpy(n,T,16));',
                     '__typeof__(memcpy(n,T,16)) p=0;(void)p;',
                     'n[0]=_Generic((memcpy(n,T,16),1),int:1,default:2);',
                     'n[0]=_Generic(1,int:1,default:(memcpy(n,T,16),2));',
                     'n[0]=__builtin_choose_expr(0,(memcpy(n,T,16),1),2);',
                     'n[0]=__builtin_constant_p(memcpy(n,T,16));',
                     'n[0]=(char)__builtin_object_size(memcpy(n,T,16),0);',
                     '__builtin_assume(memcpy(n,T,16)!=0);'):
            with self.subTest(body=body): self.assertEqual(writes(self.N%body),[])
        for body in ('n[0]=noexcept(memcpy(n,(const char*)T,16));','decltype(memcpy(n,(const char*)T,16)) p=0;(void)p;'):
            with self.subTest(body=body): self.assertEqual(writes(self.N%body,".cpp"),[])

    def test_operands_that_are_evaluated(self):
        for body in ('n[0]=_Generic(1,int:(memcpy(n,T,16),1),default:2);',
                     'n[0]=__builtin_choose_expr(1,(memcpy(n,T,16),1),2);',
                     'n[0]=__builtin_expect(memcpy(n,T,16)!=0,1);',
                     # sizeof evaluates an operand of variably modified type.
                     'int k=ext();char v[k];n[0]=(char)sizeof(*(memcpy(n,T,16),&v));',
                     'n[0]=(char)sizeof(char[8])+(memcpy(n,T,16)!=0);'):
            with self.subTest(body=body): self.assertEqual(writes(self.N%body),[("exceeds_capacity",16)])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"build/size-bounds-joins not built")
class NotEmittedTests(unittest.TestCase):
    """A source call for which clang emitted no instruction never executes in the unit."""
    G='int f(void){char n[8];n[0]=0;%s return n[0];}\nint main(void){return f();}\n'
    X='extern int ext(void);extern void die(void) __attribute__((noreturn));\n'

    def state(self,body,suffix=".c"):
        row=full(self.X+body,suffix)
        return ([(bool(s.get("ir_unreachable")),bool(s.get("not_emitted"))) for s in row["sites"]],
                sorted({f["tier"] for f in facts(row)}))

    def test_reported_minimal_case(self):
        row=full('int f(const char *src) { char d[8]; if (sizeof(d) < 16) return 0; memcpy(d, src, 16); return d[0]; }\n'
                 'int g(const char *src) { char d[8]; d[0] = 0; return d[0]; strcpy(d, "0123456789abcdef"); }\n'
                 'unsigned long h(const char *src) { char d[8]; return sizeof(memcpy(d, src, 16)); }\n'
                 'int main(void) { return f("x") + g("x") + (int)(h("x") * 0); }\n')
        self.assertEqual(facts(row),[])
        self.assertEqual(row["sites"],[])

    def test_site_the_front_end_drops_in_an_emitted_function(self):
        # Shapes the AST walk keeps: the IR has the function but no call there.
        for body in ('while((ext(),1)){if(ext())return 0;}memcpy(n,T,16);',
                     'n[0]=(die(),memcpy(n,T,16),1);',
                     'n[0]=({return 0;1;});memcpy(n,T,16);'):
            with self.subTest(body=body): self.assertEqual(self.state(self.G%body),([(True,True)],[]))
        self.assertEqual(self.state(self.G%'try{n[0]=1;}catch(...){memcpy(n,(const char*)T,16);}',".cpp"),([(True,True)],[]))
        # Emitted and reachable: the claim stays.
        for body in ('while((ext(),flag)){if(ext())return 0;}memcpy(n,T,16);','n[0]=(ext(),memcpy(n,T,16),1);'):
            with self.subTest(body=body): self.assertEqual(self.state(self.G%body),([(False,False)],["must"]))
        self.assertEqual(self.state(self.G%'try{ext();}catch(...){memcpy(n,(const char*)T,16);}',".cpp"),([(False,False)],["must"]))

    def test_function_that_is_never_emitted(self):
        g='%s int g(void){char n[8];memcpy(n,T,16);return n[0];}\n'
        # Invisible to other units and unused: no code for it exists.
        self.assertEqual(self.state(g%"static"+'int main(void){return 0;}'),([(True,True)],[]))
        self.assertEqual(self.state(g%"static"+'static int h(void){return g();}\nint main(void){return 0;}'),([(True,True)],[]))
        self.assertEqual(self.state('namespace{'+g%""+'}int main(void){return 0;}',".cpp"),([(True,True)],[]))
        self.assertEqual(self.state('int f(void){char n[8];n[0]=0;auto u=[&]{memcpy(n,(const char*)T,16);};(void)u;return n[0];}\nint main(void){return f();}',".cpp"),
                         ([(True,True)],[]))
        # Used, or reachable through its address.
        self.assertEqual(self.state(g%"static"+'int main(void){return g();}'),([(False,False)],["must"]))
        self.assertEqual(self.state(g%"static"+'int (*fp)(void)=g;\nint main(void){return 0;}'),([(False,False)],["must"]))
        self.assertEqual(self.state('int f(void){char n[8];n[0]=0;auto u=[&]{memcpy(n,(const char*)T,16);};u();return n[0];}\nint main(void){return f();}',".cpp"),
                         ([(False,False)],["must"]))
        # Visible to other units: not emitted here proves nothing.
        self.assertEqual(self.state(g%"inline"+'int main(void){return 0;}'),([(False,False)],["must"]))
        self.assertEqual(self.state('template<class X> int g(X){char n[8];memcpy(n,(const char*)T,16);return n[0];}\nint main(void){return 0;}',".cpp"),
                         ([(False,False)],["must"]))

    def test_template_guard_is_judged_by_what_was_instantiated(self):
        g='struct Big{char c[32];};template<class X> int g(X){char n[8];n[0]=0;if(sizeof(X)<16)return 0;memcpy(n,(const char*)T,16);return n[0];}\n'
        self.assertEqual(self.state(g+'int main(void){return g(1);}',".cpp"),([(True,True)],[]))
        self.assertEqual(self.state(g+'int main(void){return g(1)+g(Big());}',".cpp"),([(False,False)],["must"]))

    def test_positions_that_cannot_be_compared_conclude_nothing(self):
        # A #line directive: debug info and the site use different positions.
        row=full('#line 100 "gen.y"\nstatic int g(void){char n[8];memcpy(n,T,16);return n[0];}\nint main(void){return 0;}\n')
        self.assertEqual([(s["function"],bool(s.get("ir_unreachable"))) for s in row["sites"]],[(None,False)])
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})
        # A function without debug info: the list of emitted functions is incomplete.
        row=full('__attribute__((nodebug)) int k(void){return 1;}\nstatic int g(void){char n[8];memcpy(n,T,16);return n[0];}\nint main(void){return k();}\n')
        self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"]],[False])
        row=full('__attribute__((nodebug)) static int g(void){char n[8];memcpy(n,T,16);return n[0];}\nint main(void){return g();}\n')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_preconditions_of_the_rule(self):
        from call_extents_joins import not_emitted
        here,there=("/u/a.c",10,3),("/u/a.c",20,3)
        def code(names=(),functions=(("/u/a.c",5),),complete=True):
            return set(functions),{f for f,_ in functions},{here:set(names)} if names else {},complete
        emitted,hidden,visible=["/u/a.c",5,False],["/u/a.c",7,True],["/u/a.c",7,False]
        # No function is known for the call: nothing is concluded.
        self.assertFalse(not_emitted(None,here,"memcpy",code()))
        # An instruction that could be this call exists (also inlined, redirected or indirect).
        for name in ("memcpy","__memcpy_chk",""):
            self.assertFalse(not_emitted(emitted,here,"memcpy",code([name])))
            self.assertFalse(not_emitted(hidden,here,"memcpy",code([name])))
        self.assertFalse(not_emitted(emitted,here,None,code(["anything"])))
        # The function was emitted without it: only another callee, or nothing, is at the position.
        self.assertTrue(not_emitted(emitted,here,"memcpy",code(["strlen"])))
        self.assertTrue(not_emitted(emitted,here,"memcpy",code()))
        self.assertTrue(not_emitted(emitted,there,"memcpy",code(["memcpy"])))
        # Not emitted: concluded only for a function no other unit can refer to,
        self.assertTrue(not_emitted(hidden,here,"memcpy",code()))
        self.assertFalse(not_emitted(visible,here,"memcpy",code()))
        # when every emitted function is placed and the file's positions are comparable.
        self.assertFalse(not_emitted(hidden,here,"memcpy",code(complete=False)))
        self.assertFalse(not_emitted(hidden,here,"memcpy",code(functions=(("/u/b.c",5),))))
        self.assertFalse(not_emitted(hidden,here,"memcpy",code(functions=())))

    def test_debug_paths_that_do_not_resolve_conclude_nothing(self):
        source=H+'static int g(void){char n[8];memcpy(n,T,16);return n[0];}\nstatic int unused(void){char n[8];memcpy(n,T,12);return n[0];}\nint main(void){return g();}\n'
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp)/"a.c").write_text(source)
            plain=check(["a.c"],[],tmp,with_sites=True,combined_counts=True,loops=True)
            moved=check(["a.c"],["-fdebug-prefix-map="+tmp+"=/elsewhere"],tmp,with_sites=True,combined_counts=True,loops=True)
        self.assertEqual([bool(s.get("not_emitted")) for s in plain["sites"]],[False,True])
        self.assertEqual([bool(s.get("not_emitted")) for s in moved["sites"]],[False,False])
        self.assertEqual(sorted({f["where"][1] for f in facts(moved)}),[8,9])

    def test_redirected_callee_is_still_this_call(self):
        row=full('extern int sprintf(char *,const char *,...) __asm__("__renamed_sprintf");\n'
                 'int g(void){char n[4];sprintf(n,"%s","abcdefgh");return n[0];}\nint main(void){return g();}\n')
        self.assertEqual([bool(s.get("ir_unreachable")) for s in row["sites"]],[False])
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_inlined_copy_keeps_the_site(self):
        g='__attribute__((always_inline)) static inline int g(void){char n[8];memcpy(n,T,16);return n[0];}\n'
        self.assertEqual(self.state(g+'int main(void){return g();}'),([(False,False)],["must"]))
        self.assertEqual(self.state(g+'int main(void){return 0;}'),([(True,True)],[]))

    def test_macro_expansions_share_a_position(self):
        # Two functions from one macro on one line, two calls of one expansion.
        row=full('#define DEF(name,k) int name(void){char n[8];memcpy(n,T,k);return n[0];}\nDEF(a,16) DEF(b,8)\nint main(void){return a()+b();}\n')
        self.assertEqual(sorted((s["status"],bool(s.get("ir_unreachable"))) for s in row["sites"]),[("exceeds_capacity",False),("fits_capacity",False)])
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_caller_that_was_never_emitted_is_discounted(self):
        put='static void put(char *d,const char *s){strcpy(d,s);}\n'
        long='put(n,"0123456789abcdef");'
        # The only overflowing caller sits in an unused static function.
        row=full(put+'static int g(void){char n[8];n[0]=0;'+long+'return n[0];}\nint main(void){char m[32];put(m,"ok");return m[0];}\n')
        under=row["sites"][0]["under_direct_call"]
        self.assertEqual((under["exceeds_capacity"],under["live"]),(1,{"exceeds_capacity":0,"fits_capacity":1}))
        self.assertEqual(facts(row),[])
        # The same caller in a function that is used.
        row=full(put+'static int g(void){char n[8];n[0]=0;'+long+'return n[0];}\nint main(void){char m[32];put(m,"ok");return m[0]+g();}\n')
        self.assertEqual(row["sites"][0]["under_direct_call"]["live"]["exceeds_capacity"],1)
        self.assertIn("must",{f["tier"] for f in facts(row)})
        # A caller in a closure that is never called.
        row=full(put+'int g(void){char n[8];n[0]=0;auto u=[&]{'+long+'};(void)u;return n[0];}\n'
                 'int main(void){char m[32];put(m,"ok");return m[0]+g();}\n',".cpp")
        under=row["sites"][0]["under_direct_call"]
        self.assertEqual((under["exceeds_capacity"],under["live"]["exceeds_capacity"]),(1,0))
        self.assertEqual(facts(row),[])


@unittest.skipUnless(AST.is_file() and TOOL.is_file(),"build/size-bounds-joins not built")
class SubobjectPolicyTests(unittest.TestCase):
    ETH='struct eth{unsigned char dst[6];unsigned char src[6];uint16_t type;};\n'

    def test_raw_transfer_across_members_or_rows_stays_in_the_object(self):
        row=full('int f(void){char grid[4][16];memcpy(grid[0],W,sizeof grid);memcpy(grid[1],W,48);memcpy(&grid[2][8],W,24);return grid[3][15];}')
        self.assertEqual([(s["status"],s["remaining_bytes"],s["whole_bytes"]) for s in row["sites"]],
                         [("exceeds_subobject",16,64),("exceeds_subobject",16,48),("exceeds_subobject",8,24)])
        for s in row["calls"]:
            for c in s["contexts"]:
                self.assertEqual((c["exceeds"],c["joined_exceeds"],c["crosses_subobject"],c["tier"]),(False,False,True,"subobject"))
        self.assertEqual(tiers(row),[("ast_exceeds_subobject","subobject"),("crosses_subobject","subobject")])

    def test_raw_transfer_leaving_the_object_is_a_must_claim(self):
        row=full(self.ETH+'int f(void){char grid[4][16];struct eth e;memcpy(grid[1],W,49);memcpy(e.dst,W,15);memcpy(e.dst,W,12);return grid[3][15]+e.src[0];}')
        self.assertEqual([s["status"] for s in row["sites"]],["exceeds_capacity","exceeds_capacity","exceeds_subobject"])
        flags=[(c["exceeds"],c["crosses_subobject"]) for s in row["calls"] for c in s["contexts"]]
        self.assertEqual(flags,[(True,False),(True,False),(False,True)])
        self.assertEqual({(f["where"][1],f["tier"]) for f in facts(row)},{(9,"must"),(9,"subobject")})

    def test_struct_first_member_with_the_size_of_the_struct(self):
        row=full('typedef struct{char first[16];void *v1;void *v2;}S;\nvoid f(void){S s;memcpy(s.first,T,sizeof(s));}')
        self.assertEqual([(s["status"],s["remaining_bytes"],s["whole_bytes"],s["tier"]) for s in row["sites"]],[("exceeds_subobject",16,32,"subobject")])
        self.assertEqual({f["tier"] for f in facts(row)},{"subobject"})
        row=full('typedef struct{char first[16];void *v1;void *v2;}S;\nvoid f(void){S s;memcpy(s.first,T,sizeof(s)+1);}')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_unknown_enclosing_object(self):
        row=full('typedef struct{int path[4];unsigned char h,l,d;}PATH;\nstruct tree{PATH pv[8];};\n'
                 'void f(struct tree *t,int p){memcpy(&t->pv[p-1].h,&t->pv[p].h,3);}')
        self.assertEqual([(s["status"],s["remaining_bytes"],"whole_bytes" in s) for s in row["sites"]],[("exceeds_subobject",1,False)])
        self.assertEqual({f["tier"] for f in facts(row)},{"subobject"})

    def test_memset_follows_the_raw_policy(self):
        body=self.ETH+'void f(void){struct eth e;memset(e.dst,0,%s);}'
        self.assertEqual(writes(body%"12"),[("exceeds_subobject",12)])
        self.assertEqual(writes(body%"sizeof e"),[("exceeds_subobject",14)])
        self.assertEqual(writes(body%"sizeof e+1"),[("exceeds_capacity",15)])
        self.assertEqual(writes(body%"6"),[("fits_capacity",6)])

    def test_string_builders_keep_the_closest_subobject(self):
        body='struct rec{char a[4];char b[12];};\nvoid f(void){struct rec r;%s}'
        self.assertEqual(writes(body%'strcpy(r.a,"abcdefgh");'),[("exceeds_capacity",9)])
        self.assertEqual(writes(body%'sprintf(r.a,"%s","abcdefgh");'),[("exceeds_capacity",9)])
        self.assertEqual(writes(body%'strncpy(r.a,T,8);'),[("exceeds_capacity",8)])
        row=full(body%'sprintf(r.a,"%s","abcdefgh");')
        self.assertEqual({f["tier"] for f in facts(row)},{"must"})

    def test_whole_local_objects_are_unchanged(self):
        self.assertEqual(writes('void f(void){char d[8];memcpy(d,T,12);}'),[("exceeds_capacity",12)])
        self.assertEqual(writes('#include <stdlib.h>\nvoid f(void){char *d=malloc(8);memset(d,0,8);memcpy(d,T,12);}')[0],("exceeds_capacity",12))

    def test_member_passed_to_a_callee(self):
        put=self.ETH+'static void put(unsigned char *d){memcpy(d,W,%d);}\nvoid u(void){struct eth e;put(e.dst);}'
        row=full(put%12)
        self.assertEqual(row["sites"][0]["under_direct_call"].get("exceeds_subobject"),1)
        self.assertNotIn("exceeds_capacity",row["sites"][0]["under_direct_call"])
        self.assertEqual({f["tier"] for f in facts(row)},{"subobject"})
        row=full(put%15)
        self.assertEqual(row["sites"][0]["under_direct_call"].get("exceeds_capacity"),1)
        self.assertIn("must",{f["tier"] for f in facts(row)})
        # A whole local array passed down is its own enclosing object.
        row=full('static void put(char *d){memcpy(d,T,12);}\nvoid u(void){char s[8];put(s);}')
        self.assertEqual(row["sites"][0]["under_direct_call"].get("exceeds_capacity"),1)


if __name__=="__main__":
    unittest.main()
