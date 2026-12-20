"""Unit tests of the typed injection checker (typed_injection.py / build/typed-injection).

Every precondition of a must-tier finding has a positive control (the defect is
reported at the line marked /*SINK*/) and negative controls (correct or
neutralised code: no must-tier finding anywhere). Nothing is executed.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import typed_injection

H = r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <stdarg.h>
#include <unistd.h>
#include <fcntl.h>
#include <syslog.h>
#include <wchar.h>
#include <sys/types.h>
#include <sys/socket.h>
extern int sock;
extern int cond(void);
'''


def analyse(source, lang="c"):
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / ("a.c" if lang == "c" else "a.cpp")
        f.write_text(source)
        cc = "clang-10" if lang == "c" else "clang++-10"
        subprocess.run([cc, "-w", "-O0", "-Xclang", "-disable-O0-optnone", "-gline-tables-only", "-emit-llvm", "-c", str(f),
                        "-o", str(Path(tmp) / "a.bc")], check=True, capture_output=True)
        subprocess.run(["opt-10", "-mem2reg", str(Path(tmp) / "a.bc"), "-o", str(Path(tmp) / "s.bc")], check=True, capture_output=True)
        found = typed_injection.analyze(Path(tmp) / "s.bc", dict(side="unit", files=[str(f)], tmp=tmp, linked=Path(tmp) / "a.bc"))
        lines = source.splitlines()
        me = os.path.realpath(str(f))
        return [dict(x, text=lines[x["line"] - 1] if x["file"] == me else "") for x in found]


def must(found):
    return [x for x in found if x["tier"] == "must"]


@unittest.skipUnless(typed_injection.BIN.is_file(), "build/typed-injection not built")
class Base(unittest.TestCase):
    def assertMust(self, source, kind, lang="c"):
        found = analyse(source, lang)
        hits = [x for x in must(found) if "/*SINK*/" in x["text"] and x["kind"] == kind]
        self.assertTrue(hits, "no must %s at the sink: %r" % (kind, [(x["line"], x["kind"], x["tier"], x["detail"].get("not_established")) for x in found]))
        stray = [x for x in must(found) if "/*SINK*/" not in x["text"]]
        self.assertFalse(stray, "must finding away from the sink: %r" % [(x["line"], x["kind"]) for x in stray])
        return hits[0]

    def assertNoMust(self, source, potential=None, reason=None, lang="c"):
        found = analyse(source, lang)
        self.assertFalse(must(found), "must finding on correct code: %r" % [(x["line"], x["kind"], x["text"].strip()) for x in must(found)])
        if potential:
            pots = [x for x in found if x["kind"] == potential and x["tier"] == "potential"]
            self.assertTrue(pots, "expected a potential %s: %r" % (potential, found))
            if reason:
                self.assertTrue(any(reason in r for x in pots for r in x["detail"].get("not_established", [])),
                                "expected reason %r: %r" % (reason, [x["detail"].get("not_established") for x in pots]))
        return found


class PositiveControls(Base):
    def test_network_to_system(self):
        f = self.assertMust(H + 'void f(void){char b[100]="";int n=recv(sock,b,99,0);if(n<=0)return;b[n]=0;\nsystem(b);/*SINK*/\n}', "tainted_command")
        self.assertEqual(f["detail"]["sources"][0]["api"], "recv")

    def test_console_to_printf_format(self):
        self.assertMust(H + 'void f(void){char b[100];if(fgets(b,100,stdin)==NULL)return;\nprintf(b);/*SINK*/\n}', "tainted_format")

    def test_environment_appended_to_command(self):
        f = self.assertMust(H + 'void f(void){char b[100]="ls ";char*e=getenv("ADD");if(e!=NULL)strncat(b+strlen(b),e,100-strlen(b)-1);\n'
                            'FILE*p=popen(b,"w");/*SINK*/\nif(p)pclose(p);}', "tainted_command_env")
        self.assertEqual(f["detail"]["constant_prefix"], "ls ")

    def test_file_line_to_path_with_constant_prefix(self):
        f = self.assertMust(H + 'void f(void){char b[200]="/tmp/";size_t l=strlen(b);FILE*c=fopen("/etc/x.conf","r");if(c){if(fgets(b+l,(int)(200-l),c)==NULL)b[l]=0;fclose(c);}\n'
                            'FILE*o=fopen(b,"w");/*SINK*/\nif(o)fclose(o);}', "tainted_path")
        self.assertIn("relative", f["detail"]["traversal"])

    def test_absolute_path(self):
        f = self.assertMust(H + 'void f(void){char b[200]="";recv(sock,b,199,0);\nint d=open(b,O_RDONLY);/*SINK*/\nclose(d);}', "tainted_path")
        self.assertIn("absolute", f["detail"]["traversal"])

    def test_shell_argument_of_exec(self):
        self.assertMust(H + 'void f(void){char b[100]="ls ";recv(sock,b+3,96,0);\nexecl("/bin/sh","/bin/sh","-c",b,NULL);/*SINK*/\n}', "tainted_command")

    def test_exec_vector(self):
        self.assertMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);char*a[]={"sh","-c",b,NULL};\nexecv("/bin/sh",a);/*SINK*/\n}', "tainted_command")

    def test_tainted_program(self):
        self.assertMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);\nexecl(b,b,NULL);/*SINK*/\n}', "tainted_command")

    def test_va_list_wrapper_format(self):
        self.assertMust(H + 'static void w(char*fmt,...){va_list a;va_start(a,fmt);\nvfprintf(stdout,fmt,a);/*SINK*/\nva_end(a);}\n'
                        'void f(void){char b[100]="";recv(sock,b,99,0);w(b,b);}', "tainted_format")

    def test_struct_field_and_callee(self):
        self.assertMust(H + 'struct S{int x;char*p;};static void sink(struct S*s){\nsystem(s->p);/*SINK*/\n}\n'
                        'void f(void){char b[100]="";struct S s;s.p=b;recv(sock,b,99,0);sink(&s);}', "tainted_command")

    def test_global_pointer(self):
        self.assertMust(H + 'static char*g;static void sink(void){char*d=g;\nprintf(d);/*SINK*/\n}\n'
                        'void f(void){char b[100]="";recv(sock,b,99,0);g=b;sink();}', "tainted_format")

    def test_sprintf_string_conversion(self):
        f = self.assertMust(H + 'void f(void){char b[100]="",c[200];recv(sock,b,99,0);sprintf(c,"ls -l %s",b);\nsystem(c);/*SINK*/\n}', "tainted_command")
        self.assertEqual(f["detail"]["constant_prefix"], "ls -l ")

    def test_search_path_variable(self):
        f = self.assertMust(H + 'void f(void){char b[250]="PATH=";size_t l=strlen(b);recv(sock,b+l,250-l-1,0);\nputenv(b);/*SINK*/\n}', "tainted_search_path")
        self.assertEqual(f["detail"]["variable"], "PATH")

    def test_setenv_search_path(self):
        self.assertMust(H + 'void f(void){char b[250]="";recv(sock,b,249,0);\nsetenv("LD_LIBRARY_PATH",b,1);/*SINK*/\n}', "tainted_search_path")

    def test_heap_buffer(self):
        self.assertMust(H + 'void f(void){char*b=malloc(100);if(!b)return;b[0]=0;recv(sock,b,99,0);\nsystem(b);/*SINK*/\nfree(b);}', "tainted_command")

    def test_byte_copy_loop(self):
        self.assertMust(H + 'void f(void){char b[100]="",c[100];int i;recv(sock,b,99,0);for(i=0;i<99&&b[i];i++)c[i]=b[i];c[i]=0;\nsystem(c);/*SINK*/\n}', "tainted_command")

    def test_function_pointer(self):
        self.assertMust(H + 'static void sink(char*d){\nprintf(d);/*SINK*/\n}\nvoid f(void){void(*fp)(char*)=sink;char b[100]="";recv(sock,b,99,0);fp(b);}', "tainted_format")

    def test_memcpy_and_strdup(self):
        self.assertMust(H + 'void f(void){char b[100]="",c[100];recv(sock,b,99,0);memcpy(c,b,100);\nsystem(c);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);char*c=strdup(b);if(!c)return;\nsystem(c);/*SINK*/\n}', "tainted_command")

    def test_line_end_trimming_is_not_a_neutralisation(self):
        self.assertMust(H + 'void f(void){char b[100]="";char*r;if(fgets(b,100,stdin)==NULL)return;r=strchr(b,\'\\n\');if(r)*r=0;\nsystem(b);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'void f(void){char b[100]="";size_t l;if(fgets(b,100,stdin)==NULL)return;l=strlen(b);if(l>0&&b[l-1]==\'\\n\')b[l-1]=0;\nsystem(b);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'void f(void){char b[100]="";if(fgets(b,100,stdin)==NULL)return;b[strcspn(b,"\\r\\n")]=0;\nsystem(b);/*SINK*/\n}', "tainted_command")

    def test_use_before_the_check_in_a_loop(self):
        self.assertMust(H + 'void f(void){char b[100]="";int i;recv(sock,b,99,0);for(i=0;i<2;i++){\nif(system(b)!=0){exit(1);}/*SINK*/\n}}', "tainted_command")
        self.assertMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);\nsystem(b);/*SINK*/\nif(strchr(b,\';\'))exit(1);puts(b);}', "tainted_command")

    def test_wide_format(self):
        self.assertMust(H + 'void f(void){wchar_t b[100]=L"";if(fgetws(b,100,stdin)==NULL)return;\nwprintf(b);/*SINK*/\n}', "tainted_format")

    def test_snprintf_and_syslog_format(self):
        self.assertMust(H + 'void f(void){char b[100]="",d[100];recv(sock,b,99,0);\nsnprintf(d,99,b);/*SINK*/\n}', "tainted_format")
        self.assertMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);\nsyslog(LOG_ERR,b);/*SINK*/\n}', "tainted_format")

    def test_relative_library(self):
        P = 'void*LoadLibraryA(const char*);void*LoadLibraryW(const wchar_t*);\n'
        f = self.assertMust(H + P + 'void f(void){char b[100]="";strcpy(b,"plugin.dll");\nvoid*h=LoadLibraryA(b);/*SINK*/\n}', "relative_library")
        self.assertEqual(f["detail"]["library"], "plugin.dll")

    def test_relative_library_on_one_path(self):
        P = 'void*LoadLibraryA(const char*);\n'
        f = self.assertMust(H + P + 'void f(void){char b[100]="";if(cond())strcpy(b,"plugin.dll");else strcpy(b,"C:\\\\app\\\\plugin.dll");\nLoadLibraryA(b);/*SINK*/\n}', "relative_library")
        self.assertFalse(f["detail"]["on_every_path"])
        self.assertMust(H + P + 'void f(void){const char*n=cond()?"plugin.dll":"C:\\\\app\\\\plugin.dll";\nLoadLibraryA(n);/*SINK*/\n}', "relative_library")

    def test_tainted_library_ldap_hostname(self):
        P = ('void*LoadLibraryA(const char*);int sethostname(const char*,size_t);\n'
             'unsigned long ldap_search_ext_sA(void*,char*,unsigned long,char*,char**,unsigned long,void*,void*,void*,unsigned long,void**);\n')
        self.assertMust(H + P + 'void f(void){char b[100]="";recv(sock,b,99,0);\nLoadLibraryA(b);/*SINK*/\n}', "tainted_library")
        self.assertMust(H + P + 'void f(void*c){char b[100]="",q[200];void*m;recv(sock,b,99,0);snprintf(q,199,"(cn=%s)",b);\n'
                        'ldap_search_ext_sA(c,"base",2,q,NULL,0,NULL,NULL,NULL,0,&m);/*SINK*/\n}', "tainted_ldap_filter")
        self.assertMust(H + P + 'void f(void){char b[100]="";recv(sock,b,99,0);\nsethostname(b,strlen(b));/*SINK*/\n}', "tainted_hostname")

    def test_cxx_stream_virtual_and_vector(self):
        C = '#include <fstream>\n#include <vector>\n#include <list>\n#include <map>\nusing namespace std;\n'
        self.assertMust(H + C + 'void f(){char b[100]="";recv(sock,b,99,0);ifstream in;\nin.open(b);/*SINK*/\nin.close();}', "tainted_path", "cpp")
        self.assertMust(H + C + 'struct B{virtual void act(char*d)const=0;virtual ~B(){}};struct D:B{void act(char*d)const{\nsystem(d);/*SINK*/\n}};\n'
                        'void f(){char b[100]="";recv(sock,b,99,0);const B&o=D();o.act(b);}', "tainted_command", "cpp")
        self.assertMust(H + C + 'static void sink(vector<char*> v){char*d=v[2];\nprintf(d);/*SINK*/\n}\n'
                        'void f(){char b[100]="";vector<char*> v;recv(sock,b,99,0);v.insert(v.end(),1,b);v.insert(v.end(),1,b);v.insert(v.end(),1,b);sink(v);}', "tainted_format", "cpp")
        self.assertMust(H + C + 'static void sink(list<char*> v){char*d=v.back();\nprintf(d);/*SINK*/\n}\n'
                        'void f(){char b[100]="";list<char*> v;recv(sock,b,99,0);v.push_back(b);v.push_back(b);sink(v);}', "tainted_format", "cpp")
        self.assertMust(H + C + 'static void sink(map<int,char*> v){char*d=v[2];\nprintf(d);/*SINK*/\n}\n'
                        'void f(){char b[100]="";map<int,char*> v;recv(sock,b,99,0);v[0]=b;v[1]=b;v[2]=b;sink(v);}', "tainted_format", "cpp")


class NegativeControls(Base):
    """One violated precondition each: no must-tier finding."""

    def test_data_argument_of_constant_format(self):
        self.assertNoMust(H + 'void f(void){char b[100]="",d[100];recv(sock,b,99,0);printf("%s\\n",b);fprintf(stdout,"%s",b);snprintf(d,99,"%s",b);syslog(LOG_ERR,"%s",b);}')

    def test_va_list_wrapper_with_constant_format(self):
        self.assertNoMust(H + 'static void w(char*d,...){va_list a;va_start(a,d);vfprintf(stdout,"%s",a);va_end(a);}\nvoid f(void){char b[100]="";recv(sock,b,99,0);w(b,b);}')

    def test_overwritten_before_use(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);strcpy(b,"ls");system(b);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);snprintf(b,100,"%s","ls");system(b);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);memset(b,0,100);strcat(b,"ls");system(b);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);b[0]=0;system(b);}')
        self.assertNoMust(H + 'static void reset(char*p){strcpy(p,"ls");}\nvoid f(void){char b[100]="";recv(sock,b,99,0);reset(b);system(b);}')

    def test_overwritten_byte_by_byte(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";int i;recv(sock,b,99,0);for(i=0;i<99;i++)b[i]=\'a\';b[99]=0;system(b);}')
        self.assertNoMust(H + 'extern char other[100];void f(void){char b[100]="";size_t i,n;recv(sock,b,99,0);n=strlen(other);for(i=0;i<n;i++)b[i]=other[i];b[n]=0;system(b);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);b[0]=\'l\';b[1]=\'s\';b[2]=0;system(b);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);memcpy(b,"ls -la",7);system(b);}')
        self.assertNoMust(H + 'void f(void){char a[100]="",b[100]="";char*p=cond()?a:b;recv(sock,a,99,0);strcpy(p,"ls");system(a);}')

    def test_use_before_input(self):
        self.assertNoMust(H + 'void f(void){char b[100]="ls";system(b);recv(sock,b,99,0);}')

    def test_other_buffer(self):
        self.assertNoMust(H + 'void f(void){char b[100]="",c[100]="ls";recv(sock,b,99,0);system(c);}')
        self.assertNoMust(H + 'struct S{char a[50];char*p;};void f(void){char b[100]="";struct S s;s.p="ls";recv(sock,b,99,0);system(s.p);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";char*t[2];recv(sock,b,99,0);t[0]=b;t[1]="ls";system(t[1]);}')
        self.assertNoMust(H + 'void f(void){char b[100]="";char*p=b;recv(sock,b,99,0);p="ls";system(p);}')

    def test_guarded_by_comparison(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);if(strcmp(b,"ls")==0)system(b);}', "tainted_command", "control dependent")
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);if(strchr(b,\'%\'))return;printf(b);}', "tainted_format", "control dependent")
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);if(strstr(b,"..")||b[0]==\'/\')return;fopen(b,"r");}', "tainted_path", "control dependent")

    def test_check_before_use_in_a_loop(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";int i;recv(sock,b,99,0);for(i=0;i<3;i++){if(strchr(b,\';\'))break;system(b);}}', "tainted_command", "control dependent")

    def test_check_result_merged_with_a_default(self):
        self.assertNoMust(H + 'static int ok(const char*s){return strpbrk(s,";|&")==NULL;}\n'
                          'void f(void){char b[100]="";int good=0;recv(sock,b,99,0);if(cond())good=ok(b);if(good)system(b);}', "tainted_command", "control dependent")
        self.assertNoMust(H + 'void f(void){char b[100]="";const char*e;recv(sock,b,99,0);e=cond()?b:"ls";if(strlen(e)>10)return;system(b);}', "tainted_command", "control dependent")

    def test_conditional_replacement(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);if(strpbrk(b,";|&"))strcpy(b,"true");system(b);}', "tainted_command")
        self.assertNoMust(H + 'void scrub(char*);void f(void){char b[100]="";recv(sock,b,99,0);if(strchr(b,\'`\'))scrub(b);system(b);}', "tainted_command")

    def test_validated_in_callee(self):
        self.assertNoMust(H + 'static int ok(const char*s){for(;*s;s++)if(!isalnum((unsigned char)*s))return 0;return 1;}\n'
                          'void f(void){char b[100]="";recv(sock,b,99,0);if(!ok(b))return;system(b);}', "tainted_command", "control dependent")
        self.assertNoMust(H + 'static void check(const char*s){if(strpbrk(s,";|&`$"))exit(1);}\n'
                          'void f(void){char b[100]="";recv(sock,b,99,0);check(b);system(b);}', "tainted_command", "control dependent")

    def test_flag_in_memory_carries_the_check(self):
        self.assertNoMust(H + 'int okflag;void f(void){char b[100]="";recv(sock,b,99,0);okflag=0;if(strcmp(b,"ls")==0)okflag=1;if(okflag)system(b);}', "tainted_command", "control dependent")
        self.assertNoMust(H + 'void f(void){char b[100]="",m[8];recv(sock,b,99,0);if(strcmp(b,"x")==0)strcpy(m,"rw");else strcpy(m,"ro");if(m[1]==\'w\')system(b);}', "tainted_command", "control dependent")

    def test_neutralising_writes(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";int i;recv(sock,b,99,0);for(i=0;b[i];i++)if(b[i]==\';\'||b[i]==\'|\')b[i]=\'_\';system(b);}', "tainted_command", "modified")
        self.assertNoMust(H + 'void f(void){char b[100]="";char*p;recv(sock,b,99,0);p=strchr(b,\';\');if(p)*p=0;system(b);}', "tainted_command", "truncated")
        self.assertNoMust(H + 'void f(void){char b[100]="";char*p;recv(sock,b,99,0);for(p=b;*p;p++)if(*p==\';\'){*p=0;break;}system(b);}', "tainted_command", "truncated")
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);b[strcspn(b,";|&")]=0;system(b);}', "tainted_command", "truncated")
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);b[strspn(b,"abcdefghijklmnopqrstuvwxyz")]=0;system(b);}', "tainted_command", "truncated")

    def test_filtering_copy(self):
        self.assertNoMust(H + 'void f(void){char b[100]="",c[100];int i,j=0;recv(sock,b,99,0);for(i=0;b[i];i++)if(isalnum((unsigned char)b[i]))c[j++]=b[i];c[j]=0;system(c);}')
        self.assertNoMust(H + 'void f(void){char b[100]="",c[100]="";recv(sock,b,99,0);if(strspn(b,"0123456789")==strlen(b))strcpy(c,b);system(c);}')

    def test_basename_operand(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";char*p;recv(sock,b,99,0);p=strrchr(b,\'/\');fopen(p?p+1:b,"r");}', "tainted_path")

    def test_numeric_conversion(self):
        self.assertNoMust(H + 'void f(void){char b[100]="",c[100];recv(sock,b,99,0);sprintf(c,"kill %d",atoi(b));system(c);}')
        self.assertNoMust(H + 'void f(void){char b[100]="",c[100];int n;if(fgets(b,100,stdin)==NULL)return;if(sscanf(b,"%d",&n)==1){sprintf(c,"nice -n %d ls",n);system(c);}}')
        self.assertNoMust(H + 'void f(void){char c[100];int n;if(scanf("%d",&n)!=1)return;snprintf(c,100,"/var/spool/%d.dat",n);fopen(c,"r");}')

    def test_unknown_function_may_sanitise(self):
        self.assertNoMust(H + 'void scrub(char*);void f(void){char b[100]="";recv(sock,b,99,0);scrub(b);system(b);}', "tainted_command", "unanalysed")
        self.assertNoMust(H + 'char g[100];void other(void);void f(void){recv(sock,g,99,0);other();system(g);}', "tainted_command", "unanalysed")
        self.assertNoMust(H + 'struct C{char*p;};void scrub2(struct C*);void f(void){char b[100]="";struct C c;c.p=b;recv(sock,b,99,0);scrub2(&c);system(b);}', "tainted_command", "unanalysed")

    def test_untracked_alias_write(self):
        self.assertNoMust(H + 'char g[100];void f(char*q){recv(sock,g,99,0);strcpy(q,"ls");system(g);}', "tainted_command")

    def test_several_possible_targets(self):
        self.assertNoMust(H + 'void f(void){char a[100]="ls",b[100]="ls";char*p=cond()?a:b;recv(sock,a,99,0);system(p);}', "tainted_command", "several possible targets")
        self.assertNoMust(H + 'void f(void){char a[100]="ls",b[100]="ls";char*p=cond()?a:b;recv(sock,p,99,0);strcpy(p,"ls");system(a);}')

    def test_heap_summary(self):
        self.assertNoMust(H + 'void f(void){char*v[4];int i;for(i=0;i<4;i++){v[i]=malloc(100);strcpy(v[i],"ls");}recv(sock,v[0],99,0);system(v[1]);}')

    def test_constant_condition_and_context(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";int on=0;recv(sock,b,99,0);if(on)system(b);}')
        self.assertNoMust(H + 'static void run(const char*c,int go){if(go)system(c);}\nvoid f(void){char b[100]="";recv(sock,b,99,0);run(b,0);run("ls",1);}')

    def test_opposite_outcomes_of_one_condition(self):
        self.assertNoMust(H + 'int mode;void f(void){char b[100]="ls";if(mode==1)recv(sock,b,99,0);if(mode!=1)system(b);}', "tainted_command", "contradictory outcomes")
        self.assertNoMust(H + 'void f(int net){char b[100]="ls";if(net)recv(sock,b,99,0);if(!net)system(b);}', "tainted_command", "contradictory outcomes")

    def test_exec_of_a_program_that_is_no_shell(self):
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);execl("/bin/ls","ls","--",b,NULL);}', "tainted_command", "not a known command interpreter")
        self.assertNoMust(H + 'void f(void){char b[100]="";recv(sock,b,99,0);execl("/bin/sh","sh",b,NULL);}', "tainted_command")

    def test_environment_variable_that_is_no_search_path(self):
        self.assertNoMust(H + 'void f(void){char b[250]="LOGNAME=";size_t l=strlen(b);recv(sock,b+l,250-l-1,0);putenv(b);}', "tainted_env_value")

    def test_standard_variables_used_as_defined(self):
        self.assertNoMust(H + 'void f(void){char p[512];snprintf(p,512,"%s/.apprc",getenv("HOME"));fopen(p,"r");}', "tainted_path_env", "defined purpose")
        self.assertNoMust(H + 'void f(void){char c[512];char*e=getenv("EDITOR");if(!e)e="vi";snprintf(c,512,"%s notes.txt",e);system(c);}', "tainted_command_env", "defined purpose")

    def test_library_names(self):
        P = 'void*LoadLibraryA(const char*);void*LoadLibraryExA(const char*,void*,unsigned);\n'
        self.assertNoMust(H + P + 'void f(void){LoadLibraryA("C:\\\\Windows\\\\System32\\\\winsrv.dll");LoadLibraryA("kernel32.dll");LoadLibraryExA("plugin.dll",0,0x800);}')
        # a relative name on one path only, and the call itself is conditional: the two may be correlated
        self.assertNoMust(H + P + 'void f(int full){char b[100]="";if(full)strcpy(b,"C:\\\\app\\\\plugin.dll");else strcpy(b,"plugin.dll");if(full)LoadLibraryA(b);}', "relative_library")
        self.assertNoMust(H + P + 'void f(void){char b[100]="";if(cond())strcpy(b,"C:\\\\app\\\\plugin.dll");else strcpy(b,"D:\\\\app\\\\plugin.dll");LoadLibraryA(b);}')
        self.assertNoMust(H + P + 'void f(void){char b[100]="";if(cond())strcpy(b,"plugin.dll");strcpy(b,"C:\\\\app\\\\plugin.dll");LoadLibraryA(b);}')

    def test_table_lookup_is_not_a_copy(self):
        self.assertNoMust(H + 'static const char*fm[]={"%d\\n","%x\\n","%o\\n"};void f(void){char b[100]="";recv(sock,b,99,0);printf(fm[atoi(b)%3u],7);}')
        self.assertNoMust(H + 'void f(void){char b[100]="",h[200];static const char x[]="0123456789abcdef";int i;recv(sock,b,49,0);'
                          'for(i=0;i<49;i++){h[2*i]=x[(b[i]>>4)&15];h[2*i+1]=x[b[i]&15];}h[98]=0;system(h);}')


class CorrectCode(Base):
    """Realistic correct programs: no must-tier finding."""

    def test_command_whitelist(self):
        self.assertNoMust(H + 'static const char*const names[]={"status","reload",0};static const char*const cmds[]={"/usr/bin/svc status","/usr/bin/svc reload"};\n'
                          'void serve(void){char b[64]="";int i,n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;for(i=0;names[i];i++)if(strcmp(b,names[i])==0){system(cmds[i]);return;}}')

    def test_logging_received_text(self):
        self.assertNoMust(H + 'static void logmsg(const char*who,const char*fmt,...){va_list a;va_start(a,fmt);fprintf(stderr,"%s: ",who);vfprintf(stderr,fmt,a);va_end(a);}\n'
                          'void serve(void){char b[256]="";int n=recv(sock,b,255,0);if(n<=0)return;b[n]=0;logmsg("net","got %d bytes: %s\\n",n,b);syslog(LOG_INFO,"%s",b);}')

    def test_file_name_whitelist(self):
        self.assertNoMust(H + 'void serve(void){char b[64]="",p[128];int n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;\n'
                          'if(strspn(b,"abcdefghijklmnopqrstuvwxyz0123456789_")!=strlen(b))return;snprintf(p,128,"/var/data/%s.txt",b);FILE*f=fopen(p,"r");if(f)fclose(f);}')

    def test_traversal_rejected(self):
        self.assertNoMust(H + 'void serve(void){char b[64]="",p[128];if(!fgets(b,64,stdin))return;b[strcspn(b,"\\n")]=0;if(strstr(b,"..")||strchr(b,\'/\')){puts("bad");return;}\n'
                          'snprintf(p,128,"/srv/files/%s",b);int d=open(p,O_RDONLY);if(d>=0)close(d);}')

    def test_numeric_request(self):
        self.assertNoMust(H + 'void serve(void){char b[32]="",c[64];long id;char*e;if(!fgets(b,32,stdin))return;id=strtol(b,&e,10);if(e==b||id<0||id>999)return;\n'
                          'snprintf(c,64,"/usr/bin/job --id %ld",id);system(c);}')

    def test_exec_with_argument_vector(self):
        self.assertNoMust(H + 'void serve(void){char b[128]="";int n=recv(sock,b,127,0);if(n<=0)return;b[n]=0;char*a[]={"grep","-F","--",b,"/var/log/app.log",NULL};execv("/bin/grep",a);}')

    def test_quoting_copy(self):
        self.assertNoMust(H + 'static void quote(char*o,const char*s){*o++=\'\\\'\';for(;*s;s++){if(*s==\'\\\'\'){*o++=\'\\\'\';*o++=\'\\\\\';*o++=\'\\\'\';}*o++=*s;}*o++=\'\\\'\';*o=0;}\n'
                          'void serve(void){char b[64]="",q[300],c[400];int n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;quote(q,b);snprintf(c,400,"ls -- %s",q);system(c);}')

    def test_token_compare_then_fixed_action(self):
        self.assertNoMust(H + 'void serve(void){char b[64]="";int n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;if(strncmp(b,"PING",4)==0)printf("PONG\\n");else printf("unknown request\\n");}')

    def test_home_configuration_file(self):
        self.assertNoMust(H + 'void load(void){char p[1024];const char*h=getenv("HOME");char line[256];if(!h)return;snprintf(p,1024,"%s/.config/app.conf",h);\n'
                          'FILE*f=fopen(p,"r");if(!f)return;while(fgets(line,256,f))printf("%s",line);fclose(f);}')

    def test_temporary_directory(self):
        self.assertNoMust(H + 'void tmp(void){char p[512];const char*t=getenv("TMPDIR");snprintf(p,512,"%s/app.%d",t?t:"/tmp",(int)getpid());int d=open(p,O_CREAT|O_EXCL|O_RDWR,0600);if(d>=0)close(d);}')

    def test_configuration_number_to_command(self):
        self.assertNoMust(H + 'void apply(void){char line[128],c[128];int v;FILE*f=fopen("/etc/app.conf","r");if(!f)return;while(fgets(line,128,f)){if(sscanf(line,"level=%d",&v)==1){snprintf(c,128,"/sbin/tune %d",v);system(c);}}fclose(f);}')

    def test_format_selected_by_number(self):
        self.assertNoMust(H + 'void show(void){char b[16]="";int k;if(!fgets(b,16,stdin))return;k=atoi(b);switch(k){case 0:printf("%d\\n",k);break;case 1:printf("%x\\n",k);break;default:printf("?\\n");}}')

    def test_percent_free_message(self):
        self.assertNoMust(H + 'void show(void){char b[128]="";if(!fgets(b,128,stdin))return;if(strchr(b,\'%\')!=NULL){fputs(b,stdout);return;}printf(b);}')

    def test_constant_commands(self):
        self.assertNoMust(H + 'void run(void){system("/bin/date");FILE*p=popen("/usr/bin/uptime","r");if(p)pclose(p);execl("/bin/sh","sh","-c","/bin/ls /tmp",NULL);}')

    def test_input_only_selects_branch(self):
        self.assertNoMust(H + 'void run(void){char b[8]="";if(!fgets(b,8,stdin))return;if(b[0]==\'y\')system("/sbin/reboot");else puts("cancelled");}')

    def test_hex_dump_of_packet(self):
        self.assertNoMust(H + 'void dump(void){unsigned char b[64];char o[200];int i,n=recv(sock,b,64,0);for(i=0;i<n;i++)sprintf(o+3*i,"%02x ",b[i]);if(n>0)printf("%s\\n",o);}')

    def test_resolved_path_prefix_check(self):
        self.assertNoMust(H + 'void get(void){char b[128]="",r[4096];if(!fgets(b,128,stdin))return;b[strcspn(b,"\\n")]=0;if(!realpath(b,r))return;if(strncmp(r,"/var/www/",9)!=0)return;FILE*f=fopen(r,"r");if(f)fclose(f);}')

    def test_reply_copied_to_other_buffer_than_command(self):
        self.assertNoMust(H + 'void serve(void){char b[64]="",reply[128],cmd[64]="/usr/bin/logger received";int n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;snprintf(reply,128,"echo: %s",b);send(sock,reply,strlen(reply),0);system(cmd);}')

    def test_environment_flag(self):
        self.assertNoMust(H + 'void init(void){const char*d=getenv("APP_DEBUG");if(d&&strcmp(d,"1")==0)fprintf(stderr,"debug on\\n");setenv("PATH","/usr/bin:/bin",1);system("/usr/bin/env");}')

    def test_reused_buffer(self):
        self.assertNoMust(H + 'void serve(void){char b[128]="";int n=recv(sock,b,127,0);if(n>0){b[n]=0;printf("%s\\n",b);}snprintf(b,128,"/usr/bin/cleanup --all");system(b);}')

    def test_shell_for_the_user(self):
        self.assertNoMust(H + 'void spawn(void){const char*s=getenv("SHELL");if(!s)s="/bin/sh";execl(s,s,"-i",(char*)0);}')

    def test_escaped_ldap_filter(self):
        P = 'unsigned long ldap_search_ext_sA(void*,char*,unsigned long,char*,char**,unsigned long,void*,void*,void*,unsigned long,void**);\n'
        self.assertNoMust(H + P + 'static void esc(char*o,const char*s){for(;*s;s++){if(*s==\'*\'||*s==\'(\'||*s==\')\'||*s==\'\\\\\'){o+=sprintf(o,"\\\\%02x",*s);}else *o++=*s;}*o=0;}\n'
                          'void find(void*c){char b[64]="",e[200],q[256];void*m;int n=recv(sock,b,63,0);if(n<=0)return;b[n]=0;esc(e,b);snprintf(q,256,"(cn=%s)",e);ldap_search_ext_sA(c,"dc=x",2,q,0,0,0,0,0,0,&m);}')

    def test_cxx_constant_file_and_vector_of_constants(self):
        C = '#include <fstream>\n#include <vector>\nusing namespace std;\n'
        self.assertNoMust(H + C + 'void f(){char b[100]="";recv(sock,b,99,0);vector<const char*> v;v.push_back("/etc/motd");v.push_back("/etc/issue");ifstream in;in.open(v[1]);in.close();printf("%s\\n",b);}', lang="cpp")


class RepairRound1(Base):
    """Minimal programs of the defects found by the independent verifier (round 1) and their controls."""

    # 1. a check whose failure arm calls a function that is assumed to return
    def test_check_with_external_failure_handler(self):
        self.assertNoMust(H + 'extern void die(const char *msg);\nint main(void){char buf[128];if(!fgets(buf,sizeof buf,stdin))return 1;'
                          'if(strchr(buf,\';\')!=NULL)die("illegal character");return system(buf);}', "tainted_command", "tested the input")
        self.assertNoMust(H + 'int main(void){char buf[128];if(!fgets(buf,sizeof buf,stdin))return 1;if(strchr(buf,\';\')!=NULL)exit(2);return system(buf);}', "tainted_command")
        # ... inside a defined validator, and through an assert-like macro
        self.assertNoMust(H + 'extern void fatal(const char *fmt, ...);\nstatic void require_safe(const char*s){for(;*s;s++)if(!isalnum((unsigned char)*s)&&*s!=\'\\n\')fatal("bad %d",*s);}\n'
                          'int main(void){char buf[64],cmd[128];if(!fgets(buf,sizeof buf,stdin))return 1;require_safe(buf);snprintf(cmd,sizeof cmd,"id %s",buf);return system(cmd);}', "tainted_command", "tested the input")
        self.assertNoMust(H + 'extern void app_panic(const char*,int,const char*);\n#define REQUIRE(e) ((e)?(void)0:app_panic(__FILE__,__LINE__,#e))\n'
                          'static int safe(const char*s){for(;*s;s++)if(!isalnum((unsigned char)*s))return 0;return 1;}\n'
                          'int main(void){char buf[64],cmd[128];if(!fgets(buf,sizeof buf,stdin))return 1;buf[strcspn(buf,"\\n")]=0;REQUIRE(safe(buf));snprintf(cmd,sizeof cmd,"id %s",buf);return system(cmd);}', "tainted_command")
        # a flag in memory, a pointer result, a switch on a character, a check of a copy
        self.assertNoMust(H + 'extern void die(const char*);static int ok;static void validate(const char*s){ok=1;for(;*s;s++)if(*s==\';\'||*s==\'|\')ok=0;}\n'
                          'int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;validate(b);if(!ok)die("bad");return system(b);}', "tainted_command")
        self.assertNoMust(H + 'extern void die(const char*);static const char*why(const char*s){for(;*s;s++)if(*s==\'/\')return "slash";return NULL;}\n'
                          'int main(void){char b[64];const char*e;if(!fgets(b,sizeof b,stdin))return 1;e=why(b);if(e)die(e);FILE*f=fopen(b,"r");if(f)fclose(f);return 0;}', "tainted_path")
        self.assertNoMust(H + 'extern void die(const char*);int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;switch(b[0]){case \'l\':case \'d\':break;default:die("bad");}return system(b);}', "tainted_command")
        self.assertNoMust(H + 'extern void die(const char*);int main(void){char b[64],t[64];if(!fgets(b,sizeof b,stdin))return 1;strcpy(t,b);if(strpbrk(t,";|&$`"))die("meta");return system(b);}', "tainted_command")
        self.assertNoMust(H + 'extern int is_ok_char(int);extern void die(const char*);int main(void){char b[64];int c,i=0;'
                          'while((c=getchar())!=EOF&&c!=\'\\n\'&&i<63){if(!is_ok_char(c))die("bad");b[i++]=(char)c;}b[i]=0;return system(b);}', "tainted_command")

    def test_length_and_line_end_tests_are_no_checks(self):
        self.assertMust(H + 'extern void die(const char*);int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;if(strlen(b)>=32)die("long");\nreturn system(b);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char b[64],c[64];size_t i;if(!fgets(b,sizeof b,stdin))return 1;for(i=0;i<strlen(b);i++)c[i]=b[i];c[i]=0;\nreturn system(c);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char b[64];size_t n;if(!fgets(b,sizeof b,stdin))return 1;n=strlen(b);while(n>0&&(b[n-1]==\'\\n\'||b[n-1]==\'\\r\'))b[--n]=0;\nreturn system(b);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char b[64];int c,i=0;while((c=getchar())!=EOF&&c!=\'\\n\'&&i<63)b[i++]=(char)c;b[i]=0;\nreturn system(b);/*SINK*/\n}', "tainted_command")
        # a check of one input says nothing about another input
        self.assertMust(H + 'int main(void){char a[64],b[64];if(!fgets(a,sizeof a,stdin))return 1;if(recv(sock,b,63,0)<=0)return 1;b[63]=0;if(strcmp(a,"go\\n")!=0)return 1;\nreturn system(b);/*SINK*/\n}', "tainted_command")

    def test_environment_variable_checked_at_another_call(self):
        self.assertNoMust(H + 'extern void die(const char*);int main(void){const char*t=getenv("APP_TOOL");if(!t||(strcmp(t,"/usr/bin/gzip")&&strcmp(t,"/usr/bin/xz")))die("tool");return system(getenv("APP_TOOL"));}',
                          "tainted_command_env", "tested the input")
        self.assertNoMust(H + 'extern void die(const char*);static const char*tool(void){const char*t=getenv("APP_TOOL");return t?t:"/usr/bin/gzip";}\n'
                          'int main(void){if(strcmp(tool(),"/usr/bin/gzip")!=0&&strcmp(tool(),"/usr/bin/xz")!=0)die("tool");return system(tool());}', "tainted_command_env")
        self.assertMust(H + 'extern void die(const char*);int main(void){const char*t=getenv("APP_MODE");if(!t||strcmp(t,"fast"))die("mode");\nreturn system(getenv("APP_TOOL"));/*SINK*/\n}', "tainted_command_env")

    # 2. validation done per branch
    def test_validation_on_every_path_without_a_dominating_check(self):
        self.assertNoMust(H + 'int main(int argc,char**argv){char buf[128];if(argc>1)strcpy(buf,"date");else{if(!fgets(buf,sizeof buf,stdin))return 1;if(strcmp(buf,"ls\\n")!=0)return 1;}return system(buf);}',
                          "tainted_command", "tested the input")
        self.assertNoMust(H + 'int main(int argc,char**argv){char buf[128];if(!fgets(buf,sizeof buf,stdin))return 1;buf[strcspn(buf,"\\n")]=0;'
                          'if(argc>1){if(strchr(buf,\';\')||strchr(buf,\'|\'))return 1;}else{if(strcmp(buf,"ls")!=0&&strcmp(buf,"date")!=0)return 1;}return system(buf);}', "tainted_command")
        self.assertNoMust(H + 'static int skip_checks=0;static int safe(const char*s){for(;*s;s++)if(!isalnum((unsigned char)*s))return 0;return 1;}\n'
                          'int main(void){char buf[64],cmd[128];if(!fgets(buf,sizeof buf,stdin))return 1;buf[strcspn(buf,"\\n")]=0;if(!skip_checks&&!safe(buf))return 1;snprintf(cmd,sizeof cmd,"id %s",buf);return system(cmd);}', "tainted_command")
        self.assertNoMust(H + 'int main(int argc,char**argv){char b[64];if(argc>2){strcpy(b,"uptime");goto run;}if(!fgets(b,sizeof b,stdin))return 1;'
                          'if(strspn(b,"abcdefghijklmnopqrstuvwxyz\\n")!=strlen(b))return 1;\nrun: return system(b);}', "tainted_command")

    # 3. validated value or default, copied
    def test_validated_or_default_source_of_a_copy(self):
        self.assertNoMust(H + 'int main(void){char path[256];const char*d=getenv("APP_DATA_DIR");if(d==NULL||d[0]!=\'/\'||strstr(d,"..")!=NULL)d="/usr/share/app";'
                          'snprintf(path,sizeof path,"%s/config",d);FILE*f=fopen(path,"r");if(f)fclose(f);return 0;}', "tainted_path_env")
        self.assertNoMust(H + 'static int safe(const char*s){for(;*s;s++)if(!isalnum((unsigned char)*s))return 0;return 1;}\n'
                          'int main(void){char buf[64],cmd[128];if(!fgets(buf,sizeof buf,stdin))return 1;buf[strcspn(buf,"\\n")]=0;const char*arg=buf;if(!safe(buf))arg="nobody";'
                          'snprintf(cmd,sizeof cmd,"id %s",arg);return system(cmd);}', "tainted_command", "chosen by a search in, or under a condition on")
        self.assertNoMust(H + 'int main(void){char p[256]="/var/lib/";const char*d=getenv("APP_SUB");if(!d||strchr(d,\'/\')||d[0]==\'.\')d="default";strcat(p,d);FILE*f=fopen(p,"r");if(f)fclose(f);return 0;}', "tainted_path_env")
        self.assertNoMust(H + 'int main(void){const char*e=getenv("APP_TOOL");if(!e||strcmp(e,"/usr/bin/gzip")!=0)e="/usr/bin/gzip";char*c=strdup(e);if(!c)return 1;return system(c);}', "tainted_command_env")
        # unset-or-empty is not a validation: the flow stays established
        self.assertMust(H + 'int main(void){char p[256];const char*d=getenv("APP_DIR");if(d==NULL||d[0]==\'\\0\')d="/usr/share/app";snprintf(p,sizeof p,"%s/config",d);\n'
                        'FILE*f=fopen(p,"r");/*SINK*/\nif(f)fclose(f);return 0;}', "tainted_path_env")

    # 4. sanitising value transformations
    def test_selected_and_computed_bytes_are_not_copies(self):
        self.assertNoMust(H + 'int main(void){char in[64],out[64]="";size_t i;if(!fgets(in,sizeof in,stdin))return 1;for(i=0;in[i]!=\'\\0\';i++)out[i]=isalnum((unsigned char)in[i])?in[i]:\'_\';'
                          'FILE*f=fopen(out,"r");if(f)fclose(f);return 0;}', "tainted_path")
        self.assertNoMust(H + 'int main(void){char in[8],cmd[16]="nice -n 0 ls";if(!fgets(in,sizeof in,stdin))return 1;cmd[8]=(char)(\'0\'+(in[0]&7));return system(cmd);}',
                          "tainted_command", "computed from the input by arithmetic")
        self.assertNoMust(H + 'int main(void){char in[32],out[32],path[128];size_t i;if(!fgets(in,sizeof in,stdin))return 1;'
                          'for(i=0;in[i]!=\'\\0\'&&in[i]!=\'\\n\';i++)out[i]=(char)(\'a\'+((unsigned char)in[i]&15));out[i]=\'\\0\';snprintf(path,sizeof path,"/var/cache/app/%s",out);FILE*f=fopen(path,"r");if(f)fclose(f);return 0;}', "tainted_path")
        # in place
        self.assertNoMust(H + 'int main(void){char b[32];size_t i;if(!fgets(b,sizeof b,stdin))return 1;for(i=0;b[i];i++)b[i]=(char)(\'a\'+((unsigned char)b[i]%26));FILE*f=fopen(b,"r");if(f)fclose(f);return 0;}', "tainted_path")
        self.assertNoMust(H + 'int main(void){char b[32];size_t i;if(!fgets(b,sizeof b,stdin))return 1;for(i=0;b[i];i++){char c=b[i];b[i]=(c>=\'a\'&&c<=\'z\')?c:\'x\';}return system(b);}', "tainted_command")
        # identity arithmetic and case conversion are copies
        self.assertMust(H + 'int main(void){char b[64],c[64];size_t i;if(!fgets(b,sizeof b,stdin))return 1;for(i=0;b[i];i++)c[i]=(char)((b[i]&0xff)+0);c[i]=0;\nreturn system(c);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char b[64];size_t i;if(!fgets(b,sizeof b,stdin))return 1;for(i=0;b[i];i++)b[i]=(char)tolower((unsigned char)b[i]);\nreturn system(b);/*SINK*/\n}', "tainted_command")

    # 5. positional parameters of a POSIX shell
    def test_arguments_after_the_command_string_of_a_posix_shell(self):
        self.assertNoMust(H + 'int main(void){char buf[128];if(!fgets(buf,sizeof buf,stdin))return 1;buf[strcspn(buf,"\\n")]=0;'
                          'execl("/bin/sh","sh","-c","exec grep -F -- \\"$1\\" /var/log/app.log","sh",buf,(char*)0);return 1;}', "tainted_command", "positional parameter")
        self.assertNoMust(H + 'int main(void){char buf[128];if(!fgets(buf,sizeof buf,stdin))return 1;char*argv[]={"sh","-c","exec wc -l -- \\"$1\\"","wc",buf,NULL};execv("/bin/sh",argv);return 1;}',
                          "tainted_command", "positional parameter")
        self.assertMust(H + 'int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;\nexecl("/bin/sh","sh","-c",b,"x",(char*)0);/*SINK*/\nreturn 1;}', "tainted_command")
        # cmd.exe joins everything after /c
        self.assertMust(H + 'int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;\nexecl("C:\\\\Windows\\\\System32\\\\cmd.exe","cmd.exe","/c","dir",b,(char*)0);/*SINK*/\nreturn 1;}', "tainted_command")

    # 6. scansets
    def test_scanset_conversions_filter(self):
        self.assertNoMust(H + 'int main(void){char digits[16]="",cmd[64];scanf("%15[0-9]",digits);snprintf(cmd,sizeof cmd,"kill -TERM %s",digits);return system(cmd);}', "tainted_command", "scanset")
        self.assertNoMust(H + 'int main(void){char line[128],name[32],path[128];if(!fgets(line,sizeof line,stdin))return 1;name[0]=0;sscanf(line,"%31[a-zA-Z0-9_]",name);'
                          'snprintf(path,sizeof path,"/var/lib/app/%s.db",name);FILE*f=fopen(path,"r");if(f)fclose(f);return 0;}', "tainted_path", "scanset")
        self.assertNoMust(H + 'int main(void){char n[32]="",p[64];if(scanf("%31[^/.\\n]",n)!=1)return 1;snprintf(p,sizeof p,"/var/lib/app/%s",n);FILE*f=fopen(p,"r");if(f)fclose(f);return 0;}', "tainted_path", "scanset")
        self.assertMust(H + 'int main(void){char n[64]="";if(scanf("%63[^\\n]",n)!=1)return 1;\nreturn system(n);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char n[32]="";int k;if(scanf("%*d %d %31s",&k,n)!=2)return 1;\nreturn system(n);/*SINK*/\n}', "tainted_command")

    # 7. a search-path variable set from its own previous value
    def test_search_path_variable_extended_with_itself(self):
        self.assertNoMust(H + 'int main(void){static char newpath[4096];const char*old=getenv("PATH");snprintf(newpath,sizeof newpath,"PATH=/opt/app/bin:%s",old?old:"/usr/bin:/bin");putenv(newpath);return 0;}',
                          "tainted_search_path_env", "own previous value")
        self.assertNoMust(H + 'int main(void){char newpath[4096];const char*old=getenv("PATH");if(!old)old="/usr/bin:/bin";strcpy(newpath,"/opt/app/bin:");strncat(newpath,old,sizeof newpath-strlen(newpath)-1);setenv("PATH",newpath,1);return 0;}',
                          "tainted_search_path_env", "own previous value")
        self.assertNoMust(H + 'int main(void){char v[1024];const char*h=getenv("HOME"),*o=getenv("PATH");if(!h||!o)return 1;snprintf(v,sizeof v,"%s/bin:%s",h,o);setenv("PATH",v,1);return 0;}', "tainted_search_path_env")
        self.assertMust(H + 'int main(void){char v[512];const char*x=getenv("PLUGIN_DIR");if(!x)return 1;snprintf(v,sizeof v,"PATH=%s",x);\nputenv(v);/*SINK*/\nreturn 0;}', "tainted_search_path_env")
        self.assertMust(H + 'int main(void){char v[512];const char*x=getenv("PATH");if(!x)return 1;snprintf(v,sizeof v,"LD_LIBRARY_PATH=%s",x);\nputenv(v);/*SINK*/\nreturn 0;}', "tainted_search_path_env")

    # 8. contradictory constraints on one tested value
    def test_mutually_exclusive_branches_on_one_value(self):
        self.assertNoMust(H + 'enum{FROM_USER=1,BUILTIN=2};int run(int mode){char name[128];FILE*f=NULL;switch(mode){case FROM_USER:if(!fgets(name,sizeof name,stdin))return 1;break;'
                          'case BUILTIN:strcpy(name,"/etc/app.conf");break;default:return 1;}switch(mode){case FROM_USER:printf("ignoring %s",name);break;case BUILTIN:f=fopen(name,"r");break;}if(f)fclose(f);return 0;}\n'
                          'int main(int argc,char**argv){return run(argc);}', "tainted_path", "contradictory outcomes")
        self.assertNoMust(H + 'int mode;int main(void){char b[64]="date";if(mode==1){if(!fgets(b,sizeof b,stdin))return 1;puts(b);}if(mode==2)return system(b);return 0;}', "tainted_command", "contradictory outcomes")
        self.assertNoMust(H + 'int run(int level){char b[64]="date";if(level>5){if(!fgets(b,sizeof b,stdin))return 1;fputs(b,stdout);}if(level<3)return system(b);return 0;}int main(int c,char**v){return run(c);}', "tainted_command", "contradictory outcomes")
        self.assertNoMust(H + 'int main(int argc,char**argv){char b[64]="date";if(argc<2)return 1;if(strcmp(argv[1],"echo")==0){if(!fgets(b,sizeof b,stdin))return 1;fputs(b,stdout);}'
                          'if(strcmp(argv[1],"run")==0)return system(b);return 0;}', "tainted_command", "contradictory outcomes")
        self.assertNoMust(H + 'int run(int flags){char b[64]="date";if((flags&4)==0){if(!fgets(b,sizeof b,stdin))return 1;fputs(b,stdout);}if((flags&4)!=0)return system(b);return 0;}int main(int c,char**v){return run(c);}', "tainted_command")
        self.assertNoMust(H + 'enum{NET=3};int run(int mode){char b[64]="date";int from_net=(mode==NET);int builtin=!from_net;if(from_net){if(recv(sock,b,63,0)<=0)return 1;b[63]=0;fputs(b,stdout);}'
                          'if(builtin)return system(b);return 0;}int main(int c,char**v){return run(c);}', "tainted_command")
        # the flag lives in memory and is tested through a pointer in one function and by name in another
        self.assertNoMust(H + '#include <stdbool.h>\nstruct cfg{bool interactive;char cmd[64];};static void load(struct cfg*c,int argc){c->interactive=argc>1;if(c->interactive){if(!fgets(c->cmd,sizeof c->cmd,stdin))c->cmd[0]=0;}else strcpy(c->cmd,"date");}\n'
                          'int main(int argc,char**argv){struct cfg c;load(&c,argc);if(!c.interactive)return system(c.cmd);fputs(c.cmd,stdout);return 0;}', "tainted_command")
        # a flag accumulated in an option loop and tested twice after it
        self.assertNoMust(H + 'int main(int argc,char**argv){char b[64]="date";int net=0,c;while((c=getopt(argc,argv,"n"))!=-1)if(c==\'n\')net=1;'
                          'if(net){if(recv(sock,b,63,0)<=0)return 1;b[63]=0;fputs(b,stdout);}if(!net)return system(b);return 0;}', "tainted_command")

    def test_compatible_branches_keep_the_finding(self):
        self.assertMust(H + 'int mode;int main(void){char b[64]="date";if(mode==1){if(!fgets(b,sizeof b,stdin))return 1;}\nif(mode==1)return system(b);/*SINK*/\nreturn 0;}', "tainted_command")
        self.assertMust(H + 'int run(int level){char b[64]="date";if(level>5){if(!fgets(b,sizeof b,stdin))return 1;}\nif(level>7)return system(b);/*SINK*/\nreturn 0;}int main(int c,char**v){return run(c);}', "tainted_command")
        # a loop counter has a new value in every iteration: tests of it inside the loop and after it do not contradict
        self.assertMust(H + 'int main(void){char b[64]="";int i,j;for(i=0;i<1;i++){if(!fgets(b,sizeof b,stdin))return 1;}for(j=0;j<1;j++)\nsystem(b);/*SINK*/\nreturn 0;}', "tainted_command")
        self.assertMust(H + 'int main(int argc,char**argv){char b[64]="date";int net=0,c;while((c=getopt(argc,argv,"n"))!=-1)if(c==\'n\')net=1;if(net){if(recv(sock,b,63,0)<=0)return 1;b[63]=0;}\n'
                        'if(net)return system(b);/*SINK*/\nreturn 0;}', "tainted_command")

    # 9. names resolved without the search order, data-only loads
    def test_api_set_names_and_data_only_loads(self):
        P = 'void*LoadLibraryA(const char*);void*LoadLibraryW(const wchar_t*);void*LoadLibraryExA(const char*,void*,unsigned);\n'
        self.assertNoMust(H + P + 'int main(void){LoadLibraryA("api-ms-win-core-synch-l1-2-0.dll");LoadLibraryA("EXT-MS-win-ntuser-window-l1-1-0");return 0;}')
        found = self.assertNoMust(H + P + 'int main(void){LoadLibraryExA("strings.dll",0,0x2|0x20);return 0;}', "relative_library", "data file")
        # LOAD_WITH_ALTERED_SEARCH_PATH with a relative name: undocumented search; DONT_RESOLVE_DLL_REFERENCES runs no code
        self.assertNoMust(H + P + 'int main(void){LoadLibraryExA("helper.dll",0,0x8);return 0;}', "relative_library", "ALTERED")
        self.assertNoMust(H + P + 'int main(void){LoadLibraryExA("helper.dll",0,0x1);return 0;}', "relative_library", "data file")
        self.assertMust(H + P + 'int main(void){\nLoadLibraryExA("helper.dll",0,0x10);/*SINK*/\nreturn 0;}', "relative_library")

    def test_input_in_another_part_of_the_object(self):
        """The operand string must contain the input: other fields, unknown gaps, unknown positions."""
        R = 'struct req{char user[32];char cmd[32];};\n'
        self.assertNoMust(H + R + 'int main(void){struct req r;if(!fgets(r.user,sizeof r.user,stdin))return 1;strcpy(r.cmd,"date");fputs(r.user,stderr);return system(r.cmd);}')
        self.assertNoMust(H + R + 'int main(void){struct req r={"","date"};if(!fgets(r.user,sizeof r.user,stdin))return 1;return system(r.cmd);}')
        self.assertNoMust(H + 'struct q{char cmd[32];char user[32];};int main(void){struct q r;strcpy(r.cmd,"date");if(!fgets(r.user,sizeof r.user,stdin))return 1;return system(r.cmd);}',
                          "tainted_command", "terminator in the text before the input")
        self.assertNoMust(H + 'int main(int argc,char**argv){char bufs[2][64];snprintf(bufs[0],64,"kill -0 %d",argc);if(!fgets(bufs[1],64,stdin))return 1;return system(bufs[0]);}',
                          "tainted_command", "that text is not known")
        self.assertNoMust(H + R + 'int main(void){struct req r;char in[64];int i;strcpy(r.cmd,"date");if(!fgets(in,sizeof in,stdin))return 1;for(i=0;i<31&&in[i];i++)r.user[i]=in[i];r.user[i]=0;return system(r.cmd);}',
                          "tainted_command", "position of the input")
        self.assertNoMust(H + R + 'int main(void){struct req r;char in[64];strcpy(r.cmd,"date");if(!fgets(in,sizeof in,stdin))return 1;snprintf(r.user,sizeof r.user,"%s",in);return system(r.cmd);}')
        self.assertNoMust(H + R + 'int main(void){struct req r;char c[64];strcpy(r.cmd,"date");if(!fgets(r.user,sizeof r.user,stdin))return 1;strcpy(c,r.cmd);return system(c);}')
        # the same layouts with the input in the field that is used
        self.assertMust(H + R + 'int main(void){struct req r;strcpy(r.user,"x");if(!fgets(r.cmd,sizeof r.cmd,stdin))return 1;\nreturn system(r.cmd);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char b[64];if(!fgets(b,sizeof b,stdin))return 1;\nreturn system(b+4);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char a[64],c[128];if(!fgets(a,sizeof a,stdin))return 1;snprintf(c,sizeof c,"%s -- %s","/bin/ls",a);\nreturn system(c);/*SINK*/\n}', "tainted_command")
        self.assertMust(H + 'int main(void){char a[64],c[128];if(!fgets(a,sizeof a,stdin))return 1;strcpy(c,cond()?"ls ":"dir /b ");strcat(c,a);\nreturn system(c);/*SINK*/\n}', "tainted_command")

    def test_sizes_that_leave_no_room_for_input(self):
        self.assertNoMust(H + 'int main(void){char in[64],c[64]="date";if(!fgets(in,sizeof in,stdin))return 1;strncat(c,in,0);return system(c);}')
        self.assertNoMust(H + 'int main(void){char in[64],c[64];if(!fgets(in,sizeof in,stdin))return 1;snprintf(c,5,"date%s",in);return system(c);}')
        self.assertNoMust(H + 'int main(void){char in[64],c[64];if(!fgets(in,sizeof in,stdin))return 1;snprintf(c,sizeof c,"date%.0s",in);return system(c);}')
        self.assertNoMust(H + 'int main(void){char c[64]="date";fgets(c+4,1,stdin);read(0,c+4,0);return system(c);}')
        self.assertMust(H + 'int main(void){char in[64],c[64];if(!fgets(in,sizeof in,stdin))return 1;snprintf(c,8,"date%s",in);\nreturn system(c);/*SINK*/\n}', "tainted_command")

    # 10. buffers handed to an API with another character width
    def test_width_mismatch_has_its_own_kind_and_decides_on_what_the_api_reads(self):
        # popen reads "l": the string ends inside the constant text, the input is not part of it
        found = self.assertNoMust(H + 'int main(void){wchar_t b[100]=L"ls ";if(!fgetws(b+3,90,stdin))return 1;FILE*p=popen((char*)b,"w");if(p)pclose(p);return 0;}',
                                  "tainted_command_widthmismatch", "terminator in the text before the input")
        f = [x for x in found if x["kind"] == "tainted_command_widthmismatch"][0]
        self.assertEqual(f["detail"]["api_view"], "l")
        self.assertFalse(f["detail"]["input_in_api_string"])
        # the text before the input is not known exactly: not established either
        self.assertNoMust(H + 'int main(void){wchar_t b[100];wcscpy(b,cond()?L"ls ":L"dir ");size_t l=wcslen(b);if(!fgetws(b+l,(int)(90-l),stdin))return 1;FILE*p=popen((char*)b,"w");if(p)pclose(p);return 0;}',
                          "tainted_command_widthmismatch")
        f = self.assertMust(H + 'int main(void){wchar_t b[100]=L"";if(!fgetws(b,90,stdin))return 1;\nFILE*p=fopen((char*)b,"r");/*SINK*/\nif(p)fclose(p);return 0;}', "tainted_path_widthmismatch")
        self.assertTrue(f["detail"]["input_in_api_string"])
        # putenv reads "P", not "PATH=": no search-path variable is established
        self.assertNoMust(H + 'int main(void){wchar_t b[250]=L"PATH=";if(!fgetws(b+5,200,stdin))return 1;putenv((char*)b);return 0;}', "tainted_env_value_widthmismatch", "not a known search-path variable")
        # execl reads the program "/" and the flag "-": not a shell invocation
        self.assertNoMust(H + 'int main(void){wchar_t b[100]=L"ls ";if(!fgetws(b+3,90,stdin))return 1;execl((char*)L"/bin/sh",(char*)L"/bin/sh",(char*)L"-c",(char*)b,NULL);return 1;}',
                          "tainted_command_widthmismatch", "not a known command interpreter")
        # the same rule without a width mismatch: a record whose first field ends before the input field
        self.assertNoMust(H + 'int main(void){char rec[64]="date";if(!fgets(rec+32,32,stdin))return 1;fputs(rec+32,stderr);return system(rec);}', "tainted_command", "terminator in the text before the input")
        self.assertNoMust(H + 'int main(void){char rec[64]="date",cmd[64];if(!fgets(rec+32,32,stdin))return 1;strcpy(cmd,rec);return system(cmd);}')
        self.assertNoMust(H + 'int main(void){char rec[64]="date",cmd[80];if(!fgets(rec+32,32,stdin))return 1;snprintf(cmd,sizeof cmd,"/bin/%s",rec);return system(cmd);}')
        self.assertMust(H + 'int main(void){char rec[64]="date";if(!fgets(rec+32,32,stdin))return 1;\nreturn system(rec+32);/*SINK*/\n}', "tainted_command")
        self.assertIn("tainted_command_widthmismatch", typed_injection.CLAIMS)
        self.assertIn("tainted_command_widthmismatch", typed_injection.WIDTH_MISMATCH_KINDS)


# Adversarial programs written for repair round 1 (name, language, source). Correct or neutralising code:
# no must-tier finding anywhere.
ROUND1_CORRECT = [
    ('a01_switch_first_char_die', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1;\n  switch (b[0]) { case \'l\': case \'d\': break; default: die("bad"); }\n  return system(b); }'),
    ('a02_flag_global_die', 'c', 'extern void die(const char *);\nstatic int ok;\nstatic void validate(const char *s) { ok = 1; for (; *s; s++) if (*s == \';\' || *s == \'|\') ok = 0; }\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; validate(b); if (!ok) die("bad"); return system(b); }'),
    ('a03_pointer_result_die', 'c', 'extern void die(const char *);\nstatic const char *why(const char *s) { for (; *s; s++) if (*s == \'/\') return "slash"; return NULL; }\nint main(void) { char b[64]; const char *e; if (!fgets(b, sizeof b, stdin)) return 1; e = why(b); if (e) die(e);\n  FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('a04_bool_and_chain_die', 'c', '#include <stdbool.h>\nextern void die(const char *);\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1;\n  bool ok = strlen(b) < 20 && strchr(b, \'%\') == NULL; if (!ok) die("bad"); printf(b); return 0; }'),
    ('a05_sscanf_count_die', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; int a, c; if (!fgets(b, sizeof b, stdin)) return 1;\n  if (sscanf(b, "%d.%d", &a, &c) != 2) die("bad"); return system(b); }'),
    ('a06_strncmp_prefix_log', 'c', 'extern void log_bad(const char *);\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1;\n  if (strncmp(b, "/srv/pub/", 9) != 0) { log_bad(b); b[0] = 0; strcpy(b, "/srv/pub/index"); }\n  FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('a07_loop_break_flag_die', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; int i, bad = 0; if (!fgets(b, sizeof b, stdin)) return 1;\n  for (i = 0; b[i]; i++) { if (b[i] == \'\\n\') { b[i] = 0; break; } if (!isalnum((unsigned char)b[i])) bad++; }\n  if (bad) die("bad"); return system(b); }'),
    ('a08_struct_validator_die', 'c', 'extern void die(const char *);\nstruct req { char name[64]; int err; };\nstatic void check(struct req *r) { r->err = strpbrk(r->name, ";&|`$") != NULL; }\nint main(void) { struct req r; if (!fgets(r.name, sizeof r.name, stdin)) return 1; check(&r); if (r.err) die("bad"); return system(r.name); }'),
    ('a09_select_like_ternary', 'c', 'extern void use(int);\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1;\n  int ok = (strcmp(b, "ls\\n") == 0) | (strcmp(b, "date\\n") == 0); use(ok); if (!ok) return 1; return system(b); }'),
    ('a10_memcmp_magic_die', 'c', 'extern void die(const char *);\nint main(void) { char b[64] = ""; if (fread(b, 1, 63, stdin) < 4) return 1; if (memcmp(b, "RUN ", 4)) die("magic"); return system(b + 4); }'),
    ('b01_goto_join', 'c', 'int main(int argc, char **argv) { char b[64];\n  if (argc > 2) { strcpy(b, "uptime"); goto run; }\n  if (!fgets(b, sizeof b, stdin)) return 1;\n  if (strspn(b, "abcdefghijklmnopqrstuvwxyz\\n") != strlen(b)) return 1;\nrun: return system(b); }'),
    ('b02_loop_retry_until_valid', 'c', 'int main(void) { char b[64];\n  for (;;) { if (!fgets(b, sizeof b, stdin)) return 1; if (strcmp(b, "ls\\n") == 0 || strcmp(b, "date\\n") == 0) break; }\n  return system(b); }'),
    ('b03_validate_in_one_of_two_callers', 'c', 'static int safe(const char *s) { for (; *s; s++) if (!isalnum((unsigned char)*s) && *s != \'\\n\') return 0; return 1; }\nstatic int run(const char *c) { return system(c); }\nint main(int argc, char **argv) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; if (!safe(b)) strcpy(b, "true"); return run(b); }'),
    ('c01_fallback_strcat', 'c', 'int main(void) { char p[256] = "/var/lib/"; const char *d = getenv("APP_SUB");\n  if (!d || strchr(d, \'/\') || d[0] == \'.\') d = "default"; strcat(p, d); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('c02_fallback_memcpy', 'c', 'static int okname(const char *s) { for (; *s; s++) if (!islower((unsigned char)*s)) return 0; return 1; }\nint main(void) { char in[32] = "", p[64] = "/srv/"; const char *n = in; if (!fgets(in, sizeof in, stdin)) return 1; in[strcspn(in, "\\n")] = 0;\n  if (!okname(in)) n = "index"; memcpy(p + 5, n, strlen(n) + 1); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('c03_fallback_strdup', 'c', 'int main(void) { const char *e = getenv("APP_TOOL"); if (!e || strcmp(e, "/usr/bin/gzip") != 0) e = "/usr/bin/gzip"; char *c = strdup(e); if (!c) return 1; return system(c); }'),
    ('d01_inplace_mask', 'c', 'int main(void) { char b[32]; size_t i; if (!fgets(b, sizeof b, stdin)) return 1;\n  for (i = 0; b[i]; i++) b[i] = (char)(\'a\' + ((unsigned char)b[i] % 26)); FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('d02_clamp_ternary_inplace', 'c', "int main(void) { char b[32]; size_t i; if (!fgets(b, sizeof b, stdin)) return 1;\n  for (i = 0; b[i]; i++) { char c = b[i]; b[i] = (c >= 'a' && c <= 'z') ? c : 'x'; } return system(b); }"),
    ('d03_hex_encode', 'c', 'int main(void) { char in[16], out[40] = "", cmd[64]; size_t i; static const char hex[] = "0123456789abcdef";\n  if (!fgets(in, sizeof in, stdin)) return 1;\n  for (i = 0; in[i] && i < 15; i++) { out[2*i] = hex[(in[i] >> 4) & 15]; out[2*i+1] = hex[in[i] & 15]; } out[2*i] = 0;\n  snprintf(cmd, sizeof cmd, "lookup %s", out); return system(cmd); }'),
    ('d04_xor_decode_then_digits', 'c', 'int main(void) { char in[8], p[32] = "/proc/0/stat"; if (!fgets(in, sizeof in, stdin)) return 1; p[6] = (char)((in[0] - \'0\') % 10 + \'0\'); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('e01_bash_positional', 'c', 'int main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; execlp("bash", "bash", "-c", "printf \'%s\\\\n\' \\"$@\\"", "x", b, b, (char *)0); return 1; }'),
    ('f01_scanset_file', 'c', 'int main(void) { char n[32] = "", p[64]; FILE *c = fopen("/etc/app.conf", "r"); if (!c) return 1; if (fscanf(c, "name=%31[a-z0-9]", n) != 1) n[0] = 0; fclose(c);\n  snprintf(p, sizeof p, "/var/lib/app/%s", n); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('f02_scanset_negated_slash', 'c', 'int main(void) { char n[32] = "", p[64]; if (scanf("%31[^/.\\n]", n) != 1) return 1; snprintf(p, sizeof p, "/var/lib/app/%s", n); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('g01_ld_library_path_append', 'c', 'int main(void) { char v[1024]; const char *o = getenv("LD_LIBRARY_PATH"); snprintf(v, sizeof v, "/opt/app/lib%s%s", o ? ":" : "", o ? o : ""); setenv("LD_LIBRARY_PATH", v, 1); return 0; }'),
    ('g02_path_home_bin', 'c', 'int main(void) { char v[1024]; const char *h = getenv("HOME"), *o = getenv("PATH"); if (!h || !o) return 1; snprintf(v, sizeof v, "%s/bin:%s", h, o); setenv("PATH", v, 1); return 0; }'),
    ('h01_eq_constants', 'c', 'int mode;\nint main(void) { char b[64] = "date"; if (mode == 1) { if (!fgets(b, sizeof b, stdin)) return 1; puts(b); } if (mode == 2) return system(b); return 0; }'),
    ('h02_strcmp_subcommands', 'c', 'int main(int argc, char **argv) { char b[64] = "date"; if (argc < 2) return 1;\n  if (strcmp(argv[1], "echo") == 0) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); }\n  if (strcmp(argv[1], "run") == 0) return system(b); return 0; }'),
    ('h03_ranges', 'c', 'int run(int level) { char b[64] = "date"; if (level > 5) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); } if (level < 3) return system(b); return 0; }\nint main(int argc, char **argv) { return run(argc); }'),
    ('h04_enum_if_chain', 'c', 'enum src { CONSOLE, BUILTIN };\nstatic int go(enum src s) { char b[64]; if (s == CONSOLE) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "date");\n  if (s != CONSOLE) return system(b); fputs(b, stdout); return 0; }\nint main(int argc, char **argv) { return go(argc > 1 ? CONSOLE : BUILTIN); }'),
    ('h05_recomputed_expression', 'c', 'int run(int flags) { char b[64] = "date"; if ((flags & 4) == 0) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); } if ((flags & 4) != 0) return system(b); return 0; }\nint main(int argc, char **argv) { return run(argc); }'),
    ('i01_derived_bools', 'c', 'enum { NET = 3 };\nint run(int mode) { char b[64] = "date"; int from_net = (mode == NET); int builtin = !from_net;\n  if (from_net) { if (recv(3, b, 63, 0) <= 0) return 1; b[63] = 0; fputs(b, stdout); }\n  if (builtin) return system(b); return 0; }\nint main(int argc, char **argv) { return run(argc); }'),
    ('i02_getchar_ext_validator', 'c', 'extern int is_ok_char(int c); extern void die(const char *);\nint main(void) { char b[64]; int c, i = 0; while ((c = getchar()) != EOF && c != \'\\n\' && i < 63) { if (!is_ok_char(c)) die("bad"); b[i++] = (char)c; } b[i] = 0; return system(b); }'),
    ('i03_getchar_inline_validator', 'c', "int main(void) { char b[64]; int c, i = 0; while ((c = getchar()) != EOF && c != '\\n' && i < 63) { if (!isalnum(c)) continue; b[i++] = (char)c; } b[i] = 0; return system(b); }"),
    ('i04_bool_stored_mode', 'c', '#include <stdbool.h>\nstruct cfg { bool interactive; char cmd[64]; };\nstatic void load(struct cfg *c, int argc) { c->interactive = argc > 1; if (c->interactive) { if (!fgets(c->cmd, sizeof c->cmd, stdin)) c->cmd[0] = 0; } else strcpy(c->cmd, "date"); }\nint main(int argc, char **argv) { struct cfg c; load(&c, argc); if (!c.interactive) return system(c.cmd); fputs(c.cmd, stdout); return 0; }'),
    ('i05_wide_validator', 'c', '#include <wctype.h>\nextern void die(const char *);\nint main(void) { wchar_t b[64]; char n[64]; size_t i; if (!fgetws(b, 64, stdin)) return 1; for (i = 0; b[i] && b[i] != L\'\\n\'; i++) { if (!iswalnum(b[i])) die("bad"); n[i] = (char)b[i]; } n[i] = 0; return system(n); }'),
    ('i06_do_while_check', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; const char *p; if (!fgets(b, sizeof b, stdin)) return 1; p = b; do { if (*p == \';\' || *p == \'&\') die("meta"); } while (*p++); return system(b); }'),
    ('i07_early_continue_outer_loop', 'c', 'int main(void) { char line[128]; FILE *f = fopen("/etc/app/cmds", "r"); if (!f) return 1;\n  while (fgets(line, sizeof line, f)) { size_t n = strlen(line); if (n && line[n-1] == \'\\n\') line[--n] = 0; if (line[0] == \'#\' || line[0] == \'\\0\') continue; if (strncmp(line, "/usr/bin/", 9)) continue; system(line); }\n  fclose(f); return 0; }'),
    ('i08_assert_macro', 'c', '#include <assert.h>\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; assert(strspn(b, "0123456789\\n") == strlen(b)); return system(b); }'),
    ('i09_check_copy_not_original', 'c', 'extern void die(const char *);\nint main(void) { char b[64], t[64]; if (!fgets(b, sizeof b, stdin)) return 1; strcpy(t, b); if (strpbrk(t, ";|&$`")) die("meta"); return system(b); }'),
    ('i10_length_then_content_callee', 'c', 'extern void die(const char *);\nstatic void need(int ok) { if (!ok) die("check failed"); }\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; need(strlen(b) < 32); need(strchr(b, \'/\') == NULL); FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('j01_getopt_mode', 'c', 'int main(int argc, char **argv) { char b[64] = "date"; int net = 0, c;\n  while ((c = getopt(argc, argv, "n")) != -1) if (c == \'n\') net = 1;\n  if (net) { if (recv(3, b, 63, 0) <= 0) return 1; b[63] = 0; fputs(b, stdout); }\n  if (!net) return system(b); return 0; }'),
    ('j02_getenv_twice', 'c', 'int main(void) { char b[64] = "date"; if (getenv("APP_INTERACTIVE")) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); }\n  if (!getenv("APP_INTERACTIVE")) return system(b); return 0; }'),
    ('j03_argv_null', 'c', 'int main(int argc, char **argv) { char b[64] = "date"; if (argv[1]) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); }\n  if (!argv[1]) return system(b); return 0; }'),
    ('j04_else_if_chain_calls', 'c', 'static void handle(int op) { static char b[64] = "date";\n  if (op == \'r\') { if (!fgets(b, sizeof b, stdin)) b[0] = 0; fputs(b, stdout); strcpy(b, "date"); }\n  else if (op == \'x\') system(b); }\nint main(int argc, char **argv) { handle(argc > 1 ? argv[1][0] : \'x\'); return 0; }'),
    ('k01_all_digits_loop', 'c', 'extern void die(const char *);\nstatic int all_digits(const char *s) { while (*s >= \'0\' && *s <= \'9\') s++; return *s == \'\\0\'; }\nint main(void) { char b[32], c[64]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; if (!all_digits(b)) die("nan"); snprintf(c, sizeof c, "kill %s", b); return system(c); }'),
    ('k02_strspn_index', 'c', 'extern void die(const char *);\nint main(void) { char b[32]; size_t n; if (!fgets(b, sizeof b, stdin)) return 1; n = strspn(b, "0123456789"); if (b[n] != \'\\n\' && b[n] != \'\\0\') die("nan"); return system(b); }'),
    ('k03_regex', 'c', '#include <regex.h>\nint main(void) { char b[64]; regex_t re; if (regcomp(&re, "^[a-z]+$", REG_EXTENDED)) return 1; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; if (regexec(&re, b, 0, NULL, 0) != 0) return 1; return system(b); }'),
    ('k04_realpath_prefix', 'c', 'int main(void) { char b[256], r[4096]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; if (!realpath(b, r)) return 1; if (strncmp(r, "/srv/pub/", 9) != 0) return 1; FILE *f = fopen(r, "r"); if (f) fclose(f); return 0; }'),
    ('k05_basename', 'c', '#include <libgen.h>\nint main(void) { char b[256], p[512]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; snprintf(p, sizeof p, "/srv/pub/%s", basename(b)); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('k06_strtok_first_word_whitelist', 'c', 'static const char *ok[] = {"status", "version"};\nint main(void) { char b[64]; char *w; int i; if (!fgets(b, sizeof b, stdin)) return 1; w = strtok(b, " \\n"); if (!w) return 1; for (i = 0; i < 2; i++) if (!strcmp(w, ok[i])) { char c[64]; snprintf(c, sizeof c, "/usr/bin/app %s", ok[i]); return system(c); } return 1; }'),
    ('k07_escape_single_quotes', 'c', 'int main(void) { char in[64], out[300], cmd[400]; size_t i, j = 0; if (!fgets(in, sizeof in, stdin)) return 1; in[strcspn(in, "\\n")] = 0;\n  out[j++] = \'\\\'\'; for (i = 0; in[i]; i++) { if (in[i] == \'\\\'\') { memcpy(out + j, "\'\\\\\'\'", 4); j += 4; } else out[j++] = in[i]; } out[j++] = \'\\\'\'; out[j] = 0;\n  snprintf(cmd, sizeof cmd, "ls -ld -- %s", out); return system(cmd); }'),
    ('k08_format_percent_reject_fn', 'c', "extern void log_reject(void);\nstatic int has_pct(const char *s) { return strchr(s, '%') != NULL; }\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; if (has_pct(b)) { log_reject(); return 1; } printf(b); return 0; }"),
    ('k09_format_fixed_choice', 'c', 'int main(void) { char b[64]; const char *fmt; if (!fgets(b, sizeof b, stdin)) return 1; fmt = (b[0] == \'x\') ? "%x\\n" : "%d\\n"; printf(fmt, 42); return 0; }'),
    ('k10_env_bool', 'c', 'int main(void) { const char *v = getenv("APP_VERBOSE"); char cmd[64] = "/usr/bin/app"; if (v && strcmp(v, "1") == 0) strcat(cmd, " -v"); return system(cmd); }'),
    ('k11_config_keyed', 'c', 'int main(void) { char line[128], *eq; int level = 0; FILE *f = fopen("/etc/app.conf", "r"); char cmd[64]; if (!f) return 1;\n  while (fgets(line, sizeof line, f)) { eq = strchr(line, \'=\'); if (!eq) continue; *eq = 0; if (strcmp(line, "level") == 0) level = atoi(eq + 1); }\n  fclose(f); snprintf(cmd, sizeof cmd, "/usr/bin/app --level=%d", level); return system(cmd); }'),
    ('k12_two_buffers_swap', 'c', 'int main(void) { char a[64], b[64] = "date"; char *use = b, *log = a; if (!fgets(a, sizeof a, stdin)) return 1; fputs(log, stderr); return system(use); }'),
    ('k13_struct_copy_then_overwrite', 'c', 'struct req { char cmd[64]; int n; };\nint main(void) { struct req r, s; if (!fgets(r.cmd, sizeof r.cmd, stdin)) return 1; s = r; strcpy(s.cmd, "date"); fputs(r.cmd, stderr); return system(s.cmd); }'),
    ('k14_dirname_check_extern_abort', 'c', 'extern void security_abort(const char *why);\nint main(void) { char b[128]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; if (b[0] == \'/\' || strstr(b, "..")) security_abort("traversal"); FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('k15_while_validate_goto_fail', 'c', 'extern void report(const char *);\nint main(void) { char b[64]; size_t i = 0; if (!fgets(b, sizeof b, stdin)) return 1;\n  while (b[i] && b[i] != \'\\n\') { if (b[i] < \'0\' || b[i] > \'9\') goto fail; i++; } b[i] = 0; return system(b);\nfail: report("bad"); return 1; }'),
    ('k16_setenv_lang', 'c', 'int main(void) { char b[32]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; setenv("APP_LAST_USER", b, 1); return 0; }'),
    ('k17_printf_s_arg_and_puts', 'c', 'int main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; fprintf(stderr, "%s", b); dprintf(2, "%.*s", 10, b); puts(b); syslog(LOG_INFO, "got: %s", b); return 0; }'),
    ('k18_snprintf_then_validate_result', 'c', 'extern void die(const char *);\nint main(void) { char b[64], p[128]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; snprintf(p, sizeof p, "/srv/www/%s", b); if (strstr(p, "/../") || strstr(p, "//")) die("bad path"); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('k19_uid_gate', 'c', 'int main(void) { char b[64] = "date"; if (getuid() == 0) { if (!fgets(b, sizeof b, stdin)) return 1; fputs(b, stdout); } if (getuid() != 0) return system(b); return 0; }'),
    ('k20_caller_validates_callee_uses', 'c', 'extern void die(const char *);\nstatic void run(const char *s) { char c[128]; snprintf(c, sizeof c, "id %s", s); system(c); }\nstatic void check(const char *s) { for (; *s; s++) if (!isalnum((unsigned char)*s)) die("bad"); }\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; check(b); run(b); return 0; }'),
    ('k21_cxx_validate_throw_ext', 'cpp', 'extern void fail(const char *);\nstruct Name { char v[64]; void set(const char *s) { for (const char *p = s; *p; ++p) if (*p == \'/\' || *p == \'\\\\\') fail("sep"); strncpy(v, s, 63); v[63] = 0; } };\nint main() { char b[64]; Name n; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; n.set(b); FILE *f = fopen(n.v, "r"); if (f) fclose(f); return 0; }'),
    ('k22_memchr_nul_free', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; ssize_t n = read(0, b, 63); if (n <= 0) return 1; b[n] = 0; if (memchr(b, \';\', (size_t)n) || memchr(b, \'|\', (size_t)n)) die("meta"); return system(b); }'),
    ('k23_width_table', 'c', 'int main(void) { char b[16]; static const char *const lv[] = {"low", "mid", "high"}; char cmd[64]; unsigned i; if (!fgets(b, sizeof b, stdin)) return 1; i = (unsigned)(b[0] - \'0\'); if (i > 2) i = 0; snprintf(cmd, sizeof cmd, "/usr/bin/app --prio=%s", lv[i]); return system(cmd); }'),
    ('k24_recv_len_prefixed_validated', 'c', 'extern void die(const char *);\nint main(void) { unsigned char h[2]; char b[256]; int i; if (recv(3, h, 2, 0) != 2) return 1; if (h[0] > 200) return 1; if (recv(3, b, h[0], 0) != h[0]) return 1; b[h[0]] = 0; for (i = 0; i < h[0]; i++) if (!isprint((unsigned char)b[i]) || b[i] == \'%\') die("bad"); printf(b); return 0; }'),
    ('m01_record_fields', 'c', 'int main(void) { char rec[64] = "date"; if (!fgets(rec + 32, 32, stdin)) return 1; fputs(rec + 32, stderr); return system(rec); }'),
    ('m02_record_fields_copy', 'c', 'int main(void) { char rec[64] = "date", cmd[64]; if (!fgets(rec + 32, 32, stdin)) return 1; strcpy(cmd, rec); return system(cmd); }'),
    ('m03_record_fields_sprintf', 'c', 'int main(void) { char rec[64] = "date", cmd[80]; if (!fgets(rec + 32, 32, stdin)) return 1; snprintf(cmd, sizeof cmd, "/bin/%s", rec); return system(cmd); }'),
    ('m04_getenv_twice_validate', 'c', 'extern void die(const char *);\nint main(void) { const char *t = getenv("APP_TOOL"); if (!t || (strcmp(t, "/usr/bin/gzip") && strcmp(t, "/usr/bin/xz"))) die("tool"); return system(getenv("APP_TOOL")); }'),
    ('m05_getenv_helper_validate', 'c', 'extern void die(const char *);\nstatic const char *tool(void) { const char *t = getenv("APP_TOOL"); return t ? t : "/usr/bin/gzip"; }\nint main(void) { if (strcmp(tool(), "/usr/bin/gzip") != 0 && strcmp(tool(), "/usr/bin/xz") != 0) die("tool"); return system(tool()); }'),
    ('n01_strncat_zero', 'c', 'int main(void) { char in[64], c[64] = "date"; if (!fgets(in, sizeof in, stdin)) return 1; strncat(c, in, 0); return system(c); }'),
    ('n02_snprintf_no_room', 'c', 'int main(void) { char in[64], c[64]; if (!fgets(in, sizeof in, stdin)) return 1; snprintf(c, 5, "date%s", in); return system(c); }'),
    ('n03_precision_zero', 'c', 'int main(void) { char in[64], c[64]; if (!fgets(in, sizeof in, stdin)) return 1; snprintf(c, sizeof c, "date%.0s", in); return system(c); }'),
    ('n04_fgets_one', 'c', 'int main(void) { char c[64] = "date"; fgets(c + 4, 1, stdin); return system(c); }'),
    ('n05_read_zero', 'c', 'int main(void) { char c[64] = "date"; read(0, c + 4, 0); return system(c); }'),
    ('n06_strncpy_zero', 'c', 'int main(void) { char in[64], c[64] = "date"; if (!fgets(in, sizeof in, stdin)) return 1; strncpy(c, in, 0); return system(c); }'),
    ('u01_bit_test_bool', 'c', '#include <stdbool.h>\nextern void die(const char *);\nint main(void) { char b[64]; size_t i; bool hi = false; if (!fgets(b, sizeof b, stdin)) return 1; for (i = 0; b[i]; i++) hi |= (b[i] & 0x80) != 0; if (hi) die("8bit"); return system(b); }'),
    ('u02_custom_table', 'c', 'extern void die(const char *);\nstatic unsigned char okc[256];\nint main(void) { char b[64]; size_t i; for (i = \'a\'; i <= \'z\'; i++) okc[i] = 1; okc[\'\\n\'] = 1; if (!fgets(b, sizeof b, stdin)) return 1; for (i = 0; b[i]; i++) if (!okc[(unsigned char)b[i]]) die("bad"); return system(b); }'),
    ('u03_range_macro', 'c', 'extern void die(const char *);\n#define IS_SAFE(c) (((c) >= \'a\' && (c) <= \'z\') || ((c) >= \'0\' && (c) <= \'9\') || (c) == \'\\n\')\nint main(void) { char b[64]; const char *p; if (!fgets(b, sizeof b, stdin)) return 1; for (p = b; *p; p++) if (!IS_SAFE(*p)) die("bad"); return system(b); }'),
    ('v01_cxx_string_validate', 'cpp', '#include <string>\nint main() { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; std::string s(b); if (s.find_first_of(";|&`$\\n") != std::string::npos) return 1; std::string c = "id " + s; return system(c.c_str()); }'),
    ('v02_cxx_class_validator_exception', 'cpp', '#include <stdexcept>\nstatic void check(const char *s) { for (; *s; ++s) if (*s == \'%\') throw std::runtime_error("pct"); }\nint main() { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; try { check(b); } catch (const std::exception &) { return 1; } printf(b); return 0; }'),
    ('v03_cxx_lambda_validator', 'cpp', 'extern void die(const char *);\nint main() { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; auto ok = [](const char *s) { for (; *s; ++s) if (!isalnum((unsigned char)*s) && *s != \'\\n\') return false; return true; }; if (!ok(b)) die("bad"); return system(b); }'),
    ('v04_callback_validator_table', 'c', 'extern void die(const char *);\ntypedef int (*chk)(const char *);\nstatic int no_meta(const char *s) { return strpbrk(s, ";|&$`<>") == NULL; }\nstatic int short_enough(const char *s) { return strlen(s) < 40; }\nstatic const chk checks[] = { no_meta, short_enough };\nint main(void) { char b[64]; unsigned i; if (!fgets(b, sizeof b, stdin)) return 1; for (i = 0; i < 2; i++) if (!checks[i](b)) die("rejected"); return system(b); }'),
    ('v05_state_machine', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; int st = 0; const char *p; if (!fgets(b, sizeof b, stdin)) return 1;\n  for (p = b; *p; p++) { switch (st) { case 0: if (isalpha((unsigned char)*p)) st = 1; else st = 9; break; case 1: if (!isalnum((unsigned char)*p) && *p != \'\\n\') st = 9; break; default: break; } }\n  if (st != 1) die("syntax"); return system(b); }'),
    ('v06_errno_style', 'c', '#include <errno.h>\nextern void die(const char *);\nstatic int parse(const char *s) { for (; *s; s++) if (*s == \'/\') { errno = EINVAL; return -1; } return 0; }\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; errno = 0; parse(b); if (errno) die("bad"); FILE *f = fopen(b, "r"); if (f) fclose(f); return 0; }'),
    ('v07_count_then_compare_len', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; size_t good = 0, i; if (!fgets(b, sizeof b, stdin)) return 1; b[strcspn(b, "\\n")] = 0; for (i = 0; b[i]; i++) if (isalnum((unsigned char)b[i])) good++; if (good != strlen(b)) die("bad"); return system(b); }'),
    ('v08_two_pass_copy_valid_only', 'c', 'int main(void) { char in[64], out[64]; size_t i, n = 0; if (!fgets(in, sizeof in, stdin)) return 1; for (i = 0; in[i]; i++) if (isdigit((unsigned char)in[i])) n++; if (n != strlen(in) - 1) strcpy(out, "0"); else { memcpy(out, in, n); out[n] = 0; } char c[80]; snprintf(c, sizeof c, "kill %s", out); return system(c); }'),
    ('v09_union_reinterpret', 'c', 'int main(void) { union { char raw[64]; struct { int op; int arg; } m; } u; char c[64]; if (fread(u.raw, 1, sizeof u.raw, stdin) != sizeof u.raw) return 1; if (u.m.op != 7) return 1; snprintf(c, sizeof c, "/usr/bin/app --n=%d", u.m.arg); return system(c); }'),
    ('v10_fork_child_only_const', 'c', 'int main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; if (fork() == 0) { execl("/bin/sh", "sh", "-c", "date", (char *)0); _exit(127); } fputs(b, stdout); return 0; }'),
    ('w01_struct_other_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; if (!fgets(r.user, sizeof r.user, stdin)) return 1; strcpy(r.cmd, "date"); fputs(r.user, stderr); return system(r.cmd); }'),
    ('w02_struct_other_field_init', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r = { "", "date" }; if (!fgets(r.user, sizeof r.user, stdin)) return 1; fputs(r.user, stderr); return system(r.cmd); }'),
    ('w03_array_second_half', 'c', 'int main(void) { char b[64]; strcpy(b + 32, "date"); if (!fgets(b, 32, stdin)) return 1; fputs(b, stderr); return system(b + 32); }'),
    ('w04_struct_memset_then_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; memset(&r, 0, sizeof r); if (recv(3, r.user, sizeof r.user - 1, 0) <= 0) return 1; snprintf(r.cmd, sizeof r.cmd, "date"); return system(r.cmd); }'),
    ('w05_global_struct', 'c', 'static struct { char name[16]; char path[64]; } cfg = { "", "/etc/app.conf" };\nint main(void) { if (!fgets(cfg.name, sizeof cfg.name, stdin)) return 1; FILE *f = fopen(cfg.path, "r"); if (f) fclose(f); return 0; }'),
    ('z01_snprintf_into_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char in[64]; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; snprintf(r.user, sizeof r.user, "%s", in); return system(r.cmd); }'),
    ('z02_strncpy_into_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char in[64]; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; strncpy(r.user, in, sizeof r.user - 1); r.user[31] = 0; return system(r.cmd); }'),
    ('z03_memcpy_into_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char in[32]; strcpy(r.cmd, "date"); if (recv(3, in, 31, 0) <= 0) return 1; in[31] = 0; memcpy(r.user, in, sizeof r.user); return system(r.cmd); }'),
    ('z04_byte_loop_into_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char in[64]; int i; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; for (i = 0; i < 31 && in[i]; i++) r.user[i] = in[i]; r.user[i] = 0; return system(r.cmd); }'),
    ('z05_struct_assign_other_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r, s; strcpy(r.cmd, "date"); if (!fgets(r.user, sizeof r.user, stdin)) return 1; s = r; return system(s.cmd); }'),
    ('z06_heap_struct', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req *r = calloc(1, sizeof *r); if (!r) return 1; strcpy(r->cmd, "date"); if (!fgets(r->user, sizeof r->user, stdin)) return 1; return system(r->cmd); }'),
    ('z07_field_copy_of_other', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char c[64]; strcpy(r.cmd, "date"); if (!fgets(r.user, sizeof r.user, stdin)) return 1; strcpy(c, r.cmd); return system(c); }'),
    ('z08_field_sprintf_of_other', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char c[64]; strcpy(r.cmd, "date"); if (!fgets(r.user, sizeof r.user, stdin)) return 1; snprintf(c, sizeof c, "/bin/%s", r.cmd); return system(c); }'),
    ('z10_scan_two_fields', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char line[100]; strcpy(r.cmd, "date"); if (!fgets(line, sizeof line, stdin)) return 1; if (sscanf(line, "%31s", r.user) != 1) return 1; return system(r.cmd); }'),
    ('z11_wide_fields', 'c', 'struct req { wchar_t user[32]; wchar_t fmt[32]; };\nint main(void) { struct req r; wcscpy(r.fmt, L"%ls\\n"); if (!fgetws(r.user, 32, stdin)) return 1; wprintf(r.fmt, r.user); return 0; }'),
    ('z12_array_of_records', 'c', 'struct ent { char name[16]; char cmd[32]; };\nint main(void) { struct ent t[2] = { { "", "date" }, { "", "uptime" } }; if (!fgets(t[1].name, sizeof t[1].name, stdin)) return 1; return system(t[1].cmd) + system(t[0].cmd); }'),
    ('z13_second_field_tainted_first_used', 'c', 'struct req { char cmd[32]; char user[32]; };\nint main(void) { struct req r; strcpy(r.cmd, "date"); if (!fgets(r.user, sizeof r.user, stdin)) return 1; return system(r.cmd); }'),
    ('aa01_rows_unknown_gap', 'c', 'int main(int argc, char **argv) { char bufs[2][64]; snprintf(bufs[0], 64, "kill -0 %d", argc); if (!fgets(bufs[1], 64, stdin)) return 1; fputs(bufs[1], stderr); return system(bufs[0]); }'),
    ('aa02_field_before_unknown', 'c', 'struct job { char cmd[32]; char note[64]; };\nextern void fill_cmd(char *c, size_t n);\nint main(void) { struct job j; if (!fgets(j.note, sizeof j.note, stdin)) return 1; fill_cmd(j.cmd, sizeof j.cmd); fputs(j.note, stderr); return system(j.cmd); }'),
    ('aa03_field_after_loop_store', 'c', 'struct job { char note[32]; char cmd[32]; };\nint main(void) { struct job j; int c, i = 0; strcpy(j.cmd, "date"); while ((c = getchar()) != EOF && c != \'\\n\' && i < 31) j.note[i++] = (char)c; j.note[i] = 0; return system(j.cmd); }'),
    ('aa04_ptr_after_input_unknown', 'c', 'int main(int argc, char **argv) { char b[128]; memset(b, 0, sizeof b); strcpy(b + 64, "date"); if (!fgets(b, 32, stdin)) return 1; return system(b + 64 + (argc > 5 ? 0 : 0)); }'),
    ('cc01_scanf_width_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; strcpy(r.cmd, "date"); if (scanf("%31s", r.user) != 1) return 1; return system(r.cmd); }'),
    ('cc02_sscanf_width_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; char l[100]; strcpy(r.cmd, "date"); if (!fgets(l, sizeof l, stdin)) return 1; sscanf(l, "%31s", r.user); return system(r.cmd); }'),
    ('cc03_unknown_size_read_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nextern size_t field_size(void);\nint main(void) { struct req r; strcpy(r.cmd, "date"); if (!fgets(r.user, (int)field_size(), stdin)) return 1; return system(r.cmd); }'),
    ('cc04_memcpy_unknown_n_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nextern size_t field_size(void);\nint main(void) { struct req r; char in[64]; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; memcpy(r.user, in, field_size()); return system(r.cmd); }'),
    ('cc05_strncpy_unknown_n_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nextern size_t field_size(void);\nint main(void) { struct req r; char in[64]; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; strncpy(r.user, in, field_size()); return system(r.cmd); }'),
    ('cc06_snprintf_unknown_n_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nextern size_t field_size(void);\nint main(void) { struct req r; char in[64]; strcpy(r.cmd, "date"); if (!fgets(in, sizeof in, stdin)) return 1; snprintf(r.user, field_size(), "%s", in); return system(r.cmd); }'),
    ('cc07_recv_param_size', 'c', 'struct req { char user[32]; char cmd[32]; };\nstatic void get(char *b, size_t n) { ssize_t k = recv(3, b, n - 1, 0); b[k > 0 ? k : 0] = 0; }\nint main(void) { struct req r; strcpy(r.cmd, "date"); get(r.user, sizeof r.user); return system(r.cmd); }'),
]

# Defective counterparts: a must-tier finding is expected.
ROUND1_DEFECTIVE = [
    ('p02_copy_loop_strlen_bound', 'c', 'int main(void) { char b[64], c[64]; size_t i; if (!fgets(b, sizeof b, stdin)) return 1; for (i = 0; i < strlen(b); i++) c[i] = b[i]; c[i] = 0; return system(c); }'),
    ('p03_env_or_default_empty_test', 'c', 'int main(void) { char p[256]; const char *d = getenv("APP_DIR"); if (d == NULL || d[0] == \'\\0\') d = "/usr/share/app"; snprintf(p, sizeof p, "%s/config", d); FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
    ('p04_sh_c_tainted', 'c', 'int main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; execl("/bin/sh", "sh", "-c", b, "x", (char *)0); return 1; }'),
    ('p05_scanf_s', 'c', 'int main(void) { char n[32] = ""; if (scanf("%31s", n) != 1) return 1; return system(n); }'),
    ('p06_scanset_line', 'c', 'int main(void) { char n[64] = ""; if (scanf("%63[^\\n]", n) != 1) return 1; return system(n); }'),
    ('p07_path_other_env', 'c', 'int main(void) { char v[512]; const char *x = getenv("PLUGIN_DIR"); if (!x) return 1; snprintf(v, sizeof v, "PATH=%s", x); putenv(v); return 0; }'),
    ('p08_same_mode', 'c', 'int mode;\nint main(void) { char b[64] = "date"; if (mode == 1) { if (!fgets(b, sizeof b, stdin)) return 1; } if (mode == 1) return system(b); return 0; }'),
    ('p09_loop_17', 'c', 'int main(void) { char b[64] = ""; int i; for (i = 0; i < 1; i++) { if (!fgets(b, sizeof b, stdin)) return 1; } for (i = 0; i < 1; i++) { return system(b); } return 0; }'),
    ('p10_tolower', 'c', 'int main(void) { char b[64]; size_t i; if (!fgets(b, sizeof b, stdin)) return 1; for (i = 0; b[i]; i++) b[i] = (char)tolower((unsigned char)b[i]); return system(b); }'),
    ('p11_trim_crlf_loop', 'c', "int main(void) { char b[64]; size_t n; if (!fgets(b, sizeof b, stdin)) return 1; n = strlen(b); while (n > 0 && (b[n-1] == '\\n' || b[n-1] == '\\r')) b[--n] = 0; return system(b); }"),
    ('p12_unrelated_check', 'c', 'int main(void) { char a[64], b[64]; if (!fgets(a, sizeof a, stdin)) return 1; if (recv(3, b, 63, 0) <= 0) return 1; b[63] = 0; if (strcmp(a, "go\\n") != 0) return 1; return system(b); }'),
    ('q01_getchar_line', 'c', "int main(void) { char b[64]; int c, i = 0; while ((c = getchar()) != EOF && c != '\\n' && i < 63) b[i++] = (char)c; b[i] = 0; return system(b); }"),
    ('q02_need_len_only', 'c', 'extern void die(const char *);\nint main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; if (strlen(b) >= 32) die("long"); return system(b); }'),
    ('j05_loop17_like_sink_inside', 'c', 'int main(void) { char b[64] = ""; int i, j; for (i = 0; i < 1; i++) { if (!fgets(b, sizeof b, stdin)) return 1; } for (j = 0; j < 1; j++) system(b); return 0; }'),
    ('j06_mode_loop_then_use', 'c', 'int main(int argc, char **argv) { char b[64] = "date"; int net = 0, c;\n  while ((c = getopt(argc, argv, "n")) != -1) if (c == \'n\') net = 1;\n  if (net) { if (recv(3, b, 63, 0) <= 0) return 1; b[63] = 0; }\n  if (net) return system(b); return 0; }'),
    ('r01_trim_then_use', 'c', "int main(void) { char b[64]; char *e; if (!fgets(b, sizeof b, stdin)) return 1; e = strchr(b, '\\n'); if (e) *e = 0; return system(b); }"),
    ('r02_recv_append', 'c', 'int main(void) { char b[256] = "ping -c 1 "; size_t l = strlen(b); int n = recv(3, b + l, sizeof b - l - 1, 0); if (n <= 0) return 1; b[l + n] = 0; return system(b); }'),
    ('s01_record_second_field_used', 'c', 'int main(void) { char rec[64] = "date"; if (!fgets(rec + 32, 32, stdin)) return 1; return system(rec + 32); }'),
    ('s02_append_after_strlen', 'c', 'int main(void) { char b[100] = "ls "; size_t l = strlen(b); if (!fgets(b + l, (int)(100 - l), stdin)) return 1; return system(b); }'),
    ('s03_wide_same_width', 'c', 'int main(void) { wchar_t b[100] = L"ls "; size_t l = wcslen(b); if (!fgetws(b + l, (int)(100 - l), stdin)) return 1; wprintf(b); return 0; }'),
    ('s04_getenv_other_var_checked', 'c', 'extern void die(const char *);\nint main(void) { const char *t = getenv("APP_MODE"); if (!t || strcmp(t, "fast")) die("mode"); return system(getenv("APP_TOOL")); }'),
    ('t01_snprintf_room', 'c', 'int main(void) { char in[64], c[64]; if (!fgets(in, sizeof in, stdin)) return 1; snprintf(c, 8, "date%s", in); return system(c); }'),
    ('t02_precision_some', 'c', 'int main(void) { char in[64], c[64]; if (!fgets(in, sizeof in, stdin)) return 1; snprintf(c, sizeof c, "date %.20s", in); return system(c); }'),
    ('t03_star_width', 'c', 'int main(void) { char in[64], c[64]; if (!fgets(in, sizeof in, stdin)) return 1; snprintf(c, sizeof c, "%*s", 10, in); return system(c); }'),
    ('y01_struct_same_field', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; strcpy(r.user, "x"); if (!fgets(r.cmd, sizeof r.cmd, stdin)) return 1; return system(r.cmd); }'),
    ('z09_check_other_field_not_check', 'c', 'struct req { char user[32]; char cmd[32]; };\nextern void die(const char *);\nint main(void) { struct req r; if (!fgets(r.user, sizeof r.user, stdin)) return 1; if (!fgets(r.cmd, sizeof r.cmd, stdin)) return 1; return system(r.cmd); }'),
    ('z14_field_via_callee', 'c', 'struct req { char user[32]; char cmd[32]; };\nstatic void fill(struct req *r) { if (!fgets(r->cmd, sizeof r->cmd, stdin)) r->cmd[0] = 0; }\nint main(void) { struct req r; strcpy(r.user, "x"); fill(&r); return system(r.cmd); }'),
    ('bb01_second_conversion', 'c', 'int main(void) { char a[64], c[128]; if (!fgets(a, sizeof a, stdin)) return 1; snprintf(c, sizeof c, "%s -- %s", "/bin/ls", a); return system(c); }'),
    ('bb02_strcat_unknown_len', 'c', 'extern int cond(void);\nint main(void) { char a[64], c[128]; if (!fgets(a, sizeof a, stdin)) return 1; strcpy(c, cond() ? "ls " : "dir /b "); strcat(c, a); return system(c); }'),
    ('bb03_inside_input', 'c', 'int main(void) { char b[64]; if (!fgets(b, sizeof b, stdin)) return 1; return system(b + 4); }'),
    ('bb04_copy_then_use', 'c', 'int main(void) { char a[64], c[128] = "ls "; if (!fgets(a, sizeof a, stdin)) return 1; memcpy(c + 3, a, 60); c[63] = 0; return system(c); }'),
    ('bb05_copy_of_prefixed', 'c', 'int main(void) { char a[100] = "ls ", c[128]; if (!fgets(a + 3, 90, stdin)) return 1; strcpy(c, a); return system(c); }'),
    ('bb06_sprintf_of_prefixed', 'c', 'int main(void) { char a[100] = "-la ", c[128]; if (!fgets(a + 4, 90, stdin)) return 1; snprintf(c, sizeof c, "ls %s", a); return system(c); }'),
    ('bb07_strdup_of_prefixed', 'c', 'int main(void) { char a[100] = "ls "; char *d; if (!fgets(a + 3, 90, stdin)) return 1; d = strdup(a); if (!d) return 1; return system(d); }'),
    ('bb08_field_struct_passed', 'c', 'struct job { char note[32]; char cmd[64]; };\nstatic int go(const struct job *j) { return system(j->cmd); }\nint main(void) { struct job j; strcpy(j.note, "n"); strcpy(j.cmd, "ls "); if (!fgets(j.cmd + 3, 60, stdin)) return 1; return go(&j); }'),
    ('bb09_struct_copy_field', 'c', 'struct job { char note[32]; char cmd[64]; };\nint main(void) { struct job j, k; strcpy(j.note, "n"); if (!fgets(j.cmd, 64, stdin)) return 1; k = j; return system(k.cmd); }'),
    ('dd01_scanf_width_used', 'c', 'struct req { char user[32]; char cmd[32]; };\nint main(void) { struct req r; strcpy(r.user, "u"); if (scanf("%31s", r.cmd) != 1) return 1; return system(r.cmd); }'),
    ('dd02_unknown_size_used_at_start', 'c', 'extern size_t field_size(void);\nint main(void) { char b[64]; if (!fgets(b, (int)field_size(), stdin)) return 1; return system(b); }'),
    ('dd03_unknown_size_prefix', 'c', 'extern size_t field_size(void);\nint main(void) { char b[64] = "ls "; if (!fgets(b + 3, (int)field_size(), stdin)) return 1; return system(b); }'),
]


class AdversarialRound1(Base):
    def test_correct_programs_have_no_must_finding(self):
        self.assertGreaterEqual(len(ROUND1_CORRECT), 20)
        for name, lang, src in ROUND1_CORRECT:
            with self.subTest(name=name):
                self.assertNoMust(H + src, lang=lang)

    def test_defective_programs_keep_their_must_finding(self):
        for name, lang, src in ROUND1_DEFECTIVE:
            with self.subTest(name=name):
                found = analyse(H + src, lang)
                self.assertTrue(must(found), "no must finding: %r" % [(x["line"], x["kind"], x["detail"].get("not_established")) for x in found])


# Round 2: defects found after the first repair (each a correct program that got a must finding).
ROUND2_CORRECT = [
    ('r2_copy_from_input_end', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; memmove(b, b + strlen(b), 1); return system(b); }'),
    ('r2_operand_at_input_end', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; return system(b + strlen(b)); }'),
    ('r2_star_precision_zero', 'c', 'int main(void){ char b[128], c[160]; if(!fgets(b,sizeof b,stdin)) return 1; snprintf(c, sizeof c, "ls%.*s", 0, b); return system(c); }'),
    ('r2_count_chosen_zero', 'c', 'int main(int argc, char **argv){ char b[128], c[160] = "ls "; size_t n = argc > 100 ? 5 : 0; if(!fgets(b,sizeof b,stdin)) return 1; if (argc <= 100) { strncat(c, b, n); return system(c);} return 0; }'),
    ('r2_char_nul_before_string', 'c', 'int main(void){ char b[128], c[160]; if(!fgets(b,sizeof b,stdin)) return 1; sprintf(c, "ls%c%s", 0, b); return system(c); }'),
    ('r2_sh_script_operand_then_c', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; b[strcspn(b,"\\n")]=0; execl("/bin/sh", "sh", "/usr/lib/app/run.sh", "-c", b, (char *)0); return 1; }'),
    ('r2_bash_script_operand_execv', 'c', 'int main(void){ char b[128]; char *av[6]; if(!fgets(b,sizeof b,stdin)) return 1; av[0]="bash"; av[1]="/usr/lib/app/run.sh"; av[2]="-c"; av[3]=b; av[4]=0; execv("/bin/bash", av); return 1; }'),
    ('r2_sh_end_of_options_then_script', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/sh", "sh", "--", "/usr/lib/app/run.sh", "-c", b, (char *)0); return 1; }'),
    ('r2_sh_stdin_option', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/sh", "sh", "-s", "-c", b, (char *)0); return 1; }'),
    ('r2_busybox_other_applet', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/busybox", "busybox", "ls", "-c", b, (char *)0); return 1; }'),
    ('r2_flag_phi', 'c', 'int main(int argc, char **argv){ char b[128]; int fromUser = 0;\n if (argc > 1) { if(!fgets(b,sizeof b,stdin)) return 1; fromUser = 1; } else strcpy(b, "ls");\n if (!fromUser) return system(b);\n printf("%s", b); return 0; }'),
    ('r2_bool_flag', 'c', '#include <stdbool.h>\nint main(int argc, char **argv){ char b[128]; bool user = false;\n if (argc > 1) { if(!fgets(b,sizeof b,stdin)) return 1; user = true; } else strcpy(b, "ls");\n if (user) { printf("%s", b); return 0; }\n return system(b); }'),
    ('r2_mode_switch', 'c', 'int main(int argc, char **argv){ char b[128]; int mode;\n if (argc > 1) { if(!fgets(b,sizeof b,stdin)) return 1; mode = 2; } else { strcpy(b, "ls"); mode = 1; }\n switch (mode) { case 1: return system(b); case 2: puts(b); break; }\n return 0; }'),
    ('r2_flag_returned_by_callee', 'c', 'static int get(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) return -1; return 1; } strcpy(b, "ls"); return 0; }\nint main(int argc, char **argv){ char b[128]; int r = get(b, argc); if (r < 0) return 1; if (r == 0) return system(b); puts(b); return 0; }'),
    ('r2_derived_truth_value', 'c', 'int main(int argc, char **argv){ char b[128]; int a = argc > 1; int c = a + 10;\n if (a) { if(!fgets(b,sizeof b,stdin)) return 1; } else strcpy(b, "ls");\n if (c == 10) return system(b); return 0; }'),
    ('r2_pointer_flag', 'c', 'int main(int argc, char **argv){ char b[128]; char *user = NULL;\n if (argc > 1) { if(!fgets(b,sizeof b,stdin)) return 1; user = b; } else strcpy(b, "ls");\n if (user == NULL) return system(b); puts(user); return 0; }'),
]

ROUND2_DEFECTIVE = [
    ('r2d_sh_e_c', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/sh", "sh", "-e", "-c", b, (char *)0); return 1; }'),
    ('r2d_sh_ec_cluster', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/sh", "sh", "-ec", b, (char *)0); return 1; }'),
    ('r2d_busybox_sh', 'c', 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; execl("/bin/busybox", "sh", "-c", b, (char *)0); return 1; }'),
    ('r2d_flag_compatible', 'c', 'int main(int argc, char **argv){ char b[128]; int fromUser = 0;\n if (argc > 1) { if(!fgets(b,sizeof b,stdin)) return 1; fromUser = 1; } else strcpy(b, "ls");\n if (fromUser) return system(b);\n return 0; }'),
    ('r2d_star_width', 'c', 'int main(void){ char b[128], c[160]; if(!fgets(b,sizeof b,stdin)) return 1; snprintf(c, sizeof c, "ls %*s", 3, b); return system(c); }'),
    ('r2d_char_nonzero_before', 'c', 'int main(void){ char b[128], c[160]; if(!fgets(b,sizeof b,stdin)) return 1; sprintf(c, "ls%c%s", 32, b); return system(c); }'),
    ('r2d_two_inputs_one_checked', 'c', 'int main(void){ char a[64], b[64], c[160]; if(!fgets(a,sizeof a,stdin)) return 1; if(!fgets(b,sizeof b,stdin)) return 1; if (strchr(a, 59)) return 1; snprintf(c, sizeof c, "echo %s %s", a, b); return system(c); }'),
]


class AdversarialRound2(Base):
    def test_correct_programs_have_no_must_finding(self):
        for name, lang, src in ROUND2_CORRECT:
            with self.subTest(name=name):
                self.assertNoMust(H + src, lang=lang)

    def test_defective_programs_keep_their_must_finding(self):
        for name, lang, src in ROUND2_DEFECTIVE:
            with self.subTest(name=name):
                found = analyse(H + src, lang)
                self.assertTrue(must(found), "no must finding: %r" % [(x["line"], x["kind"], x["detail"].get("not_established")) for x in found])


# Round 3: defects found after the second repair. Correct programs (no must finding anywhere), each with the
# reason its potential finding must carry, and defective controls that keep their must finding.
ROUND3_CORRECT = [
    # unsigned comparisons: contradictory facts in the unsigned domain of the tested value
    ('n21_unsigned_ge_lt', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode >= 2u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode < 2u) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('m21b_unsigned_gt_le', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode <= 1u) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('m21c_size_t_gt_zero_eq_zero', 'c', 'int main(int argc, char **argv){ char b[128]; size_t n = argc > 1 ? strlen(argv[1]) : 0;\n if (n > 0) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (n == 0) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('m21d_unsigned_disjoint_ranges', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode >= 10u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode < 5u) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('p08_unsigned_mode_struct_two_functions', 'c', 'struct opts { unsigned verbose; unsigned source; char name[128]; };\nstatic void parse(struct opts *o, int argc) { o->verbose = 0; o->source = (unsigned)argc; strcpy(o->name, "/etc/app.conf"); }\nstatic int load(struct opts *o) { if (o->source > 2u) { if (!fgets(o->name, sizeof o->name, stdin)) return 1; } return 0; }\nstatic void open_it(struct opts *o) { if (o->source <= 2u) { FILE *f = fopen(o->name, "r"); if (f) fclose(f); } else printf("ignoring %s", o->name); }\nint main(int argc, char **argv) { struct opts o; parse(&o, argc); if (load(&o)) return 1; open_it(&o); return 0; }', 'contradictory outcomes'),
    # a flag in memory set together with the input
    ('m24a_global_flag_set_with_read', 'c', 'static int g_from_user; static char g_cmd[128] = "uptime";\nstatic void maybe_read(int argc) { if (argc > 1) { g_from_user = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { maybe_read(argc);\n if (g_from_user) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }', 'flag kept in memory'),
    ('m24b_out_parameter_flag', 'c', 'static void maybe_read(char *b, int argc, int *from_user) { *from_user = 0; if (argc > 1) { *from_user = 1; if (!fgets(b, 128, stdin)) exit(1); } }\nint main(int argc, char **argv) { char b[128] = "uptime"; int u;\n maybe_read(b, argc, &u);\n if (u) { printf("refusing %s", b); return 1; }\n return system(b); }', 'flag kept in memory'),
    ('m24c_struct_field_flag', 'c', 'struct job { int user; char cmd[128]; };\nstatic void init(struct job *j, int argc) { j->user = 0; strcpy(j->cmd, "uptime"); if (argc > 1) { j->user = 1; if (!fgets(j->cmd, sizeof j->cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { struct job j; init(&j, argc);\n if (j.user) { printf("not running %s", j.cmd); return 0; }\n return system(j.cmd); }', 'flag kept in memory'),
    ('r3_flag_set_after_read_global', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic void rd(int argc) { if (argc > 1) { if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); g_u = 1; } }\nint main(int argc, char **argv) { rd(argc); if (g_u != 0) return 1; return system(g_cmd); }', 'flag kept in memory'),
    ('r3_bool_flag_heap_struct', 'c', '#include <stdbool.h>\nstruct job { bool user; char cmd[128]; };\nint main(int argc, char **argv) { struct job *j = malloc(sizeof *j); if (!j) return 1; j->user = false; strcpy(j->cmd, "uptime");\n if (argc > 1) { j->user = true; if (!fgets(j->cmd, sizeof j->cmd, stdin)) return 1; }\n if (j->user) return 1; return system(j->cmd); }', 'flag kept in memory'),
    ('r3_flag_set_by_helper_after_read', 'c', 'struct st { int from_user; char cmd[128]; };\nstatic void mark(struct st *s) { s->from_user = 1; }\nstatic void rd(struct st *s, int argc) { s->from_user = 0; strcpy(s->cmd, "uptime"); if (argc > 1) { if (!fgets(s->cmd, sizeof s->cmd, stdin)) exit(1); mark(s); } }\nint main(int argc, char **argv) { struct st s; rd(&s, argc); if (s.from_user) { printf("no %s", s.cmd); return 1; } return system(s.cmd); }', 'flag kept in memory'),
    # a flag phi on the cycle of the loop that reads the input, tested after the loop
    ('r3_loop_flag_phi', 'c', 'int main(int argc, char **argv) { char b[128] = "uptime"; int u = 0, i;\n for (i = 1; i < argc; i++) { if (!fgets(b, sizeof b, stdin)) return 1; u = 1; }\n if (u) { printf("%s", b); return 1; } return system(b); }', 'contradictory outcomes'),
    # loop-carried state separating use and input
    ('n36_state_machine', 'c', 'int main(void) { char b[128] = "uptime"; int state = 0;\n while (state != 3) { switch (state) {\n case 0: system(b); state = 1; break;\n case 1: if (!fgets(b, sizeof b, stdin)) return 1; state = 2; break;\n case 2: printf("echo: %s", b); state = 3; break; } }\n return 0; }', 'lie in one loop'),
    ('d08_loop_state_flag_and_counter', 'c', 'int main(int argc, char **argv){ char b[128]; int i, have = 0; strcpy(b, "ls");\n for (i = 0; i < 2; i++) { if (i == 0) { if (!have) system(b); } else { if(!fgets(b,sizeof b,stdin)) return 1; have = 1; } }\n return 0; }', 'lie in one loop'),
    ('m36a_first_iteration_special', 'c', 'int main(void) { char b[128] = "uptime"; int i;\n for (i = 0; i < 3; i++) { if (i == 0) { system(b); continue; }\n if (!fgets(b, sizeof b, stdin)) return 1; printf("echo: %s", b); }\n return 0; }', 'lie in one loop'),
]

ROUND3_DEFECTIVE = [
    ('m21e_unsigned_overlapping', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode >= 2u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode < 3u) return system(b); return 0; }'),
    ('r3_signed_compatible_unsigned_view', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode != 0u) return system(b); return 0; }'),
    ('m24d_flag_true_arm', 'c', 'static int g_from_user; static char g_cmd[128] = "uptime";\nstatic void maybe_read(int argc) { if (argc > 1) { g_from_user = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { maybe_read(argc);\n if (g_from_user) return system(g_cmd); return 0; }'),
    ('r3_flag_reset_after_read', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; g_u = 0; }\n if (g_u) return 1; return system(g_cmd); }'),
    ('r3_flag_reset_through_pointer', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic void clear(int *p) { *p = 0; }\nint main(int argc, char **argv) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; clear(&g_u); }\n if (g_u) return 1; return system(g_cmd); }'),
    ('r3_flag_given_to_unknown_function', 'c', 'extern void reset(int *);\nint main(int argc, char **argv) { char b[128] = "uptime"; int u = 0; if (argc > 1) { u = 1; if (!fgets(b, sizeof b, stdin)) return 1; reset(&u); }\n if (u) return 1; return system(b); }'),
    ('r3_flag_other_value_tested', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc); if (g_u == 2) return 0; return system(g_cmd); }'),
    ('r3_flag_reset_before_next_read', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { int i;\n for (i = 0; i < 3; i++) { if (g_u) { g_u = 0; continue; } system(g_cmd); g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; g_u = 0; }\n return 0; }'),
    ('r3_second_read_without_flag', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; } else { if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; }\n if (g_u) return 1; return system(g_cmd); }'),
    ('r3_weak_store_may_reset_flag', 'c', 'static int g_a, g_b; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { int *p = argc > 5 ? &g_a : &g_b;\n if (argc > 1) { g_a = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; *p = 0; }\n if (g_a) return 1; return system(g_cmd); }'),
    ('r3_loop_flag_tested_before_read', 'c', 'int main(int argc, char **argv) { char b[128] = "uptime"; int u = 0, i;\n for (i = 0; i < argc; i++) { if (u == 0) { if (!fgets(b, sizeof b, stdin)) return 1; system(b); } u = 1; }\n return 0; }'),
    ('r3_loop_use_before_read', 'c', 'int main(void) { char b[128] = "uptime"; int i;\n for (i = 0; i < 3; i++) { system(b); if (!fgets(b, sizeof b, stdin)) return 1; }\n return 0; }'),
    ('r3_loop_read_then_use_same_iteration', 'c', 'int main(int argc, char **argv) { char b[128]; int i;\n for (i = 0; i < argc; i++) { if (i == 0) continue; if (!fgets(b, sizeof b, stdin)) return 1; system(b); }\n return 0; }'),
    ('r3_file_probe_is_no_check', 'c', '#include <sys/stat.h>\nint main(void) { char p[256]; struct stat st; if (!fgets(p, sizeof p, stdin)) return 1; p[strcspn(p, "\\n")] = 0;\n if (stat(p, &st) != 0 || access(p, R_OK) != 0) return 1; FILE *f = fopen(p, "r"); if (f) fclose(f); return 0; }'),
]


class AdversarialRound3(Base):
    def test_correct_programs_have_no_must_finding(self):
        for name, lang, src, reason in ROUND3_CORRECT:
            with self.subTest(name=name):
                found = self.assertNoMust(H + src, lang=lang)
                reasons = [r for x in found if x["tier"] == "potential" for r in x["detail"].get("not_established", [])]
                self.assertTrue(any(reason in r for r in reasons), "expected reason %r: %r" % (reason, reasons))

    def test_defective_programs_keep_their_must_finding(self):
        for name, lang, src in ROUND3_DEFECTIVE:
            with self.subTest(name=name):
                found = analyse(H + src, lang)
                self.assertTrue(must(found), "no must finding: %r" % [(x["line"], x["kind"], x["detail"].get("not_established")) for x in found])


# Round 4: defects found after the third repair. Correct programs (no must finding anywhere), each with the
# reason its potential finding must carry, and defective twins that keep their must finding.
ROUND4_CORRECT = [
    # (e) a flag with several constant values on the paths of the input
    ('f17_flag_two_values', 'c', 'static int g_src; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; if (argc > 2) g_src = 2; else g_src = 1; }\n if (g_src != 0) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }', 'flag kept in memory'),
    ('f18_flag_two_values_struct', 'c', 'enum { SRC_NONE, SRC_STDIN, SRC_FILE };\nstruct job { int src; char cmd[128]; };\nint main(int argc, char **argv) { struct job j; j.src = SRC_NONE; strcpy(j.cmd, "uptime");\n if (argc > 1) { FILE *in = argc > 2 ? fopen(argv[2], "r") : stdin; if (!in) return 1; j.src = in == stdin ? SRC_STDIN : SRC_FILE; if (!fgets(j.cmd, sizeof j.cmd, in)) return 1; }\n if (j.src == SRC_NONE) return system(j.cmd);\n printf("not running %s", j.cmd); return 0; }', 'flag kept in memory'),
    ('l02_state_global', 'c', 'static int g_state; static char b[128] = "uptime";\nint main(void) {\n while (g_state != 3) { switch (g_state) {\n case 0: system(b); g_state = 1; break;\n case 1: if (!fgets(b, sizeof b, stdin)) return 1; g_state = 2; break;\n case 2: printf("echo: %s", b); g_state = 3; break; } }\n return 0; }', 'flag kept in memory'),
    ('l02c_three_state_struct_field', 'c', 'struct ctx { int state; char line[256]; };\nint main(void) { struct ctx c; c.state = 0; strcpy(c.line, "uptime");\n for (;;) {\n   if (c.state == 0) { system(c.line); c.state = 1; }\n   else if (c.state == 1) { if (!fgets(c.line, sizeof c.line, stdin)) return 1; c.state = 2; }\n   else if (c.state == 2) { printf("%s", c.line); c.state = 3; }\n   else break; }\n return 0; }', 'flag kept in memory'),
    ('l10_state_mem_local_array', 'c', 'int main(void) { char b[128] = "uptime"; int st[1] = {0};\n while (st[0] != 3) { switch (st[0]) {\n case 0: system(b); st[0] = 1; break;\n case 1: if (!fgets(b, sizeof b, stdin)) return 1; st[0] = 2; break;\n case 2: printf("echo: %s", b); st[0] = 3; break; } }\n return 0; }', 'flag kept in memory'),
    # (e) the result of the call that reads the input: a non-null address, a nested call, an error return
    ('e02_call_result_ptr', 'c', 'static char *rd(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) exit(1); return b; } strcpy(b, "uptime"); return NULL; }\nint main(int argc, char **argv){ char b[128]; if (rd(b, argc) != NULL) { printf("%s", b); return 1; } return system(b); }', 'flag kept in memory'),
    ('e02b_ptr_not', 'c', 'static char *rd(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) exit(1); return b; } strcpy(b, "uptime"); return NULL; }\nint main(int argc, char **argv){ char b[128]; if (rd(b, argc)) { printf("%s", b); return 1; } return system(b); }', 'flag kept in memory'),
    ('e05_nested_call_result', 'c', 'static int rd2(char *b) { if (!fgets(b, 128, stdin)) exit(1); return 1; }\nstatic int rd(char *b, int argc) { if (argc > 1) return rd2(b); strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; if (rd(b, argc)) { printf("%s", b); return 1; } return system(b); }', 'contradictory outcomes'),
    ('e04_call_result_in_global', 'c', 'static int g_u;\nstatic int rd(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) exit(1); return 1; } strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; g_u = rd(b, argc); if (g_u) { printf("%s", b); return 1; } return system(b); }', 'flag kept in memory'),
    ('e06_result_via_out_and_ret', 'c', 'static int rd(char *b, int argc, int *src) { *src = 0; if (argc > 1) { if (!fgets(b, 128, stdin)) return -1; *src = 1; } else strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; int src; if (rd(b, argc, &src) < 0) return 1; if (src == 1) { printf("%s", b); return 1; } return system(b); }', 'flag kept in memory'),
    ('e06d_if_src', 'c', 'static int rd(char *b, int argc, int *src) { *src = 0; if (argc > 1) { if (!fgets(b, 128, stdin)) return -1; *src = 1; } else strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; int src; if (rd(b, argc, &src) < 0) return 1; if (src) { printf("%s", b); return 1; } return system(b); }', 'flag kept in memory'),
    # (d) across parameters: a formal parameter is the actual argument (also a struct passed by value)
    ('u13_unsigned_param_callee', 'c', 'static int run(const char *c, unsigned m) { if (m <= 1u) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n return run(b, mode); }', 'contradictory outcomes'),
    ('u13s_signed_param_callee', 'c', 'static int run(const char *c, int m) { if (m <= 1) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; int mode = argc;\n if (mode > 1) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n return run(b, mode); }', 'contradictory outcomes'),
    ('u13g_input_in_callee_unsigned', 'c', 'static int rd(char *b, unsigned m) { if (m > 1u) { if (!fgets(b, 128, stdin)) return 1; } else strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (rd(b, mode)) return 1;\n if (mode <= 1u) return system(b);\n printf("%s", b); return 0; }', 'contradictory outcomes'),
    ('u13j_both_callees_signed', 'c', 'static int rd(char *b, int m) { if (m > 1) { if (!fgets(b, 128, stdin)) return 1; } else strcpy(b, "uptime"); return 0; }\nstatic int run(const char *c, int m) { if (m <= 1) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; int mode = argc;\n if (rd(b, mode)) return 1;\n return run(b, mode); }', 'contradictory outcomes'),
    ('u16_size_t_param', 'c', 'static void run(const char *c, size_t n) { if (n == 0) system(c); else printf("%s", c); }\nint main(int argc, char **argv){ char b[128]; size_t n = argc > 1 ? strlen(argv[1]) : 0;\n if (n > 0) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n run(b, n); return 0; }', 'contradictory outcomes'),
    ('o06_opts_by_value', 'c', 'struct opts { int interactive; };\nstatic int run(struct opts o, const char *cmd) { if (!o.interactive) return system(cmd); printf("%s", cmd); return 0; }\nint main(int argc, char **argv){ char cmd[128]; struct opts o; o.interactive = argc > 1;\n if (o.interactive) { if (!fgets(cmd, sizeof cmd, stdin)) return 1; } else strcpy(cmd, "uptime");\n return run(o, cmd); }', 'contradictory outcomes'),
    # (d) / (e) through side-effect-free getters and predicates
    ('o02_getter_opts', 'c', 'static struct { int interactive; } opts;\nstatic int is_interactive(void) { return opts.interactive; }\nint main(int argc, char **argv){ char cmd[128]; opts.interactive = argc > 1;\n if (is_interactive()) { if (!fgets(cmd, sizeof cmd, stdin)) return 1; } else strcpy(cmd, "uptime");\n if (!is_interactive()) return system(cmd);\n printf("%s", cmd); return 0; }', 'contradictory outcomes'),
    ('f02_getter', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic int from_user(void) { return g_u; }\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc);\n if (from_user()) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }', 'flag kept in memory'),
    ('f03_predicate_fn', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic int allowed(void) { if (g_u) return 0; return 1; }\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc);\n if (!allowed()) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }', 'flag kept in memory'),
    ('f01_flag_copied_to_local', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc); int u = g_u;\n if (argc > 3) puts("many");\n if (u) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }', 'flag kept in memory'),
    ('f15_struct_assign_flags', 'c', 'struct fl { int user; int verbose; };\nstatic struct fl g_f; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; struct fl t = {1, 0}; g_f = t; }\n if (g_f.user) return 1; return system(g_cmd); }', 'flag kept in memory'),
    # (f) loop shapes: a counter that leaves the loop, a condition through a call, state advanced through a pointer
    ('l01_leave_branch', 'c', 'int main(void) { char b[128] = "uptime"; int i;\n for (i = 0; ; i++) { if (i > 0) break; system(b); if (!fgets(b, sizeof b, stdin)) return 1; }\n printf("%s", b); return 0; }', 'lie in one loop'),
    ('l05_cond_via_call', 'c', 'static int is_first(int i) { return i == 0; }\nint main(void) { char b[128] = "uptime"; int i;\n for (i = 0; i < 3; i++) { if (is_first(i)) { system(b); continue; } if (!fgets(b, sizeof b, stdin)) return 1; printf("%s", b); }\n return 0; }', 'lie in one loop'),
    ('l11_state_out_param', 'c', 'static void adv(int *s) { *s = *s + 1; }\nint main(void) { char b[128] = "uptime"; int s = 0;\n while (s < 3) { if (s == 0) system(b); else if (s == 1) { if (!fgets(b, sizeof b, stdin)) return 1; } else printf("%s", b); adv(&s); }\n return 0; }', 'lie in one loop'),
    # (d) a comparison of two variables and its negation; a disjunction at the use
    ('u04_var_bound_unsigned', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc, lim = (unsigned)strlen(argv[0]);\n if (mode >= lim) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode < lim) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('u04c_var_bound_swapped', 'c', 'int main(int argc, char **argv){ char b[128]; int mode = argc, lim = (int)strlen(argv[0]);\n if (mode > lim) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (lim >= mode) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
    ('u07_disjunction_use', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode == 0u || mode == 1u) return system(b);\n printf("got %s", b); return 0; }', 'contradictory outcomes'),
]

ROUND4_DEFECTIVE = [
    ('x_f17_zero_value', 'c', 'static int g_src; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; if (argc > 2) g_src = 2; else g_src = 0; }\n if (g_src != 0) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }'),
    ('x_f18_ternary_none', 'c', 'enum { SRC_NONE, SRC_STDIN, SRC_FILE };\nstruct job { int src; char cmd[128]; };\nint main(int argc, char **argv) { struct job j; j.src = SRC_NONE; strcpy(j.cmd, "uptime");\n if (argc > 1) { FILE *in = argc > 2 ? fopen(argv[2], "r") : stdin; if (!in) return 1; j.src = in == stdin ? SRC_NONE : SRC_FILE; if (!fgets(j.cmd, sizeof j.cmd, in)) return 1; }\n if (j.src == SRC_NONE) return system(j.cmd);\n printf("not running %s", j.cmd); return 0; }'),
    ('x_l02_back_to_zero', 'c', 'static int g_state; static char b[128] = "uptime";\nint main(int argc, char **argv) {\n while (g_state != 3) { switch (g_state) {\n case 0: system(b); g_state = 1; break;\n case 1: if (!fgets(b, sizeof b, stdin)) return 1; g_state = argc > 5 ? 0 : 2; break;\n case 2: printf("echo: %s", b); g_state = 3; break; } }\n return 0; }'),
    ('x_l10_back_to_zero', 'c', 'int main(int argc, char **argv) { char b[128] = "uptime"; int st[1] = {0};\n while (st[0] != 3) { switch (st[0]) {\n case 0: system(b); st[0] = 1; break;\n case 1: if (!fgets(b, sizeof b, stdin)) return 1; st[0] = argc > 5 ? 2 : 0; break;\n case 2: printf("echo: %s", b); st[0] = 3; break; } }\n return 0; }'),
    ('x_e02_input_returns_null', 'c', 'static char *rd(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) exit(1); return NULL; } strcpy(b, "uptime"); return b; }\nint main(int argc, char **argv){ char b[128]; if (rd(b, argc) != NULL) { printf("%s", b); return 1; } return system(b); }'),
    ('x_e05_nested_returns_zero', 'c', 'static int rd2(char *b) { if (!fgets(b, 128, stdin)) exit(1); return 0; }\nstatic int rd(char *b, int argc) { if (argc > 1) return rd2(b); strcpy(b, "uptime"); return 1; }\nint main(int argc, char **argv){ char b[128]; if (rd(b, argc)) { printf("%s", b); return 1; } return system(b); }'),
    ('x_e06_flag_cleared_on_input', 'c', 'static int rd(char *b, int argc, int *src) { *src = 0; if (argc > 1) { if (!fgets(b, 128, stdin)) return -1; *src = 0; } else { strcpy(b, "uptime"); *src = 1; } return 0; }\nint main(int argc, char **argv){ char b[128]; int src; if (rd(b, argc, &src) < 0) return 1; if (src == 1) { printf("%s", b); return 1; } return system(b); }'),
    ('x_e04_stored_result_true', 'c', 'static int g_u;\nstatic int rd(char *b, int argc) { if (argc > 1) { if (!fgets(b, 128, stdin)) exit(1); return 1; } strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; g_u = rd(b, argc); if (!g_u) { printf("%s", b); return 1; } return system(b); }'),
    ('x_u13_overlap_param', 'c', 'static int run(const char *c, unsigned m) { if (m <= 2u) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n return run(b, mode); }'),
    ('x_u13s_overlap_signed', 'c', 'static int run(const char *c, int m) { if (m >= 3) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; int mode = argc;\n if (mode > 1) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n return run(b, mode); }'),
    ('x_u13g_input_in_callee_overlap', 'c', 'static int rd(char *b, unsigned m) { if (m > 1u) { if (!fgets(b, 128, stdin)) return 1; } else strcpy(b, "uptime"); return 0; }\nint main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (rd(b, mode)) return 1;\n if (mode != 0u) return system(b);\n printf("%s", b); return 0; }'),
    ('x_u13_other_argument', 'c', 'static int run(const char *c, int m) { if (m <= 1) return system(c); printf("%s", c); return 0; }\nint main(int argc, char **argv){ char b[128]; int mode = argc, other = argc - 5;\n if (mode > 1) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n return run(b, other); }'),
    ('x_u16_size_t_same', 'c', 'static void run(const char *c, size_t n) { if (n != 0) system(c); else printf("%s", c); }\nint main(int argc, char **argv){ char b[128]; size_t n = argc > 1 ? strlen(argv[1]) : 0;\n if (n > 0) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n run(b, n); return 0; }'),
    ('x_o06_same_truth', 'c', 'struct opts { int interactive; };\nstatic int run(struct opts o, const char *cmd) { if (o.interactive) return system(cmd); printf("%s", cmd); return 0; }\nint main(int argc, char **argv){ char cmd[128]; struct opts o; o.interactive = argc > 1;\n if (o.interactive) { if (!fgets(cmd, sizeof cmd, stdin)) return 1; } else strcpy(cmd, "uptime");\n return run(o, cmd); }'),
    ('x_o02_same_truth', 'c', 'static struct { int interactive; } opts;\nstatic int is_interactive(void) { return opts.interactive; }\nint main(int argc, char **argv){ char cmd[128]; opts.interactive = argc > 1;\n if (is_interactive()) { if (!fgets(cmd, sizeof cmd, stdin)) return 1; } else strcpy(cmd, "uptime");\n if (is_interactive()) return system(cmd);\n printf("%s", cmd); return 0; }'),
    ('x_f02_getter_true_arm', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic int from_user(void) { return g_u; }\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc);\n if (!from_user()) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }'),
    ('x_f03_predicate_other_arm', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic int allowed(void) { if (g_u) return 0; return 1; }\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { rd(argc);\n if (allowed()) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }'),
    ('x_f01_loaded_before', 'c', 'static int g_u; static char g_cmd[128] = "uptime";\nstatic void rd(int argc) { if (argc > 1) { g_u = 1; if (!fgets(g_cmd, sizeof g_cmd, stdin)) exit(1); } }\nint main(int argc, char **argv) { int u = g_u; rd(argc);\n if (argc > 3) puts("many");\n if (u) { printf("refusing %s", g_cmd); return 1; }\n return system(g_cmd); }'),
    ('x_f15_struct_assign_zero', 'c', 'struct fl { int user; int verbose; };\nstatic struct fl g_f; static char g_cmd[128] = "uptime";\nint main(int argc, char **argv) { if (argc > 1) { if (!fgets(g_cmd, sizeof g_cmd, stdin)) return 1; struct fl t = {0, 1}; g_f = t; }\n if (g_f.user) return 1; return system(g_cmd); }'),
    ('x_l01_two_rounds', 'c', 'int main(void) { char b[128] = "uptime"; int i;\n for (i = 0; ; i++) { if (i > 1) break; system(b); if (!fgets(b, sizeof b, stdin)) return 1; }\n printf("%s", b); return 0; }'),
    ('x_l01_unknown_bound', 'c', 'int main(int argc, char **argv) { char b[128] = "uptime"; int i;\n for (i = 0; ; i++) { if (i >= argc) break; system(b); if (!fgets(b, sizeof b, stdin)) return 1; }\n printf("%s", b); return 0; }'),
    ('x_l05_call_not_loop_state', 'c', 'static int pick(int a) { return a > 0; }\nint main(int argc, char **argv) { char b[128] = "uptime"; int i;\n for (i = 0; i < 3; i++) { if (pick(argc)) system(b); if (!fgets(b, sizeof b, stdin)) return 1; }\n return 0; }'),
    ('x_l11_reset_through_callee', 'c', 'static void reset(int *p) { *p = 0; }\nint main(void) { char b[128] = "uptime"; int s = 0, i;\n for (i = 0; i < 3; i++) { if (s == 0) system(b); if (!fgets(b, sizeof b, stdin)) return 1; reset(&s); }\n return 0; }'),
    ('x_l11_other_cell_advanced', 'c', 'static void adv(int *s) { *s = *s + 1; }\nint main(void) { char b[128] = "uptime"; int s = 0, t = 0;\n while (t < 3) { if (s == 0) system(b); if (!fgets(b, sizeof b, stdin)) return 1; adv(&t); }\n return 0; }'),
    ('x_u04_overlap', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc, lim = (unsigned)strlen(argv[0]);\n if (mode >= lim) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode > lim) return system(b);\n printf("got %s", b); return 0; }'),
    ('x_u07_one_disjunct_compatible', 'c', 'int main(int argc, char **argv){ char b[128]; unsigned mode = (unsigned)argc;\n if (mode > 1u) { if (!fgets(b, sizeof b, stdin)) return 1; } else strcpy(b, "uptime");\n if (mode == 0u || mode == 2u) return system(b);\n printf("got %s", b); return 0; }'),
]


class AdversarialRound4(Base):
    def test_correct_programs_have_no_must_finding(self):
        for name, lang, src, reason in ROUND4_CORRECT:
            with self.subTest(name=name):
                found = self.assertNoMust(H + src, lang=lang)
                reasons = [r for x in found if x["tier"] == "potential" for r in x["detail"].get("not_established", [])]
                self.assertTrue(any(reason in r for r in reasons), "expected reason %r: %r" % (reason, reasons))

    def test_global_initializer_after_a_call_that_may_change_it(self):
        # an external function may change a global of external linkage: its initializer is no known constant
        P = 'void*LoadLibraryA(const char*);\nextern void init(void);\n'
        self.assertNoMust(H + P + 'char g_lib[64] = "plugin.dll";\nint main(void){ init(); LoadLibraryA(g_lib); return 0; }',
                          "relative_library", "may have changed")
        # ... but not a static global whose address it never saw
        self.assertMust(H + P + 'static char g_lib[64] = "plugin.dll";\nint main(void){ init();\nLoadLibraryA(g_lib);/*SINK*/\nreturn 0; }',
                        "relative_library")

    def test_defective_programs_keep_their_must_finding(self):
        for name, lang, src in ROUND4_DEFECTIVE:
            with self.subTest(name=name):
                found = analyse(H + src, lang)
                self.assertTrue(must(found), "no must finding: %r" % [(x["line"], x["kind"], x["detail"].get("not_established")) for x in found])


def sanitized(found):
    return [x for x in found if x["tier"] == "sanitized"]


class SanitizerRecords(Base):
    def lineOf(self, src, marker):
        for i, l in enumerate(src.splitlines(), 1):
            if marker in l: return i
        raise AssertionError(marker)

    def test_constant_format_with_input_as_data_argument(self):
        src = H + 'int main(void){ char b[100]; if(!fgets(b,sizeof b,stdin)) return 1;\nprintf("%s\\n", b); /*SAN*/\nreturn 0; }'
        found = self.assertNoMust(src)
        recs = sanitized(found)
        self.assertTrue(recs, found)
        r = recs[0]
        self.assertEqual(r["kind"], "tainted_format")
        self.assertEqual(r["detail"]["would_be"], "tainted_format")
        self.assertIn("data argument", r["detail"]["sanitizer"])
        self.assertEqual(r["detail"]["sanitizer_at"][0][1], self.lineOf(src, "/*SAN*/"))
        self.assertTrue(r["detail"]["source"])

    def test_constant_format_through_va_list(self):
        src = H + 'static void sink(char *d, ...){ va_list a; va_start(a, d);\nvfprintf(stdout, "%s", a); /*SAN*/\nva_end(a);}\nint main(void){ char b[100]; if(!fgets(b,sizeof b,stdin)) return 1; sink(b,b); return 0; }'
        recs = sanitized(self.assertNoMust(src))
        self.assertTrue(any(r["line"] == self.lineOf(src, "/*SAN*/") for r in recs), recs)

    def test_validation_names_the_check(self):
        src = H + 'extern void die(const char*);\nint main(void){ char b[128], c[256]; if(!fgets(b,sizeof b,stdin)) return 1; b[strcspn(b,"\\n")]=0;\nif (strpbrk(b, ";|&`$") != NULL) die("bad"); /*CHECK*/\nsnprintf(c, sizeof c, "ls %s", b); return system(c); /*SINK*/\n}'
        found = self.assertNoMust(src, potential="tainted_command")
        recs = [r for r in sanitized(found) if r["kind"] == "tainted_command"]
        self.assertTrue(recs, found)
        self.assertEqual(recs[0]["line"], self.lineOf(src, "/*SINK*/"))
        self.assertIn(self.lineOf(src, "/*CHECK*/"), [a[1] for a in recs[0]["detail"]["sanitizer_at"]])
        self.assertIn("tested", recs[0]["detail"]["sanitizer"])
        self.assertEqual(recs[0]["detail"]["would_be"], "tainted_command")

    def test_replacement_loop_names_the_write(self):
        src = H + 'int main(void){ char b[128]; size_t i; if(!fgets(b,sizeof b,stdin)) return 1;\nfor (i=0;b[i];i++) if(!isalnum((unsigned char)b[i])) b[i]=95; /*FIX*/\nFILE *f=fopen(b,"r"); if(f) fclose(f); return 0; }'
        recs = [r for r in sanitized(self.assertNoMust(src)) if r["kind"] == "tainted_path"]
        self.assertTrue(recs)
        self.assertIn("modified", recs[0]["detail"]["sanitizer"])
        self.assertIn(self.lineOf(src, "/*FIX*/"), [a[1] for a in recs[0]["detail"]["sanitizer_at"]])

    def test_validated_or_default_names_the_choice(self):
        src = H + 'int main(void){ char p[256]; const char *d=getenv("APP_DIR");\nif (d==NULL || d[0] != 47 || strstr(d,"..")) d="/usr/share/app"; /*CHOICE*/\nsnprintf(p,sizeof p,"%s/config",d); FILE *f=fopen(p,"r"); if(f) fclose(f); return 0; }'
        recs = [r for r in sanitized(self.assertNoMust(src)) if r["kind"] == "tainted_path_env"]
        self.assertTrue(recs)
        self.assertIn(self.lineOf(src, "/*CHOICE*/"), [a[1] for a in recs[0]["detail"]["sanitizer_at"]])

    def test_argument_of_a_non_shell_program(self):
        src = H + 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1; b[strcspn(b,"\\n")]=0;\nexecl("/bin/ls","ls","--",b,(char*)0); /*SINK*/\nreturn 1; }'
        recs = [r for r in sanitized(self.assertNoMust(src)) if r["kind"] == "tainted_command"]
        self.assertTrue(recs)
        self.assertIn("not a command interpreter", recs[0]["detail"]["sanitizer"])

    def test_positional_parameter_of_sh_c(self):
        src = H + 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1;\nexecl("/bin/sh", "sh", "-c", "exec grep -F -- \\"$1\\" /var/log/x", "sh", b, (char *)0); /*SINK*/\nreturn 1; }'
        recs = [r for r in sanitized(self.assertNoMust(src)) if r["kind"] == "tainted_command"]
        self.assertTrue(recs)
        self.assertIn("positional parameter", recs[0]["detail"]["sanitizer"])

    def test_guard_positions_are_the_branches_the_use_depends_on(self):
        src = H + 'int main(void){ char b[128]; size_t n; if(!fgets(b,sizeof b,stdin)) return 1; n=strlen(b);\nif (n && b[n-1]==10) b[n-1]=0; /*TRIM*/\nif (isalnum((unsigned char)b[0])) /*GUARD*/\nreturn system(b); return 0; }'
        recs = [r for r in sanitized(self.assertNoMust(src)) if r["kind"] == "tainted_command"]
        self.assertTrue(recs)
        lines = [a[1] for a in recs[0]["detail"]["sanitizer_at"]]
        self.assertIn(self.lineOf(src, "/*GUARD*/"), lines)
        self.assertNotIn(self.lineOf(src, "/*TRIM*/"), lines)

    def test_file_system_probe_is_no_validation(self):
        src = H + '#include <sys/stat.h>\nint main(void){ char d[256]; const char *e = getenv("APPBAK"); if (!e) return 1; strcpy(d, e);\nif (access(d, W_OK) && mkdir(d, 0700)) return 1; /*SINK*/\nreturn 0; }'
        found = analyse(src)
        self.assertTrue([x for x in must(found) if "/*SINK*/" in x["text"]], found)
        self.assertFalse([r for r in sanitized(found) if "tested" in r["detail"]["sanitizer"]], found)

    def test_no_record_for_an_unchecked_flow(self):
        found = analyse(H + 'int main(void){ char b[128]; if(!fgets(b,sizeof b,stdin)) return 1;\nreturn system(b); /*SINK*/\n}')
        self.assertTrue(must(found))
        self.assertFalse(sanitized(found), found)
        self.assertTrue(must(found)[0]["detail"].get("source"))

    def test_records_are_never_warnings(self):
        found = analyse(H + 'int main(void){ char b[100]; if(!fgets(b,sizeof b,stdin)) return 1; printf("%s", b); syslog(LOG_INFO, "%s", b); return 0; }')
        self.assertTrue(sanitized(found))
        self.assertFalse([x for x in found if x["tier"] not in ("sanitized", "potential")])


class OpenProgram(Base):
    SRC = 'char cmd[64] = "ls ";\nint main(void){ if (!fgets(cmd + 3, 60, stdin)) return 1;\nreturn system(cmd); /*SINK*/\n}'

    def test_closed_program_uses_the_initialiser(self):
        old = os.environ.pop("LEESA_OPEN_PROGRAM", None)
        try: self.assertMust(H + self.SRC, "tainted_command")
        finally:
            if old is not None: os.environ["LEESA_OPEN_PROGRAM"] = old

    def test_open_program_does_not_trust_external_globals(self):
        old = os.environ.get("LEESA_OPEN_PROGRAM")
        os.environ["LEESA_OPEN_PROGRAM"] = "1"
        try:
            self.assertNoMust(H + self.SRC, "tainted_command")
            self.assertMust(H + "static " + self.SRC, "tainted_command")  # internal linkage: only this unit writes it
        finally:
            if old is None: os.environ.pop("LEESA_OPEN_PROGRAM", None)
            else: os.environ["LEESA_OPEN_PROGRAM"] = old


if __name__ == "__main__":
    unittest.main()
