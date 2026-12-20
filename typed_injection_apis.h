// Library / OS API tables of the typed injection checker (see typed_injection.cpp).
// Every entry names a standard C, POSIX, C++ runtime or Win32 function; the
// operand positions follow the documented prototypes and are checked against the
// call's argument count before use.
#ifndef LEESA_TYPED_INJECTION_APIS_H
#define LEESA_TYPED_INJECTION_APIS_H
#include <cstring>
#include <map>
#include <set>
#include <string>

namespace inj {

enum SinkKind { K_CMD, K_FMT, K_PATH, K_LIB, K_LDAP, K_ENV, K_HOST };

// printf / scanf families. fmt: index of the format operand; dst: index of the
// destination buffer (-1: none); n: index of the size operand (-1: none).
struct FmtApi { const char *name; int fmt; int dst; int n; bool wide; bool va; bool scan; };
static const FmtApi FMT_APIS[] = {
  {"printf", 0, -1, -1, false, false, false}, {"wprintf", 0, -1, -1, true, false, false},
  {"vprintf", 0, -1, -1, false, true, false}, {"vwprintf", 0, -1, -1, true, true, false},
  {"fprintf", 1, -1, -1, false, false, false}, {"fwprintf", 1, -1, -1, true, false, false},
  {"vfprintf", 1, -1, -1, false, true, false}, {"vfwprintf", 1, -1, -1, true, true, false},
  {"dprintf", 1, -1, -1, false, false, false}, {"vdprintf", 1, -1, -1, false, true, false},
  {"sprintf", 1, 0, -1, false, false, false}, {"vsprintf", 1, 0, -1, false, true, false},
  {"snprintf", 2, 0, 1, false, false, false}, {"vsnprintf", 2, 0, 1, false, true, false},
  {"_snprintf", 2, 0, 1, false, false, false}, {"_vsnprintf", 2, 0, 1, false, true, false},
  {"_snwprintf", 2, 0, 1, true, false, false}, {"_vsnwprintf", 2, 0, 1, true, true, false},
  {"swprintf", 2, 0, 1, true, false, false}, {"vswprintf", 2, 0, 1, true, true, false},
  {"wsprintfA", 1, 0, -1, false, false, false}, {"wsprintfW", 1, 0, -1, true, false, false},
  {"wvsprintfA", 1, 0, -1, false, true, false}, {"wvsprintfW", 1, 0, -1, true, true, false},
  {"sprintf_s", 2, 0, 1, false, false, false}, {"swprintf_s", 2, 0, 1, true, false, false},
  {"_snprintf_s", 3, 0, 1, false, false, false}, {"_snwprintf_s", 3, 0, 1, true, false, false},
  {"vsprintf_s", 2, 0, 1, false, true, false}, {"_vsnprintf_s", 3, 0, 1, false, true, false},
  {"printf_s", 0, -1, -1, false, false, false}, {"fprintf_s", 1, -1, -1, false, false, false},
  {"wprintf_s", 0, -1, -1, true, false, false}, {"fwprintf_s", 1, -1, -1, true, false, false},
  {"syslog", 1, -1, -1, false, false, false}, {"vsyslog", 1, -1, -1, false, true, false},
  {"asprintf", 1, -1, -1, false, false, false}, {"vasprintf", 1, -1, -1, false, true, false},
  {"err", 1, -1, -1, false, false, false}, {"errx", 1, -1, -1, false, false, false},
  {"warn", 0, -1, -1, false, false, false}, {"warnx", 0, -1, -1, false, false, false},
  {"verr", 1, -1, -1, false, true, false}, {"verrx", 1, -1, -1, false, true, false},
  {"vwarn", 0, -1, -1, false, true, false}, {"vwarnx", 0, -1, -1, false, true, false},
  {"error", 2, -1, -1, false, false, false},
  {"__printf_chk", 1, -1, -1, false, false, false}, {"__fprintf_chk", 2, -1, -1, false, false, false},
  {"__sprintf_chk", 3, 0, -1, false, false, false}, {"__snprintf_chk", 4, 0, 1, false, false, false},
  {"__vprintf_chk", 1, -1, -1, false, true, false}, {"__vfprintf_chk", 2, -1, -1, false, true, false},
  {"__vsprintf_chk", 3, 0, -1, false, true, false}, {"__vsnprintf_chk", 4, 0, 1, false, true, false},
  {"__syslog_chk", 2, -1, -1, false, false, false}, {"__dprintf_chk", 2, -1, -1, false, false, false},
  {"__asprintf_chk", 2, -1, -1, false, false, false},
  {"__mingw_printf", 0, -1, -1, false, false, false}, {"__mingw_fprintf", 1, -1, -1, false, false, false},
  {"__mingw_sprintf", 1, 0, -1, false, false, false}, {"__mingw_snprintf", 2, 0, 1, false, false, false},
  {"__mingw_vprintf", 0, -1, -1, false, true, false}, {"__mingw_vfprintf", 1, -1, -1, false, true, false},
  {"__mingw_vsprintf", 1, 0, -1, false, true, false}, {"__mingw_vsnprintf", 2, 0, 1, false, true, false},
  {"__mingw_wprintf", 0, -1, -1, true, false, false}, {"__mingw_fwprintf", 1, -1, -1, true, false, false},
  {"__mingw_snwprintf", 2, 0, 1, true, false, false}, {"__mingw_vsnwprintf", 2, 0, 1, true, true, false},
  {"__mingw_vwprintf", 0, -1, -1, true, true, false}, {"__mingw_vfwprintf", 1, -1, -1, true, true, false},
  {"scanf", 0, -1, -1, false, false, true}, {"wscanf", 0, -1, -1, true, false, true},
  {"fscanf", 1, -1, -1, false, false, true}, {"fwscanf", 1, -1, -1, true, false, true},
  {"sscanf", 1, -1, -1, false, false, true}, {"swscanf", 1, -1, -1, true, false, true},
  {"vscanf", 0, -1, -1, false, true, true}, {"vfscanf", 1, -1, -1, false, true, true},
  {"vsscanf", 1, -1, -1, false, true, true},
  {"__isoc99_scanf", 0, -1, -1, false, false, true}, {"__isoc99_fscanf", 1, -1, -1, false, false, true},
  {"__isoc99_sscanf", 1, -1, -1, false, false, true}, {"__isoc99_wscanf", 0, -1, -1, true, false, true},
  {"__isoc99_fwscanf", 1, -1, -1, true, false, true}, {"__isoc99_swscanf", 1, -1, -1, true, false, true},
  {"__isoc99_vscanf", 0, -1, -1, false, true, true}, {"__isoc99_vfscanf", 1, -1, -1, false, true, true},
  {"__isoc99_vsscanf", 1, -1, -1, false, true, true},
};
inline const FmtApi *fmtApi(const std::string &n) {
  for (const FmtApi &f : FMT_APIS) if (n == f.name) return &f;
  return nullptr;
}

// Plain string-operand sinks. op: operand index; op2: second operand (-1 none).
// flavour: 0 plain, 1 exec list (path op, then argv strings up to NULL),
// 2 exec vector (path op, argv array op2), 3 environment "NAME=VALUE" string,
// 4 environment (name op, value op2), 5 process command line (application op, command line op2),
// 6 potential only.
struct SinkApi { const char *name; SinkKind kind; int op; int op2; int flavour; bool wide; };
static const SinkApi SINK_APIS[] = {
  {"system", K_CMD, 0, -1, 0, false}, {"_wsystem", K_CMD, 0, -1, 0, true},
  {"popen", K_CMD, 0, -1, 0, false}, {"_popen", K_CMD, 0, -1, 0, false}, {"_wpopen", K_CMD, 0, -1, 0, true},
  {"execl", K_CMD, 0, -1, 1, false}, {"execlp", K_CMD, 0, -1, 1, false}, {"execle", K_CMD, 0, -1, 1, false},
  {"_execl", K_CMD, 0, -1, 1, false}, {"_execlp", K_CMD, 0, -1, 1, false}, {"_execle", K_CMD, 0, -1, 1, false},
  {"_execlpe", K_CMD, 0, -1, 1, false},
  {"_wexecl", K_CMD, 0, -1, 1, true}, {"_wexeclp", K_CMD, 0, -1, 1, true}, {"_wexecle", K_CMD, 0, -1, 1, true},
  {"_wexeclpe", K_CMD, 0, -1, 1, true},
  {"execv", K_CMD, 0, 1, 2, false}, {"execvp", K_CMD, 0, 1, 2, false}, {"execve", K_CMD, 0, 1, 2, false},
  {"execvpe", K_CMD, 0, 1, 2, false},
  {"_execv", K_CMD, 0, 1, 2, false}, {"_execvp", K_CMD, 0, 1, 2, false}, {"_execve", K_CMD, 0, 1, 2, false},
  {"_execvpe", K_CMD, 0, 1, 2, false},
  {"_wexecv", K_CMD, 0, 1, 2, true}, {"_wexecvp", K_CMD, 0, 1, 2, true}, {"_wexecve", K_CMD, 0, 1, 2, true},
  {"_wexecvpe", K_CMD, 0, 1, 2, true},
  {"_spawnl", K_CMD, 1, -1, 1, false}, {"_spawnlp", K_CMD, 1, -1, 1, false}, {"_spawnle", K_CMD, 1, -1, 1, false},
  {"_spawnlpe", K_CMD, 1, -1, 1, false},
  {"_wspawnl", K_CMD, 1, -1, 1, true}, {"_wspawnlp", K_CMD, 1, -1, 1, true}, {"_wspawnle", K_CMD, 1, -1, 1, true},
  {"_wspawnlpe", K_CMD, 1, -1, 1, true},
  {"spawnl", K_CMD, 1, -1, 1, false}, {"spawnlp", K_CMD, 1, -1, 1, false},
  {"_spawnv", K_CMD, 1, 2, 2, false}, {"_spawnvp", K_CMD, 1, 2, 2, false}, {"_spawnve", K_CMD, 1, 2, 2, false},
  {"_spawnvpe", K_CMD, 1, 2, 2, false},
  {"_wspawnv", K_CMD, 1, 2, 2, true}, {"_wspawnvp", K_CMD, 1, 2, 2, true}, {"_wspawnve", K_CMD, 1, 2, 2, true},
  {"_wspawnvpe", K_CMD, 1, 2, 2, true},
  {"spawnv", K_CMD, 1, 2, 2, false}, {"spawnvp", K_CMD, 1, 2, 2, false},
  {"posix_spawn", K_CMD, 1, 4, 2, false}, {"posix_spawnp", K_CMD, 1, 4, 2, false},
  {"CreateProcessA", K_CMD, 0, 1, 5, false}, {"CreateProcessW", K_CMD, 0, 1, 5, true},
  {"WinExec", K_CMD, -1, 0, 5, false},
  {"ShellExecuteA", K_CMD, 2, 3, 6, false}, {"ShellExecuteW", K_CMD, 2, 3, 6, true},
  {"fopen", K_PATH, 0, -1, 0, false}, {"fopen64", K_PATH, 0, -1, 0, false}, {"_wfopen", K_PATH, 0, -1, 0, true},
  {"freopen", K_PATH, 0, -1, 0, false}, {"freopen64", K_PATH, 0, -1, 0, false},
  {"open", K_PATH, 0, -1, 0, false}, {"open64", K_PATH, 0, -1, 0, false}, {"_open", K_PATH, 0, -1, 0, false},
  {"_wopen", K_PATH, 0, -1, 0, true}, {"_sopen", K_PATH, 0, -1, 0, false}, {"_wsopen", K_PATH, 0, -1, 0, true},
  {"creat", K_PATH, 0, -1, 0, false}, {"creat64", K_PATH, 0, -1, 0, false}, {"_creat", K_PATH, 0, -1, 0, false},
  {"openat", K_PATH, 1, -1, 0, false}, {"openat64", K_PATH, 1, -1, 0, false},
  {"fopen_s", K_PATH, 1, -1, 0, false}, {"_wfopen_s", K_PATH, 1, -1, 0, true},
  {"CreateFileA", K_PATH, 0, -1, 0, false}, {"CreateFileW", K_PATH, 0, -1, 0, true},
  {"unlink", K_PATH, 0, -1, 0, false}, {"_unlink", K_PATH, 0, -1, 0, false}, {"_wunlink", K_PATH, 0, -1, 0, true},
  {"remove", K_PATH, 0, -1, 0, false}, {"_wremove", K_PATH, 0, -1, 0, true},
  {"rmdir", K_PATH, 0, -1, 0, false}, {"mkdir", K_PATH, 0, -1, 0, false}, {"chdir", K_PATH, 0, -1, 0, false},
  {"opendir", K_PATH, 0, -1, 0, false}, {"chmod", K_PATH, 0, -1, 0, false}, {"chown", K_PATH, 0, -1, 0, false},
  {"truncate", K_PATH, 0, -1, 0, false},
  {"DeleteFileA", K_PATH, 0, -1, 0, false}, {"DeleteFileW", K_PATH, 0, -1, 0, true},
  {"LoadLibraryA", K_LIB, 0, -1, 0, false}, {"LoadLibraryW", K_LIB, 0, -1, 0, true},
  {"LoadLibraryExA", K_LIB, 0, -1, 0, false}, {"LoadLibraryExW", K_LIB, 0, -1, 0, true},
  {"dlopen", K_LIB, 0, -1, 0, false},
  {"ldap_search_ext_sA", K_LDAP, 3, -1, 0, false}, {"ldap_search_ext_sW", K_LDAP, 3, -1, 0, true},
  {"ldap_search_sA", K_LDAP, 3, -1, 0, false}, {"ldap_search_sW", K_LDAP, 3, -1, 0, true},
  {"ldap_search_extA", K_LDAP, 3, -1, 0, false}, {"ldap_search_extW", K_LDAP, 3, -1, 0, true},
  {"ldap_searchA", K_LDAP, 3, -1, 0, false}, {"ldap_searchW", K_LDAP, 3, -1, 0, true},
  {"ldap_search_stA", K_LDAP, 3, -1, 0, false}, {"ldap_search_stW", K_LDAP, 3, -1, 0, true},
  {"ldap_search_ext_s", K_LDAP, 3, -1, 0, false}, {"ldap_search_s", K_LDAP, 3, -1, 0, false},
  {"ldap_search_ext", K_LDAP, 3, -1, 0, false}, {"ldap_search", K_LDAP, 3, -1, 0, false},
  {"ldap_search_st", K_LDAP, 3, -1, 0, false},
  {"putenv", K_ENV, 0, -1, 3, false}, {"_putenv", K_ENV, 0, -1, 3, false}, {"_wputenv", K_ENV, 0, -1, 3, true},
  {"setenv", K_ENV, 0, 1, 4, false}, {"_putenv_s", K_ENV, 0, 1, 4, false}, {"_wputenv_s", K_ENV, 0, 1, 4, true},
  {"SetEnvironmentVariableA", K_ENV, 0, 1, 4, false}, {"SetEnvironmentVariableW", K_ENV, 0, 1, 4, true},
  {"SetComputerNameA", K_HOST, 0, -1, 0, false}, {"SetComputerNameW", K_HOST, 0, -1, 0, true},
  {"SetComputerNameExA", K_HOST, 1, -1, 0, false}, {"SetComputerNameExW", K_HOST, 1, -1, 0, true},
  {"sethostname", K_HOST, 0, -1, 0, false}, {"setdomainname", K_HOST, 0, -1, 0, false},
};
inline const SinkApi *sinkApi(const std::string &n) {
  for (const SinkApi &s : SINK_APIS) if (n == s.name) return &s;
  return nullptr;
}
// std::basic_[io]fstream / basic_filebuf <char or wchar_t>::open(const char*, openmode) and the
// constructors taking (const char*, openmode): path operand 1 (after `this`).
inline bool cxxStreamOpen(const std::string &n) {
  static const char *pre[] = {"_ZNSt14basic_ifstreamI", "_ZNSt14basic_ofstreamI", "_ZNSt13basic_fstreamI", "_ZNSt13basic_filebufI"};
  bool ok = false;
  for (const char *p : pre) ok |= n.compare(0, strlen(p), p) == 0;
  if (!ok) return false;
  return n.find("E4openEPKcSt13_Ios_Openmode") != std::string::npos || n.find("EC1EPKcSt13_Ios_Openmode") != std::string::npos ||
         n.find("EC2EPKcSt13_Ios_Openmode") != std::string::npos;
}

// Library functions whose result is determined by the strings / bytes their arguments address.
inline bool comparisonName(const std::string &n) {
  static const std::set<std::string> s = {"strcmp", "strncmp", "strcasecmp", "strncasecmp", "wcscmp", "wcsncmp", "_stricmp", "_strnicmp",
                                          "_wcsicmp", "_wcsnicmp", "stricmp", "strnicmp", "memcmp", "wmemcmp", "strlen", "wcslen", "atoi", "atol"};
  return s.count(n) != 0;
}
// Queries whose answer does not normally change while a function runs (used only to recognise two tests
// of the same thing; a wrong guess can only turn a must into a potential).
inline bool stableQueryName(const std::string &n) {
  static const std::set<std::string> s = {"getenv", "secure_getenv", "_wgetenv", "isatty", "_isatty", "getuid", "geteuid", "getgid",
                                          "getegid", "getpid", "access", "_access"};
  return s.count(n) != 0;
}
// File-system probes: the result says whether / how a file exists, not what the name's bytes are. outArg: the
// status buffer the call writes (-1: none). Other arguments are only read.
inline bool fsProbe(const std::string &n, int &outArg) {
  static const std::map<std::string, int> s = {
    {"access", -1}, {"_access", -1}, {"_waccess", -1}, {"faccessat", -1}, {"euidaccess", -1}, {"eaccess", -1},
    {"stat", 1}, {"lstat", 1}, {"stat64", 1}, {"lstat64", 1}, {"_stat", 1}, {"_stat64", 1}, {"_wstat", 1},
    {"__xstat", 2}, {"__lxstat", 2}, {"__xstat64", 2}, {"__lxstat64", 2}, {"fstatat", 2}, {"fstatat64", 2},
    {"__fxstatat", 3}, {"__fxstatat64", 3}, {"GetFileAttributesA", -1}, {"GetFileAttributesW", -1},
    {"PathFileExistsA", -1}, {"PathFileExistsW", -1}};
  auto it = s.find(n);
  if (it == s.end()) return false;
  outArg = it->second;
  return true;
}
// 1: returns 0 exactly when both strings are equal; 2: the same ignoring ASCII case; 0: neither.
inline int stringEqualityName(const std::string &n) {
  if (n == "strcmp" || n == "wcscmp") return 1;
  if (n == "strcasecmp" || n == "_stricmp" || n == "stricmp" || n == "_wcsicmp") return 2;
  return 0;
}
// Functions that end the path.
inline bool noReturnName(const std::string &n) {
  static const std::set<std::string> s = {
    "exit", "_exit", "_Exit", "abort", "quick_exit", "__assert_fail", "__assert", "_assert", "__assert_rtn",
    "__stack_chk_fail", "longjmp", "siglongjmp", "_longjmp", "pthread_exit", "ExitProcess", "ExitThread",
    "_ZSt9terminatev", "__cxa_throw", "__cxa_rethrow", "_ZSt17__throw_bad_allocv", "_ZSt20__throw_length_errorPKc",
    "_ZSt19__throw_logic_errorPKc", "_ZSt24__throw_out_of_range_fmtPKcz", "_ZSt16__throw_bad_castv",
    "_ZSt21__throw_bad_exceptionv", "_ZSt25__throw_bad_function_callv", "_ZSt20__throw_out_of_rangePKc",
    "_ZSt24__throw_invalid_argumentPKc", "_ZSt21__throw_runtime_errorPKc", "_ZSt19__throw_range_errorPKc",
    "_ZSt22__throw_overflow_errorPKc", "_ZSt28__throw_bad_array_new_lengthv", "_Unwind_Resume", "__cxa_bad_cast",
    "__cxa_bad_typeid", "__cxa_pure_virtual", "__cxa_call_unexpected", "err", "errx", "verr", "verrx", "llvm.trap",
  };
  return s.count(n) != 0;
}

// Standard C, POSIX, C++ runtime and Win32 routines that return to their caller (certain reachability: a call of an
// external function not listed here, or of one that may end the process or replace its image - exit, abort, exec*,
// raise, longjmp, err - may not return). Functions that call back into the program (qsort, bsearch, pthread_create,
// atexit handlers run at exit) are not listed.
inline bool returningName(const std::string &n) {
  static const std::set<std::string> s = {
    // string.h / wchar.h / ctype.h / stdlib.h conversions
    "strlen", "strnlen", "strcpy", "strncpy", "strcat", "strncat", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strchr", "strrchr",
    "strstr", "strcasestr", "strpbrk", "strspn", "strcspn", "strtok", "strtok_r", "strsep", "strdup", "strndup", "strerror", "strerror_r",
    "strcoll", "strxfrm", "stpcpy", "stpncpy", "strlcpy", "strlcat", "strchrnul", "memcpy", "memmove", "memset", "memcmp", "memchr", "memrchr",
    "mempcpy", "bcopy", "bzero", "bcmp", "index", "rindex", "__strdup", "__strcpy_chk", "__strncpy_chk", "__strcat_chk", "__strncat_chk",
    "__stpcpy_chk", "__memcpy_chk", "__memmove_chk", "__memset_chk", "_strdup", "_stricmp", "_strnicmp", "stricmp", "strnicmp", "_mbscpy",
    "wcslen", "wcsnlen", "wcscpy", "wcsncpy", "wcscat", "wcsncat", "wcscmp", "wcsncmp", "wcschr", "wcsrchr", "wcsstr", "wcspbrk", "wcsspn",
    "wcscspn", "wcstok", "wcsdup", "_wcsdup", "_wcsicmp", "_wcsnicmp", "wcslcpy", "wcslcat", "wmemcpy", "wmemmove", "wmemset", "wmemcmp",
    "wmemchr", "wcscoll", "wcsxfrm", "wcstol", "wcstoul", "wcstoll", "wcstoull", "wcstod", "mbstowcs", "wcstombs", "mbtowc", "wctomb",
    "mbrtowc", "wcrtomb", "btowc", "wctob", "mblen", "mbrlen", "mbsrtowcs", "wcsrtombs", "towupper", "towlower", "toupper", "tolower",
    "isalnum", "isalpha", "isdigit", "isxdigit", "isspace", "isupper", "islower", "ispunct", "isprint", "isgraph", "iscntrl", "isblank",
    "isascii", "iswalnum", "iswalpha", "iswdigit", "iswspace", "iswxdigit", "iswupper", "iswlower", "iswpunct", "iswprint", "iswgraph",
    "iswcntrl", "__ctype_b_loc", "__ctype_tolower_loc", "__ctype_toupper_loc", "atoi", "atol", "atoll", "atof", "_wtoi", "_wtol",
    "_atoi64", "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strtof", "strtold", "strtoimax", "strtoumax", "__isoc99_strtol",
    "abs", "labs", "llabs", "div", "ldiv", "rand", "srand", "random", "srandom", "rand_r", "drand48", "lrand48", "mrand48", "srand48",
    "lstrlenA", "lstrlenW", "lstrcpyA", "lstrcpyW", "lstrcpynA", "lstrcpynW", "lstrcatA", "lstrcatW", "strcpy_s", "wcscpy_s", "strcat_s",
    "wcscat_s", "strncpy_s", "wcsncpy_s", "strncat_s", "wcsncat_s", "_itoa", "itoa", "_ltoa", "_snprintf", "_snwprintf", "_vsnprintf",
    // math
    "sqrt", "pow", "floor", "ceil", "fabs", "fmod", "log", "log10", "exp", "sin", "cos", "tan", "atan", "atan2", "round", "trunc",
    // memory
    "malloc", "calloc", "realloc", "reallocarray", "free", "valloc", "aligned_alloc", "memalign", "posix_memalign", "alloca",
    // stdio
    "printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf", "vsprintf", "vsnprintf", "dprintf", "vdprintf", "asprintf", "vasprintf",
    "wprintf", "fwprintf", "swprintf", "vwprintf", "vfwprintf", "vswprintf", "printf_s", "fprintf_s", "sprintf_s", "swprintf_s", "wprintf_s",
    "fwprintf_s", "_snprintf_s", "_snwprintf_s", "vsprintf_s", "_vsnprintf_s", "_vsnwprintf", "__printf_chk", "__fprintf_chk",
    "__sprintf_chk", "__snprintf_chk", "__vprintf_chk", "__vfprintf_chk", "__vsprintf_chk", "__vsnprintf_chk", "__dprintf_chk",
    "__asprintf_chk", "__mingw_printf", "__mingw_fprintf", "__mingw_sprintf", "__mingw_snprintf", "__mingw_vprintf", "__mingw_vfprintf",
    "__mingw_vsprintf", "__mingw_vsnprintf", "__mingw_wprintf", "__mingw_fwprintf", "__mingw_snwprintf", "__mingw_vsnwprintf",
    "__mingw_vwprintf", "__mingw_vfwprintf", "wsprintfA", "wsprintfW", "wvsprintfA", "wvsprintfW", "scanf", "fscanf", "sscanf", "wscanf",
    "fwscanf", "swscanf", "vscanf", "vfscanf", "vsscanf", "__isoc99_scanf", "__isoc99_fscanf", "__isoc99_sscanf", "__isoc99_wscanf",
    "__isoc99_fwscanf", "__isoc99_swscanf", "__isoc99_vscanf", "__isoc99_vfscanf", "__isoc99_vsscanf", "puts", "fputs", "fputc", "putc",
    "putchar", "fputws", "putwchar", "putwc", "fputwc", "_putws", "fwrite", "fread", "fread_unlocked", "fgets", "fgets_unlocked", "fgetws",
    "gets", "gets_s", "_getws", "getchar", "fgetc", "getc", "_IO_getc", "fgetwc", "getwc", "getwchar", "ungetc", "ungetwc", "getline",
    "getdelim", "__getdelim", "fopen", "fopen64", "_wfopen", "fopen_s", "_wfopen_s", "freopen", "freopen64", "fdopen", "fclose", "fflush",
    "fseek", "fseeko", "ftell", "ftello", "rewind", "fgetpos", "fsetpos", "feof", "ferror", "clearerr", "fileno", "_fileno", "setvbuf",
    "setbuf", "tmpfile", "tmpnam", "remove", "_wremove", "rename", "perror", "popen", "pclose", "_popen", "_pclose", "_wpopen",
    "fputs_unlocked", "fflush_unlocked", "flockfile", "funlockfile", "syslog", "vsyslog", "__syslog_chk", "openlog", "closelog", "warn",
    "warnx", "vwarn", "vwarnx", "__acrt_iob_func", "__iob_func", "system", "_wsystem",
    // POSIX
    "read", "_read", "pread", "pread64", "write", "_write", "pwrite", "open", "open64", "_open", "_wopen", "_sopen", "_wsopen", "openat",
    "openat64", "creat", "creat64", "_creat", "close", "_close", "lseek", "_lseek", "dup", "dup2", "pipe", "fsync", "fdatasync", "sync",
    "ftruncate", "truncate", "unlink", "_unlink", "_wunlink", "rmdir", "mkdir", "chdir", "_chdir", "_wchdir", "fchdir", "getcwd", "chmod",
    "fchmod", "chown", "fchown", "chroot", "access", "_access", "_waccess", "faccessat", "euidaccess", "eaccess", "stat", "lstat", "fstat",
    "stat64", "lstat64", "fstat64", "_stat", "_stat64", "_wstat", "__xstat", "__lxstat", "__fxstat", "__xstat64", "__lxstat64",
    "__fxstat64", "fstatat", "fstatat64", "__fxstatat", "__fxstatat64", "opendir", "fdopendir", "readdir", "readdir64", "closedir",
    "getpid", "getppid", "getuid", "geteuid", "getgid", "getegid", "setuid", "setgid", "seteuid", "setegid", "umask", "isatty", "_isatty",
    "sleep", "usleep", "nanosleep", "alarm", "time", "_time64", "_time32", "gettimeofday", "clock_gettime", "clock", "difftime", "mktime",
    "localtime", "localtime_r", "gmtime", "gmtime_r", "ctime", "ctime_r", "asctime", "strftime", "getenv", "_wgetenv", "secure_getenv",
    "__secure_getenv", "setenv", "unsetenv", "putenv", "_putenv", "_wputenv", "_putenv_s", "_wputenv_s", "clearenv", "sysconf",
    "getopt", "getopt_long", "signal", "sigaction", "sigemptyset", "sigaddset", "sigprocmask", "nice", "sched_yield", "fork", "vfork",
    "waitpid", "wait", "posix_spawn", "posix_spawnp", "sethostname", "setdomainname", "gethostname", "uname", "dlopen", "dlsym", "dlclose",
    "dlerror", "mmap", "munmap", "fcntl", "ioctl", "select", "poll", "setlocale", "textdomain", "bindtextdomain", "gettext", "dgettext",
    "__errno_location", "__error", "_errno", "pthread_mutex_lock", "pthread_mutex_unlock", "pthread_mutex_init", "pthread_mutex_destroy",
    "pthread_self", "realpath", "basename", "dirname", "mkstemp", "mkdtemp", "glob", "globfree", "wordexp", "wordfree",
    // sockets
    "socket", "connect", "bind", "listen", "accept", "recv", "recvfrom", "recvmsg", "send", "sendto", "sendmsg", "shutdown", "setsockopt",
    "getsockopt", "getsockname", "getpeername", "getaddrinfo", "freeaddrinfo", "gai_strerror", "gethostbyname", "gethostbyaddr",
    "inet_addr", "inet_ntoa", "inet_pton", "inet_ntop", "inet_aton", "htons", "htonl", "ntohs", "ntohl", "closesocket", "ioctlsocket",
    "WSAStartup", "WSACleanup", "WSAGetLastError",
    // LDAP
    "ldap_init", "ldap_initA", "ldap_initW", "ldap_open", "ldap_connect", "ldap_bind_s", "ldap_bind_sA", "ldap_bind_sW", "ldap_simple_bind_s",
    "ldap_simple_bind_sA", "ldap_simple_bind_sW", "ldap_unbind", "ldap_unbind_s", "ldap_msgfree", "ldap_first_entry", "ldap_next_entry",
    "ldap_count_entries", "ldap_search", "ldap_search_s", "ldap_search_st", "ldap_search_ext", "ldap_search_ext_s", "ldap_searchA",
    "ldap_searchW", "ldap_search_sA", "ldap_search_sW", "ldap_search_stA", "ldap_search_stW", "ldap_search_extA", "ldap_search_extW",
    "ldap_search_ext_sA", "ldap_search_ext_sW",
    // Win32
    "GetLastError", "SetLastError", "CloseHandle", "CreateFileA", "CreateFileW", "ReadFile", "WriteFile", "ReadConsoleA", "ReadConsoleW",
    "GetStdHandle", "GetEnvironmentVariableA", "GetEnvironmentVariableW", "SetEnvironmentVariableA", "SetEnvironmentVariableW",
    "LoadLibraryA", "LoadLibraryW", "LoadLibraryExA", "LoadLibraryExW", "FreeLibrary", "GetProcAddress", "GetModuleHandleA",
    "GetModuleHandleW", "CreateProcessA", "CreateProcessW", "WaitForSingleObject", "Sleep", "GetProcessHeap", "HeapAlloc", "HeapReAlloc",
    "HeapFree", "LocalAlloc", "LocalFree", "GlobalAlloc", "GlobalFree", "SetComputerNameA", "SetComputerNameW", "SetComputerNameExA",
    "SetComputerNameExW", "DeleteFileA", "DeleteFileW", "GetFileAttributesA", "GetFileAttributesW", "PathFileExistsA", "PathFileExistsW",
    "MultiByteToWideChar", "WideCharToMultiByte", "RegOpenKeyExA", "RegOpenKeyExW", "RegQueryValueExA", "RegQueryValueExW", "RegCloseKey",
    "InitializeCriticalSection", "DeleteCriticalSection", "EnterCriticalSection", "LeaveCriticalSection", "ShellExecuteA", "ShellExecuteW",
    "WinExec", "_spawnl", "_spawnlp", "_spawnle", "_spawnlpe", "_spawnv", "_spawnvp", "_spawnve", "_spawnvpe", "_wspawnl", "_wspawnlp",
    "_wspawnle", "_wspawnlpe", "_wspawnv", "_wspawnvp", "_wspawnve", "_wspawnvpe", "spawnl", "spawnlp", "spawnv", "spawnvp",
    // C++ runtime
    "_Znwm", "_Znam", "_Znwj", "_Znaj", "_Znwy", "_Znay", "_ZnwmRKSt9nothrow_t", "_ZnamRKSt9nothrow_t", "_ZdlPv", "_ZdaPv", "_ZdlPvm",
    "_ZdaPvm", "_ZdlPvy", "_ZdaPvy", "_ZdlPvj", "_ZdaPvj", "__cxa_allocate_exception", "__cxa_free_exception", "__cxa_begin_catch",
    "__cxa_end_catch", "__cxa_atexit", "atexit", "__cxa_guard_acquire", "__cxa_guard_release", "__cxa_guard_abort", "__dynamic_cast",
    "_ZNSt8ios_base4InitC1Ev", "_ZNSt8ios_base4InitD1Ev", "_ZSt18_Rb_tree_incrementPSt18_Rb_tree_node_base",
    "_ZSt18_Rb_tree_incrementPKSt18_Rb_tree_node_base", "_ZSt18_Rb_tree_decrementPSt18_Rb_tree_node_base",
    "_ZSt18_Rb_tree_decrementPKSt18_Rb_tree_node_base", "_ZSt29_Rb_tree_insert_and_rebalancebPSt18_Rb_tree_node_baseS0_RS_",
    "_ZNSt8__detail15_List_node_base7_M_hookEPS0_", "_ZNSt8__detail15_List_node_base9_M_unhookEv",
  };
  return s.count(n) != 0;
}

// Library functions that do not write to memory of the program through their
// arguments (they may read strings) and do not retain or expose pointers.
inline bool pureName(const std::string &n) {
  static const std::set<std::string> s = {
    "strlen", "wcslen", "strnlen", "wcsnlen", "strcmp", "strncmp", "strcasecmp", "strncasecmp", "wcscmp", "wcsncmp",
    "_stricmp", "_strnicmp", "_wcsicmp", "_wcsnicmp", "stricmp", "strnicmp", "memcmp", "wmemcmp", "bcmp", "strcoll",
    "strspn", "strcspn", "wcsspn", "wcscspn", "atoi", "atol", "atoll", "atof", "_wtoi", "_wtol", "_atoi64",
    "isalnum", "isalpha", "isdigit", "isxdigit", "isspace", "isupper", "islower", "ispunct", "isprint", "isgraph",
    "iscntrl", "isblank", "isascii", "iswalnum", "iswalpha", "iswdigit", "iswspace", "iswxdigit", "iswupper",
    "iswlower", "iswpunct", "iswprint", "__ctype_b_loc", "__ctype_tolower_loc", "__ctype_toupper_loc",
    "puts", "fputs", "fputc", "putc", "putchar", "fputws", "putwchar", "putwc", "fputwc", "_putws", "fwrite", "write",
    "_write", "send", "sendto", "fflush", "fclose", "pclose", "_pclose", "close", "closesocket", "_close", "shutdown",
    "socket", "connect", "bind", "listen", "htons", "htonl", "ntohs", "ntohl", "inet_addr", "WSACleanup",
    "WSAGetLastError", "srand", "rand", "random", "srandom", "free", "_ZdlPv", "_ZdaPv", "_ZdlPvm", "_ZdaPvm",
    "_ZdlPvy", "_ZdaPvy", "_ZdlPvj", "_ZdaPvj", "fileno", "_fileno", "feof", "ferror", "clearerr", "rewind", "fseek",
    "ftell", "fseeko", "ftello", "perror", "abs", "labs", "llabs", "getpid", "getppid", "getuid", "geteuid",
    "getgid", "getegid", "sleep", "usleep", "Sleep", "CloseHandle", "FreeLibrary", "GetLastError", "SetLastError",
    "ldap_initA", "ldap_initW", "ldap_init", "ldap_connect", "ldap_unbind", "ldap_msgfree", "ldap_unbind_s",
    "__acrt_iob_func", "__iob_func", "__errno_location", "_errno", "__error", "strerror", "GetProcessHeap",
    "HeapFree", "LocalFree", "GlobalFree", "isatty", "_isatty", "umask", "alarm", "signal", "raise", "kill",
    "__cxa_begin_catch", "__cxa_end_catch", "__cxa_atexit", "atexit", "__cxa_guard_acquire", "__cxa_guard_release",
    "__cxa_guard_abort", "__cxa_free_exception", "__gxx_personality_v0", "__gxx_personality_seh0",
    "_ZNSt8ios_base4InitC1Ev", "_ZNSt8ios_base4InitD1Ev", "llvm.va_end", "llvm.stackrestore", "llvm.donothing",
    "llvm.assume", "llvm.prefetch", "fsync", "fdatasync", "sync", "dup", "dup2", "pthread_mutex_lock",
    "pthread_mutex_unlock", "pthread_self", "sched_yield", "getc", "fgetc", "getchar", "ungetc", "access", "_access",
    "lseek", "_lseek", "ftruncate", "fchmod", "fchown", "setuid", "setgid", "seteuid", "setegid", "chroot", "nice",
    "_Unwind_GetIP", "fputs_unlocked", "fflush_unlocked", "setlocale", "textdomain", "bindtextdomain",
    "RegCloseKey", "DeleteCriticalSection", "EnterCriticalSection", "LeaveCriticalSection",
  };
  return s.count(n) != 0;
}
// Stream classes of the C++ library: constructors, destructors, close, is_open,
// insertion operators do not write to objects of the program other than the stream.
inline bool cxxStreamBenign(const std::string &n) {
  static const char *pre[] = {"_ZNSt14basic_ifstreamI", "_ZNSt14basic_ofstreamI", "_ZNSt13basic_fstreamI",
                              "_ZNSt13basic_filebufI", "_ZNKSt14basic_ifstreamI", "_ZNKSt14basic_ofstreamI",
                              "_ZNKSt13basic_fstreamI", "_ZNSt9basic_iosI", "_ZNKSt9basic_iosI", "_ZNSolsE", "_ZNSo3putEc",
                              "_ZNSo5flushEv", "_ZStlsISt11char_traitsIcEERSt13basic_ostreamIcT_ES5_",
                              "_ZSt4endlIcSt11char_traitsIcEERSt13basic_ostreamIT_T0_ES6_", "_ZNSt8ios_base"};
  for (const char *p : pre) if (n.compare(0, strlen(p), p) == 0) return true;
  return false;
}

inline std::string lowerAscii(std::string s) {
  for (char &c : s) if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
  return s;
}
inline std::string baseName(const std::string &p) {
  size_t i = p.find_last_of("/\\");
  return i == std::string::npos ? p : p.substr(i + 1);
}
// Command interpreters whose "-c" / "/c" argument is parsed as a command line.
inline bool shellProgram(const std::string &path) {
  static const std::set<std::string> s = {"sh", "bash", "dash", "ksh", "zsh", "csh", "tcsh", "ash", "busybox",
                                          "cmd.exe", "cmd", "command.com", "powershell.exe", "powershell", "pwsh"};
  return s.count(lowerAscii(baseName(path))) != 0;
}
// POSIX-style shells: only the one argument after -c is the command string.
inline bool posixShellProgram(const std::string &path) {
  static const std::set<std::string> s = {"sh", "bash", "dash", "ksh", "zsh", "csh", "tcsh", "ash", "busybox"};
  return s.count(lowerAscii(baseName(path))) != 0;
}
inline bool shellCommandFlag(const std::string &a) {
  std::string l = lowerAscii(a);
  return l == "-c" || l == "/c" || l == "/k" || l == "-command";
}
// Environment variables that the loader / command interpreters use as search paths.
inline bool searchPathVariable(const std::string &name, bool caseInsensitive) {
  static const std::set<std::string> s = {"PATH", "LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "LIBPATH", "SHLIB_PATH",
                                          "DYLD_LIBRARY_PATH", "DYLD_INSERT_LIBRARIES", "PYTHONPATH", "PERL5LIB", "PERLLIB",
                                          "RUBYLIB", "CLASSPATH", "NODE_PATH", "GCONV_PATH", "PATHEXT"};
  if (s.count(name)) return true;
  if (!caseInsensitive) return false;
  std::string u = name;
  for (char &c : u) if (c >= 'a' && c <= 'z') c = (char)(c - 'a' + 'A');
  return s.count(u) != 0;
}
// Environment variables whose documented meaning is "a directory / file chosen by the user or the
// system" (POSIX base definitions, XDG base directory specification, Windows): using their value in a
// path is the purpose they are defined for.
inline bool directoryVariable(const std::string &name) {
  static const std::set<std::string> s = {"HOME", "TMPDIR", "TMP", "TEMP", "PWD", "OLDPWD", "XDG_CONFIG_HOME", "XDG_DATA_HOME",
                                          "XDG_CACHE_HOME", "XDG_STATE_HOME", "XDG_RUNTIME_DIR", "XDG_CONFIG_DIRS", "XDG_DATA_DIRS",
                                          "USERPROFILE", "APPDATA", "LOCALAPPDATA", "HOMEPATH", "HOMEDRIVE", "SystemRoot", "windir",
                                          "ProgramFiles", "ProgramData", "ALLUSERSPROFILE", "MAIL"};
  return s.count(name) != 0;
}
// Environment variables defined to name the program the user wants to be run.
inline bool programVariable(const std::string &name) {
  static const std::set<std::string> s = {"SHELL", "EDITOR", "VISUAL", "PAGER", "BROWSER", "COMSPEC", "ComSpec"};
  return s.count(name) != 0;
}
// Windows KnownDLLs: always mapped from the system directory, never searched.
inline bool knownDll(const std::string &name) {
  static const std::set<std::string> s = {"advapi32", "clbcatq", "combase", "comdlg32", "coml2", "difxapi", "gdi32",
                                          "gdiplus", "imagehlp", "imm32", "kernel32", "kernelbase", "msctf", "msvcrt",
                                          "normaliz", "nsi", "ntdll", "ole32", "oleaut32", "psapi", "rpcrt4", "sechost",
                                          "setupapi", "shcore", "shell32", "shlwapi", "user32", "wldap32", "ws2_32"};
  std::string l = lowerAscii(name);
  if (l.size() > 4 && l.compare(l.size() - 4, 4, ".dll") == 0) l.resize(l.size() - 4);
  return s.count(l) != 0;
}
// Windows API-set contract names are resolved by the loader's ApiSet schema, not by the search order.
inline bool apiSetName(const std::string &name) {
  std::string l = lowerAscii(name);
  return l.compare(0, 11, "api-ms-win-") == 0 || l.compare(0, 7, "ext-ms-") == 0;
}
// Words that a POSIX shell / cmd.exe executes itself (no search for a program file).
inline bool shellBuiltin(const std::string &w, bool windows) {
  static const std::set<std::string> sh = {".", ":", "[", "[[", "alias", "bg", "break", "builtin", "caller", "case", "cd", "command",
    "continue", "declare", "dirs", "disown", "do", "done", "echo", "elif", "else", "enable", "esac", "eval", "exec", "exit",
    "export", "false", "fc", "fg", "fi", "for", "function", "getopts", "hash", "help", "history", "if", "jobs", "kill", "let",
    "local", "logout", "popd", "printf", "pushd", "pwd", "read", "readonly", "return", "select", "set", "shift", "shopt",
    "source", "suspend", "test", "then", "time", "times", "trap", "true", "type", "typeset", "ulimit", "umask", "unalias",
    "unset", "until", "wait", "while", "{", "}", "!"};
  static const std::set<std::string> cmd = {"assoc", "break", "call", "cd", "chdir", "cls", "color", "copy", "date", "del", "dir",
    "echo", "endlocal", "erase", "exit", "for", "ftype", "goto", "if", "md", "mkdir", "mklink", "move", "path", "pause", "popd",
    "prompt", "pushd", "rd", "rem", "ren", "rename", "rmdir", "set", "setlocal", "shift", "start", "time", "title", "type",
    "ver", "verify", "vol"};
  return windows ? cmd.count(lowerAscii(w)) != 0 : sh.count(w) != 0;
}

}  // namespace inj
#endif
