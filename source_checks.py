"""Build-free, syntax-level review signals. Does not claim proven flows or defects."""
from collections import defaultdict
from engine import FORMAT_ABI
import tree_sitter_c
import tree_sitter_cpp
from tree_sitter import Language, Parser, Query, QueryCursor


LANG = {"c": Language(tree_sitter_c.language()), "cpp": Language(tree_sitter_cpp.language())}
CALLS = {k: Query(v, "(call_expression) @call") for k,v in LANG.items()}
SIZE_ARGS = {"malloc": (0,), "realloc": (1,), "calloc": (0,1), "reallocarray": (1,2),
             "memcpy": (2,), "memmove": (2,), "memset": (2,)}
for _name in ("g_malloc","g_malloc0","g_try_malloc","g_try_malloc0"):
    SIZE_ARGS[_name]=(0,)
for _name in ("g_realloc","g_try_realloc"):
    SIZE_ARGS[_name]=(1,)
for _name in ("g_malloc_n","g_malloc0_n","g_try_malloc_n","g_try_malloc0_n"):
    SIZE_ARGS[_name]=(0,1)
for _name in ("g_realloc_n","g_try_realloc_n"):
    SIZE_ARGS[_name]=(1,2)
FORMAT_ARG = {name:sig[0] for name,sig in FORMAT_ABI.items()}


def field(n, key):
    return n.child_by_field_name(key)


def unwrap(n):
    while n is not None:
        if n.type == "parenthesized_expression" and n.named_child_count == 1:
            n=n.named_children[0]
        elif n.type=="cast_expression":
            n=field(n,"value")
        else: break
    return n


def variable(n):
    n=unwrap(n)
    if n is None: return False
    if n.type in ("identifier","field_expression","subscript_expression"): return True
    if n.type=="binary_expression": return variable(field(n,"left")) or variable(field(n,"right"))
    return False


def size_math(n):
    n=unwrap(n)
    if n is None or n.type!="binary_expression": return False
    op=field(n,"operator")
    return ((op is not None and op.text in (b"+",b"-",b"*",b"<<") and variable(n))
            or size_math(field(n,"left")) or size_math(field(n,"right")))


def prior_value(call, ident):
    # Only a local straight-line assignment or declaration in this block.
    # An intervening statement (including a call or branch) is a barrier.
    stmt=call
    while stmt.parent and stmt.parent.type!="compound_statement":
        if stmt.parent.type in ("if_statement","for_statement","while_statement",
                                "conditional_expression","lambda_expression"): return None
        stmt=stmt.parent
    if not stmt.parent: return None
    prev=stmt.prev_named_sibling
    while prev and prev.type=="comment": prev=prev.prev_named_sibling
    if not prev or prev.has_error: return None
    if prev.type=="expression_statement" and prev.named_child_count==1:
        a=prev.named_children[0]
        if a.type=="assignment_expression" and field(a,"operator").text==b"=":
            left=field(a,"left")
            if left.type=="identifier" and left.text==ident: return field(a,"right")
    if prev.type=="declaration":
        decs=prev.children_by_field_name("declarator")
        if len(decs)==1 and decs[0].type=="init_declarator":
            left=field(decs[0],"declarator")
            if left.type=="identifier" and left.text==ident: return field(decs[0],"value")
    return None


def scalar_assignment(stmt):
    """A simple local statement; no indirect stores, calls or composite declarations."""
    if stmt.has_error: return None
    if stmt.type=="declaration":
        ds=stmt.children_by_field_name("declarator")
        typ=field(stmt,"type")
        if not typ or typ.type not in ("primitive_type","sized_type_specifier") or len(ds)!=1:
            return None
        d=ds[0]
        if d.type!="init_declarator": return None
        lhs,rhs=field(d,"declarator"),field(d,"value")
    elif stmt.type=="expression_statement" and stmt.named_child_count==1:
        a=stmt.named_children[0]
        if a.type!="assignment_expression" or field(a,"operator").text!=b"=": return None
        lhs,rhs=field(a,"left"),field(a,"right")
    else: return None
    if not lhs or lhs.type!="identifier" or not rhs: return None
    allowed={"identifier","number_literal","parenthesized_expression","binary_expression",
             "sizeof_expression","primitive_type","type_descriptor","sized_type_specifier"}
    todo=[rhs]
    while todo:
        node=todo.pop()
        if node.type not in allowed: return None
        todo.extend(node.named_children)
    return lhs.text,rhs


def earlier_size(call,ident,limit=8):
    # This is lexical provenance in C, not alias analysis. Do not cross
    # control flow, side-effecting statements or a same-name redefinition.
    stmt=call
    while stmt.parent and stmt.parent.type!="compound_statement":
        if stmt.parent.type not in ("init_declarator","declaration","assignment_expression",
                                     "expression_statement","return_statement","cast_expression",
                                     "parenthesized_expression"): return False
        stmt=stmt.parent
    prev=stmt.prev_named_sibling if stmt.parent else None
    while prev and limit>0:
        if prev.type!="comment":
            pair=scalar_assignment(prev)
            if not pair: break
            name,rhs=pair
            if name==ident:
                if size_math(rhs): return True
                rhs=unwrap(rhs)
                if not rhs or rhs.type!="identifier": break
                ident=rhs.text
            limit-=1
        prev=prev.prev_named_sibling
    return False


def signals(tree,lang):
    found=defaultdict(set)
    for call in QueryCursor(CALLS[lang]).captures(tree.root_node).get("call",[]):
        fn=field(call,"function")
        if call.has_error or fn.type!="identifier": continue
        name=fn.text.decode("ascii",errors="replace")
        args=[n for n in field(call,"arguments").named_children if n.type!="comment"]
        line=fn.start_point.row+1
        for i in SIZE_ARGS.get(name,()):
            if i>=len(args): continue
            n=unwrap(args[i])
            if size_math(n):
                found[line].add((name,"size_arithmetic"))
            elif n is not None and n.type=="identifier" and size_math(prior_value(call,n.text)):
                found[line].add((name,"assigned_size_arithmetic"))
            elif lang=="c" and n is not None and n.type=="identifier" and earlier_size(call,n.text):
                found[line].add((name,"local_size_arithmetic"))
        if name in FORMAT_ARG and len(args)>FORMAT_ARG[name]:
            n=unwrap(args[FORMAT_ARG[name]])
            if n is not None and n.type in ("identifier","field_expression","subscript_expression"):
                prev=unwrap(prior_value(call,n.text)) if n.type=="identifier" else None
                if prev is None or prev.type not in ("string_literal","concatenated_string"):
                    found[line].add((name,"nonliteral_format"))
    return {line:sorted(items) for line,items in sorted(found.items())}

def bare_name(n):
    return n.text.decode("utf-8",errors="replace") if n is not None and n.type=="identifier" else None


def format_forms(tree,lang):
    """Lexical call forms, not a determination of external linkage or taint."""
    forms=defaultdict(set)
    for call in QueryCursor(CALLS[lang]).captures(tree.root_node).get("call",[]):
        fn=field(call,"function")
        if call.has_error or fn is None: continue
        name=bare_name(fn)
        pos=FORMAT_ARG.get(name)
        args=[n for n in field(call,"arguments").named_children if n.type!="comment"]
        if pos is None:
            form="other_direct_call" if name else "other_call_expression"
        elif pos>=len(args):
            form="argument_absent"
        else:
            arg=unwrap(args[pos])
            form=("literal" if arg is not None and arg.type in ("string_literal","concatenated_string") else "expression")
        forms[fn.start_point.row+1].add(form)
    return {line:sorted(v) for line,v in forms.items()}


def written_name(stmt):
    if stmt.type=="declaration":
        ds=stmt.children_by_field_name("declarator")
        if len(ds)==1 and ds[0].type=="init_declarator":
            return bare_name(field(ds[0],"declarator"))
    if stmt.type=="expression_statement" and stmt.named_child_count==1:
        n=stmt.named_children[0]
        if n.type=="assignment_expression" and field(n,"operator").text==b"=":
            return bare_name(field(n,"left"))
    return None


def argument_names(n):
    # A lexical observation, not alias, type, preprocessor or call semantics.
    name=bare_name(n)
    if name is not None: return {name}
    if n.type=="parenthesized_expression" and n.named_child_count==1:
        return argument_names(n.named_children[0])
    if n.type=="binary_expression" and field(n,"operator").text in (b"*",b"+",b"-",b"/",b"%"):
        return argument_names(field(n,"left")) | argument_names(field(n,"right"))
    return set()


def line_context(node,line):
    stmt=None
    func=node
    while func and func.type not in ("function_definition","comment","ERROR"):
        if stmt is None and func.parent and func.parent.type=="compound_statement": stmt=func
        func=func.parent
    if not func or func.type!="function_definition": return None
    result={"function_offset":func.start_byte}
    if not stmt: return result
    # Require the selected statement to be unique on its line. Including its
    # byte offset lets a separately inspected sink refer back to it unambiguously.
    def sibling(n,side):
        other=getattr(n,side)
        while other and other.type=="comment": other=getattr(other,side)
        return other
    prev=sibling(stmt,"prev_named_sibling")
    after=sibling(stmt,"next_named_sibling")
    if (stmt.has_error or stmt.start_point.row!=line-1 or
            (prev and prev.end_point.row>=line-1) or (after and after.start_point.row==line-1)): return result
    result.update(block_offset=stmt.parent.start_byte,statement_offset=stmt.start_byte,
                  preceding_offset=prev.start_byte if prev else None,written=written_name(stmt))
    if stmt.type in ("expression_statement","return_statement") and stmt.named_child_count==1:
        call=stmt.named_children[0]
        if call.type=="call_expression" and bare_name(field(call,"function")):
            args=field(call,"arguments").named_children
            result["arguments"]=sorted(set().union(*(argument_names(a) for a in args)))
    return result


def pair_context(src, dst, same_file):
    if src is None or dst is None: return "location_not_mapped_to_function"
    if not same_file or src["function_offset"]!=dst["function_offset"]: return "different_functions"
    if (src.get("written") and src.get("block_offset")==dst.get("block_offset") and
            src.get("statement_offset")==dst.get("preceding_offset") and
            src["written"] in dst.get("arguments",())): return "adjacent_definition_and_argument"
    return "same_function"


def inspect_file(path,lines):
    lang="cpp" if path.suffix in (".cc",".cpp",".cxx",".hpp",".C") else "c"
    data=path.read_bytes()
    tree=Parser(LANG[lang]).parse(data)
    found=signals(tree,lang)
    contents=data.split(b"\n")
    mapped,contexts={},{}
    for line in lines:
        if not 1<=line<=len(contents): mapped[line]="outside_file"; continue
        raw=contents[line-1]
        if not raw.strip(): mapped[line]="blank"; continue
        col=len(raw)-len(raw.lstrip())
        node=tree.root_node.descendant_for_point_range((line-1,col),(line-1,col))
        contexts[line]=line_context(node,line)
        while node and node.type not in ("ERROR","comment","function_definition"):
            node=node.parent
        mapped[line]=node.type if node else "outside_function"
    forms=format_forms(tree,lang)
    return dict(language=lang,parse_has_errors=tree.root_node.has_error,locations=mapped,signals=found,contexts=contexts,
                format_call_forms={line:forms.get(line,[]) for line in lines})
