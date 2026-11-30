# ════════════════════════════════════════════════════════════════════════════
#  PARAMETRIC CORE · shared by PropositionalLogic and FirstOrderLogic
# ════════════════════════════════════════════════════════════════════════════
#
# Included (with `include`) inside both library modules, so each library gets its own copy of these
# definitions. It holds everything that does not depend on the logic:
#
#   · the tokenizer and the parser state (`_PTok`, `_PParser`),
#   · the syntax tree node (`_PNode`) and the parsing of big operators `⋀(F for …)`,
#   · expressions: numbers, names, tuples, lists, dictionaries, ranges, arithmetic, comparisons, `and`,
#     `or`, `not`, indexing and a few functions,
#   · parameters (`parse_params`), values and their evaluation, generators with limits.
#
# Each library writes its own grammar of formulas on top of this (parser.jl) and its own expansion of
# the tree into formulas (parametric.jl). It must define `_plimit(limit::Symbol, value)`, called when a
# limit (`:max_size`, `:max_steps`, `:max_time`) is reached; it must throw.
#
# Grammar of the shared part:
#
#   big       := Op "(" formula generator ")" | Op "(" [formula ("," formula)*] ")"
#   Op        := "⋀" | "all" | "⋁" | "any" | "exactly_one" | "at_most_one"
#   generator := ("for" iterator ("," iterator)* ("if" expr)?)+
#   iterator  := Name ("in" | "∈" | "=") expr
#   expr      := or ;  or := and (("or" | "||" | "|") and)* ;  and := not (("and" | "&&" | "&") not)*
#   not       := ("not" | "!" | "¬") not | cmp ;  cmp := range (("=="|"!="|"<"|"<="|">"|">="|"in"|"∉") range)*
#   range     := arith (":" arith (":" arith)?)? ;  arith := term (("+"|"-") term)* ;  term := unary (("*"|"÷"|"%") unary)*
#   unary     := "-" unary | postfix ;  postfix := primary ("[" expr "]")*
#   primary   := Int | true | false | Name | Name "(" args ")" | "(" expr ("," expr)* ")" | "[" … "]" | "{" k ":" v, … "}"

# ── Tokens ──────────────────────────────────────────────────────────────────

# Longest tokens first where one is a prefix of another.
const _P_TOKENS = [
    "<->" => :iff, "<=>" => :iff, "↔" => :iff, "~" => :iff,
    "->" => :imp, "=>" => :imp, "→" => :imp,
    ">=" => :ge, "≥" => :ge, ">" => :imp,                     # `>` is → in formulas and "greater" in expressions
    "<=" => :le, "≤" => :le, "<" => :lt,
    "==" => :eq, "!=" => :ne, "≠" => :ne, "=" => :assign,
    "||" => :or, "∨" => :or, "|" => :or,
    "&&" => :and, "∧" => :and, "&" => :and,
    "¬" => :not, "!" => :not, "-" => :minus,                  # `-` is ¬ in formulas and minus in expressions
    "⊤" => :top, "⊥" => :bottom,
    "⋀" => :bigand, "⋁" => :bigor, "∈" => :in, "∉" => :notin,
    "∀" => :forall, "∃" => :exists,
    "+" => :plus, "*" => :times, "÷" => :div, "%" => :mod,
    "(" => :lpar, ")" => :rpar, "[" => :lbrack, "]" => :rbrack, "{" => :lbrace, "}" => :rbrace,
    "," => :comma, ":" => :colon, ";" => :semi, "." => :dot,
]

struct _PTok
    kind::Symbol          # see _P_TOKENS, plus :name, :int and :end
    text::String
    pos::Int              # character position (for error messages)
end

_is_name_char(c) = isletter(c) || isdigit(c) || c in ('_', '\'')

# `quantifiers = true` (first-order logic) reads the words `forall` and `exists` as ∀ and ∃.
function _ptokenize(s::AbstractString; quantifiers::Bool = false)
    toks, chars, i = _PTok[], collect(s), 1
    while i <= length(chars)
        c = chars[i]
        if isspace(c)
            i += 1
        elseif c == '#'                                        # comment
            while i <= length(chars) && chars[i] != '\n'
                i += 1
            end
        elseif _is_name_char(c)
            j = i
            while j <= length(chars) && _is_name_char(chars[j])
                j += 1
            end
            w = String(chars[i:j-1])
            kind = w == "true" ? :top : w == "false" ? :bottom : all(isdigit, w) ? :int :
                   quantifiers && w == "forall" ? :forall : quantifiers && w == "exists" ? :exists : :name
            push!(toks, _PTok(kind, w, i)); i = j
        else
            rest = String(chars[i:min(end, i + 3)])
            k = findfirst(p -> startswith(rest, p.first), _P_TOKENS)
            k === nothing && throw(ArgumentError("parse_formula: unexpected character '$c' at position $i"))
            push!(toks, _PTok(_P_TOKENS[k].second, _P_TOKENS[k].first, i))
            i += length(_P_TOKENS[k].first)
        end
    end
    push!(toks, _PTok(:end, "end of input", length(chars) + 1))
    return toks
end

# Node of the syntax tree. Formula kinds are chosen by each library (:var / :pred, :not, :and, :or, :imp,
# :iff, :top, :bottom, :quant, and :big = operator, body or list of formulas, clauses or nothing).
# Expression kinds: :int, :bool, :name, :tuple, :list, :dict, :range, :arith, :neg, :call, :index,
# :cmp, :land, :lor, :lnot.
struct _PNode
    kind::Symbol
    args::Vector{Any}
    pos::Int
end

mutable struct _PParser
    toks::Vector{_PTok}
    i::Int
end

_peek(p::_PParser, k = 0) = p.toks[min(p.i + k, end)]
_next!(p::_PParser) = (t = p.toks[p.i]; p.i += 1; t)
_pfail(t::_PTok, what) = throw(ArgumentError("parse_formula: expected $what but found '$(t.text)' at position $(t.pos)"))
function _pexpect!(p::_PParser, kind, what)
    t = _next!(p)
    t.kind === kind || _pfail(t, what)
    return t
end
_is_word(t::_PTok, w) = t.kind === :name && t.text == w

# ── Big operators ───────────────────────────────────────────────────────────

const _BIG_OPS = Dict("⋀" => :and, "all" => :and, "⋁" => :or, "any" => :or,
                      "exactly_one" => :one, "at_most_one" => :atmost)

# Is the token `t` (already read) the start of a big operator?
_is_big(p::_PParser, t::_PTok) = t.kind in (:bigand, :bigor) ||
                                 (t.kind === :name && haskey(_BIG_OPS, t.text) && _peek(p).kind === :lpar)

# ⋀(body for … if …) or ⋀(f1, f2, …); `formula(p)` reads one formula of the library.
function _pbig(p::_PParser, t::_PTok, formula)
    op = _BIG_OPS[t.text]
    _pexpect!(p, :lpar, "'(' after $(t.text)")
    if _peek(p).kind === :rpar
        _next!(p)
        return _PNode(:big, Any[op, _PNode[], nothing], t.pos)
    end
    first = formula(p)
    if _is_word(_peek(p), "for")
        clauses = _pe_clauses(p)
        _pexpect!(p, :rpar, "')' to close $(t.text)(…)")
        return _PNode(:big, Any[op, first, clauses], t.pos)
    end
    items = _PNode[first]
    while _peek(p).kind === :comma
        _next!(p); push!(items, formula(p))
    end
    _pexpect!(p, :rpar, "',', 'for' or ')' in $(t.text)(…)")
    return _PNode(:big, Any[op, items, nothing], t.pos)
end

# Clauses of a generator: (:for, name, collection, pos) and (:if, condition, pos)
function _pe_clauses(p)
    clauses = Tuple[]
    while _is_word(_peek(p), "for")
        _next!(p)
        while true
            v = _pexpect!(p, :name, "the name of an index")
            sep = _next!(p)
            (_is_word(sep, "in") || sep.kind in (:in, :assign)) || _pfail(sep, "'in' after $(v.text)")
            push!(clauses, (:for, v.text, _pe_expr(p), v.pos))
            _peek(p).kind === :comma || break
            _next!(p)
        end
        if _is_word(_peek(p), "if")
            t = _next!(p)
            push!(clauses, (:if, _pe_expr(p), t.pos))
        end
    end
    return clauses
end

# ── Expressions (indices, conditions, parameters) ───────────────────────────

_pe_expr(p) = _pe_or(p)

function _pe_or(p)
    e = _pe_and(p)
    while _peek(p).kind === :or || _is_word(_peek(p), "or")
        t = _next!(p); e = _PNode(:lor, Any[e, _pe_and(p)], t.pos)
    end
    return e
end

function _pe_and(p)
    e = _pe_not(p)
    while _peek(p).kind === :and || _is_word(_peek(p), "and")
        t = _next!(p); e = _PNode(:land, Any[e, _pe_not(p)], t.pos)
    end
    return e
end

function _pe_not(p)
    t = _peek(p)
    if t.kind === :not || _is_word(t, "not")
        _next!(p)
        return _PNode(:lnot, Any[_pe_not(p)], t.pos)
    end
    return _pe_cmp(p)
end

const _CMP_OPS = Dict(:eq => :(==), :ne => :!=, :lt => :<, :le => :<=, :ge => :>=, :in => :in, :notin => :∉)

function _cmp_op(t::_PTok)
    t.kind === :imp && t.text == ">" && return :>
    _is_word(t, "in") && return :in
    return Base.get(_CMP_OPS, t.kind, nothing)
end

function _pe_cmp(p)
    e = _pe_range(p)
    op = _cmp_op(_peek(p))
    op === nothing && return e
    ops, operands, pos = Symbol[], Any[e], _peek(p).pos
    while (op = _cmp_op(_peek(p))) !== nothing                 # chained: a < b <= c
        _next!(p); push!(ops, op); push!(operands, _pe_range(p))
    end
    return _PNode(:cmp, Any[ops, operands], pos)
end

function _pe_range(p)
    a = _pe_arith(p)
    _peek(p).kind === :colon || return a
    t = _next!(p)
    b = _pe_arith(p)
    _peek(p).kind === :colon || return _PNode(:range, Any[a, nothing, b], t.pos)
    _next!(p)
    return _PNode(:range, Any[a, b, _pe_arith(p)], t.pos)       # a:step:b
end

function _pe_arith(p)
    e = _pe_term(p)
    while _peek(p).kind in (:plus, :minus)
        t = _next!(p); e = _PNode(:arith, Any[t.kind === :plus ? :+ : :-, e, _pe_term(p)], t.pos)
    end
    return e
end

function _pe_term(p)
    e = _pe_unary(p)
    while _peek(p).kind in (:times, :div, :mod)
        t = _next!(p)
        op = t.kind === :times ? :* : t.kind === :div ? :÷ : :%
        e = _PNode(:arith, Any[op, e, _pe_unary(p)], t.pos)
    end
    return e
end

function _pe_unary(p)
    _peek(p).kind === :minus || return _pe_postfix(p)
    t = _next!(p)
    return _PNode(:neg, Any[_pe_unary(p)], t.pos)
end

function _pe_postfix(p)
    e = _pe_primary(p)
    while _peek(p).kind === :lbrack                              # d[k]
        t = _next!(p)
        k = _pe_expr(p)
        _pexpect!(p, :rbrack, "']'")
        e = _PNode(:index, Any[e, k], t.pos)
    end
    return e
end

function _pe_list(p, close, what)                                # elements up to `close`
    elts = _PNode[]
    _peek(p).kind === close && (_next!(p); return elts)
    while true
        push!(elts, _pe_expr(p))
        t = _next!(p)
        t.kind === close && return elts
        t.kind === :comma || _pfail(t, what)
    end
end

function _pe_primary(p)
    t = _next!(p)
    t.kind === :int && return _PNode(:int, Any[parse(Int, t.text), t.text], t.pos)
    t.kind === :top && return _PNode(:bool, Any[true], t.pos)
    t.kind === :bottom && return _PNode(:bool, Any[false], t.pos)
    if t.kind === :name
        t.text in ("for", "if", "in", "and", "or", "not") && _pfail(t, "a value")
        if _peek(p).kind === :lpar                               # function call
            _next!(p)
            return _PNode(:call, Any[t.text, _pe_list(p, :rpar, "',' or ')'")], t.pos)
        end
        return _PNode(:name, Any[t.text], t.pos)
    end
    if t.kind === :lpar                                          # (e) or a tuple (a, b)
        elts = _pe_list(p, :rpar, "',' or ')'")
        length(elts) == 1 && return elts[1]
        return _PNode(:tuple, Any[elts], t.pos)
    end
    t.kind === :lbrack && return _PNode(:list, Any[_pe_list(p, :rbrack, "',' or ']'")], t.pos)
    if t.kind === :lbrace                                        # {key: value, …}
        pairs = Tuple{_PNode,_PNode}[]
        if _peek(p).kind === :rbrace
            _next!(p)
        else
            while true
                k = _pe_arith(p)
                _pexpect!(p, :colon, "':' after a key")
                push!(pairs, (k, _pe_expr(p)))
                s = _next!(p)
                s.kind === :rbrace && break
                s.kind === :comma || _pfail(s, "',' or '}'")
            end
        end
        return _PNode(:dict, Any[pairs], t.pos)
    end
    _pfail(t, "a value")
end

# Names that appear in an expression (to decide how a first-order term is read).
function _pnames!(out, e::_PNode)
    e.kind === :name && push!(out, e.args[1])
    for a in e.args
        a isa _PNode && _pnames!(out, a)
        a isa AbstractVector && foreach(x -> x isa _PNode && _pnames!(out, x), a)
    end
    if e.kind === :dict
        foreach(pr -> (_pnames!(out, pr[1]); _pnames!(out, pr[2])), e.args[1])
    end
    return out
end
_pnames(e::_PNode) = _pnames!(Set{String}(), e)

# ── Values ──────────────────────────────────────────────────────────────────
#
# Int, Bool, names (String), tuples, lists (Vector{Any}), ranges and dictionaries (`_PDict`, which keeps
# the order of its keys so that expansions are reproducible).

struct _PDict
    keys::Vector{Any}
    vals::Vector{Any}
end

_peval_fail(pos, msg) = throw(ArgumentError("parse_formula: $msg (position $pos)"))

function _dict_get(d::_PDict, k, pos)
    i = findfirst(x -> isequal(x, k), d.keys)
    i === nothing && _peval_fail(pos, "the dictionary has no key $(_show_value(k))")
    return d.vals[i]
end

_show_value(v::String) = v
_show_value(v::Tuple) = "(" * join(_show_value.(v), ", ") * ")"
_show_value(v::AbstractVector) = "[" * join(_show_value.(v), ", ") * "]"
_show_value(v::AbstractRange) = string(v)
_show_value(v::_PDict) = "{" * join([_show_value(k) * ": " * _show_value(x) for (k, x) in zip(v.keys, v.vals)], ", ") * "}"
_show_value(v) = string(v)

_kind_of(v) = v isa Bool ? "a Boolean" : v isa Integer ? "a number" : v isa String ? "a name" :
              v isa Tuple ? "a tuple" : v isa _PDict ? "a dictionary" : "a list"

# Julia values given as parameters → values of the language.
_pvalue(x::Bool) = x
_pvalue(x::Integer) = Int(x)
_pvalue(x::AbstractString) = String(x)
_pvalue(x::Symbol) = String(x)
_pvalue(x::Enum) = string(x)
_pvalue(x::AbstractRange{<:Integer}) = x
_pvalue(x::Tuple) = map(_pvalue, x)
_pvalue(x::AbstractVector) = Any[_pvalue(v) for v in x]
_pvalue(x::_PDict) = x
function _pvalue(x::AbstractDict)
    ks = collect(keys(x))
    x isa Dict && sort!(ks; by = string)                      # Dict has no order: make it reproducible
    return _PDict(Any[_pvalue(k) for k in ks], Any[_pvalue(x[k]) for k in ks])
end
_pvalue(x) = throw(ArgumentError("parameters: values must be numbers, names, lists, ranges or dictionaries, not $(typeof(x))"))

# ── Evaluation context and limits ───────────────────────────────────────────

mutable struct _PEnv
    params::Dict{String,Any}
    locals::Dict{String,Any}           # names bound by generators
    size::Int                          # connectives built so far
    max_size::Int
    steps::Int                         # iterations of generators
    max_steps::Int
    deadline::Float64
    max_time::Float64
    cardinality::Symbol                # encoding of exactly_one / at_most_one: :pairwise or :sequential
end

# exactly_one / at_most_one: :pairwise (no new symbols, n(n-1)/2 clauses, equivalent) or :sequential
# (Sinz 2005: n-1 auxiliary atoms, about 3n clauses; only equisatisfiable)
_check_encoding(e) = e in (:pairwise, :sequential) ||
    throw(ArgumentError("the encoding of exactly_one / at_most_one must be :pairwise or :sequential"))

# Name of the auxiliary atoms of a sequential encoding: derived from the formulas, so it is the same in
# every run and different for different constraints (aux_<tag>_1, aux_<tag>_2…)
_aux_tag(strs) = string(hash(join(strs, ";")) % UInt64(36)^6; base = 36, pad = 6)

function _penv(params; max_size = typemax(Int), max_steps = typemax(Int), max_time = Inf, cardinality = :pairwise)
    _check_encoding(cardinality)
    ps = params === nothing ? Dict{String,Any}() :
         params isa AbstractString ? parse_params(params) :
         params isa AbstractDict ? Dict{String,Any}(string(k) => _pvalue(v) for (k, v) in params) :
         throw(ArgumentError("parse_formula: `params` must be a dictionary or a text"))
    return _PEnv(ps, Dict{String,Any}(), 0, max_size, 0, max_steps,
                 isfinite(max_time) ? time() + max_time : Inf, max_time, cardinality)
end

function _charge!(env::_PEnv, n)
    env.size += n
    env.size > env.max_size && _plimit(:max_size, env.max_size)
    return nothing
end

function _step!(env::_PEnv)
    env.steps += 1
    env.steps > env.max_steps && _plimit(:max_steps, env.max_steps)
    (env.steps & 1023 == 0 && time() > env.deadline) && _plimit(:max_time, env.max_time)
    return nothing
end

function _lookup(env::_PEnv, name)
    haskey(env.locals, name) && return env.locals[name]
    haskey(env.params, name) && return env.params[name]
    return nothing
end
_is_bound(env::_PEnv, name) = haskey(env.locals, name) || haskey(env.params, name)

# ── Expressions ─────────────────────────────────────────────────────────────

function _num(v, pos, what = "a number")
    v isa Integer && !(v isa Bool) && return v
    _peval_fail(pos, "expected $what but found $(_kind_of(v)) ($(_show_value(v)))" *
                     (v isa String ? "; there is no parameter or index called $v" : ""))
end

_pbool(v, pos) = v isa Bool ? v : _peval_fail(pos, "expected a condition (true or false) but found $(_kind_of(v)) ($(_show_value(v)))")

function _collection(v, pos)
    (v isa AbstractVector || v isa AbstractRange || v isa Tuple) && return v
    v isa _PDict && _peval_fail(pos, "a dictionary cannot be iterated directly: use keys(d) or values(d)")
    _peval_fail(pos, "expected a list or a range but found $(_kind_of(v)) ($(_show_value(v)))" *
                     (v isa String ? "; there is no parameter called $v" : ""))
end

function _peval(e::_PNode, env::_PEnv)
    k, a = e.kind, e.args
    k === :int  && return a[1]
    k === :bool && return a[1]
    if k === :name
        v = _lookup(env, a[1])
        return v === nothing ? String(a[1]) : v               # an unknown name is a value: red, color…
    end
    k === :tuple && return Tuple(_peval(x, env) for x in a[1])
    k === :list  && return Any[_peval(x, env) for x in a[1]]
    k === :dict  && return _PDict(Any[_peval(p[1], env) for p in a[1]], Any[_peval(p[2], env) for p in a[1]])
    if k === :range
        lo = _num(_peval(a[1], env), e.pos)
        hi = _num(_peval(a[3], env), e.pos)
        a[2] === nothing && return lo:hi
        st = _num(_peval(a[2], env), e.pos)
        st == 0 && _peval_fail(e.pos, "the step of a range cannot be 0")
        return lo:st:hi
    end
    k === :neg && return -_num(_peval(a[1], env), e.pos)
    if k === :arith
        x, y = _num(_peval(a[2], env), e.pos), _num(_peval(a[3], env), e.pos)
        a[1] === :+ && return x + y
        a[1] === :- && return x - y
        a[1] === :* && return x * y
        y == 0 && _peval_fail(e.pos, "division by zero")
        return a[1] === :÷ ? div(x, y) : mod(x, y)
    end
    k === :lnot && return !_pbool(_peval(a[1], env), e.pos)
    k === :land && return _pbool(_peval(a[1], env), e.pos) && _pbool(_peval(a[2], env), e.pos)
    k === :lor  && return _pbool(_peval(a[1], env), e.pos) || _pbool(_peval(a[2], env), e.pos)
    if k === :cmp
        vals = [_peval(x, env) for x in a[2]]
        for (i, op) in enumerate(a[1])
            _compare(op, vals[i], vals[i+1], e.pos) || return false
        end
        return true
    end
    if k === :index
        c, key = _peval(a[1], env), _peval(a[2], env)
        c isa _PDict && return _dict_get(c, key, e.pos)
        if c isa AbstractVector || c isa AbstractRange || c isa Tuple
            i = _num(key, e.pos, "a position (1, 2, …)")
            1 <= i <= length(c) || _peval_fail(e.pos, "position $i is out of range 1:$(length(c))")
            return c[i]
        end
        _peval_fail(e.pos, "$(_show_value(c)) cannot be indexed: it is $(_kind_of(c))")
    end
    k === :call && return _pcall(a[1], [_peval(x, env) for x in a[2]], e.pos)
    _peval_fail(e.pos, "this is a formula, not a value")
end

function _compare(op, x, y, pos)
    op === :(==) && return isequal(x, y)
    op === :!=   && return !isequal(x, y)
    if op in (:in, :∉)
        c = y isa _PDict ? y.keys : _collection(y, pos)
        r = any(z -> isequal(z, x), c)
        return op === :in ? r : !r
    end
    comparable = (x isa Integer && y isa Integer) || (x isa String && y isa String) ||
                 (x isa Tuple && y isa Tuple && length(x) == length(y))
    comparable || _peval_fail(pos, "cannot compare $(_show_value(x)) and $(_show_value(y)) with $op")
    try
        op === :<  && return x < y
        op === :<= && return x <= y
        op === :>  && return x > y
        op === :>= && return x >= y
    catch
        _peval_fail(pos, "cannot compare $(_show_value(x)) and $(_show_value(y)) with $op")
    end
    _peval_fail(pos, "unknown comparison $op")
end

const _PFUNCTIONS = ("abs", "min", "max", "length", "keys", "values", "first", "last", "sum", "mod", "div", "collect", "reverse")

function _pcall(f, args, pos)
    nargs(n) = length(args) == n || _peval_fail(pos, "$f takes $n argument$(n == 1 ? "" : "s")")
    if f == "abs";  nargs(1); return abs(_num(args[1], pos)); end
    if f in ("mod", "div")
        nargs(2); x, y = _num(args[1], pos), _num(args[2], pos)
        y == 0 && _peval_fail(pos, "division by zero")
        return f == "mod" ? mod(x, y) : div(x, y)
    end
    if f in ("min", "max", "sum")
        xs = length(args) == 1 && !(args[1] isa Integer) ? collect(_collection(args[1], pos)) : args
        isempty(xs) && _peval_fail(pos, "$f of an empty collection")
        ns = [_num(x, pos) for x in xs]
        return f == "min" ? minimum(ns) : f == "max" ? maximum(ns) : sum(ns)
    end
    f in _PFUNCTIONS || _peval_fail(pos, "unknown function $f (available: $(join(_PFUNCTIONS, ", ")))")
    nargs(1)
    x = args[1]
    if f in ("keys", "values")
        x isa _PDict || _peval_fail(pos, "$f needs a dictionary, not $(_kind_of(x))")
        return Any[(f == "keys" ? x.keys : x.vals)...]
    end
    f == "length" && return x isa _PDict ? length(x.keys) : length(_collection(x, pos))
    c = _collection(x, pos)
    if f in ("first", "last")
        isempty(c) && _peval_fail(pos, "$f of an empty collection")
        return f == "first" ? first(c) : last(c)
    end
    f == "collect" && return Any[c...]
    return Any[reverse(collect(c))...]                           # reverse
end

# Runs the clauses of a generator and calls `body()` once per combination of values.
function _pgenerate(body, clauses, env::_PEnv, k = 1)
    k > length(clauses) && return body()
    c = clauses[k]
    if c[1] === :if
        _pbool(_peval(c[2], env), c[3]) && _pgenerate(body, clauses, env, k + 1)
        return nothing
    end
    _, name, coll, pos = c
    had, old = haskey(env.locals, name), Base.get(env.locals, name, nothing)
    try
        for v in _collection(_peval(coll, env), pos)
            _step!(env)
            env.locals[name] = v
            _pgenerate(body, clauses, env, k + 1)
        end
    finally
        had ? (env.locals[name] = old) : delete!(env.locals, name)
    end
    return nothing
end

# Text of a value used as an index of a variable or as a constant: r(1,2), has(1,color,red)
function _index_text(v, pos)
    v isa Bool && _peval_fail(pos, "an index cannot be true or false")
    (v isa Integer || v isa String) && return string(v)
    _peval_fail(pos, "an index must be a number or a name, but this is $(_kind_of(v)) ($(_show_value(v)))")
end

# Premises: an outer ⋀ (also nested) gives one formula per element; `formula(e)` expands one node.
function _ppremises!(out, e::_PNode, env::_PEnv, formula)
    if e.kind === :big && e.args[1] === :and
        _, body, clauses = e.args
        if clauses === nothing
            foreach(x -> _ppremises!(out, x, env, formula), body)
        else
            _pgenerate(() -> _ppremises!(out, body, env, formula), clauses, env)
        end
    else
        push!(out, formula(e))
    end
    return out
end

"""
    parse_params(s) -> Dict{String,Any}

Reads parameters for parametric formulas, one `name = value` per line (or separated by `;`).
A value is a number, a range, a list of names, a dictionary or an expression that uses the
parameters defined before. Names that are not parameters are values (`red`, `english`).
`#` starts a comment.

```julia
parse_params(\"\"\"
    n = 4
    pigeons = 1:n+1
    colors = [red, green, blue]
    attrs = {color: colors, pet: [dog, cat, fish]}
\"\"\")
```
"""
function parse_params(s::AbstractString)
    p = _PParser(_ptokenize(s), 1)
    env = _penv(nothing)
    while _peek(p).kind !== :end
        _peek(p).kind === :semi && (_next!(p); continue)
        t = _pexpect!(p, :name, "a parameter name")
        _pexpect!(p, :assign, "'=' after $(t.text)")
        env.params[t.text] = _peval(_pe_expr(p), env)
        _peek(p).kind in (:semi, :end, :name) || _pfail(_peek(p), "a new line or ';'")
    end
    return env.params
end
