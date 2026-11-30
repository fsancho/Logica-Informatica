# ════════════════════════════════════════════════════════════════════════════
#  SEMANTICS · L-structures and evaluation of terms and formulas
# ════════════════════════════════════════════════════════════════════════════

"""
    LStructure(universe, predicates, functions, constants)
    LStructure(; universe, predicates = Dict(), functions = Dict(), constants = Dict())

A finite L-structure:

- `universe`    non-empty collection of elements
- `predicates`  name ⇒ set of tuples (the extension). A unary predicate may be
                given as a set of elements, and a 0-ary one as `true`/`false`.
- `functions`   name ⇒ Dict(tuple of arguments ⇒ value); must be total
- `constants`   name ⇒ element

```julia
M = LStructure(Set([0, 1, 2]),
               Dict("P" => Set([0, 1]), "R" => Set([(0, 1), (1, 2)])),
               Dict("f" => Dict((0,) => 1, (1,) => 2, (2,) => 0)),
               Dict("c" => 0))
```

The constructor checks that everything is inside the universe, that each
symbol has a single arity and that the functions are total.
"""
struct LStructure
    universe::Set{Any}
    predicate_interp::Dict{String, Set{Tuple}}
    function_interp::Dict{String, Dict{Tuple, Any}}
    constant_interp::Dict{String, Any}
    function LStructure(universe, predicates = Dict(), functions = Dict(), constants = Dict())
        U = Set{Any}(universe)
        preds = Dict{String, Set{Tuple}}(string(k) => _extension(v) for (k, v) in predicates)
        funcs = Dict{String, Dict{Tuple, Any}}(string(k) => Dict{Tuple, Any}(_tuple(a) => r for (a, r) in v)
                                               for (k, v) in functions)
        consts = Dict{String, Any}(string(k) => v for (k, v) in constants)
        M = new(U, preds, funcs, consts)
        validate(M)
        return M
    end
end
LStructure(; universe, predicates = Dict(), functions = Dict(), constants = Dict()) =
    LStructure(universe, predicates, functions, constants)

_tuple(t::Tuple) = t
_tuple(x) = (x,)
_extension(b::Bool) = b ? Set{Tuple}([()]) : Set{Tuple}()
_extension(v) = Set{Tuple}(_tuple(t) for t in v)

_universe_str(M) = "{" * join(sort!(collect(M.universe), by = string), ", ") * "}"

"""Checks that the constants are in the universe."""
function validate_constants(M::LStructure)
    for (c, v) in M.constant_interp
        v in M.universe || throw(ArgumentError("constant $c = $v is not in the universe $(_universe_str(M))"))
    end
end

"""Checks that the predicate extensions are tuples of elements of the universe, all of the same length."""
function validate_predicates(M::LStructure)
    for (P, ext) in M.predicate_interp
        length(Set(length(t) for t in ext)) <= 1 || throw(ArgumentError("predicate $P has tuples of different lengths"))
        for t in ext, e in t
            e in M.universe || throw(ArgumentError("predicate $P: element $e of $t is not in the universe $(_universe_str(M))"))
        end
    end
end

"""Checks that the functions take and return elements of the universe and are total."""
function validate_functions(M::LStructure)
    for (f, tab) in M.function_interp
        isempty(tab) && continue
        ns = Set(length(k) for k in keys(tab))
        length(ns) == 1 || throw(ArgumentError("function $f has argument tuples of different lengths"))
        n = only(ns)
        for (args, r) in tab
            all(in(M.universe), args) || throw(ArgumentError("function $f: arguments $args are not in the universe $(_universe_str(M))"))
            r in M.universe || throw(ArgumentError("function $f: value $r of $f$args is not in the universe $(_universe_str(M))"))
        end
        if length(M.universe)^n <= 100_000
            for args in Iterators.product(ntuple(_ -> collect(M.universe), n)...)
                haskey(tab, args) || throw(ArgumentError("function $f is not total: $f$args is not defined"))
            end
        end
    end
end

"""
    validate(M) -> true

Checks the structure (the constructor already calls it): non-empty universe,
constants in the universe, coherent predicates and total functions.
"""
function validate(M::LStructure)
    isempty(M.universe) && throw(ArgumentError("the universe must be non-empty"))
    validate_constants(M); validate_predicates(M); validate_functions(M)
    return true
end

# ─── Evaluation ─────────────────────────────────────────────────────────────

const Assignment = Dict{String, Any}
_assignment(σ::AbstractDict) = Assignment(string(k isa Var_FOL ? k.name : k) => v for (k, v) in σ)

"""
    eval_term(t, M, σ = Dict()) -> element of the universe

Value of the term `t` in `M` under the assignment `σ` (variable name or
`Var_FOL` ⇒ element). A constant without interpretation denotes itself if its
name is an element of the universe (Herbrand structures).
"""
eval_term(t::Term, M::LStructure, σ::AbstractDict = Assignment()) = _eval(t, M, _assignment(σ))

_eval(t::Var_FOL, M, σ) = haskey(σ, t.name) ? σ[t.name] :
    throw(ArgumentError("variable $(t.name) is free and has no value in the assignment"))
function _eval(t::Const_FOL, M, σ)
    haskey(M.constant_interp, t.name) && return M.constant_interp[t.name]
    t.name in M.universe && return t.name
    throw(ArgumentError("constant $(t.name) has no interpretation"))
end
function _eval(t::Func_FOL, M, σ)
    haskey(M.function_interp, t.name) || throw(ArgumentError("function $(t.name) has no interpretation"))
    args = Tuple(_eval(a, M, σ) for a in t.args)
    tab = M.function_interp[t.name]
    haskey(tab, args) || throw(ArgumentError("$(t.name)$args is not defined"))
    return tab[args]
end

"""
    eval_formula(f, M, σ = Dict()) -> Bool

Truth value of `f` in `M` under the assignment `σ` (Tarski semantics). A
predicate without interpretation is empty (false everywhere).
"""
eval_formula(f::FOLFormula, M::LStructure, σ::AbstractDict = Assignment()) = _sat(f, M, _assignment(σ))

_sat(f::Predicate_FOL, M, σ) =
    is_equality(f) ? _eval(f.args[1], M, σ) == _eval(f.args[2], M, σ) :          # = is always the identity
    Tuple(_eval(a, M, σ) for a in f.args) in get(M.predicate_interp, f.name, Set{Tuple}())
_sat(f::NotFOL, M, σ)     = !_sat(f.operand, M, σ)
_sat(f::AndFOL, M, σ)     = _sat(f.left, M, σ) && _sat(f.right, M, σ)
_sat(f::OrFOL, M, σ)      = _sat(f.left, M, σ) || _sat(f.right, M, σ)
_sat(f::ImpliesFOL, M, σ) = !_sat(f.left, M, σ) || _sat(f.right, M, σ)
_sat(f::IffFOL, M, σ)     = _sat(f.left, M, σ) == _sat(f.right, M, σ)
_sat(f::Forall, M, σ)     = all(_sat(f.body, M, merge(σ, Assignment(f.var.name => e))) for e in M.universe)
_sat(f::Exists, M, σ)     = any(_sat(f.body, M, merge(σ, Assignment(f.var.name => e))) for e in M.universe)

"""
    is_model_of(M, f) / is_model_of(M, Γ) -> Bool

`M ⊨ f` (or `M ⊨ φ` for every `φ ∈ Γ`), for sentences.
"""
is_model_of(M::LStructure, f::FOLFormula) = eval_formula(f, M)
is_model_of(M::LStructure, Γ::AbstractVector) = all(f -> eval_formula(f, M), Γ)

# ─── Display ────────────────────────────────────────────────────────────────

"""
    show_LS([io], M)

Prints the structure: universe, predicates, functions and constants.
"""
show_LS(M::LStructure; io::IO = stdout) = show_LS(io, M)
function show_LS(io::IO, M::LStructure)
    srt(x) = sort!(collect(x), by = string)
    tup(t) = length(t) == 1 ? string(t[1]) : "(" * join(t, ", ") * ")"
    println(io, "Universe: ", _universe_str(M))
    for (P, ext) in sort!(collect(M.predicate_interp), by = first)
        println(io, "  ", P, " = {", join(map(tup, srt(ext)), ", "), "}")
    end
    for (f, tab) in sort!(collect(M.function_interp), by = first)
        println(io, "  ", f, ": ", join(("$f(" * join(a, ", ") * ") = $r" for (a, r) in sort!(collect(tab), by = string)), ", "))
    end
    for (c, v) in sort!(collect(M.constant_interp), by = first)
        println(io, "  ", c, " = ", v)
    end
end
Base.show(io::IO, ::MIME"text/plain", M::LStructure) = show_LS(io, M)
Base.show(io::IO, M::LStructure) = print(io, "LStructure(|U| = ", length(M.universe), ")")
