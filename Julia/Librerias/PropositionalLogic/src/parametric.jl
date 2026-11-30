# ════════════════════════════════════════════════════════════════════════════
#  PARAMETRIC FORMULAS · ⋀(… for i in 1:n), exactly_one, parameters
# ════════════════════════════════════════════════════════════════════════════
#
# The syntax tree read by parser.jl is expanded here into an ordinary formula. Generators follow
# Julia: `⋀(¬r(i,j) ∨ ¬r(i,k) for i in 1:n, j in 1:n, k in 1:n if j < k)`. Inside `r(…)`, a name bound
# by a generator or defined as a parameter is replaced by its value; any other name stays as it is
# (`has(h, color, red)` → `has(1,color,red)`).
#
# Values, parameters, expressions and generators are shared with FirstOrderLogic
# (shared/parametric_core.jl); this file only builds propositional formulas.

_plimit(limit, value) = throw(LimitExceeded("parametric formula", limit, value))

# ── Formulas ────────────────────────────────────────────────────────────────

_nconn(f::FormulaPL) = f isa Neg_PL ? 1 + _nconn(f.operand) : f isa BinaryPL ? 1 + _nconn(f.left) + _nconn(f.right) : 0

function _pformula(e::_PNode, env::_PEnv)::FormulaPL
    k, a = e.kind, e.args
    k === :top && return ⊤
    k === :bottom && return ⊥
    if k === :var
        name, idx = a
        if idx === nothing
            haskey(env.locals, name) || return Var_PL(name)
            return Var_PL(_index_text(env.locals[name], e.pos))   # ⋀(x for x in [p, q])
        end
        texts = [x.kind === :int ? x.args[2] : _index_text(_peval(x, env), x.pos) for x in idx]
        return Var_PL(name * "(" * join(texts, ",") * ")")
    end
    if k === :not
        f = _pformula(a[1], env); _charge!(env, 1)
        return Neg_PL(f)
    end
    if k in (:and, :or, :imp, :iff)
        l, r = _pformula(a[1], env), _pformula(a[2], env)
        _charge!(env, 1)
        return k === :and ? And_PL(l, r) : k === :or ? Or_PL(l, r) : k === :imp ? Imp_PL(l, r) : Iff_PL(l, r)
    end
    k === :big || _peval_fail(e.pos, "expected a formula")
    op, body, clauses = a
    items = FormulaPL[]
    if clauses === nothing
        foreach(x -> push!(items, _pformula(x, env)), body)
    else
        _pgenerate(() -> push!(items, _pformula(body, env)), clauses, env)
    end
    return _pcombine(op, items, env)
end

function _pcombine(op, items, env)
    if op === :and
        filter!(f -> !(f isa Top_PL), items)
        _charge!(env, max(length(items) - 1, 0))
        return ⋀(items)
    elseif op === :or
        filter!(f -> !(f isa Bottom_PL), items)
        _charge!(env, max(length(items) - 1, 0))
        return ⋁(items)
    end
    n = length(items)
    if env.cardinality === :sequential                            # each item appears at most 3 times
        _charge!(env, 9n + 3 * sum(_nconn, items; init = 0) + (op === :one ? n : 0))
    else
        pairs = n * (n - 1) ÷ 2
        copies = (n - 1) * sum(_nconn, items; init = 0)           # each item appears in n-1 pairs
        _charge!(env, 4 * pairs + copies + (op === :one ? n : 0))
    end
    return op === :one ? exactly_one(items; encoding = env.cardinality) : at_most_one(items; encoding = env.cardinality)
end

"""
    exactly_one(Γ; encoding = :pairwise) -> FormulaPL

Formula that is true when exactly one of the formulas of `Γ` (any collection, also a generator) is
true: `⋁Γ ∧ at_most_one(Γ)`. Empty `Γ` gives ⊥. The pairwise encoding uses no new variables and
has n(n-1)/2 clauses `¬A ∨ ¬B`.

```julia
r = [Var_PL("r(\$i,\$j)") for i in 1:4, j in 1:4]
⋀(exactly_one(r[i, j] for j in 1:4) for i in 1:4)       # one queen per row
```

In text: `parse_formula("⋀(exactly_one(r(i,j) for j in 1:4) for i in 1:4)")`.

`encoding = :sequential` uses the sequential encoding (Sinz 2005) of [`at_most_one`](@ref): n-1 new
variables `aux_…_i` and about 3n clauses instead of n(n-1)/2. The result is **equisatisfiable**, not
equivalent (it has new variables): good for satisfiability and for finding models with DPLL (big
problems: sudoku, many queens), not for checking tautologies or equivalences.
"""
function exactly_one(Γ; encoding::Symbol = :pairwise)
    _check_encoding(encoding)
    fs = collect(FormulaPL, Γ)
    isempty(fs) && return ⊥
    length(fs) == 1 && return fs[1]
    return And_PL(⋁(fs), at_most_one(fs; encoding))
end

"""
    at_most_one(Γ) -> FormulaPL

Formula that is true when at most one of the formulas of `Γ` is true: the conjunction of
`¬A ∨ ¬B` for each pair. With fewer than two formulas it is ⊤. See [`exactly_one`](@ref).

With `encoding = :sequential`, the sequential encoding with auxiliary variables s₁…sₙ₋₁ ("one of
f₁…fᵢ is true"): `¬f₁ ∨ s₁`, and for each i, `¬fᵢ ∨ sᵢ`, `¬sᵢ₋₁ ∨ sᵢ`, `¬fᵢ ∨ ¬sᵢ₋₁`, and
`¬fₙ ∨ ¬sₙ₋₁`. Equisatisfiable, not equivalent.
"""
function at_most_one(Γ; encoding::Symbol = :pairwise)
    _check_encoding(encoding)
    fs = collect(FormulaPL, Γ)
    n = length(fs)
    n <= 1 && return ⊤
    encoding === :pairwise &&
        return ⋀(FormulaPL[Or_PL(Neg_PL(fs[i]), Neg_PL(fs[j])) for i in 1:n-1 for j in i+1:n])
    # sequential (Sinz): sᵢ means "one of f₁…fᵢ is true"
    tag = _aux_tag(string.(fs))
    s = [Var_PL("aux_$(tag)_$i") for i in 1:n-1]
    cl = FormulaPL[Or_PL(Neg_PL(fs[1]), s[1])]
    for i in 2:n-1
        push!(cl, Or_PL(Neg_PL(fs[i]), s[i]), Or_PL(Neg_PL(s[i-1]), s[i]), Or_PL(Neg_PL(fs[i]), Neg_PL(s[i-1])))
    end
    push!(cl, Or_PL(Neg_PL(fs[n]), Neg_PL(s[n-1])))
    return ⋀(cl)
end

"""
    parse_formula(s; params = nothing, max_size, max_steps, max_time) -> FormulaPL

Reads a formula written as text, with the usual symbols or their ASCII versions.
It never evaluates code, so it is safe for input typed by a user.

| symbol | alternatives        |   | symbol | alternatives        |
|:------:|:--------------------|---|:------:|:--------------------|
| ¬      | `!`, `-`            |   | →      | `->`, `=>`, `>`     |
| ∧      | `&`, `&&`           |   | ↔      | `<->`, `<=>`, `~`   |
| ∨      | `\\|`, `\\|\\|`         |   | ⊤, ⊥   | `true`, `false`     |

Precedence: ¬ > ∧ > ∨ > → > ↔ (→ and ↔ associate to the right), the same as in
FirstOrderLogic. Note that `p → q ↔ r` is `(p → q) ↔ r` here, while the Julia
operators read it as `p → (q ↔ r)`. A name followed by parentheses is a single
variable: `r(1,2)`. `#` starts a comment.

**Parametric formulas.** `⋀(F for …)` (or `all`), `⋁(F for …)` (or `any`), `exactly_one(F for …)` and
`at_most_one(F for …)`, with Julia generators: `for i in 1:n, j in 1:n if i < j`. They also take a
list: `exactly_one(p, q, r)`. Inside `r(…)` the indices are expressions (`r(i, j+1)`); a name bound
by a generator or given in `params` is replaced by its value and any other name is kept
(`has(h, color, red)` → `has(1,color,red)`). `params` is a dictionary (`Dict(:n => 4, :colors =>
[:red, :green])`; values: numbers, names, `Symbol`s, enums, ranges, vectors, dictionaries) or a
text read with [`parse_params`](@ref). Empty ⋀ is ⊤ and empty ⋁ is ⊥.

Optional limits (none by default) throw `LimitExceeded`: `max_size` (connectives of the
result), `max_steps` (iterations of the generators) and `max_time` (seconds).
`cardinality = :sequential` writes every `exactly_one` / `at_most_one` with the sequential encoding
(auxiliary variables, much smaller for big problems; only equisatisfiable, see [`at_most_one`](@ref)).

```julia
parse_formula("(p → q) ∧ p → q")
parse_formula("!(p & q) <-> !p | !q")
parse_formula("r(1,1) | r(1,2)")
parse_formula("⋀(exactly_one(r(i,j) for j in 1:n) for i in 1:n)"; params = Dict(:n => 4))
pl"p > q > r"                     # string macro: p → (q → r)
```

See also [`parse_premises`](@ref), which splits the outer ⋀ into several formulas.
"""
function parse_formula(s::AbstractString; params = nothing, max_size::Integer = typemax(Int),
                       max_steps::Integer = typemax(Int), max_time::Real = Inf, cardinality::Symbol = :pairwise)
    tree = _pl_parse_tree(s)
    return _pformula(tree, _penv(params; max_size, max_steps, max_time, cardinality))
end

"""
    parse_premises(s; params = nothing, max_size, max_steps, max_time) -> Vector{FormulaPL}

Like [`parse_formula`](@ref), but an outer `⋀(…)` (also nested: `⋀(⋀(… for j) for i)`) gives one
formula per element instead of their conjunction, and premises that are ⊤ are left out. A text
without an outer ⋀ gives a single formula. This keeps the premises of a problem readable.

```julia
parse_premises("⋀(exactly_one(r(i,j) for j in 1:3) for i in 1:3)")    # 3 formulas
```
"""
function parse_premises(s::AbstractString; params = nothing, max_size::Integer = typemax(Int),
                        max_steps::Integer = typemax(Int), max_time::Real = Inf, cardinality::Symbol = :pairwise)
    tree = _pl_parse_tree(s)
    env = _penv(params; max_size, max_steps, max_time, cardinality)
    out = FormulaPL[]
    _ppremises!(out, tree, env, e -> _pformula(e, env))
    filter!(f -> !(f isa Top_PL), out)
    return out
end

"""
    pl"…"

String macro: `pl"p ∧ q → r"` is `parse_formula("p ∧ q → r")`.
"""
macro pl_str(s)
    return :(parse_formula($s))
end
