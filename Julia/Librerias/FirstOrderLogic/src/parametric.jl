# ════════════════════════════════════════════════════════════════════════════
#  PARAMETRIC FORMULAS · ⋀(… for i in 1:n), exactly_one, parameters
# ════════════════════════════════════════════════════════════════════════════
#
# The syntax tree read by parser.jl is expanded here into a first-order formula. The generators run over
# PARAMETERS (finite collections fixed when the problem is written), not over the universe of a
# structure: ∀ and ∃ are still quantifiers.
#
#   ⋀(∀x (Q(x) → ¬R(x, i)) for i in 1:3)        ⟶   ∀x (Q(x) → ¬R(x, 1)) ∧ ∀x (Q(x) → ¬R(x, 2)) ∧ …
#
# Inside an atom, each argument is a term:
#   · a name bound by a quantifier (or declared in `vars`) is a variable;
#   · a name bound by a generator or defined as a parameter is replaced by its value, which becomes a
#     constant (`has(h, color, red)` → `has(1, color, red)`);
#   · an expression over indices and parameters (`i + 1`, `attrs[a]`, `abs(i - j)`) is evaluated and
#     becomes a constant; a call to any other name is a function term (`f(x)`);
#   · any other name is a constant.
# A name cannot be both a quantified variable and a parameter or index (error).
#
# First-order formulas have no constants ⊤ and ⊥, so an empty ⋀ (⊤) or ⋁ (⊥) and the constants
# `true`/`false` are simplified away while expanding (A ∧ ⊤ = A, A ↔ ⊥ = ¬A, ∀x ⊤ = ⊤…). Only a whole
# formula that reduces to ⊤ or ⊥ cannot be represented (error; `parse_premises` leaves out ⊤).
#
# Values, parameters, expressions and generators are shared with PropositionalLogic
# (shared/parametric_core.jl).

_plimit(limit, value) =
    throw(ArgumentError("parse_formula: the parametric formula is too large (limit $limit = $value)"))

struct _PConst                         # ⊤ / ⊥ during the expansion
    value::Bool
end
const _PTRUE = _PConst(true)
const _PFALSE = _PConst(false)

struct _FCtx
    env::_PEnv
    qbound::Vector{String}             # variables bound by the enclosing quantifiers
    always::Set{String}                # names declared as variables (`vars`)
end

_is_var(c::_FCtx, name) = name in c.qbound || name in c.always

# ── ⊤/⊥ simplification ──────────────────────────────────────────────────────

_fnot(a) = a isa _PConst ? _PConst(!a.value) : NotFOL(a)
_fand(a, b) = a isa _PConst ? (a.value ? b : _PFALSE) : b isa _PConst ? (b.value ? a : _PFALSE) : AndFOL(a, b)
_for(a, b)  = a isa _PConst ? (a.value ? _PTRUE : b) : b isa _PConst ? (b.value ? _PTRUE : a) : OrFOL(a, b)
_fimp(a, b) = a isa _PConst ? (a.value ? b : _PTRUE) : b isa _PConst ? (b.value ? _PTRUE : _fnot(a)) : ImpliesFOL(a, b)
_fiff(a, b) = a isa _PConst ? (a.value ? b : _fnot(b)) : b isa _PConst ? (b.value ? a : _fnot(a)) : IffFOL(a, b)

function _fat_most_one(fs, encoding = :pairwise)
    _check_encoding(encoding)
    n = length(fs)
    if encoding === :pairwise || n <= 1 || any(x -> x isa _PConst, fs)
        return foldl(_fand, [_for(_fnot(fs[i]), _fnot(fs[j])) for i in 1:n-1 for j in i+1:n]; init = _PTRUE)
    end
    # sequential (Sinz), with auxiliary 0-ary atoms aux_<tag>_i ("one of f₁…fᵢ is true")
    tag = _aux_tag(string.(fs))
    s = [Predicate_FOL("aux_$(tag)_$i") for i in 1:n-1]
    cl = Any[OrFOL(NotFOL(fs[1]), s[1])]
    for i in 2:n-1
        push!(cl, OrFOL(NotFOL(fs[i]), s[i]), OrFOL(NotFOL(s[i-1]), s[i]), OrFOL(NotFOL(fs[i]), NotFOL(s[i-1])))
    end
    push!(cl, OrFOL(NotFOL(fs[n]), NotFOL(s[n-1])))
    return foldl(_fand, cl; init = _PTRUE)
end
_fexactly_one(fs, encoding = :pairwise) = _fand(foldl(_for, fs; init = _PFALSE), _fat_most_one(fs, encoding))

_nconn(f::NotFOL) = 1 + _nconn(f.operand)
_nconn(f::BinaryFOL) = 1 + _nconn(f.left) + _nconn(f.right)
_nconn(f::QuantifierFOL) = 1 + _nconn(f.body)
_nconn(_) = 0

# ── Terms ───────────────────────────────────────────────────────────────────

function _const_of(e::_PNode, c::_FCtx)                  # an expression over indices and parameters
    names = _pnames(e)
    for n in names
        _is_var(c, n) && _peval_fail(e.pos, "the variable $n cannot be used inside an expression such as i + 1 " *
                                            "(only indices and parameters can)")
    end
    return Const_FOL(_index_text(_peval(e, c.env), e.pos))
end

function _fterm(e::_PNode, c::_FCtx)::Term
    k, a = e.kind, e.args
    k === :int && return Const_FOL(a[2])
    if k === :name
        n = a[1]
        _is_var(c, n) && return Var_FOL(n)
        _is_bound(c.env, n) && return Const_FOL(_index_text(_lookup(c.env, n), e.pos))
        return Const_FOL(n)
    end
    if k === :call
        f, args = a
        names = _pnames(e)
        if f in _PFUNCTIONS && all(n -> _is_bound(c.env, n) && !_is_var(c, n), names)
            return _const_of(e, c)                     # abs(i - j), first(colors)…
        end
        return Func_FOL(f, Term[_fterm(x, c) for x in args])
    end
    return _const_of(e, c)                             # i + 1, attrs[a], …
end

# ── Formulas ────────────────────────────────────────────────────────────────

function _fformula(e::_PNode, c::_FCtx)
    k, a = e.kind, e.args
    k === :top && return _PTRUE
    k === :bottom && return _PFALSE
    if k === :pred
        name, args = a
        if args === nothing
            haskey(c.env.locals, name) || return Predicate_FOL(name)
            return Predicate_FOL(_index_text(c.env.locals[name], e.pos))     # ⋀(x for x in [p, q])
        end
        return Predicate_FOL(name, Term[_fterm(x, c) for x in args])
    end
    if k === :eq                                       # s = t, s ≠ t
        atom = Predicate_FOL("=", Term[_fterm(a[1], c), _fterm(a[2], c)])
        a[3] || return atom
        _charge!(c.env, 1)
        return NotFOL(atom)
    end
    if k === :not
        f = _fformula(a[1], c); _charge!(c.env, 1)
        return _fnot(f)
    end
    if k in (:and, :or, :imp, :iff)
        l, r = _fformula(a[1], c), _fformula(a[2], c)
        _charge!(c.env, 1)
        return k === :and ? _fand(l, r) : k === :or ? _for(l, r) : k === :imp ? _fimp(l, r) : _fiff(l, r)
    end
    if k === :quant
        kind, names, body = a
        for n in names
            _is_bound(c.env, n) && _peval_fail(e.pos, "$n is both a quantified variable and a parameter or an index")
        end
        append!(c.qbound, names)
        f = try
            _fformula(body, c)
        finally
            resize!(c.qbound, length(c.qbound) - length(names))
        end
        f isa _PConst && return f                      # ∀x ⊤ = ⊤
        _charge!(c.env, length(names))
        Q = kind === :forall ? Forall : Exists
        return foldr((n, b) -> Q(Var_FOL(n), b), names; init = f)
    end
    k === :big || _peval_fail(e.pos, "expected a formula")
    op, body, clauses = a
    items = Any[]
    if clauses === nothing
        foreach(x -> push!(items, _fformula(x, c)), body)
    else
        _pgenerate(() -> push!(items, _fformula(body, c)), clauses, c.env)
    end
    n = length(items)
    if op in (:and, :or)
        _charge!(c.env, max(n - 1, 0))
        return foldl(op === :and ? _fand : _for, items; init = op === :and ? _PTRUE : _PFALSE)
    end
    fs = filter(x -> !(x isa _PConst), items)
    if c.env.cardinality === :sequential
        _charge!(c.env, 9n + 3 * sum(_nconn, fs; init = 0) + (op === :one ? n : 0))
    else
        copies = (n - 1) * sum(_nconn, fs; init = 0)                # each item appears in n-1 pairs
        _charge!(c.env, 4 * (n * (n - 1) ÷ 2) + copies + (op === :one ? n : 0))
    end
    return op === :one ? _fexactly_one(items, c.env.cardinality) : _fat_most_one(items, c.env.cardinality)
end

_fconst_error(v, what) = throw(ArgumentError("parse_formula: $what reduces to $(v ? "⊤ (true)" : "⊥ (false)"), " *
                                             "and first-order formulas have no constants ⊤ and ⊥"))

"""
    exactly_one(Γ; encoding = :pairwise) -> FOLFormula

Formula that is true when exactly one of the formulas of `Γ` (any collection, also a generator) is
true: `⋁Γ ∧ at_most_one(Γ)`, with the pairwise encoding `¬A ∨ ¬B`. `Γ` must not be empty
(that would be ⊥, which first-order formulas cannot express).

```julia
P = predicate("P", 1)
exactly_one(P(const_(c)) for c in ["a", "b", "c"])
```

In text: `parse_formula("exactly_one(P(c) for c in [a, b, c])")`.

`encoding = :sequential`: the sequential encoding (Sinz 2005), with auxiliary 0-ary atoms `aux_…_i`
and about 3n clauses instead of n(n-1)/2; equisatisfiable, not equivalent (as in PropositionalLogic).
"""
function exactly_one(Γ; encoding::Symbol = :pairwise)
    f = _fexactly_one(collect(FOLFormula, Γ), encoding)
    f isa _PConst && _fconst_error(f.value, "exactly_one of no formulas")
    return f
end

"""
    at_most_one(Γ) -> FOLFormula

Formula that is true when at most one of the formulas of `Γ` is true: the conjunction of `¬A ∨ ¬B`
for each pair. `Γ` needs at least two formulas (otherwise it is ⊤). See [`exactly_one`](@ref).
"""
function at_most_one(Γ; encoding::Symbol = :pairwise)
    f = _fat_most_one(collect(FOLFormula, Γ), encoding)
    f isa _PConst && _fconst_error(f.value, "at_most_one of fewer than two formulas")
    return f
end

"""
    parse_formula(s; vars = (), params = nothing, max_size, max_steps, max_time) -> FOLFormula

Reads a formula written with the usual symbols (or their ASCII versions). It never evaluates code,
so it is safe for input typed by a user.

| symbol | alternatives        |   | symbol | alternatives          |
|:------:|:--------------------|---|:------:|:----------------------|
| ¬      | `!`, `-`            |   | ∀      | `forall`              |
| ∧      | `&`, `&&`           |   | ∃      | `exists`              |
| ∨      | `\\|`, `\\|\\|`         |   | →      | `->`, `=>`, `>`       |
| ↔      | `<->`, `<=>`, `~`   |   | =, ≠   | `=`, `!=`             |

Precedence: ¬ and quantifiers > ∧ > ∨ > → > ↔ (→ and ↔ associate to the right).

- `∀x P(x) → Q(x)` is `(∀x P(x)) → Q(x)`; use `∀x. …` or `∀x (…)` for a larger scope.
- A name is a variable when a quantifier binds it, otherwise a constant;
  `vars = ["x"]` declares names that must always be read as variables.
- A predicate name without arguments is a propositional atom: `p ∧ q`. `#` starts a comment.
- Equality: `s = t` and `s ≠ t` (that is, `¬(s = t)`), with terms on both sides; its meaning is fixed
  (the identity of the universe, see [`≐`](@ref) and [`equality_axioms`](@ref)).

**Parametric formulas** (as in PropositionalLogic): `⋀(F for …)` (or `all`), `⋁(F for …)` (or `any`),
`exactly_one(F for …)` and `at_most_one(F for …)`, with Julia generators over parameters:
`⋀(∀x (P(x, i) → Q(x, i)) for i in 1:n)`. The generators run over parameters, not over the
universe: ∀ and ∃ are still quantifiers. Inside an atom, a name bound by a generator or given in
`params` is replaced by its value, which becomes a constant (`has(h, color, red)` → `has(1, color, red)`);
expressions over indices (`i + 1`, `abs(i - j)`) are evaluated. A name cannot be both a quantified
variable and a parameter. `params` is a dictionary or a text read with [`parse_params`](@ref).
Empty ⋀ and ⋁ are simplified away (first-order formulas have no ⊤ and ⊥). Optional limits:
`max_size` (connectives), `max_steps` (iterations of the generators), `max_time` (seconds).

```julia
parse_formula("∀x (Human(x) → Mortal(x))")
parse_formula("∀x,y. R(x,y) → R(y,x)")
parse_formula("¬P(a)∧Q(f(a))")
parse_formula("⋀(Edge(i, i+1) for i in 1:n-1)"; params = Dict(:n => 4))
fol"∃x P(x)"                     # string macro, same as parse_formula
```

See also [`parse_premises`](@ref), which splits the outer ⋀ into several formulas.
"""
function parse_formula(s::AbstractString; vars = (), params = nothing, max_size::Integer = typemax(Int),
                       max_steps::Integer = typemax(Int), max_time::Real = Inf, cardinality::Symbol = :pairwise)
    tree = _fol_parse_tree(s)
    c = _FCtx(_penv(params; max_size, max_steps, max_time, cardinality), String[], Set(string.(vars)))
    f = _fformula(tree, c)
    f isa _PConst && _fconst_error(f.value, "the formula")
    signature(f)                                    # checks consistent arities
    return f
end

"""
    parse_premises(s; vars = (), params = nothing, max_size, max_steps, max_time) -> Vector{FOLFormula}

Like [`parse_formula`](@ref), but an outer `⋀(…)` (also nested) gives one formula per element instead
of their conjunction, and premises that reduce to ⊤ are left out.

```julia
parse_premises("⋀(∀x (P(x, i) → P(x, i+1)) for i in 1:n-1)"; params = "n = 4")    # 3 formulas
```
"""
function parse_premises(s::AbstractString; vars = (), params = nothing, max_size::Integer = typemax(Int),
                        max_steps::Integer = typemax(Int), max_time::Real = Inf, cardinality::Symbol = :pairwise)
    tree = _fol_parse_tree(s)
    c = _FCtx(_penv(params; max_size, max_steps, max_time, cardinality), String[], Set(string.(vars)))
    out = _ppremises!(Any[], tree, c.env, e -> _fformula(e, c))
    any(f -> f === _PFALSE, out) && _fconst_error(false, "a premise")
    fs = FOLFormula[f for f in out if !(f isa _PConst)]
    signature(fs)
    return fs
end
