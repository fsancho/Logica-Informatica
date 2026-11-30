# ════════════════════════════════════════════════════════════════════════════
#  SEMANTICS · valuations, evaluation, truth tables, models and properties
# ════════════════════════════════════════════════════════════════════════════
#
# Every semantic notion is built on ONE primitive: enumerating the 2ⁿ
# valuations over a set of variables. When several formulas are involved
# (consequence, equivalence) the variables used are always the union of the
# variables of all of them.

# ─── Valuations ─────────────────────────────────────────────────────────────

"""
    Valuation = Dict{Var_PL, Bool}

Truth assignment v : Var → {0, 1}.

```julia
v = Valuation(p => true, q => false)
v(p & q)            # a valuation can be applied to a formula as a function
```
"""
const Valuation = Dict{Var_PL, Bool}

function Base.show(io::IO, v::Valuation)
    isempty(v) && return print(io, "∅")
    pairs = sort!(collect(v), by = first)
    print(io, "{", join(("$(x.name) = $(Int(b))" for (x, b) in pairs), ", "), "}")
end

(v::Valuation)(f::FormulaPL) = evaluate(f, v)

# ─── Evaluation ─────────────────────────────────────────────────────────────

"""
    evaluate(f, v::Valuation) -> Bool

Truth value of `f` under `v`, defined compositionally. Variables that are not
assigned in `v` are taken as false.
"""
evaluate(f::Var_PL,    v::Valuation) = get(v, f, false)
evaluate(::Top_PL,     v::Valuation) = true
evaluate(::Bottom_PL,  v::Valuation) = false
evaluate(f::Neg_PL,    v::Valuation) = !evaluate(f.operand, v)
evaluate(f::And_PL,    v::Valuation) = evaluate(f.left, v) && evaluate(f.right, v)
evaluate(f::Or_PL,     v::Valuation) = evaluate(f.left, v) || evaluate(f.right, v)
evaluate(f::Imp_PL,    v::Valuation) = !evaluate(f.left, v) || evaluate(f.right, v)
evaluate(f::Iff_PL,    v::Valuation) = evaluate(f.left, v) == evaluate(f.right, v)

# ─── Enumerating valuations ─────────────────────────────────────────────────

"""
    all_valuations_for(vs::Vector{Var_PL})
    all_valuations_for(f)  /  all_valuations_for(Γ)

Generator of the 2ⁿ valuations over the variables `vs` (or over the variables
of a formula / collection of formulas, sorted alphabetically). They follow the
binary order 00…0, 00…1, …, 11…1, with the first variable as the most
significant bit.
"""
all_valuations_for(vs::AbstractVector{Var_PL}) =
    (valuation_from_binary(vs, i) for i in 0:(2^length(vs) - 1))
all_valuations_for(x) = all_valuations_for(sorted_vars(x))

"""
    valuation_from_binary(vs, i) -> Valuation

Valuation over `vs` given by the binary digits of `i` (first variable = most
significant bit).
"""
function valuation_from_binary(vs::AbstractVector{Var_PL}, i::Integer)
    n = length(vs)
    return Valuation(x => isodd(i >> (n - k)) for (k, x) in enumerate(vs))
end

_over(over) = over isa AbstractVector{Var_PL} ? over : sort!(collect(over))
_holds(v, Γ::AbstractVector) = all(v(γ) for γ in Γ)
_holds(v, f::FormulaPL)      = v(f)

# ─── Truth tables ───────────────────────────────────────────────────────────

"""
    truth_table(f)  -> Vector{Tuple{Valuation, Bool}}
    truth_table(Γ)  -> Vector{Tuple{Valuation, Vector{Bool}}}

Truth table of a formula, or joint table of several formulas (over the union
of their variables).
"""
truth_table(f::FormulaPL)     = [(v, v(f)) for v in all_valuations_for(f)]
truth_table(Γ::AbstractVector) = [(v, [v(f) for f in Γ]) for v in all_valuations_for(Γ)]

# ─── Models ─────────────────────────────────────────────────────────────────

"""
    models(f; over = vars_of(f))   -> Vector{Valuation}
    models(Γ; over = vars_of(Γ))   -> Vector{Valuation}

Valuations (over the variables `over`) that make `f` true, or that make every
formula of `Γ` true.
"""
models(x::Union{FormulaPL, AbstractVector}; over = vars_of(x)) =
    [v for v in all_valuations_for(_over(over)) if _holds(v, x)]

"""
    countermodels(f; over = vars_of(f)) -> Vector{Valuation}

Valuations that make `f` false.
"""
countermodels(f::FormulaPL; over = vars_of(f)) =
    [v for v in all_valuations_for(_over(over)) if !v(f)]

# ─── Semantic properties ────────────────────────────────────────────────────

"""
    SAT(f) / SAT(Γ) -> Bool

Satisfiability: some valuation makes `f` (every formula of `Γ`) true.
"""
SAT(x::Union{FormulaPL, AbstractVector}) = any(_holds(v, x) for v in all_valuations_for(x))

"""
    UNSAT(f) / UNSAT(Γ) -> Bool

Unsatisfiability: no valuation makes `f` (all of `Γ`) true.
"""
UNSAT(x::Union{FormulaPL, AbstractVector}) = !SAT(x)

"""
    TAUT(f) -> Bool

Validity: every valuation makes `f` true.
"""
TAUT(f::FormulaPL) = all(v(f) for v in all_valuations_for(f))

# ─── Logical consequence ────────────────────────────────────────────────────
#
# Three equivalent characterisations of Γ ⊨ φ. Each accepts a vector of
# premises or a single premise.

"""
    LC_Def(Γ, φ) -> Bool

Γ ⊨ φ by definition: every model of Γ is a model of φ (valuations over the
variables of Γ and φ together).
"""
LC_Def(Γ::AbstractVector, φ::FormulaPL) =
    all(v(φ) for v in models(Γ; over = vars_of(Γ) ∪ vars_of(φ)))

"""
    LC_TAUT(Γ, φ) -> Bool

Γ ⊨ φ  ⟺  ⊨ ⋀Γ → φ   (deduction theorem).
"""
LC_TAUT(Γ::AbstractVector, φ::FormulaPL) = TAUT(⋀(Γ) → φ)

"""
    LC_RA(Γ, φ) -> Bool

Γ ⊨ φ  ⟺  Γ ∪ {¬φ} is unsatisfiable   (reductio ad absurdum).
"""
LC_RA(Γ::AbstractVector, φ::FormulaPL) = UNSAT(FormulaPL[Γ..., !φ])

LC_Def(F::FormulaPL, φ::FormulaPL)  = LC_Def([F], φ)
LC_TAUT(F::FormulaPL, φ::FormulaPL) = LC_TAUT([F], φ)
LC_RA(F::FormulaPL, φ::FormulaPL)   = LC_RA([F], φ)

# ─── Logical equivalence ────────────────────────────────────────────────────

"""
    EQUIV(f, g) -> Bool

f ≡ g  ⟺  ⊨ f ↔ g.
"""
EQUIV(f::FormulaPL, g::FormulaPL) = TAUT(f ↔ g)

"""
    EQUIV_models(f, g) -> Bool

f ≡ g  ⟺  f and g have the same models (over the variables of both).
"""
function EQUIV_models(f::FormulaPL, g::FormulaPL)
    vs = vars_of(f) ∪ vars_of(g)
    return Set(models(f; over = vs)) == Set(models(g; over = vs))
end

# ─── Printing tables ────────────────────────────────────────────────────────

_bit(b::Bool) = b ? "1" : "0"
_header_vars(v::Valuation) = sort!(collect(keys(v)))

"""
    print_table([io], table; tabs = "")

Prints, as rows of 1/0, the result of `truth_table(f)`, `truth_table(Γ)`, or a
list of valuations such as `models(f)`.
"""
print_table(table; kw...) = print_table(stdout, table; kw...)

function print_table(io::IO, table::AbstractVector{<:Tuple{Valuation, Bool}}; tabs = "")
    isempty(table) && return println(io, tabs, "Empty table")
    xs = _header_vars(first(table)[1])
    header = " " * join(xs, "   ") * "   F"
    println(io, tabs, header)
    println(io, tabs, "-"^(length(header) + 1))
    for (v, b) in table
        println(io, tabs, " ", join((_bit(v[x]) for x in xs), "   "), "   ", _bit(b))
    end
end

function print_table(io::IO, table::AbstractVector{<:Tuple{Valuation, <:AbstractVector{Bool}}}; tabs = "")
    isempty(table) && return println(io, tabs, "Empty table")
    xs = _header_vars(first(table)[1])
    nf = length(first(table)[2])
    header = " " * join(xs, "   ") * "  |  " * join(("F$i" for i in 1:nf), "  ")
    println(io, tabs, header)
    println(io, tabs, "-"^(length(header) + 1))
    for (v, bs) in table
        println(io, tabs, " ", join((_bit(v[x]) for x in xs), "   "), "  |  ", join(map(_bit, bs), "   "))
    end
end

function print_table(io::IO, table::AbstractVector{<:Valuation}; tabs = "")
    isempty(table) && return println(io, tabs, "There are no valuations")
    xs = _header_vars(first(table))
    header = " " * join(xs, "   ")
    println(io, tabs, header)
    println(io, tabs, "-"^(length(header) + 1))
    for v in table
        println(io, tabs, " ", join((_bit(v[x]) for x in xs), "   "))
    end
end
