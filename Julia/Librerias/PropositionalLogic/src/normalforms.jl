# ════════════════════════════════════════════════════════════════════════════
#  NORMAL FORMS · NNF, CNF, DNF, literals, clauses and cubes
# ════════════════════════════════════════════════════════════════════════════
#
# Pipeline (the same for CNF and DNF, with the roles of ∧ and ∨ swapped):
#
#   simplify_constants → remove_imp → move_negation_in → distribute → extract → build
#
# Simplifying constants first guarantees that ⊤ and ⊥ either disappear or are
# the whole formula, so the later steps only ever see literals, ∧ and ∨.

# ─── Literals ───────────────────────────────────────────────────────────────

"""
    Literal(variable::Var_PL, positive::Bool)
    Literal(f)                     # from a formula p or ¬p

A variable (`positive = true`) or its negation (`positive = false`).
"""
struct Literal
    variable::Var_PL
    positive::Bool
end
Literal(f::Var_PL) = Literal(f, true)
Literal(f::Neg_PL) = f.operand isa Var_PL ? Literal(f.operand, false) :
                     throw(ArgumentError("$f is not a literal"))
Literal(f::FormulaPL) = throw(ArgumentError("$f is not a literal"))

Base.show(io::IO, L::Literal) = print(io, L.positive ? "" : "¬", L.variable)
Base.isless(a::Literal, b::Literal) = isless((a.variable, !a.positive), (b.variable, !b.positive))

"""Complementary literal: p ↦ ¬p, ¬p ↦ p."""
complement(L::Literal) = Literal(L.variable, !L.positive)

"""`true` if `L1` and `L2` are p and ¬p (in any order)."""
are_complementary(L1::Literal, L2::Literal) = L1 == complement(L2)

"""The literal as a formula (`p` or `¬p`)."""
formula_from_literal(L::Literal) = L.positive ? L.variable : !L.variable

# ─── Clauses and cubes ──────────────────────────────────────────────────────

"""
    LitSet{op}

Set of literals read as a disjunction (`op = :∨`, a **clause**) or as a
conjunction (`op = :∧`, a **cube**). Use the aliases `Clause` and `Cube`:

```julia
C = Clause([Literal(p), Literal(!q)])      # (p ∨ ¬q)
K = Cube([Literal(p), Literal(!q)])        # (p ∧ ¬q)
Clause()                                   # ☐  empty clause  (≡ ⊥)
Cube()                                     # ◯  empty cube    (≡ ⊤)
```
"""
struct LitSet{op}
    literals::Set{Literal}
    LitSet{op}(ls) where {op} = new{op}(Set{Literal}(ls))
    LitSet{op}() where {op}   = new{op}(Set{Literal}())
end
const Clause = LitSet{:∨}
const Cube   = LitSet{:∧}

Base.:(==)(a::LitSet{op}, b::LitSet{op}) where {op} = a.literals == b.literals
Base.hash(c::LitSet{op}, h::UInt) where {op} = hash(c.literals, hash(op, h))
Base.isempty(c::LitSet) = isempty(c.literals)
Base.length(c::LitSet)  = length(c.literals)
Base.in(L::Literal, c::LitSet) = L in c.literals
Base.iterate(c::LitSet, st...) = iterate(c.literals, st...)
Base.isless(a::LitSet, b::LitSet) = isless((length(a), sort!(collect(a.literals))),
                                           (length(b), sort!(collect(b.literals))))

_empty_symbol(::Clause) = "☐"
_empty_symbol(::Cube)   = "◯"
function Base.show(io::IO, c::LitSet{op}) where {op}
    isempty(c)     && return print(io, _empty_symbol(c))
    length(c) == 1 && return print(io, first(c.literals))
    print(io, "(", join(sort!(collect(c.literals)), " $op "), ")")
end

"""`true` if the set contains a literal and its complement."""
has_complementary_literals(c::LitSet) = any(complement(L) in c for L in c)

"""A clause with p and ¬p is always true."""
is_tautological(C::Clause) = has_complementary_literals(C)

"""A cube with p and ¬p is always false."""
is_contradictory(K::Cube) = has_complementary_literals(K)

# ─── Simplification of constants ────────────────────────────────────────────

"""
    simplify_constants(f) -> FormulaPL

Removes ⊤ and ⊥ using

    x ∧ ⊤ ≡ x    x ∧ ⊥ ≡ ⊥    x ∨ ⊤ ≡ ⊤    x ∨ ⊥ ≡ x    ¬⊤ ≡ ⊥    ¬⊥ ≡ ⊤
    ⊥ → x ≡ ⊤    x → ⊤ ≡ ⊤    ⊤ → x ≡ x    x → ⊥ ≡ ¬x
    ⊤ ↔ x ≡ x    ⊥ ↔ x ≡ ¬x   (and symmetrically)

The result is either ⊤, ⊥, or a formula without constants.
"""
simplify_constants(f::FormulaPL) = f            # variables and constants
function simplify_constants(f::Neg_PL)
    g = simplify_constants(f.operand)
    return g isa Top_PL ? ⊥ : g isa Bottom_PL ? ⊤ : !g
end
function simplify_constants(f::And_PL)
    l, r = simplify_constants(f.left), simplify_constants(f.right)
    (l isa Bottom_PL || r isa Bottom_PL) && return ⊥
    return l isa Top_PL ? r : r isa Top_PL ? l : l & r
end
function simplify_constants(f::Or_PL)
    l, r = simplify_constants(f.left), simplify_constants(f.right)
    (l isa Top_PL || r isa Top_PL) && return ⊤
    return l isa Bottom_PL ? r : r isa Bottom_PL ? l : l | r
end
function simplify_constants(f::Imp_PL)
    l, r = simplify_constants(f.left), simplify_constants(f.right)
    (l isa Bottom_PL || r isa Top_PL) && return ⊤
    return l isa Top_PL ? r : r isa Bottom_PL ? !l : Imp_PL(l, r)
end
function simplify_constants(f::Iff_PL)
    l, r = simplify_constants(f.left), simplify_constants(f.right)
    l isa Top_PL    && return r
    r isa Top_PL    && return l
    l isa Bottom_PL && return simplify_constants(!r)
    r isa Bottom_PL && return simplify_constants(!l)
    return Iff_PL(l, r)
end

# ─── Removing implications and moving negations inwards ─────────────────────

"""
    remove_imp(f) -> FormulaPL

Replaces  φ → ψ  by  ¬φ ∨ ψ  and  φ ↔ ψ  by  (¬φ ∨ ψ) ∧ (¬ψ ∨ φ).
"""
remove_imp(f::FormulaPL) = f                    # variables and constants
remove_imp(f::Neg_PL)    = !remove_imp(f.operand)
remove_imp(f::And_PL)    = remove_imp(f.left) & remove_imp(f.right)
remove_imp(f::Or_PL)     = remove_imp(f.left) | remove_imp(f.right)
remove_imp(f::Imp_PL)    = !remove_imp(f.left) | remove_imp(f.right)
function remove_imp(f::Iff_PL)
    l, r = remove_imp(f.left), remove_imp(f.right)
    return (!l | r) & (!r | l)
end

"""
    move_negation_in(f) -> FormulaPL

Negation Normal Form: negations only in front of variables. Uses
¬¬φ ≡ φ, De Morgan's laws, ¬⊤ ≡ ⊥, ¬⊥ ≡ ⊤ (and removes → and ↔ first).
"""
move_negation_in(f::FormulaPL) = f              # variables and constants
move_negation_in(f::And_PL)    = move_negation_in(f.left) & move_negation_in(f.right)
move_negation_in(f::Or_PL)     = move_negation_in(f.left) | move_negation_in(f.right)
move_negation_in(f::Union{Imp_PL, Iff_PL}) = move_negation_in(remove_imp(f))
move_negation_in(f::Neg_PL)    = _negate(f.operand)

# NNF of ¬f
_negate(f::Var_PL)    = !f
_negate(::Top_PL)     = ⊥
_negate(::Bottom_PL)  = ⊤
_negate(f::Neg_PL)    = move_negation_in(f.operand)                  # ¬¬φ ≡ φ
_negate(f::And_PL)    = _negate(f.left) | _negate(f.right)           # De Morgan
_negate(f::Or_PL)     = _negate(f.left) & _negate(f.right)           # De Morgan
_negate(f::Union{Imp_PL, Iff_PL}) = _negate(remove_imp(f))

"""
    to_NNF(f) -> FormulaPL

Negation Normal Form (equivalent to `move_negation_in(remove_imp(f))`).
"""
to_NNF(f::FormulaPL) = move_negation_in(remove_imp(f))

# ─── Distribution ───────────────────────────────────────────────────────────

"""
    dist_and_or(f) -> FormulaPL

Distributes ∨ over ∧ (towards CNF):  (φ ∧ ψ) ∨ χ ≡ (φ ∨ χ) ∧ (ψ ∨ χ).
Expects a formula in NNF.
"""
dist_and_or(f::FormulaPL) = _distribute(f, And_PL, Or_PL)

"""
    dist_or_and(f) -> FormulaPL

Distributes ∧ over ∨ (towards DNF):  (φ ∨ ψ) ∧ χ ≡ (φ ∧ χ) ∨ (ψ ∧ χ).
Expects a formula in NNF.
"""
dist_or_and(f::FormulaPL) = _distribute(f, Or_PL, And_PL)

# Outer: connective that must end up outside; Inner: the one pushed inside
function _distribute(f::FormulaPL, Outer, Inner)
    f isa Union{Imp_PL, Iff_PL} && return _distribute(remove_imp(f), Outer, Inner)
    f isa Outer && return Outer(_distribute(f.left, Outer, Inner), _distribute(f.right, Outer, Inner))
    f isa Inner || return f
    l, r = _distribute(f.left, Outer, Inner), _distribute(f.right, Outer, Inner)
    l isa Outer && return Outer(_distribute(Inner(l.left, r), Outer, Inner),
                                _distribute(Inner(l.right, r), Outer, Inner))
    r isa Outer && return Outer(_distribute(Inner(l, r.left), Outer, Inner),
                                _distribute(Inner(l, r.right), Outer, Inner))
    return Inner(l, r)
end

# ─── From formulas to sets of clauses / cubes, and back ─────────────────────

"""
    extract_clauses_from_CNF(f) -> Set{Clause}

Clauses of a formula in CNF (tautological clauses are discarded).
`⊤` gives no clauses and `⊥` gives the empty clause.
"""
extract_clauses_from_CNF(f::FormulaPL) = _extract(simplify_constants(f), Clause, And_PL, Or_PL)

"""
    extract_cubes_from_DNF(f) -> Set{Cube}

Cubes of a formula in DNF (contradictory cubes are discarded).
`⊥` gives no cubes and `⊤` gives the empty cube.
"""
extract_cubes_from_DNF(f::FormulaPL) = _extract(simplify_constants(f), Cube, Or_PL, And_PL)

_neutral(::Type{Clause}) = ⊤       # the formula with no clauses
_neutral(::Type{Cube})   = ⊥       # the formula with no cubes

function _extract(f::FormulaPL, S::Type{<:LitSet}, Outer, Inner)
    f == _neutral(S) && return Set{S}()
    sets = Set{S}()
    for part in _operands(f, Outer)
        lits = Literal[]
        for g in _operands(part, Inner)
            is_literal(g) || f isa Union{Top_PL, Bottom_PL} ||
                throw(ArgumentError("$f is not in $(S == Clause ? "CNF" : "DNF")"))
            is_literal(g) && push!(lits, Literal(g))
        end
        c = S(lits)
        has_complementary_literals(c) || push!(sets, c)
    end
    return sets
end

"""
    build_CNF_from_clauses(clauses) -> FormulaPL

Conjunction of the clauses (sorted: shorter first). No clauses gives `⊤`; the
empty clause gives `⊥`.
"""
build_CNF_from_clauses(cs) = _build(cs, Clause, ⋀, ⋁)

"""
    build_DNF_from_cubes(cubes) -> FormulaPL

Disjunction of the cubes (sorted: shorter first). No cubes gives `⊥`; the
empty cube gives `⊤`.
"""
build_DNF_from_cubes(ks) = _build(ks, Cube, ⋁, ⋀)

function _build(sets, S, outer, inner)
    isempty(sets) && return _neutral(S)
    any(isempty, sets) && return outer === ⋀ ? ⊥ : ⊤
    return outer([inner(map(formula_from_literal, sort!(collect(c.literals)))) for c in sort!(collect(sets))])
end

# ─── Main conversions ───────────────────────────────────────────────────────

"""
    to_CNF(f) -> FormulaPL

Conjunctive Normal Form, equivalent to `f`:

    (p → q) ∧ (q → r)   ⟶   (¬p ∨ q) ∧ (¬q ∨ r)
"""
to_CNF(f::FormulaPL) = build_CNF_from_clauses(extract_clauses_from_CNF(dist_and_or(to_NNF(simplify_constants(f)))))

"""
    to_DNF(f) -> FormulaPL

Disjunctive Normal Form, equivalent to `f`:

    (p ∧ q) → r   ⟶   ¬p ∨ ¬q ∨ r
"""
to_DNF(f::FormulaPL) = build_DNF_from_cubes(extract_cubes_from_DNF(dist_or_and(to_NNF(simplify_constants(f)))))

"""
    to_CF(f) -> Vector{Clause}
    to_CF(Γ) -> Vector{Clause}

Clausal form: the (sorted) clauses of the CNF of `f`, or of all the formulas of
`Γ`. Tautological clauses (with p and ¬p) are left out, so a tautology gives no
clauses; `⊥` gives `[☐]`. A contradiction is not detected: `p ∧ ¬p` gives `[p, ¬p]`
(DPLL or resolution show that the clauses are unsatisfiable).
"""
to_CF(f::FormulaPL) = sort!(collect(extract_clauses_from_CNF(to_CNF(f))))
function to_CF(Γ::AbstractVector)
    S = Set{Clause}()
    foreach(f -> union!(S, extract_clauses_from_CNF(to_CNF(f))), Γ)   # (one set: linear in the number of formulas)
    return sort!(collect(S))
end
