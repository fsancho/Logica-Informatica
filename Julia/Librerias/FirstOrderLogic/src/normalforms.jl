# ════════════════════════════════════════════════════════════════════════════
#  NORMAL FORMS · NNF, prenex, Skolem, CNF and clausal form
# ════════════════════════════════════════════════════════════════════════════
#
#   f ──remove_imp──▶ ──move_negation_in──▶ NNF ──rename──▶ ──to_Px──▶ prenex
#     ──to_Sk──▶ Skolem form ──remove_∀_prefix──▶ matrix ──to_cnf──▶ ──to_clauses──▶ clauses
#
# No global counters: fresh names (renamed variables, Skolem symbols) are chosen
# so that they do not clash with the symbols already present.

# ─── Implications and negations ─────────────────────────────────────────────

"""
    remove_imp(f)

Replaces φ → ψ by ¬φ ∨ ψ and φ ↔ ψ by (¬φ ∨ ψ) ∧ (¬ψ ∨ φ).
"""
remove_imp(f::Predicate_FOL)    = f
remove_imp(f::NotFOL)           = NotFOL(remove_imp(f.operand))
remove_imp(f::AndFOL)           = AndFOL(remove_imp(f.left), remove_imp(f.right))
remove_imp(f::OrFOL)            = OrFOL(remove_imp(f.left), remove_imp(f.right))
remove_imp(f::ImpliesFOL)       = OrFOL(NotFOL(remove_imp(f.left)), remove_imp(f.right))
remove_imp(f::IffFOL)           = (l = remove_imp(f.left); r = remove_imp(f.right); AndFOL(OrFOL(NotFOL(l), r), OrFOL(NotFOL(r), l)))
remove_imp(f::T) where {T <: QuantifierFOL} = T(f.var, remove_imp(f.body))

"""
    move_negation_in(f)        (also `move_!_in`)

Negation Normal Form: negations only in front of atoms. Uses ¬¬φ ≡ φ,
De Morgan, ¬∀x φ ≡ ∃x ¬φ, ¬∃x φ ≡ ∀x ¬φ (and removes → and ↔ first).
"""
move_negation_in(f::Predicate_FOL) = f
move_negation_in(f::AndFOL)        = AndFOL(move_negation_in(f.left), move_negation_in(f.right))
move_negation_in(f::OrFOL)         = OrFOL(move_negation_in(f.left), move_negation_in(f.right))
move_negation_in(f::Union{ImpliesFOL, IffFOL}) = move_negation_in(remove_imp(f))
move_negation_in(f::T) where {T <: QuantifierFOL} = T(f.var, move_negation_in(f.body))
move_negation_in(f::NotFOL)        = _negate(f.operand)
_negate(f::Predicate_FOL) = NotFOL(f)
_negate(f::NotFOL)        = move_negation_in(f.operand)
_negate(f::AndFOL)        = OrFOL(_negate(f.left), _negate(f.right))
_negate(f::OrFOL)         = AndFOL(_negate(f.left), _negate(f.right))
_negate(f::Union{ImpliesFOL, IffFOL}) = _negate(remove_imp(f))
_negate(f::Forall)        = Exists(f.var, _negate(f.body))
_negate(f::Exists)        = Forall(f.var, _negate(f.body))
const move_!_in = move_negation_in

"""`to_NNF(f)`: Negation Normal Form (same as `move_negation_in(remove_imp(f))`)."""
to_NNF(f::FOLFormula) = move_negation_in(remove_imp(f))

# ─── Renaming bound variables ───────────────────────────────────────────────

"""
    rename_vars(f)

Renames bound variables so that every quantifier binds a different variable,
distinct from the free ones. Variables keep their name when possible:
`∀x P(x) ∧ ∃x Q(x)` becomes `∀x P(x) ∧ ∃x_1 Q(x_1)`.
"""
function rename_vars(f::FOLFormula)
    used = Set{Var_FOL}(free_vars(f))
    return _rename(f, used)
end
_rename(f::Predicate_FOL, used) = f
_rename(f::NotFOL, used) = NotFOL(_rename(f.operand, used))
_rename(f::T, used) where {T <: BinaryFOL} = (l = _rename(f.left, used); T(l, _rename(f.right, used)))
function _rename(f::T, used) where {T <: QuantifierFOL}
    y = f.var in used ? fresh_var(f.var, used ∪ all_vars(f)) : f.var
    push!(used, y)
    body = y == f.var ? f.body : substitute_var(f.body, f.var, y)
    return T(y, _rename(body, used))
end

# ─── Prenex form ────────────────────────────────────────────────────────────
#
# After NNF and renaming, every quantifier can be moved to the front as long as
# a quantifier stays after the quantifiers that contain it. Among those orders,
# `to_Px` chooses one that minimises the arity of the Skolem functions (number
# of ∀ before each ∃), computed exactly in polynomial time (see `_best_order`),
# never by trying the n! permutations.

struct _Q
    kind::Symbol            # :forall / :exists
    var::Var_FOL
    parent::Int             # index of the enclosing quantifier (0 = none)
end

function _quantifiers(f)
    qs = _Q[]
    walk(g::Predicate_FOL, p) = nothing
    walk(g::NotFOL, p)        = walk(g.operand, p)
    walk(g::BinaryFOL, p)     = (walk(g.left, p); walk(g.right, p))
    walk(g::QuantifierFOL, p) = (push!(qs, _Q(g isa Forall ? :forall : :exists, g.var, p)); walk(g.body, length(qs)))
    walk(f, 0)
    return qs
end

"""Matrix of a formula: the formula without its quantifiers."""
extract_matrix(f::Predicate_FOL) = f
extract_matrix(f::NotFOL) = NotFOL(extract_matrix(f.operand))
extract_matrix(f::T) where {T <: BinaryFOL} = T(extract_matrix(f.left), extract_matrix(f.right))
extract_matrix(f::QuantifierFOL) = extract_matrix(f.body)

_available(qs, placed) = [i for i in eachindex(qs) if !(i in placed) && (qs[i].parent == 0 || qs[i].parent in placed)]

# Best order (minimum Skolem arity). Placing the quantifiers is a scheduling
# problem with tree precedences: each ∀ takes time 1, each ∃ takes time 0 and
# has weight 1, and the Skolem arity is Σ (completion time of each ∃). That is
# 1|outtree|Σ wⱼCⱼ, solved exactly by Horn's algorithm (1972): repeatedly merge
# the non-root group with the largest ratio w/p into the group of its parent,
# then order the roots by decreasing ratio. Cost O(n²).
function _best_order(qs)
    n = length(qs)
    group = collect(1:n)                                   # node ⇒ group id
    seq = [[i] for i in 1:n]
    w = [q.kind === :exists ? 1 : 0 for q in qs]
    p = [q.kind === :forall ? 1 : 0 for q in qs]
    alive = trues(n)
    root(g) = qs[seq[g][1]].parent == 0
    better(a, b) = w[a] * p[b] > w[b] * p[a] || (w[a] * p[b] == w[b] * p[a] && seq[a][1] < seq[b][1])
    while true
        cands = [g for g in 1:n if alive[g] && !root(g)]
        isempty(cands) && break
        g = reduce((a, b) -> better(a, b) ? a : b, cands)
        h = group[qs[seq[g][1]].parent]                     # group containing the parent
        append!(seq[h], seq[g]); w[h] += w[g]; p[h] += p[g]
        foreach(i -> group[i] = h, seq[g]); alive[g] = false
    end
    roots = sort!([g for g in 1:n if alive[g]], lt = better)
    return reduce(vcat, (seq[g] for g in roots); init = Int[])
end

_build(qs, order, matrix) = foldr((i, b) -> (qs[i].kind === :forall ? Forall : Exists)(qs[i].var, b), order; init = matrix)

"""
    to_Px(f) -> FOLFormula

Prenex form of `f` (after NNF and renaming) whose Skolem form has functions of
minimum arity.

    to_Px(∀x P(x) → ∃y Q(y))   ⟶   ∃x ∃y (¬P(x) ∨ Q(y))
"""
function to_Px(f::FOLFormula)
    g = rename_vars(to_NNF(f))
    qs = _quantifiers(g)
    return _build(qs, _best_order(qs), extract_matrix(g))
end

"""
    prenex_forms(f) -> Vector{FOLFormula}

All the prenex forms obtained by moving the quantifiers of (the NNF of) `f` to
the front in any order compatible with their nesting. Their number can grow
very fast: use it with few quantifiers.
"""
function prenex_forms(f::FOLFormula)
    g = rename_vars(to_NNF(f))
    qs, m = _quantifiers(g), extract_matrix(g)
    out = FOLFormula[]
    gen(placed) = (av = _available(qs, placed);
                   isempty(av) ? push!(out, _build(qs, placed, m)) : foreach(i -> gen([placed; i]), av))
    gen(Int[])
    return out
end

"""
    skolem_arity(f) -> Int

For a prenex formula, the sum over its ∃ of the number of ∀ before them (the
total arity of the Skolem functions it will produce).
"""
function skolem_arity(f::FOLFormula)
    n, tot = 0, 0
    while f isa QuantifierFOL
        f isa Forall ? (n += 1) : (tot += n)
        f = f.body
    end
    return tot
end

"""
    prenex_forms_sorted(f) -> Vector{Tuple{FOLFormula, Int}}

The prenex forms of `f` with their Skolem arity, sorted by arity.
"""
prenex_forms_sorted(f::FOLFormula) = sort!([(g, skolem_arity(g)) for g in prenex_forms(f)], by = last)

"""`true` if all the quantifiers of `f` are at the front."""
is_prenex(f::FOLFormula) = f isa QuantifierFOL ? is_prenex(f.body) : isempty(_quantifiers(f))

# ─── Skolem form ────────────────────────────────────────────────────────────

# Skolem names sk1, sk2, … not used by any symbol of the input
function _skolem_namer(x)
    sig = signature(x)
    used = Set{String}(c.name for c in sig.constants) ∪ keys(sig.functions) ∪ keys(sig.predicates)
    k = Ref(0)
    return () -> (while true; k[] += 1; n = "sk$(k[])"; n in used || return n; end)
end

_skolemize(f::FOLFormula, univ, next) = f                     # quantifier-free part
_skolemize(f::Forall, univ, next) = Forall(f.var, _skolemize(f.body, [univ; f.var], next))
function _skolemize(f::Exists, univ, next)
    name = next()
    t = isempty(univ) ? Const_FOL(name) : Func_FOL(name, Term[univ...])
    return _skolemize(substitute_var(f.body, f.var, t), univ, next)
end

"""
    to_Sk(f)  -> FOLFormula
    to_Sk(Γ)  -> Vector{FOLFormula}

Skolem form: prenex form (`to_Px`) whose existential quantifiers are replaced
by new constants / functions of the preceding universal variables
(`sk1`, `sk2`, …, never clashing with existing symbols). For a set `Γ` all the
formulas are skolemized together, so different formulas get different symbols.

    to_Sk(∀x ∃y R(x, y))   ⟶   ∀x R(x, sk1(x))
"""
function to_Sk(f::FOLFormula; _next = _skolem_namer(f))
    g = is_prenex(f) ? f : to_Px(f)
    return _skolemize(g, Var_FOL[], _next)
end
function to_Sk(Γ::AbstractVector)
    next = _skolem_namer(Γ)
    return FOLFormula[to_Sk(f; _next = next) for f in Γ]
end

"""`true` if `f` is in Skolem form: prenex and only universal quantifiers."""
is_Sk_form(f::FOLFormula) = f isa Forall ? is_Sk_form(f.body) : isempty(_quantifiers(f))

"""`true` if `f` contains an existential quantifier."""
has_∃(f::FOLFormula) = any(q -> q.kind === :exists, _quantifiers(f))

"""Removes the universal quantifiers at the front (they are implicit in clauses)."""
remove_∀_prefix(f::FOLFormula) = f isa Forall ? remove_∀_prefix(f.body) : f

# ─── CNF and clauses ────────────────────────────────────────────────────────

"""
    to_cnf(f)

Conjunctive normal form of a quantifier-free formula (NNF, then ∨ distributed
over ∧).
"""
to_cnf(f::FOLFormula) = _dist(to_NNF(f))
_dist(f::FOLFormula) = f
_dist(f::AndFOL) = AndFOL(_dist(f.left), _dist(f.right))
function _dist(f::OrFOL)
    l, r = _dist(f.left), _dist(f.right)
    l isa AndFOL && return AndFOL(_dist(OrFOL(l.left, r)), _dist(OrFOL(l.right, r)))
    r isa AndFOL && return AndFOL(_dist(OrFOL(l, r.left)), _dist(OrFOL(l, r.right)))
    return OrFOL(l, r)
end

"""
    Literal(atom, positive)

An atom (`positive = true`) or its negation.
"""
struct Literal
    atom::Predicate_FOL
    positive::Bool
end
Literal(f::Predicate_FOL) = Literal(f, true)
Literal(f::NotFOL) = f.operand isa Predicate_FOL ? Literal(f.operand, false) :
                     throw(ArgumentError("$f is not a literal"))
Literal(f::FOLFormula) = throw(ArgumentError("$f is not a literal"))
Base.:(==)(a::Literal, b::Literal) = a.positive == b.positive && a.atom == b.atom
Base.hash(L::Literal, h::UInt) = hash((L.atom, L.positive), h)
Base.show(io::IO, L::Literal) = !L.positive && is_equality(L.atom) ? print(io, L.atom.args[1], " ≠ ", L.atom.args[2]) :
                                print(io, L.positive ? "" : "¬", L.atom)
Base.isless(a::Literal, b::Literal) = isless((string(a.atom), !a.positive), (string(b.atom), !b.positive))
"""`complement(L)`: the opposite literal (P(a) ↔ ¬P(a))."""
complement(L::Literal) = Literal(L.atom, !L.positive)
"""`formula_from_literal(L)`: the literal as a formula (the atom, or its negation)."""
formula_from_literal(L::Literal) = L.positive ? L.atom : NotFOL(L.atom)

"""
    Clause(literals)

Set of literals read as their disjunction; its variables are implicitly
universally quantified. `Clause()` is the empty clause ☐.
"""
struct Clause
    literals::Set{Literal}
    Clause(ls) = new(Set{Literal}(ls))
    Clause() = new(Set{Literal}())
end
Base.:(==)(a::Clause, b::Clause) = a.literals == b.literals
Base.hash(c::Clause, h::UInt) = hash(c.literals, hash(:Clause, h))
Base.isempty(c::Clause) = isempty(c.literals)
Base.length(c::Clause) = length(c.literals)
Base.iterate(c::Clause, st...) = iterate(c.literals, st...)
Base.in(L::Literal, c::Clause) = L in c.literals
Base.isless(a::Clause, b::Clause) = isless((length(a), sort!(collect(a.literals))), (length(b), sort!(collect(b.literals))))
function Base.show(io::IO, c::Clause)
    isempty(c) && return print(io, "☐")
    length(c) == 1 && return print(io, first(c.literals))
    print(io, "(", join(sort!(collect(c.literals)), " ∨ "), ")")
end
"""`true` if the clause contains an atom and its negation."""
is_tautological(c::Clause) = any(complement(L) in c for L in c)
"""All the variables of a clause."""
free_vars(c::Clause) = reduce(∪, (free_vars(L.atom) for L in c); init = Set{Var_FOL}())

"""
    to_clauses(f) -> Set{Clause}

Clauses of a universal formula (Skolem form, or its matrix). Tautological
clauses are discarded.

    to_clauses(to_Sk(f))
    f |> to_Px |> to_Sk |> remove_∀_prefix |> to_clauses
"""
function to_clauses(f::FOLFormula)
    has_∃(f) && throw(ArgumentError("to_clauses: the formula contains ∃; use to_Sk first"))
    m = remove_∀_prefix(f)
    is_Sk_form(m) || (m = remove_∀_prefix(to_Px(m)))       # universal, not prenex
    out = Set{Clause}()
    for part in _parts(to_cnf(m), AndFOL)
        lits = [Literal(g) for g in _parts(part, OrFOL)]
        c = Clause(lits)
        is_tautological(c) || push!(out, c)
    end
    return out
end
# all the operands of a chain of ∧ (or ∨), however it is grouped
_parts(f::T, ::Type{T}) where {T <: Union{AndFOL, OrFOL}} = [_parts(f.left, T); _parts(f.right, T)]
_parts(f::FOLFormula, ::Type) = FOLFormula[f]

"""
    to_CF(f) / to_CF(Γ) -> Vector{Clause}

Clausal form of a sentence or of a set of sentences: Skolem form (jointly for
the whole set) and clauses, sorted.
"""
to_CF(f::FOLFormula) = sort!(collect(to_clauses(to_Sk(f))))
function to_CF(Γ::AbstractVector)
    S = Set{Clause}()
    foreach(g -> union!(S, to_clauses(g)), to_Sk(Γ))      # (one set: linear in the number of formulas)
    return sort!(collect(S))
end

# ─── Compatibility ──────────────────────────────────────────────────────────

"""
    reset_counters!()   reset_skolem_counter!()   reset_var_rename_counter!()   reset_TS_constant_counter!()

Kept for compatibility with version 1: version 2 has no global counters (new
names are chosen to avoid the existing ones), so they do nothing.
"""
reset_counters!() = nothing
"""`reset_skolem_counter!()`: does nothing (kept from version 1; see `reset_counters!`)."""
reset_skolem_counter!() = nothing
"""`reset_var_rename_counter!()`: does nothing (kept from version 1; see `reset_counters!`)."""
reset_var_rename_counter!() = nothing
"""`reset_TS_constant_counter!()`: does nothing (kept from version 1; see `reset_counters!`)."""
reset_TS_constant_counter!() = nothing
