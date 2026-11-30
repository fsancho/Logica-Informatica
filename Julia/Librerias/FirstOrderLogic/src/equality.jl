# ════════════════════════════════════════════════════════════════════════════
#  EQUALITY · the predicate = (identity of the universe)
# ════════════════════════════════════════════════════════════════════════════
#
# Equality is the atom `s = t` (`Predicate_FOL("=", [s, t])`, built with `s ≐ t` or read by `parse_formula`).
# Its meaning does not depend on the structure: it is always the identity of the universe, so
# `eval_formula` evaluates it directly, it is not part of the signature and an `LStructure` does not
# declare it.
#
# The algorithms treat it with their own rules (congruence in the tableaux, paramodulation in
# resolution). `equality_axioms` gives the classical alternative (the axioms of equality added to the
# premises): explained in theory, useful to compare and to check the results on small problems, but
# far too inefficient to be the method.

_conj(fs) = foldl(AndFOL, fs)
_forall(vs, f) = foldr((v, b) -> Forall(v, b), vs; init = f)

"""
    equality_axioms(Γ) -> Vector{FOLFormula}

The axioms of equality for the signature of `Γ` (a formula or a collection of formulas):
reflexivity, symmetry, transitivity and, for every function `f/n` and every predicate `P/n` of the
signature, substitutivity:

    ∀x1…∀xn ∀y1…∀yn (x1 = y1 ∧ … ∧ xn = yn → f(x1, …, xn) = f(y1, …, yn))
    ∀x1…∀xn ∀y1…∀yn (x1 = y1 ∧ … ∧ xn = yn ∧ P(x1, …, xn) → P(y1, …, yn))

With them, the algorithms that do not know equality (as if `=` were one more predicate) give the
right answer: `RES_SAT([Γ; equality_axioms(Γ)])`. It is the classical method and it is very
inefficient; the library's algorithms treat equality with their own rules.

```julia
Γ = [parse_formula("a = b"), parse_formula("P(a)"), parse_formula("¬P(b)")]
equality_axioms(Γ)      # reflexivity, symmetry, transitivity, substitutivity for P
```
"""
function equality_axioms(Γ)
    sig = signature(Γ)
    x, y, z = Var_FOL("x"), Var_FOL("y"), Var_FOL("z")
    axioms = FOLFormula[
        Forall(x, x ≐ x),
        _forall([x, y], ImpliesFOL(x ≐ y, y ≐ x)),
        _forall([x, y, z], ImpliesFOL(AndFOL(x ≐ y, y ≐ z), x ≐ z)),
    ]
    fresh(n, s) = [Var_FOL("$s$i") for i in 1:n]
    for (f, n) in sort!(collect(sig.functions); by = first)
        xs, ys = fresh(n, "x"), fresh(n, "y")
        push!(axioms, _forall([xs; ys], ImpliesFOL(_conj(xs .≐ ys), Func_FOL(f, xs) ≐ Func_FOL(f, ys))))
    end
    for (P, n) in sort!(collect(sig.predicates); by = first)
        n == 0 && continue
        xs, ys = fresh(n, "x"), fresh(n, "y")
        push!(axioms, _forall([xs; ys], ImpliesFOL(AndFOL(_conj(xs .≐ ys), Predicate_FOL(P, xs)), Predicate_FOL(P, ys))))
    end
    return axioms
end

# ─── Congruence closure (tableaux) ──────────────────────────────────────────
#
# A tableau works with ground formulas (γ instantiates with ground terms of the branch), so a branch is
# contradictory modulo equality exactly when the congruence closure of its literals finds it:
#   · s ≠ t with s and t in the same class (also t ≠ t);
#   · P(s1, …, sn) and ¬P(t1, …, tn) with si and ti in the same class.
# Classes: the equalities s = t of the branch, closed under congruence (if ai ~ bi then f(a…) ~ f(b…)).

_subterms!(acc, t::Func_FOL) = (foreach(a -> _subterms!(acc, a), t.args); t in acc || push!(acc, t); acc)
_subterms!(acc, t::Term) = (t in acc || push!(acc, t); acc)

_term_key(t::Term) = (_term_size(t), string(t))         # representative of a class: the smallest term
_term_size(t::Func_FOL) = 1 + sum(_term_size, t.args; init = 0)
_term_size(::Term) = 1

"""
    _congruence(eqs, terms) -> find

Congruence closure of the ground equalities `eqs` (pairs of terms) over the terms `terms` (closed under
subterms here). Returns `find`, which gives the representative (the smallest term) of the class of a term.
"""
function _congruence(eqs, terms)
    all_terms = Term[]
    foreach(t -> _subterms!(all_terms, t), terms)
    foreach(((s, t),) -> (_subterms!(all_terms, s); _subterms!(all_terms, t)), eqs)
    parent = Dict{Term, Term}(t => t for t in all_terms)
    find(t) = (p = get!(parent, t, t); p == t ? t : (r = find(p); parent[t] = r; r))
    function union!(a, b)
        ra, rb = find(a), find(b)
        ra == rb && return false
        _term_key(ra) <= _term_key(rb) ? (parent[rb] = ra) : (parent[ra] = rb)
        return true
    end
    foreach(((s, t),) -> union!(s, t), eqs)
    changed = true
    while changed                                           # congruence: equal arguments, equal values
        changed = false
        table = Dict{Any, Term}()
        for t in all_terms
            t isa Func_FOL || continue
            key = (t.name, map(find, t.args)...)
            haskey(table, key) ? (changed |= union!(t, table[key])) : (table[key] = t)
        end
    end
    return find
end

_literal_atom(F) = F isa NotFOL ? F.operand : F
_is_literal(F) = F isa Predicate_FOL || (F isa NotFOL && F.operand isa Predicate_FOL)

"""
    congruence_conflict(lits) -> Vector{FOLFormula} or nothing

Are the ground literals `lits` (atoms and negated atoms, equalities among them) contradictory modulo
equality? If so, returns literals of `lits` that already are: the positive equalities and the
conflicting literals (`s ≠ t` with s, t in the same class; or `P(…)` and `¬P(…)` with arguments in
the same classes; or `t ≠ t` alone). Used by the tableaux (closing a branch) and by Gilmore's
procedure with equality (the negation of the result is a clause valid in the theory of equality).
"""
function congruence_conflict(lits)
    lits = [F for F in lits if _is_literal(F)]
    eq_lits = [F for F in lits if F isa Predicate_FOL && is_equality(F)]
    for F in lits                                           # t ≠ t needs no equality
        F isa NotFOL && is_equality(F.operand) && F.operand.args[1] == F.operand.args[2] && return FOLFormula[F]
    end
    terms = Term[]
    foreach(F -> foreach(a -> _subterms!(terms, a), _literal_atom(F).args), lits)
    find = _congruence([(F.args[1], F.args[2]) for F in eq_lits], terms)
    for F in lits
        F isa NotFOL && is_equality(F.operand) || continue
        find(F.operand.args[1]) == find(F.operand.args[2]) && return FOLFormula[eq_lits; F]
    end
    pos = [F for F in lits if F isa Predicate_FOL && !is_equality(F)]
    for F in lits
        (F isa NotFOL && !is_equality(F.operand)) || continue
        A = F.operand
        for P in pos
            P.name == A.name && length(P.args) == length(A.args) || continue
            all(i -> find(P.args[i]) == find(A.args[i]), eachindex(P.args)) && return FOLFormula[eq_lits; P; F]
        end
    end
    return nothing
end

"""Contradiction of a branch modulo equality (the reason, or `nothing`)."""
function _equality_closure(Fs)
    lits = [F for F in Fs if _is_literal(F)]
    any(F -> is_equality(_literal_atom(F)), lits) || return nothing
    c = congruence_conflict(lits)
    c === nothing && return nothing
    F = c[end]
    length(c) == 1 && return "$F (every term is equal to itself)"
    is_equality(F.operand) && return "$F, but $(F.operand.args[1]) = $(F.operand.args[2]) follows from the equalities of the branch"
    return "$(c[end-1]) and $F, with equal arguments by the equalities of the branch"
end

"""
Model of an open branch with equality: the ground terms of the branch divided by the congruence of its
equalities (each class named by its smallest term); atoms are true for the classes of their arguments.
"""
function _quotient_model(Fs)
    lits = [F for F in Fs if _is_literal(F)]
    eqs = [(F.args[1], F.args[2]) for F in lits if F isa Predicate_FOL && is_equality(F)]
    terms = Term[]
    foreach(F -> _ground_terms!(terms, F), Fs)
    isempty(terms) && push!(terms, Const_FOL("c0"))
    find = _congruence(eqs, terms)
    rep(t) = string(find(t))
    U = Set{Any}(rep(t) for t in terms)
    d0 = rep(first(sort(terms; by = _term_key)))
    preds = Dict{String, Set{Tuple}}()
    for F in lits
        F isa Predicate_FOL && !is_equality(F) && push!(get!(preds, F.name, Set{Tuple}()), Tuple(rep(a) for a in F.args))
    end
    sig = signature(Fs)
    funcs = Dict{String, Dict{Tuple, Any}}()
    for (fname, n) in sig.functions
        tab = Dict{Tuple, Any}()
        for t in terms
            t isa Func_FOL && t.name == fname && (tab[Tuple(rep(a) for a in t.args)] = rep(t))
        end
        for args in Iterators.product(ntuple(_ -> collect(U), n)...)
            haskey(tab, args) || (tab[args] = d0)
        end
        funcs[fname] = tab
    end
    consts = Dict{String, Any}()
    for t in terms
        t isa Const_FOL && (consts[t.name] = rep(t))
    end
    for c in sig.constants
        consts[c.name] = rep(c)
    end
    return LStructure(U, preds, funcs, consts)
end

# ─── Paramodulation (resolution) ────────────────────────────────────────────
#
#   Paramodulation:  C₁ ∨ l = r ,  C₂ ∨ L[u]   ⊢   (C₁ ∨ C₂ ∨ L[r])σ     σ = UMG(l, u), u not a variable
#                    (each equality is used in both directions; the clauses are renamed apart)
#   Reflexivity:     C ∨ s ≠ t                 ⊢   Cσ                     σ = UMG(s, t)
#                    (the same as resolving with x = x)
#
# With resolution and factoring, they form a refutationally complete calculus for first-order logic with
# equality (no paramodulation into variables is needed). A clause with a literal t = t is a tautology.

# Non-variable subterms of a term, each with a function that rebuilds the term with that subterm replaced.
function _positions(t::Term)
    t isa Var_FOL && return Tuple{Term, Function}[]
    out = Tuple{Term, Function}[(t, r -> r)]
    if t isa Func_FOL
        for (i, a) in enumerate(t.args), (u, put) in _positions(a)
            push!(out, (u, r -> Func_FOL(t.name, Term[t.args[1:i-1]; put(r); t.args[i+1:end]])))
        end
    end
    return out
end

# In a literal: also the argument i where the subterm is and whether it is that whole argument (root).
function _positions(L::Literal)
    out = Tuple{Term, Function, Int, Bool}[]
    A = L.atom
    for (i, a) in enumerate(A.args), (u, put) in _positions(a)
        push!(out, (u, r -> Literal(Predicate_FOL(A.name, Term[A.args[1:i-1]; put(r); A.args[i+1:end]]), L.positive),
                    i, u === a))
    end
    return out
end

"""`_eq_tautology(C)`: does the clause contain a literal t = t?"""
_eq_tautology(c::Clause) = any(L -> L.positive && is_equality(L.atom) && L.atom.args[1] == L.atom.args[2], c.literals)

"""
    paramodulants(C₁, C₂; ordered = false) -> Vector{(Clause, Substitution, Literal, Literal)}

Paramodulants of an equality of `C₁` into `C₂` (renamed apart): for each positive literal `l = r` of
`C₁` (and `r = l`) and each non-variable subterm `u` of a literal `L` of `C₂` with σ = UMG(l, u), the
clause (C₁ ∖ {l = r} ∪ C₂ ∖ {L} ∪ {L[u := r]})σ. Also returns the equality and the literal used.

With `ordered = true`, **ordered paramodulation** (as in the superposition calculus): only from the
larger side of the equality (lσ is not smaller than rσ in the order [`kbo_greater`](@ref)) and, when `L`
is itself an equality s = t (or s ≠ t), only into its larger side. Far fewer clauses, and still complete
together with [`equality_factors`](@ref).
"""
function paramodulants(c1::Clause, c2::Clause; ordered::Bool = false)
    d = rename_apart(c2, free_vars(c1))
    out = Tuple{Clause, Substitution, Literal, Literal}[]
    for E in sort!(collect(c1.literals))
        (E.positive && is_equality(E.atom)) || continue
        s, t = E.atom.args
        for (l, r) in ((s, t), (t, s))
            for K in sort!(collect(d.literals)), (u, put, i, _) in _positions(K)
                σ = UMG(l, u)
                σ === nothing && continue
                if ordered
                    lσ, rσ = apply_substitution(l, σ), apply_substitution(r, σ)
                    (lσ == rσ || kbo_greater(rσ, lσ)) && continue
                    if is_equality(K.atom)                     # only into the larger side of an equality
                        a, b = apply_substitution(K.atom.args[i], σ), apply_substitution(K.atom.args[3 - i], σ)
                        kbo_greater(b, a) && continue
                    end
                end
                lits = [setdiff(c1.literals, (E,))..., setdiff(d.literals, (K,))..., put(r)]
                R = _normalize(apply_substitution(Clause(lits), σ))
                push!(out, (R, σ, E, K))
            end
        end
    end
    return out
end

"""
    reflexivity_resolvents(C) -> Vector{(Clause, Substitution, Literal)}

For each literal `s ≠ t` of `C` such that `s` and `t` unify with σ, the clause (C ∖ {s ≠ t})σ (resolution
with the reflexivity axiom x = x).
"""
function reflexivity_resolvents(c::Clause)
    out = Tuple{Clause, Substitution, Literal}[]
    for L in sort!(collect(c.literals))
        (!L.positive && is_equality(L.atom)) || continue
        σ = UMG(L.atom.args[1], L.atom.args[2])
        σ === nothing && continue
        push!(out, (_normalize(apply_substitution(Clause(collect(setdiff(c.literals, (L,)))), σ)), σ, L))
    end
    return out
end

# ─── Term order, equality factoring and demodulation ───────────────────────
#
# Ordered paramodulation needs an order of terms that is well founded, stable under substitutions and
# total on ground terms: the Knuth–Bendix order (KBO) with weight 1 for every symbol and variable, and the
# symbols ordered by arity and then by name. It also orients equalities for demodulation: with it the
# associativity (x·y)·z = x·(y·z) is used from left to right.
#
#   Equality factoring:  C ∨ s = t ∨ s' = t'   ⊢   (C ∨ t ≠ t' ∨ s' = t')σ     σ = UMG(s, s'), sσ not smaller than tσ
#   Demodulation:        l = r (unit, l ≻ r),  C[lθ]   ⟹   C[rθ]   (C is replaced: a simplification, not an inference)

_kbo_symbol(t::Func_FOL) = (length(t.args), t.name)
_kbo_symbol(t::Const_FOL) = (0, t.name)
_varcount!(d, t::Var_FOL) = (d[t.name] = get(d, t.name, 0) + 1; d)
_varcount!(d, t::Func_FOL) = (foreach(a -> _varcount!(d, a), t.args); d)
_varcount!(d, ::Term) = d

"""
    kbo_greater(s, t) -> Bool

Knuth–Bendix order of terms (weight 1 for every symbol and variable; symbols ordered by arity and then
by name): `s ≻ t` if every variable occurs in `s` at least as often as in `t` and `s` is heavier or,
with the same weight, has a greater head symbol or, with the same head, a greater first different
argument. If `s ≻ t`, then `sσ ≻ tσ` for every substitution σ. Used by ordered paramodulation and by
demodulation.

```julia
x = Var_FOL("x")
kbo_greater(Func_FOL("f", [Func_FOL("f", [x])]), Func_FOL("f", [x]))     # true
```
"""
function kbo_greater(s::Term, t::Term)
    (s == t || s isa Var_FOL) && return false
    cs, ct = _varcount!(Dict{String, Int}(), s), _varcount!(Dict{String, Int}(), t)
    all(((x, n),) -> get(cs, x, 0) >= n, ct) || return false
    ws, wt = _term_size(s), _term_size(t)
    ws != wt && return ws > wt
    t isa Var_FOL && return false
    ps, pt = _kbo_symbol(s), _kbo_symbol(t)
    ps != pt && return ps > pt
    for (a, b) in zip(s.args, t.args)
        a == b || return kbo_greater(a, b)
    end
    return false
end

"""
    equality_factors(C) -> Vector{(Clause, Substitution)}

Equality factoring: for two positive equalities `s = t` and `s' = t'` of `C` with σ = UMG(s, s') and
sσ not smaller than tσ, the clause (C ∖ {s = t} ∪ {t ≠ t'})σ. Needed, together with ordered
paramodulation, for completeness.
"""
function equality_factors(c::Clause)
    out = Tuple{Clause, Substitution}[]
    eqs = [L for L in sort!(collect(c.literals)) if L.positive && is_equality(L.atom)]
    for E1 in eqs, E2 in eqs
        E1 == E2 && continue
        a1, a2 = E1.atom.args, E2.atom.args
        for (s, t) in ((a1[1], a1[2]), (a1[2], a1[1])), (s2, t2) in ((a2[1], a2[2]), (a2[2], a2[1]))
            σ = UMG(s, s2)
            σ === nothing && continue
            sσ, tσ = apply_substitution(s, σ), apply_substitution(t, σ)
            (sσ == tσ || kbo_greater(tσ, sσ)) && continue
            lits = [setdiff(c.literals, (E1,))..., Literal(Predicate_FOL("=", Term[t, t2]), false)]
            push!(out, (_normalize(apply_substitution(Clause(lits), σ)), σ))
        end
    end
    return unique(first, out)
end

"""Orientation `(l, r)` (with `l ≻ r`) of a unit clause `l = r` usable for demodulation, or `nothing`."""
function _demodulator(c::Clause)
    length(c) == 1 || return nothing
    L = first(c.literals)
    (L.positive && is_equality(L.atom)) || return nothing
    s, t = L.atom.args
    kbo_greater(s, t) && return (s, t)
    kbo_greater(t, s) && return (t, s)
    return nothing
end

# One rewriting step of `c` with the demodulators `ds` (vector of (clause, l, r)): (new clause, demodulator, θ)
# or nothing. A whole side s of a positive equality s = t is only rewritten if rθ ≺ t: then the step is a
# simplification (the instance of the demodulator is smaller than the clause), and a unit equality is
# never rewritten by itself.
function _demodulate_once(c::Clause, ds)
    for L in sort!(collect(c.literals)), (u, put, i, root) in _positions(L)
        for (D, l, r) in ds
            D == c && continue
            θ = _match(l, u, Dict{String, Term}())
            θ === nothing && continue
            σ = Substitution(θ)
            rθ = apply_substitution(r, σ)
            root && L.positive && is_equality(L.atom) && !kbo_greater(L.atom.args[3 - i], rθ) && continue
            lits = [setdiff(c.literals, (L,))..., put(rθ)]
            return (_normalize(Clause(lits)), D, σ)
        end
    end
    return nothing
end

_demodulators(Cs) = [(D, o...) for D in Cs for o in (_demodulator(D),) if o !== nothing]

"""
    demodulate(C, E) -> Clause

Rewrites the clause `C` with the unit equalities of `E` (clauses, or formulas that are turned into
clauses), each one oriented by [`kbo_greater`](@ref) from the larger side to the smaller one, until no
more rewriting is possible (its normal form). Resolution with equality does this with every new clause
(`equality = :ordered`, the default).

```julia
demodulate(first(to_clauses(parse_formula("P(f(f(a)))"))), parse_formula("∀x f(x) = x"))   # {P(a)}
```
"""
function demodulate(c::Clause, E)
    ds = _demodulators(E isa Union{AbstractVector{Clause}, AbstractSet{Clause}} ? collect(E) : _clauseset(E))
    while (r = _demodulate_once(c, ds)) !== nothing
        c = r[1]
    end
    return c
end
