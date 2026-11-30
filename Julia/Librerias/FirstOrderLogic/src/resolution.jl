# ════════════════════════════════════════════════════════════════════════════
#  RESOLUTION
# ════════════════════════════════════════════════════════════════════════════
#
#   Binary resolution:   C₁ ∨ L ,  C₂ ∨ ¬L'   ⊢   (C₁ ∨ C₂)σ      σ = UMG(L, L')
#                        (the clauses are first renamed apart)
#   Factoring:           C ∨ L ∨ L'           ⊢   (C ∨ L)σ         σ = UMG(L, L')
#   With equality (s = t), also paramodulation, reflexivity, equality factoring and demodulation:
#   see equality.jl.
#
# A set of clauses is unsatisfiable ⟺ ☐ can be derived (refutation completeness).
# Saturation may not terminate in first-order logic, so every procedure has
# limits and THREE possible answers: :unsat (☐ derived), :sat (saturated
# without ☐) and :unknown (limit reached).

# ─── Inputs ─────────────────────────────────────────────────────────────────

_clauseset(S::AbstractSet{Clause})     = collect(S)
_clauseset(S::AbstractVector{Clause})  = collect(S)
_clauseset(x)                          = to_CF(x)          # formula or vector of formulas

# ─── Clause operations ──────────────────────────────────────────────────────

# Readable variable names inside a clause: x, y, x_1 … (lowest free index)
function _normalize(c::Clause)
    vs = sort!(collect(free_vars(c)), by = v -> v.name)
    used, σ = Set{String}(), Dict{String, Term}()
    for v in vs
        base = replace(v.name, r"_\d+$" => "")
        n = base; i = 0
        while n in used
            i += 1; n = "$(base)_$i"
        end
        push!(used, n)
        n != v.name && (σ[v.name] = Var_FOL(n))
    end
    return isempty(σ) ? c : apply_substitution(c, Substitution(σ))
end

"""
    factors(C) -> Vector{(Clause, Substitution)}

Factors of `C`: for two literals of the same sign that unify with σ, the clause Cσ.
"""
function factors(c::Clause)
    ls, out = sort!(collect(c.literals)), Tuple{Clause, Substitution}[]
    for i in eachindex(ls), j in i+1:length(ls)
        σ = UMG(ls[i], ls[j])
        σ === nothing || push!(out, (_normalize(apply_substitution(c, σ)), σ))
    end
    return out
end

"""
    resolvents(C₁, C₂) -> Vector{(Clause, Substitution, Literal, Literal)}

All the binary resolvents of `C₁` and `C₂` (renamed apart first), with the
unifier and the two literals resolved upon.
"""
function resolvents(c1::Clause, c2::Clause)
    d = rename_apart(c2, free_vars(c1))
    out = Tuple{Clause, Substitution, Literal, Literal}[]
    for L in sort!(collect(c1.literals)), K in sort!(collect(d.literals))
        L.positive != K.positive || continue
        σ = UMG(L.atom, K.atom)
        σ === nothing && continue
        lits = [setdiff(c1.literals, (L,))..., setdiff(d.literals, (K,))...]
        push!(out, (_normalize(apply_substitution(Clause(lits), σ)), σ, L, K))
    end
    return out
end

# one-way matching: θ with sθ == t (only variables of s are bound)
function _match(s::Term, t::Term, θ::Dict{String, Term})
    if s isa Var_FOL
        haskey(θ, s.name) && return θ[s.name] == t ? θ : nothing
        θ2 = copy(θ); θ2[s.name] = t; return θ2
    end
    s isa Const_FOL && return s == t ? θ : nothing
    (t isa Func_FOL && s.name == t.name && length(s.args) == length(t.args)) || return nothing
    for (a, b) in zip(s.args, t.args)
        θ = _match(a, b, θ); θ === nothing && return nothing
    end
    return θ
end
function _match(L::Literal, K::Literal, θ)
    (L.positive == K.positive && L.atom.name == K.atom.name && length(L.atom.args) == length(K.atom.args)) || return nothing
    for (a, b) in zip(L.atom.args, K.atom.args)
        θ = _match(a, b, θ); θ === nothing && return nothing
    end
    return θ
end
function _subsumes(ls::Vector{Literal}, D::Vector{Literal}, θ)
    isempty(ls) && return true
    for K in D
        θ2 = _match(ls[1], K, θ)
        θ2 !== nothing && _subsumes(ls[2:end], D, θ2) && return true
    end
    return false
end

"""
    subsumes(C, D) -> Bool

C θ-subsumes D if Cθ ⊆ D for some substitution θ (then D is redundant).
"""
function subsumes(c::Clause, d::Clause)
    length(c) <= length(d) || return false
    # quick test: every literal of c needs a literal of d with the same sign and predicate
    keys_d = Set((K.positive, K.atom.name, length(K.atom.args)) for K in d)
    all(L -> (L.positive, L.atom.name, length(L.atom.args)) in keys_d, c) || return false
    c = rename_apart(c, free_vars(d))
    return _subsumes(sort!(collect(c.literals), by = L -> -length(string(L))), collect(d.literals), Dict{String, Term}())
end

# Number of symbols of a clause (to choose the given clause when there are equalities).
_weight(c::Clause) = sum(L -> 1 + sum(_term_size, L.atom.args; init = 0), c.literals; init = 0)

# ─── Derivations ────────────────────────────────────────────────────────────

"""
    RESStep

One inference: `kind` is `:resolution` (from `parent1` and `parent2`), `:factor` (from `parent1`),
`:paramodulation` (an equality of `parent1` used in `parent2`), `:reflexivity` (a literal s ≠ t of
`parent1` removed), `:equality_factoring` (from `parent1`) or `:demodulation` (`parent2` rewritten with the
unit equality `parent1`, which replaces it); `mgu` is the unifier (the matching substitution in a
demodulation).
"""
struct RESStep
    kind::Symbol
    parent1::Clause
    parent2::Union{Clause, Nothing}
    mgu::Substitution
    resolvent::Clause
end

"""
    RESHistory

Result of a saturation: `initial_clauses`, `steps` (every clause generated and
kept), `final_result` (`:unsat`, `:sat`, `:unknown`), `iterations` and `strategy`
(`:none` or `:positive`, see `resolution_trace`).
"""
struct RESHistory
    initial_clauses::Vector{Clause}
    steps::Vector{RESStep}
    final_result::Symbol
    iterations::Int
    strategy::Symbol
end
RESHistory(init, steps, result, iterations) = RESHistory(init, steps, result, iterations, :none)

"""
    resolution_trace(x; max_steps = 500, max_clauses = 3000, max_time = 10.0) -> RESHistory

Saturation by resolution and factoring of `x` (a formula, a vector of
formulas, or clauses), with subsumption. `strategy = :positive` is positive resolution (P1, Robinson):
one of the two parents is always a positive clause; it is still complete. The default `:auto` uses it
for function-free Horn clauses (facts and rules, as in Datalog), where it is forward chaining and the
saturation always ends, so that the answer "satisfiable" (a query that does not follow) is found too;
otherwise `:none` (any two clauses). When there are equalities (`s = t`), also paramodulation and
reflexivity (see `paramodulants`), which make it complete for equality. With `equality = :ordered` (the
default) the paramodulation is **ordered** (only from and into the larger side of an equality, in the
order `kbo_greater`), with equality factoring, and the unit equalities that can be oriented rewrite the
other clauses (**demodulation**, see `demodulate`): far fewer clauses (problems of groups, for example);
`equality = :unrestricted` is the plain paramodulation of every subterm in both directions.
Given-clause loop: the clause chosen
is usually the shortest one and, every fifth time, the oldest one (fair).
The search stops with `:unknown` after `max_steps` chosen clauses, more than
`max_clauses` clauses or `max_time` seconds. (`max_iterations`, the limit of
version 1, counted saturation levels; it is accepted and ignored.)
"""
function resolution_trace(x; max_steps::Int = 500, max_clauses::Int = 3000, max_time::Real = 10.0,
                          strategy::Symbol = :auto, equality::Symbol = :ordered,
                          max_iterations = nothing)       # version 1 keyword: accepted and ignored
    strategy in (:auto, :none, :positive) || throw(ArgumentError("strategy must be :auto, :none or :positive"))
    equality in (:ordered, :unrestricted) || throw(ArgumentError("equality must be :ordered or :unrestricted"))
    t0 = time()
    over() = length(active) + length(passive) > max_clauses || time() - t0 > max_time
    init = sort!(unique(_normalize.(filter(!is_tautological, _clauseset(x)))))
    steps, active = RESStep[], Clause[]
    passive = copy(init)
    any(isempty, init) && return RESHistory(init, steps, :unsat, 0)
    has_eq = any(C -> any(L -> is_equality(L.atom), C.literals), init)        # rules of equality only then
    has_eq && filter!(!_eq_tautology, passive)
    # :auto uses positive resolution for function-free Horn clauses (Datalog: facts and rules), where it is
    # forward chaining and the saturation always ends, so that "no" answers are found too
    horn = all(C -> count(L -> L.positive, C.literals) <= 1, init)
    function_free = !any(C -> any(L -> any(a -> a isa Func_FOL, L.atom.args), C.literals), init)
    strat = strategy === :auto ? (horn && function_free && !has_eq ? :positive : :none) : strategy
    positive(C) = all(L -> L.positive, C.literals)
    it = 0
    redundant(R) = any(C -> subsumes(C, R), active) || any(C -> subsumes(C, R), passive)
    useless(R) = is_tautological(R) || (has_eq && _eq_tautology(R))
    ordered = has_eq && equality === :ordered
    demods = Tuple{Clause, Term, Term}[]               # unit equalities of `active` oriented by kbo_greater
    function simplify(R)                               # normal form by demodulation, with its steps
        sts = RESStep[]
        while ordered && length(sts) < 1000 && (d = _demodulate_once(R, demods)) !== nothing
            push!(sts, RESStep(:demodulation, d[2], R, d[3], d[1]))
            R = d[1]
        end
        return R, sts
    end
    while !isempty(passive)
        it += 1
        (it > max_steps || over()) && return RESHistory(init, steps, :unknown, it - 1, strat)
        # the shortest clause (with equality: the lightest one, fewest symbols) and, every fifth time, the oldest one
        k = it % 5 == 0 ? 1 : argmin(i -> (ordered ? _weight(passive[i]) : length(passive[i]), i), eachindex(passive))
        given = popat!(passive, k)
        any(C -> subsumes(C, given), active) && continue
        filter!(C -> !subsumes(given, C), active)
        push!(active, given)
        if ordered
            empty!(demods); append!(demods, _demodulators(active))
            o = _demodulator(given)
            if o !== nothing                             # backward demodulation with the new unit equality
                one = [(given, o...)]
                old = Clause[]
                for list in (active, passive)
                    for i in reverse(eachindex(list))
                        C = list[i]
                        C !== given && _demodulate_once(C, one) !== nothing && (push!(old, C); deleteat!(list, i))
                    end
                end
                empty!(demods); append!(demods, _demodulators(active))
                for C in reverse(old)
                    R, sts = simplify(C)
                    if isempty(R)
                        append!(steps, sts)
                        return RESHistory(init, steps, :unsat, it, strat)
                    end
                    (useless(R) || redundant(R)) && continue
                    append!(steps, sts); push!(passive, R)
                end
            end
        end
        new = [(RESStep(:factor, given, nothing, σ, F), F) for (F, σ) in factors(given)]
        if has_eq
            for (R, σ, _) in reflexivity_resolvents(given)
                push!(new, (RESStep(:reflexivity, given, nothing, σ, R), R))
            end
            if ordered
                for (R, σ) in equality_factors(given)
                    push!(new, (RESStep(:equality_factoring, given, nothing, σ, R), R))
                end
            end
        end
        for A in active
            over() && return RESHistory(init, steps, :unknown, it, strat)
            if strat !== :positive || positive(given) || positive(A)     # P1: a positive parent
                for (Rc, σ, _, _) in resolvents(given, A)
                    push!(new, (RESStep(:resolution, given, A, σ, Rc), Rc))
                end
            end
            has_eq || continue
            for (R, σ, _, _) in paramodulants(given, A; ordered)
                push!(new, (RESStep(:paramodulation, given, A, σ, R), R))
            end
            A === given && continue
            for (R, σ, _, _) in paramodulants(A, given; ordered)
                push!(new, (RESStep(:paramodulation, A, given, σ, R), R))
            end
        end
        for (st, Rc) in new
            over() && return RESHistory(init, steps, :unknown, it, strat)
            if isempty(Rc)
                push!(steps, st)
                return RESHistory(init, steps, :unsat, it, strat)
            end
            useless(Rc) && continue
            R2, sts = simplify(Rc)
            if isempty(R2)
                push!(steps, st); append!(steps, sts)
                return RESHistory(init, steps, :unsat, it, strat)
            end
            (useless(R2) || redundant(R2)) && continue
            push!(steps, st); append!(steps, sts); push!(passive, R2)
        end
    end
    return RESHistory(init, steps, :sat, it, strat)
end

"""
    RES_FOL(x; max_steps = 500, max_clauses = 3000)

Runs the saturation and returns `(result, iterations, empty_clause, final_clauses)`,
with `result` ∈ (`:unsat`, `:sat`, `:unknown`). `max_iterations` (version 1)
is accepted and ignored.
"""
function RES_FOL(x; kw...)
    h = resolution_trace(x; kw...)
    final = unique([h.initial_clauses; [s.resolvent for s in h.steps]])
    return (result = h.final_result, iterations = h.iterations,
            empty_clause = h.final_result === :unsat, final_clauses = final)
end

"""Same as `resolution_trace` (name kept from previous versions)."""
RES_FOL_with_tracking(x; kw...) = resolution_trace(x; kw...)

"""
    refutation(h::RESHistory) -> Vector{RESStep}       (also `extract_proof_path`)

Only the steps needed to derive ☐, in order (empty if ☐ was not derived).
"""
function refutation(h::RESHistory)
    h.final_result === :unsat && !isempty(h.steps) || return RESStep[]
    by = Dict{Clause, RESStep}()
    for s in h.steps
        haskey(by, s.resolvent) || (by[s.resolvent] = s)
    end
    needed, pending = Set{RESStep}(), [last(h.steps)]
    while !isempty(pending)
        s = pop!(pending)
        s in needed && continue
        push!(needed, s)
        for p in (s.parent1, s.parent2)
            p !== nothing && haskey(by, p) && !(p in h.initial_clauses) && push!(pending, by[p])
        end
    end
    return [s for s in h.steps if s in needed]
end
const extract_proof_path = refutation

# ─── Decision functions (three-valued) ──────────────────────────────────────

_bool(r::Symbol, yes::Symbol) = r === :unknown ? nothing : r === yes

"""
    RES_SAT(f; verbose = false, kw...) -> true / false / nothing

Satisfiability of a sentence (or set of sentences) by resolution: `false` if
☐ is derived, `true` if the clauses saturate without ☐, `nothing` if the
limits are reached (`max_steps`, `max_clauses`, `max_time`).
"""
function RES_SAT(x; verbose::Bool = false, kw...)
    h = resolution_trace(x; kw...)
    verbose && print_resolution(h)
    return _bool(h.final_result, :sat)
end

"""
    RES_VALID(f; verbose = false, kw...) -> true / false / nothing

Validity by refutation: `true` if ☐ is derived from the clauses of ¬f.
"""
function RES_VALID(f::FOLFormula; verbose::Bool = false, kw...)
    h = resolution_trace(NotFOL(f); kw...)
    verbose && print_resolution(h)
    return _bool(h.final_result, :unsat)
end

"""
    RES_LC(Γ, φ; verbose = false, kw...) -> true / false / nothing

Γ ⊨ φ by refutation: Γ ∪ {¬φ} is skolemized as a whole and ☐ is searched for.
`Γ` can also be a single formula.
"""
function RES_LC(Γ::AbstractVector, φ::FOLFormula; verbose::Bool = false, kw...)
    h = resolution_trace(FOLFormula[Γ..., NotFOL(φ)]; kw...)
    verbose && print_resolution(h)
    return _bool(h.final_result, :unsat)
end
RES_LC(F::FOLFormula, φ::FOLFormula; kw...) = RES_LC([F], φ; kw...)

# ─── Printing ───────────────────────────────────────────────────────────────

"""
    print_resolution([io], h::RESHistory; all_steps = false)

Prints the initial clauses (C1, C2, …), the result and, if ☐ was derived, the
refutation (or every step with `all_steps = true`), with the unifiers used.
"""
print_resolution(h::RESHistory; kw...) = print_resolution(stdout, h; kw...)
function print_resolution(io::IO, h::RESHistory; all_steps::Bool = false)
    ids = Dict{Clause, Int}()
    name(C) = "C" * string(get!(ids, C, length(ids) + 1))
    foreach(C -> println(io, "  ", name(C), " = ", C), h.initial_clauses)
    shown = all_steps || h.final_result !== :unsat ? h.steps : refutation(h)
    (all_steps || h.final_result === :unsat) && !isempty(shown) &&
        println(io, all_steps ? "Steps:" : "Refutation:")
    if all_steps || h.final_result === :unsat
        for s in shown
            src = s.kind === :factor ? "Fact($(name(s.parent1)))" :
                  s.kind === :reflexivity ? "Refl($(name(s.parent1)))" :
                  s.kind === :equality_factoring ? "EqFact($(name(s.parent1)))" :
                  s.kind === :demodulation ? "Demod($(name(s.parent1)), $(name(s.parent2)))" :
                  s.kind === :paramodulation ? "Para($(name(s.parent1)), $(name(s.parent2)))" :
                  "Res($(name(s.parent1)), $(name(s.parent2)))"
            mgu = isempty(s.mgu) ? "" : "  with $(s.mgu)"
            println(io, "  ", name(s.resolvent), " = ", src, " = ", s.resolvent, mgu)
        end
    end
    h.strategy === :positive && println(io, "(positive resolution: one of the two parents is always a positive clause)")
    println(io, h.final_result === :unsat ? "☐ derived → UNSATISFIABLE" :
                h.final_result === :sat   ? "Saturated without ☐ → SATISFIABLE" :
                "Limit reached ($(h.iterations) iterations) → UNKNOWN")
end

"""
    proof_of_insat_text(f; kw...) -> RESHistory

Prints the refutation of the clauses of `f` (if ☐ is derived).
"""
function proof_of_insat_text(f; kw...)
    h = resolution_trace(f; kw...)
    print_resolution(h)
    return h
end
