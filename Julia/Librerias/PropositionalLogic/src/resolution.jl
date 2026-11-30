# ════════════════════════════════════════════════════════════════════════════
#  RESOLUTION
# ════════════════════════════════════════════════════════════════════════════
#
#   Resolution rule:     C₁ ∨ x ,  C₂ ∨ ¬x   ⊢   C₁ ∨ C₂
#
#   A set of clauses S is unsatisfiable  ⟺  ☐ can be derived from S.
#
# Two procedures:
#   · saturation (optionally restricted by a strategy): keeps adding resolvents
#     until ☐ appears (UNSAT) or nothing new can be derived (SAT);
#   · regular resolution (Davis–Putnam): eliminates the variables one by one.
#
# All functions return `true` when the set is SATISFIABLE (same convention as
# DPLL and tableaux). They accept a set/vector of clauses, a formula or a
# vector of formulas (converted with `to_CF`).

_clauseset(S::AbstractSet{Clause})    = Set{Clause}(S)
_clauseset(Cs::AbstractVector{Clause}) = Set{Clause}(Cs)
_clauseset(x)                          = Set{Clause}(to_CF(x))

# ─── Basic operations ───────────────────────────────────────────────────────

"""`true` if the clause is ☐."""
is_empty_clause(C::Clause) = isempty(C)

"""
    subsumes(C₁, C₂) -> Bool

C₁ subsumes C₂ if C₁ ⊆ C₂ (then C₂ is redundant).
"""
subsumes(C1::Clause, C2::Clause) = issubset(C1.literals, C2.literals)

"""
    remove_tautologies!(S) -> Int

Removes the tautological clauses of `S`; returns how many were removed.
"""
function remove_tautologies!(S::AbstractSet{Clause})
    taut = filter(is_tautological, S)
    setdiff!(S, taut)
    return length(taut)
end

"""
    remove_subsumed!(S) -> Int

Removes the clauses of `S` subsumed by another clause of `S`; returns how many.
"""
function remove_subsumed!(S::AbstractSet{Clause})
    red = Set(C for C in S if any(D != C && subsumes(D, C) for D in S))
    setdiff!(S, red)
    return length(red)
end

"""
    simplify!(S) -> (tautologies_removed, subsumed_removed)
"""
simplify!(S::AbstractSet{Clause}) = (remove_tautologies!(S), remove_subsumed!(S))

"""
    can_resolve(C₁, C₂) -> Vector{Var_PL}

Variables on which `C₁` and `C₂` can be resolved.
"""
can_resolve(C1::Clause, C2::Clause) =
    sort!([L.variable for L in C1 if complement(L) in C2])

"""
    resolve(C₁, C₂, x) -> Clause or nothing

Resolvent of `C₁` and `C₂` on the variable `x` (`nothing` if `x` does not
occur with opposite signs).
"""
function resolve(C1::Clause, C2::Clause, x::Var_PL)
    x in can_resolve(C1, C2) || return nothing
    return Clause(L for L in C1.literals ∪ C2.literals if L.variable != x)
end

"""
    resolvents(C₁, C₂) -> Vector{Tuple{Clause, Var_PL}}

All the resolvents of `C₁` and `C₂`, with the variable used.
"""
resolvents(C1::Clause, C2::Clause) = [(resolve(C1, C2, x), x) for x in can_resolve(C1, C2)]

# ─── Strategies ─────────────────────────────────────────────────────────────

"""
    ResolutionStrategy

Restricts which pairs of clauses may be resolved. Subtypes:

| strategy           | allowed pairs: at least one of the clauses…  | refutation complete |
|:-------------------|:---------------------------------------------|:--------------------|
| `NoStrategy`       | (no restriction)                             | yes                 |
| `PositiveStrategy` | …has only positive literals                  | yes                 |
| `NegativeStrategy` | …has only negative literals                  | yes                 |
| `UnitStrategy`     | …is a unit clause                            | no (yes for Horn)   |
| `InputStrategy`    | …belongs to the initial set                  | no (yes for Horn)   |
| `LinearStrategy`   | (a search, not a filter: see below)          | yes                 |

New strategies only need a method of `can_resolve_with_strategy`.

`LinearStrategy` is not a restriction of the saturation but a search (`_linear_trace`): linear deductions
C₀, C₁, …, Cₙ in which each Cᵢ₊₁ is a resolvent of Cᵢ (the centre) and an input clause or an earlier centre, with
iterative deepening on their length and every input clause as top clause C₀. It is refutation complete (since
28-11-2026; before, a simplified and incomplete filter «one of the clauses is the last resolvent»).
"""
abstract type ResolutionStrategy end
"""`NoStrategy()`: resolution without restrictions (complete). See `ResolutionStrategy`."""
struct NoStrategy       <: ResolutionStrategy end
"""`PositiveStrategy()`: one of the two clauses has only positive literals (complete). See `ResolutionStrategy`."""
struct PositiveStrategy <: ResolutionStrategy end
"""`NegativeStrategy()`: one of the two clauses has only negative literals (complete). See `ResolutionStrategy`."""
struct NegativeStrategy <: ResolutionStrategy end
"""`UnitStrategy()`: one of the two clauses is a unit clause (complete only for Horn clauses). See `ResolutionStrategy`."""
struct UnitStrategy     <: ResolutionStrategy end
"""`InputStrategy()`: one of the two clauses is in the initial set (complete only for Horn clauses). See `ResolutionStrategy`."""
struct InputStrategy    <: ResolutionStrategy end
"""`LinearStrategy()`: linear resolution, each resolvent comes from the previous one and an input clause or an earlier resolvent (complete; a search with iterative deepening). See `ResolutionStrategy`."""
struct LinearStrategy   <: ResolutionStrategy end

"""
    StrategyContext

Information some strategies need: the initial clauses and the last resolvent.
"""
mutable struct StrategyContext
    original_clauses::Set{Clause}
    last_resolvent::Union{Clause, Nothing}
end
StrategyContext(S::AbstractSet{Clause}) = StrategyContext(Set{Clause}(S), nothing)

"""
    can_resolve_with_strategy(strategy, C₁, C₂, ctx) -> Bool
"""
can_resolve_with_strategy(::NoStrategy, C1, C2, ctx)       = true
can_resolve_with_strategy(::PositiveStrategy, C1, C2, ctx) = all(L -> L.positive, C1) || all(L -> L.positive, C2)
can_resolve_with_strategy(::NegativeStrategy, C1, C2, ctx) = all(L -> !L.positive, C1) || all(L -> !L.positive, C2)
can_resolve_with_strategy(::UnitStrategy, C1, C2, ctx)     = length(C1) == 1 || length(C2) == 1
can_resolve_with_strategy(::InputStrategy, C1, C2, ctx)    = C1 in ctx.original_clauses || C2 in ctx.original_clauses
can_resolve_with_strategy(::LinearStrategy, C1, C2, ctx)   =
    ctx.last_resolvent === nothing || C1 == ctx.last_resolvent || C2 == ctx.last_resolvent

const _STRATEGY_INFO = [
    (NoStrategy(),       "No restrictions: any pair of clauses can be resolved (complete)"),
    (PositiveStrategy(), "At least one clause must have only positive literals (complete)"),
    (NegativeStrategy(), "At least one clause must have only negative literals (complete)"),
    (UnitStrategy(),     "At least one clause must be a unit clause (complete for Horn clauses)"),
    (InputStrategy(),    "At least one clause must belong to the initial set (complete for Horn clauses)"),
    (LinearStrategy(),   "Linear: each resolvent comes from the previous one and an input clause or an earlier resolvent (complete)"),
]

"""Description of a strategy."""
function get_strategy_info(s::ResolutionStrategy)
    i = findfirst(t -> t[1] == s, _STRATEGY_INFO)
    return i === nothing ? "User-defined strategy" : _STRATEGY_INFO[i][2]
end

"""Prints the available strategies."""
list_strategies(io::IO = stdout) =
    foreach(((i, (s, d)),) -> println(io, i, ". ", nameof(typeof(s)), ": ", d), enumerate(_STRATEGY_INFO))

# ─── Derivations ────────────────────────────────────────────────────────────

"""
    ResolutionStep

One resolution step: `resolvent = Res(left, right; variable)`.
"""
struct ResolutionStep
    left::Clause
    right::Clause
    variable::Var_PL
    resolvent::Clause
end

"""
    refutation(steps) -> Vector{ResolutionStep}

Only the steps needed to derive ☐ (empty if ☐ was not derived), in order.
"""
function refutation(steps::AbstractVector{ResolutionStep})
    (isempty(steps) || !isempty(last(steps).resolvent)) && return ResolutionStep[]
    by_res = Dict(s.resolvent => s for s in steps)
    needed = Set{ResolutionStep}()
    pending = [last(steps)]
    while !isempty(pending)
        s = pop!(pending)
        s in needed && continue
        push!(needed, s)
        for parent in (s.left, s.right)
            haskey(by_res, parent) && push!(pending, by_res[parent])
        end
    end
    return [s for s in steps if s in needed]
end

# ─── Saturation ─────────────────────────────────────────────────────────────

"""
    resolution_trace(x; strategy = NoStrategy(), max_steps, max_clauses, max_time) -> (sat, initial_clauses, steps)

Saturation by resolution recording every step, so the derivation (or the
refutation, with `refutation(steps)`) can be displayed or analysed.
The optional limits (resolvents kept, clauses in the set, seconds) throw a
`LimitExceeded` when reached; the functions built on it accept them too.
"""
function resolution_trace(x; strategy::ResolutionStrategy = NoStrategy(), max_steps::Integer = typemax(Int),
                          max_clauses::Integer = typemax(Int), max_time::Real = Inf)
    b = _budget("resolution", :max_steps, max_steps, max_time)
    S = _clauseset(x)
    simplify!(S)
    initial = sort!(collect(S))
    steps = ResolutionStep[]
    Clause() in S && return false, initial, steps
    strategy isa LinearStrategy && return _linear_trace(initial, b)
    ctx = StrategyContext(S)
    queue = copy(initial)
    while !isempty(queue)
        current = popfirst!(queue)
        current in S || continue                       # removed by subsumption
        for other in sort!(collect(S))                 # snapshot: S may change below
            _check_time(b)
            (other == current || !(other in S)) && continue
            can_resolve_with_strategy(strategy, current, other, ctx) || continue
            for (R, x) in resolvents(current, other)
                if isempty(R)
                    push!(steps, ResolutionStep(current, other, x, R))
                    return false, initial, steps
                end
                (is_tautological(R) || any(subsumes(E, R) for E in S)) && continue
                removed = filter(E -> subsumes(R, E), S)
                setdiff!(S, removed)
                # R replaces the clauses it subsumes; if one of them was an input
                # clause, R inherits that role (keeps InputStrategy complete on Horn)
                any(in(ctx.original_clauses), removed) && push!(ctx.original_clauses, R)
                push!(S, R); push!(queue, R)
                _tick!(b)
                _check_size(b, length(S), max_clauses, :max_clauses)
                push!(steps, ResolutionStep(current, other, x, R))
                ctx.last_resolvent = R
            end
            current in S || break                      # current became redundant
        end
    end
    return true, initial, steps
end

# ─── Linear resolution ──────────────────────────────────────────────────────
#
# A linear deduction from S is C₀, C₁, …, Cₙ with C₀ ∈ S (the top clause) and each Cᵢ₊₁ a resolvent of the centre Cᵢ
# and a side clause: an input clause or an earlier centre (C₀, …, Cᵢ₋₁). Linear resolution is refutation complete.
#
# The search is MODEL ELIMINATION (Loveland), the usual efficient way to find linear refutations: the centre is kept as
# a chain of literals and each step works on ONE literal, L, the last one still to remove:
#   · extension: resolve the centre with an input clause that contains ¬L (L stays in the chain, framed, as an
#     «ancestor» literal; the other literals of the input clause are added after it);
#   · reduction: if ¬L is a framed ancestor literal, L is removed: it is the resolution of the centre with the earlier
#     centre in which that ancestor was resolved (its resolvent is the centre without L: an s-linear step).
# So every step is a linear resolution step, and the steps returned form a linear refutation. Regularity (a literal is
# never added if it is already framed in the chain) and iterative deepening on the number of extensions, trying every
# positive input clause as top clause (enough: an unsatisfiable set always has one), keep it complete and give a
# short refutation.
# A satisfiable set has no refutation (soundness), but proving that by exhausting the linear search takes exponential
# time: so first DPLL decides it, and for a satisfiable set the answer is «satisfiable» with no steps.

function _linear_trace(initial::Vector{Clause}, b)
    DPLL(initial)[1] && return true, initial, ResolutionStep[]      # (no linear refutation exists)
    sides = sort(initial; by = length)                             # (short clauses first)
    tops = filter(C -> all(L -> L.positive, C), initial)           # (enough: every unsatisfiable set has one)
    depth = 1
    while true
        for top in tops
            steps = ResolutionStep[]
            chain = [(L, false) for L in sort!(collect(top.literals))]       # (literal, framed?)
            _me_search(chain, Clause[], sides, depth, steps, b) && return false, initial, steps
        end
        depth += 1
    end
end

# The centre: the literals of the chain that are not framed
_me_centre(chain) = Clause(Set{Literal}(L for (L, framed) in chain if !framed))

# `framed_centres[k]`: the centre in which the k-th framed literal of the chain was resolved (for the reductions)
function _me_search(chain, framed_centres::Vector{Clause}, sides, left::Int, steps, b)
    chain = copy(chain); framed_centres = copy(framed_centres)
    while !isempty(chain) && last(chain)[2]                       # truncation: framed literals at the end go away
        pop!(chain); pop!(framed_centres)
    end
    isempty(chain) && return true                                  # ☐ (the last step derived the empty clause)
    _check_time(b)
    L = last(chain)[1]
    centre = _me_centre(chain)
    # reduction: ¬L is a framed ancestor
    for (k, i) in enumerate(findall(e -> e[2], chain))
        if chain[i][1] == complement(L)
            _tick!(b)
            R = Clause(setdiff(centre.literals, (L,)))
            push!(steps, ResolutionStep(centre, framed_centres[k], L.variable, R))
            _me_search(chain[1:end-1], framed_centres, sides, left, steps, b) && return true
            pop!(steps)
            return false                                           # (a reduction is always the best move)
        end
    end
    left == 0 && return false
    framed = Set(e[1] for e in chain if e[2])
    for D in sides
        complement(L) in D || continue
        new = sort!([M for M in D.literals if M != complement(L)])
        any(in(framed), new) && continue                           # regularity
        any(M -> complement(M) in centre, new) && continue         # the resolvent would be a tautology
        _tick!(b)
        R = Clause(union(setdiff(centre.literals, (L,)), new))
        push!(steps, ResolutionStep(centre, D, L.variable, R))
        added = [(M, false) for M in new if !(M in centre)]        # (literals already in the centre merge)
        _me_search(vcat(chain[1:end-1], [(L, true)], added), vcat(framed_centres, [centre]), sides, left - 1, steps, b) &&
            return true
        pop!(steps)
    end
    return false
end

"""
    resolution_with_strategy(x, strategy; verbose = false, max_steps, max_clauses, max_time) -> Bool

Saturation restricted by `strategy`. `true` = satisfiable (no ☐ derived).
With an incomplete strategy, `true` only means that ☐ was not found.
"""
function resolution_with_strategy(x, strategy::ResolutionStrategy; verbose::Bool = false, kw...)
    sat, initial, steps = resolution_trace(x; strategy = strategy, kw...)
    verbose && print_resolution(stdout, initial, steps, sat; strategy = strategy)
    return sat
end

"""
    resolution_saturation(x; verbose = false, max_steps, max_clauses, max_time) -> Bool

Saturation without restrictions. `true` = satisfiable.

```julia
resolution_saturation((p → q) & p & !q)       # false: ☐ is derived
```
"""
resolution_saturation(x; verbose::Bool = false, kw...) = resolution_with_strategy(x, NoStrategy(); verbose = verbose, kw...)

"""Spanish name kept for compatibility: same as `resolution_saturation`."""
const resolution_saturacion = resolution_saturation

# ─── SAT / TAUT / LC by resolution (refutation) ─────────────────────────────
#
#   RES_SAT(Γ)     Γ is satisfiable      ⟺ ☐ is not derived from Γ
#   RES_TAUT(φ)    φ is a tautology      ⟺ ☐ is derived from ¬φ
#   RES_LC(Γ, φ)   Γ ⊨ φ                 ⟺ ☐ is derived from Γ ∪ {¬φ}
#
# With an incomplete strategy (UnitStrategy, InputStrategy) a
# "satisfiable" answer only means that ☐ was not found.

"""
    RES_SAT(x; strategy = NoStrategy(), verbose = false, max_steps, max_clauses, max_time) -> Bool

Satisfiability of a formula, a set of formulas or a set of clauses by
resolution: `true` if ☐ is not derived. Same as `resolution_with_strategy`.
The optional limits throw a `LimitExceeded` when reached (also in `RES_TAUT`
and `RES_LC`).
"""
RES_SAT(x; strategy::ResolutionStrategy = NoStrategy(), verbose::Bool = false, kw...) =
    resolution_with_strategy(x, strategy; verbose = verbose, kw...)

"""
    RES_TAUT(φ; strategy = NoStrategy(), verbose = false) -> Bool

φ is a tautology iff ☐ is derived from ¬φ (refutation).
"""
RES_TAUT(f::FormulaPL; kw...) = !RES_SAT(Neg_PL(f); kw...)

"""
    RES_LC(Γ, φ; strategy = NoStrategy(), verbose = false) -> Bool

Γ ⊨ φ iff ☐ is derived from Γ ∪ {¬φ}. `Γ` can also be a single formula.

```julia
RES_LC([p → q, q → r, p], r)      # true
```
"""
RES_LC(Γ::AbstractVector, φ::FormulaPL; kw...) = !RES_SAT(FormulaPL[Γ..., Neg_PL(φ)]; kw...)
RES_LC(F::FormulaPL, φ::FormulaPL; kw...) = RES_LC([F], φ; kw...)

# ─── Regular resolution (variable elimination) ──────────────────────────────

"""
    resolution_regular(x, order; verbose = false, max_clauses = typemax(Int), max_time = Inf) -> Bool

Eliminates the variables in the given `order` (variables missing from it are
eliminated afterwards, alphabetically): replaces the clauses containing `x`
by all their resolvents on `x`. `true` = satisfiable. The optional limits
(clauses in the set, seconds) throw a `LimitExceeded` when reached.
"""
function resolution_regular(x, order::AbstractVector{Var_PL}; verbose::Bool = false,
                            max_clauses::Integer = typemax(Int), max_time::Real = Inf)
    b = _budget("regular resolution", :max_clauses, typemax(Int), max_time)
    S = _clauseset(x)
    simplify!(S)
    allvars = sort!(unique(L.variable for C in S for L in C))
    order = [order; setdiff(allvars, order)]
    verbose && println("Regular resolution · order: ", join(order, " < "), "\nS = {", join(sort!(collect(S)), ", "), "}")
    Clause() in S && (verbose && println("☐ ∈ S → UNSATISFIABLE"); return false)
    for x in order
        pos = [C for C in S if Literal(x, true) in C]
        neg = [C for C in S if Literal(x, false) in C]
        isempty(pos) && isempty(neg) && continue
        new = Set{Clause}()
        for P in pos, Q in neg
            _check_time(b)
            R = resolve(P, Q, x)
            if isempty(R)
                verbose && println("  eliminating ", x, ": ☐ = Res(", P, ", ", Q, ") → UNSATISFIABLE")
                return false
            end
            is_tautological(R) || push!(new, R)
            _check_size(b, length(S) + length(new), max_clauses, :max_clauses)
        end
        S = setdiff(S, pos, neg) ∪ new
        simplify!(S)
        verbose && println("  eliminating ", x, ": S = {", join(sort!(collect(S)), ", "), "}")
    end
    verbose && println("No ☐ derived → SATISFIABLE")
    return true
end

"""
    resolution_regular_auto(x; var_order = nothing, verbose = false, max_clauses, max_time) -> Bool

Regular resolution with alphabetical order (or the given `var_order`).
"""
resolution_regular_auto(x; var_order = nothing, verbose::Bool = false, kw...) =
    resolution_regular(x, var_order === nothing ? Var_PL[] : var_order; verbose = verbose, kw...)

"""Variables sorted by number of occurrences (most frequent first)."""
function order_by_frequency(x)
    S = _clauseset(x)
    vs = [L.variable for C in S for L in C]
    return sort!(unique(vs), by = v -> (-count(==(v), vs), v))
end

"""Variables sorted by polarity balance (most balanced first)."""
function order_by_polarity_balance(x)
    S = _clauseset(x)
    ls = [L for C in S for L in C]
    bal(v) = (n = count(L -> L.variable == v, ls); p = count(L -> L == Literal(v, true), ls); abs(2p - n) / n)
    return sort!(unique(L.variable for L in ls), by = v -> (bal(v), v))
end

# ─── Printing ───────────────────────────────────────────────────────────────

"""
    print_resolution([io], initial, steps, sat; strategy = nothing)

Prints a derivation numbering the clauses (C1, C2, …). If ☐ was derived, it
also prints the refutation (only the steps that lead to ☐).
"""
function print_resolution(io::IO, initial, steps, sat; strategy = nothing)
    ids = Dict{Clause, Int}()
    name(C) = get!(ids, C, length(ids) + 1)
    strategy === nothing || println(io, "Strategy: ", nameof(typeof(strategy)))
    for C in initial
        println(io, "  C", name(C), " = ", C)
    end
    line(s) = "C$(name(s.resolvent)) = Res(C$(name(s.left)), C$(name(s.right)); $(s.variable)) = $(s.resolvent)"
    !isempty(steps) && println(io, "Resolvents:")
    for s in steps
        println(io, "  ", line(s))
    end
    println(io, sat ? (strategy isa LinearStrategy ? "No linear refutation: the set is SATISFIABLE (decided by DPLL; exhausting the linear search would take exponential time)" :
                       "No ☐ derived → SATISFIABLE") : "☐ derived → UNSATISFIABLE")
    if !sat && !isempty(steps)
        println(io, "Refutation:")
        foreach(s -> println(io, "  ", line(s)), refutation(steps))
    end
end
print_resolution(initial, steps, sat; kw...) = print_resolution(stdout, initial, steps, sat; kw...)
