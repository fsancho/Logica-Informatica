# ════════════════════════════════════════════════════════════════════════════
#  DPLL · Davis–Putnam–Logemann–Loveland
# ════════════════════════════════════════════════════════════════════════════
#
#   DPLL(S, v):
#     S = ∅                  → SAT (v is a model)
#     ☐ ∈ S                  → conflict
#     unit clause {L} ∈ S    → assign L and continue          (unit propagation)
#     pure literal L in S    → assign L and continue          (pure literal rule)
#     otherwise              → choose x:  DPLL(S[x=1]) or DPLL(S[x=0])   (split)
#
# Choices are deterministic (sorted clauses, alphabetical variables), so the
# same input always produces the same run — useful in class.

# ─── Clause-set operations ──────────────────────────────────────────────────

"""
    apply_val(Cs, x::Var_PL, b::Bool) -> Vector{Clause}
    apply_val(Cs, L::Literal)          -> Vector{Clause}

Simplifies the clauses after assigning `x = b` (or making `L` true): clauses
that become true are removed, and the false literal is removed from the rest.
"""
apply_val(Cs::AbstractVector{Clause}, x::Var_PL, b::Bool) = apply_val(Cs, Literal(x, b))
apply_val(Cs::AbstractVector{Clause}, L::Literal) =
    [Clause(setdiff(C.literals, (complement(L),))) for C in Cs if !(L in C)]

"""Literals of the unit clauses (clauses with a single literal)."""
unit_clauses(Cs::AbstractVector{Clause}) = [first(C.literals) for C in Cs if length(C) == 1]

"""Pure literals: those whose complement does not occur in any clause (sorted)."""
function pure_literals(Cs::AbstractVector{Clause})
    ls = Set{Literal}(L for C in Cs for L in C)
    return sort!([L for L in ls if !(complement(L) in ls)])
end

"""Removes the tautological clauses."""
clean_CF(Cs::AbstractVector{Clause}) = [C for C in Cs if !is_tautological(C)]

# ─── Trace ──────────────────────────────────────────────────────────────────

"""
    DPLLStep

One step of a DPLL run (`DPLL_trace` returns a vector of them):

- `depth`     recursion depth
- `action`    `:state`, `:sat`, `:conflict`, `:unit`, `:pure`, `:decide`, `:backtrack`
- `literal`   literal made true by the step (or `nothing`)
- `clauses`   current clauses (only in `:state` steps)
- `valuation` current partial valuation
"""
struct DPLLStep
    depth::Int
    action::Symbol
    literal::Union{Literal, Nothing}
    clauses::Vector{Clause}
    valuation::Valuation
end

_record!(::Nothing, args...) = nothing
_record!(steps::Vector{DPLLStep}, depth, action, L = nothing, Cs = Clause[], v = Valuation()) =
    push!(steps, DPLLStep(depth, action, L, Cs, copy(v)))

_assign(v::Valuation, L::Literal) = (w = copy(v); w[L.variable] = L.positive; w)

# ─── Algorithm ──────────────────────────────────────────────────────────────

function _dpll(Cs::Vector{Clause}, v::Valuation, depth::Int, steps, b::_Budget)
    _tick!(b)
    _record!(steps, depth, :state, nothing, Cs, v)
    if isempty(Cs)
        _record!(steps, depth, :sat, nothing, Clause[], v)
        return true, v
    end
    if any(isempty, Cs)
        _record!(steps, depth, :conflict)
        return false, Valuation()
    end
    units = unit_clauses(Cs)
    if !isempty(units)
        L = first(units)
        _record!(steps, depth, :unit, L)
        return _dpll(apply_val(Cs, L), _assign(v, L), depth + 1, steps, b)
    end
    pures = pure_literals(Cs)
    if !isempty(pures)
        L = first(pures)
        _record!(steps, depth, :pure, L)
        return _dpll(apply_val(Cs, L), _assign(v, L), depth + 1, steps, b)
    end
    x = _decision_variable(Cs)
    _record!(steps, depth, :decide, Literal(x, true))
    sat, model = _dpll(apply_val(Cs, x, true), _assign(v, Literal(x, true)), depth + 1, steps, b)
    sat && return true, model
    _record!(steps, depth, :backtrack, Literal(x, false))
    return _dpll(apply_val(Cs, x, false), _assign(v, Literal(x, false)), depth + 1, steps, b)
end

# All the models (`all_models = true`, asked by Fernando on 27-11-2026, for the section «SAT y modelos» of the course):
# the same search, but (1) without the pure literal rule, which keeps satisfiability but loses models (with p pure,
# p = 1 leaves out the models with p = 0), and (2) after an open branch it goes on with the other branch of each split.
# Each open branch is a PARTIAL valuation: its models are all the ways to complete it (the variables it does not assign
# can take any value), and different branches give disjoint sets of models (they differ in a split variable).
function _dpll_all(Cs::Vector{Clause}, v::Valuation, depth::Int, steps, b::_Budget, found::Vector{Valuation})
    _tick!(b)
    _record!(steps, depth, :state, nothing, Cs, v)
    if isempty(Cs)
        _record!(steps, depth, :sat, nothing, Clause[], v)
        push!(found, v)
        return
    end
    if any(isempty, Cs)
        _record!(steps, depth, :conflict)
        return
    end
    units = unit_clauses(Cs)
    if !isempty(units)
        L = first(units)
        _record!(steps, depth, :unit, L)
        return _dpll_all(apply_val(Cs, L), _assign(v, L), depth + 1, steps, b, found)
    end
    x = _decision_variable(Cs)
    _record!(steps, depth, :decide, Literal(x, true))
    _dpll_all(apply_val(Cs, x, true), _assign(v, Literal(x, true)), depth + 1, steps, b, found)
    _record!(steps, depth, :backtrack, Literal(x, false))
    _dpll_all(apply_val(Cs, x, false), _assign(v, Literal(x, false)), depth + 1, steps, b, found)
end

# Variable to split on: the smallest one, but the auxiliary variables of a sequential encoding
# (`aux_…`, see `at_most_one`) last: their value follows from the others by unit propagation, and
# splitting on them first makes the search explode.
function _decision_variable(Cs)
    vs = (L.variable for C in Cs for L in C)
    main = [x for x in vs if !startswith(x.name, "aux_")]
    return isempty(main) ? minimum(vs) : minimum(main)
end

_dpll_budget(max_steps, max_time) = _budget("DPLL", :max_steps, max_steps, max_time)

_clauses(Cs::AbstractVector{Clause}) = sort!(collect(Cs))
_clauses(x) = to_CF(x)                         # a formula or a vector of formulas

_input_vars(Cs::AbstractVector{Clause}) = Set{Var_PL}(L.variable for C in Cs for L in C)
_input_vars(x) = vars_of(x)

# The search may leave variables unassigned (any value works for them); the
# returned model gives them the value false so that it is a total valuation.
function _complete(sat, model, x)
    sat || return model
    for v in _input_vars(x)
        haskey(model, v) || (model[v] = false)
    end
    return model
end

"""
    DPLL_trace(x; all_models = false, max_steps = typemax(Int), max_time = Inf) -> (sat, model, steps)

Runs DPLL on `x` (a formula, a vector of formulas or a vector of clauses) and
also returns the list of `DPLLStep`s, so the run can be displayed or analysed.
With `all_models = true` the search does not stop at the first open branch and
does not use the pure literal rule, so its open branches give all the models
(see `DPLL_models`); `model` is then the first one found.
The optional limits (number of recursive calls and seconds) throw a
`LimitExceeded` when reached.
"""
function DPLL_trace(x; all_models::Bool = false, max_steps::Integer = typemax(Int), max_time::Real = Inf)
    steps = DPLLStep[]
    if all_models
        found = Valuation[]
        _dpll_all(_clauses(x), Valuation(), 0, steps, _dpll_budget(max_steps, max_time), found)
        sat = !isempty(found)
        return sat, _complete(sat, sat ? copy(first(found)) : Valuation(), x), steps
    end
    sat, model = _dpll(_clauses(x), Valuation(), 0, steps, _dpll_budget(max_steps, max_time))
    return sat, _complete(sat, model, x), steps
end

"""
    DPLL_models(x; verbose = false, max_steps = typemax(Int), max_time = Inf) -> Vector{Valuation}

All the models of `x` (a formula, a vector of formulas or a vector of clauses)
found by DPLL: one PARTIAL valuation per open branch of the complete search
(without the pure literal rule, which would lose models). The models of a branch
are all the ways to give a value to the variables it does not assign, and
different branches give different models. Empty if `x` is unsatisfiable.
With `verbose = true` prints the run step by step.

```julia
DPLL_models([p ∨ q, ¬p ∨ r])     # [{p = 1, r = 1}, {p = 0, q = 1}]: 2 + 2 models over p, q, r
```
"""
function DPLL_models(x::Union{FormulaPL, AbstractVector}; verbose::Bool = false,
                     max_steps::Integer = typemax(Int), max_time::Real = Inf)
    steps = verbose ? DPLLStep[] : nothing
    found = Valuation[]
    _dpll_all(_clauses(x), Valuation(), 0, steps, _dpll_budget(max_steps, max_time), found)
    verbose && print_DPLL_trace(stdout, steps)
    return found
end

"""
    DPLL(f; verbose = false, max_steps = typemax(Int), max_time = Inf)  -> (Bool, Valuation)
    DPLL(Γ; …)  -> (Bool, Valuation)
    DPLL(Cs; …) -> (Bool, Valuation)

Satisfiability of a formula, of a set of formulas, or of a set of clauses.
Returns `(true, model)` or `(false, ∅)`. The model assigns every variable of
the input; those the search did not need get the value `false`.
With `verbose = true` prints the run step by step. The optional limits
(number of recursive calls and seconds) throw a `LimitExceeded` when reached.

```julia
sat, model = DPLL((p | q) & (!p | q) & (p | !q))
```
"""
function DPLL(x::Union{FormulaPL, AbstractVector}; verbose::Bool = false,
              max_steps::Integer = typemax(Int), max_time::Real = Inf)
    if !verbose
        sat, model = _dpll(_clauses(x), Valuation(), 0, nothing, _dpll_budget(max_steps, max_time))
        return sat, _complete(sat, model, x)
    end
    sat, model, steps = DPLL_trace(x; max_steps = max_steps, max_time = max_time)
    print_DPLL_trace(stdout, steps)
    return sat, model
end

"""
    DPLL_LC(Γ, φ; verbose = false, max_steps, max_time) -> Bool

Γ ⊨ φ  ⟺  DPLL finds Γ ∪ {¬φ} unsatisfiable. `Γ` can also be a single formula.
"""
DPLL_LC(Γ::AbstractVector, φ::FormulaPL; kw...) = !DPLL(FormulaPL[Γ..., !φ]; kw...)[1]
DPLL_LC(F::FormulaPL, φ::FormulaPL; kw...) = DPLL_LC([F], φ; kw...)

# ─── Printing a run ─────────────────────────────────────────────────────────

_bitstr(L::Literal) = "$(L.variable) = $(Int(L.positive))"

"""
    print_DPLL_trace([io], steps)

Prints the steps returned by `DPLL_trace`, indented by depth.
"""
print_DPLL_trace(steps) = print_DPLL_trace(stdout, steps)
function print_DPLL_trace(io::IO, steps::AbstractVector{DPLLStep})
    for s in steps
        ind = "  "^s.depth
        if s.action === :state
            cs = isempty(s.clauses) ? "∅" : "{" * join(s.clauses, ", ") * "}"
            println(io, ind, "S = ", cs, "    v = ", s.valuation)
        elseif s.action === :sat
            println(io, ind, "→ no clauses left: SATISFIABLE, model ", s.valuation)
        elseif s.action === :conflict
            println(io, ind, "→ empty clause: conflict")
        elseif s.action === :unit
            println(io, ind, "→ unit clause ", s.literal, ": ", _bitstr(s.literal))
        elseif s.action === :pure
            println(io, ind, "→ pure literal ", s.literal, ": ", _bitstr(s.literal))
        elseif s.action === :decide
            println(io, ind, "→ split on ", s.literal.variable, ": try ", _bitstr(s.literal))
        elseif s.action === :backtrack
            println(io, ind, "→ backtrack: try ", _bitstr(s.literal))
        end
    end
end
