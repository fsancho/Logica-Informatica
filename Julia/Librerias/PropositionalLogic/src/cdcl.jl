# ════════════════════════════════════════════════════════════════════════════
#  CDCL · Conflict-Driven Clause Learning
# ════════════════════════════════════════════════════════════════════════════
#
# DPLL (dpll.jl) is the didactic version: it simplifies the clause set at each call and, after a
# conflict, tries the other value of the last decision. CDCL is the algorithm of modern SAT solvers and
# it is offered as an additional, faster alternative for big problems (DPLL is kept unchanged):
#
#   loop:
#     propagate the unit clauses (two watched literals per clause)
#     conflict?  → analyse it: learn a new clause (first unique implication point, 1-UIP),
#                  jump back to the level where it becomes unit (non-chronological backtracking);
#                  a conflict at level 0 means UNSATISFIABLE
#     otherwise  → no variable left: SATISFIABLE; else decide a variable (VSIDS: the most active in
#                  recent conflicts; it takes the value it had last time: phase saving)
#     from time to time, restart (Luby sequence); the learned clauses are kept
#
# The learned clauses are consequences of the input, so they prune the rest of the search. The run is
# deterministic (variables numbered in alphabetical order, ties broken by that order).

"""
    CDCLStep

One step of a CDCL run (`CDCL_trace` returns a vector of them):

- `action`  `:decide`, `:propagate`, `:conflict`, `:learn`, `:restart`, `:sat`, `:unsat`
- `level`   decision level (for `:learn`, the level it jumps back to)
- `literal` the literal made true (decisions and propagations), or `nothing`
- `clause`  the reason of a propagation, the clause in conflict or the learned clause, or `nothing`
"""
struct CDCLStep
    action::Symbol
    level::Int
    literal::Union{Literal, Nothing}
    clause::Union{Clause, Nothing}
end

mutable struct _CDCLState
    vars::Vector{Var_PL}
    clauses::Vector{Vector{Int}}           # literals as ±(variable number); learned clauses at the end
    ninput::Int
    watches::Vector{Vector{Int}}           # watches[_widx(l)]: clauses watching literal l
    assign::Vector{Int8}                   # 1 true, -1 false, 0 unassigned
    level::Vector{Int}
    reason::Vector{Int}                    # clause that implied the variable (0: decision or level 0)
    trail::Vector{Int}
    trail_lim::Vector{Int}                 # trail length before each decision
    qhead::Int
    activity::Vector{Float64}
    var_inc::Float64
    phase::Vector{Int8}
    seen::Vector{Bool}
    steps::Union{Vector{CDCLStep}, Nothing}
end

_widx(l::Int) = 2 * abs(l) - (l > 0 ? 1 : 0)
_val(s::_CDCLState, l::Int) = l > 0 ? s.assign[l] : -s.assign[-l]
_dlevel(s::_CDCLState) = length(s.trail_lim)
_lit(s::_CDCLState, l::Int) = Literal(s.vars[abs(l)], l > 0)
_clause(s::_CDCLState, c) = Clause([_lit(s, l) for l in c])

_cdcl_record!(s::_CDCLState, action, level, l = 0, c = nothing) =
    s.steps === nothing || push!(s.steps, CDCLStep(action, level, l == 0 ? nothing : _lit(s, l),
                                                   c === nothing ? nothing : _clause(s, c)))

function _enqueue!(s::_CDCLState, l::Int, from::Int)
    v = abs(l)
    s.assign[v] = l > 0 ? 1 : -1
    s.level[v] = _dlevel(s)
    s.reason[v] = from
    push!(s.trail, l)
    from == 0 || _cdcl_record!(s, :propagate, _dlevel(s), l, s.clauses[from])
    return nothing
end

function _watch!(s::_CDCLState, ci::Int)
    c = s.clauses[ci]
    push!(s.watches[_widx(c[1])], ci)
    push!(s.watches[_widx(c[2])], ci)
end

# Unit propagation with two watched literals: the index of a clause in conflict, or 0.
function _propagate!(s::_CDCLState)
    while s.qhead <= length(s.trail)
        p = s.trail[s.qhead]
        s.qhead += 1
        f = -p                                            # the literal that has just become false
        ws = s.watches[_widx(f)]
        i = j = 1
        while i <= length(ws)
            ci = ws[i]; i += 1
            c = s.clauses[ci]
            c[1] == f && ((c[1], c[2]) = (c[2], c[1]))   # the false watched literal goes second
            if _val(s, c[1]) == 1                         # the clause is already true
                ws[j] = ci; j += 1
                continue
            end
            moved = false
            for k in 3:length(c)                          # look for another literal to watch
                if _val(s, c[k]) != -1
                    (c[2], c[k]) = (c[k], c[2])
                    push!(s.watches[_widx(c[2])], ci)
                    moved = true
                    break
                end
            end
            moved && continue
            ws[j] = ci; j += 1
            if _val(s, c[1]) == -1                        # every literal false: conflict
                while i <= length(ws)
                    ws[j] = ws[i]; i += 1; j += 1
                end
                resize!(ws, j - 1)
                return ci
            end
            _enqueue!(s, c[1], ci)                        # unit clause: c[1] must be true
        end
        resize!(ws, j - 1)
    end
    return 0
end

function _bump!(s::_CDCLState, v::Int)
    s.activity[v] += s.var_inc
    if s.activity[v] > 1e100                              # rescale to avoid overflow
        s.activity .*= 1e-100
        s.var_inc *= 1e-100
    end
end

# Conflict analysis (1-UIP): the learned clause (its first literal is the one that becomes true after
# the jump) and the level to jump back to.
function _analyze(s::_CDCLState, confl::Int)
    learnt = [0]
    counter, p, idx, c = 0, 0, length(s.trail), confl
    while true
        for q in s.clauses[c]
            q == p && continue
            v = abs(q)
            if !s.seen[v] && s.level[v] > 0
                s.seen[v] = true
                _bump!(s, v)
                s.level[v] == _dlevel(s) ? (counter += 1) : push!(learnt, q)
            end
        end
        while !s.seen[abs(s.trail[idx])]
            idx -= 1
        end
        p = s.trail[idx]; idx -= 1
        c = s.reason[abs(p)]
        s.seen[abs(p)] = false
        counter -= 1
        counter == 0 && break
    end
    learnt[1] = -p
    foreach(q -> s.seen[abs(q)] = false, learnt)
    s.var_inc /= 0.95                                     # VSIDS: recent conflicts weigh more
    length(learnt) == 1 && return learnt, 0
    k = argmax(i -> s.level[abs(learnt[i])], 2:length(learnt))
    (learnt[2], learnt[k]) = (learnt[k], learnt[2])       # watch the literal of the highest level
    return learnt, s.level[abs(learnt[2])]
end

function _backjump!(s::_CDCLState, lvl::Int)
    _dlevel(s) <= lvl && return
    target = s.trail_lim[lvl + 1]
    for i in length(s.trail):-1:target + 1
        v = abs(s.trail[i])
        s.phase[v] = s.assign[v]
        s.assign[v] = 0
        s.reason[v] = 0
    end
    resize!(s.trail, target)
    resize!(s.trail_lim, lvl)
    s.qhead = target + 1
end

# Next decision: the unassigned variable with most activity (ties: the first one); the auxiliary
# variables of a sequential encoding (`aux_…`) only when no other is left, as in DPLL.
function _pick(s::_CDCLState)
    best, besta, bestaux = 0, -1.0, true
    for v in eachindex(s.assign)
        s.assign[v] == 0 || continue
        aux = startswith(s.vars[v].name, "aux_")
        if best == 0 || (bestaux && !aux) || (aux == bestaux && s.activity[v] > besta)
            best, besta, bestaux = v, s.activity[v], aux
        end
    end
    return best
end

# Luby sequence 1 1 2 1 1 2 4 1 1 2 … (restart intervals)
function _luby(i::Int)
    k = 1
    while true
        i == (1 << k) - 1 && return 1 << (k - 1)
        (1 << (k - 1)) <= i < (1 << k) - 1 && return _luby(i - (1 << (k - 1)) + 1)
        k += 1
    end
end

function _cdcl(Cs::Vector{Clause}, steps, b::_Budget)
    vars = sort!(collect(_input_vars(Cs)))
    num = Dict(x => i for (i, x) in enumerate(vars))
    n = length(vars)
    s = _CDCLState(vars, Vector{Int}[], 0, [Int[] for _ in 1:2n], zeros(Int8, n), zeros(Int, n), zeros(Int, n),
                   Int[], Int[], 1, zeros(n), 1.0, fill(Int8(-1), n), falses(n), steps)
    units = Int[]
    for C in Cs
        is_tautological(C) && continue
        c = [num[L.variable] * (L.positive ? 1 : -1) for L in sort!(collect(C.literals))]
        isempty(c) && (_cdcl_record!(s, :unsat, 0); return false, Valuation())
        foreach(l -> s.activity[abs(l)] += 1, c)       # first decisions: the most frequent variables
        if length(c) == 1
            push!(units, c[1])
        else
            push!(s.clauses, c); _watch!(s, length(s.clauses))
        end
    end
    s.ninput = length(s.clauses)
    for l in units
        _val(s, l) == -1 && (_cdcl_record!(s, :unsat, 0); return false, Valuation())
        _val(s, l) == 0 && (_enqueue!(s, l, 0); _cdcl_record!(s, :propagate, 0, l, [l]))
    end
    conflicts, restarts, next_restart = 0, 0, 100 * _luby(1)
    while true
        confl = _propagate!(s)
        if confl != 0
            _tick!(b)                                     # one unit of work per conflict
            conflicts += 1
            _cdcl_record!(s, :conflict, _dlevel(s), 0, s.clauses[confl])
            _dlevel(s) == 0 && (_cdcl_record!(s, :unsat, 0); return false, Valuation())
            learnt, lvl = _analyze(s, confl)
            _cdcl_record!(s, :learn, lvl, 0, learnt)
            _backjump!(s, lvl)
            if length(learnt) == 1                        # a unit clause: its literal holds at level 0
                _enqueue!(s, learnt[1], 0)
                _cdcl_record!(s, :propagate, 0, learnt[1], learnt)
            else
                push!(s.clauses, learnt); _watch!(s, length(s.clauses))
                _enqueue!(s, learnt[1], length(s.clauses))
            end
        else
            if conflicts >= next_restart && _dlevel(s) > 0
                restarts += 1
                next_restart = conflicts + 100 * _luby(restarts + 1)
                _backjump!(s, 0)
                _cdcl_record!(s, :restart, 0)
                continue
            end
            _check_time(b)
            v = _pick(s)
            if v == 0
                model = Valuation(vars[i] => s.assign[i] == 1 for i in 1:n)
                _cdcl_record!(s, :sat, _dlevel(s))
                return true, model
            end
            push!(s.trail_lim, length(s.trail))
            l = s.phase[v] == 1 ? v : -v
            _cdcl_record!(s, :decide, _dlevel(s), l)
            _enqueue!(s, l, 0)
        end
    end
end

_cdcl_budget(max_conflicts, max_time) = _budget("CDCL", :max_conflicts, max_conflicts, max_time)

"""
    CDCL_trace(x; max_conflicts = typemax(Int), max_time = Inf) -> (sat, model, steps)

Runs CDCL on `x` (a formula, a vector of formulas or a vector of clauses) and also returns the list of
`CDCLStep`s: decisions, propagations (with the clause that forces them), conflicts, learned clauses
(with the level of the jump back) and restarts. For small examples: big problems give long traces.
"""
function CDCL_trace(x; max_conflicts::Integer = typemax(Int), max_time::Real = Inf)
    steps = CDCLStep[]
    sat, model = _cdcl(_clauses(x), steps, _cdcl_budget(max_conflicts, max_time))
    return sat, _complete(sat, model, x), steps
end

"""
    CDCL(f; verbose = false, max_conflicts = typemax(Int), max_time = Inf)  -> (Bool, Valuation)
    CDCL(Γ; …)  -> (Bool, Valuation)
    CDCL(Cs; …) -> (Bool, Valuation)

Satisfiability by **conflict-driven clause learning** (CDCL), the algorithm of modern SAT solvers: unit
propagation with watched literals, a new clause learned from each conflict (1-UIP), non-chronological
backtracking, VSIDS decisions and restarts. Same answers as [`DPLL`](@ref) (`(true, model)` or
`(false, ∅)`; the model assigns every variable of the input), usually much faster in big problems
(N queens, sudoku, the sequential encoding of `exactly_one`). `DPLL` remains the didactic version.

With `verbose = true` prints the run step by step (see [`CDCL_trace`](@ref)). The optional limits
(number of conflicts and seconds) throw a `LimitExceeded` when reached.

```julia
sat, model = CDCL((p | q) & (!p | q) & (p | !q))
```
"""
function CDCL(x::Union{FormulaPL, AbstractVector}; verbose::Bool = false,
              max_conflicts::Integer = typemax(Int), max_time::Real = Inf)
    if !verbose
        sat, model = _cdcl(_clauses(x), nothing, _cdcl_budget(max_conflicts, max_time))
        return sat, _complete(sat, model, x)
    end
    sat, model, steps = CDCL_trace(x; max_conflicts, max_time)
    print_CDCL_trace(stdout, steps)
    return sat, model
end

"""
    CDCL_LC(Γ, φ; verbose = false, max_conflicts, max_time) -> Bool

Γ ⊨ φ  ⟺  CDCL finds Γ ∪ {¬φ} unsatisfiable. `Γ` can also be a single formula.
"""
CDCL_LC(Γ::AbstractVector, φ::FormulaPL; kw...) = !CDCL(FormulaPL[Γ..., !φ]; kw...)[1]
CDCL_LC(F::FormulaPL, φ::FormulaPL; kw...) = CDCL_LC([F], φ; kw...)

"""
    print_CDCL_trace([io], steps)

Prints the steps returned by `CDCL_trace`, indented by decision level, and a summary.
"""
print_CDCL_trace(steps) = print_CDCL_trace(stdout, steps)
function print_CDCL_trace(io::IO, steps::AbstractVector{CDCLStep})
    for s in steps
        ind = "  "^s.level
        if s.action === :decide
            println(io, ind, "decide ", _bitstr(s.literal), "   (level ", s.level, ")")
        elseif s.action === :propagate
            println(io, ind, "  ", _bitstr(s.literal), "   by ", s.clause)
        elseif s.action === :conflict
            println(io, ind, "  conflict: ", s.clause, " is false")
        elseif s.action === :learn
            println(io, "  "^s.level, "learn ", s.clause, ", back to level ", s.level)
        elseif s.action === :restart
            println(io, "restart (the learned clauses are kept)")
        elseif s.action === :sat
            println(io, "→ every variable assigned without conflict: SATISFIABLE")
        elseif s.action === :unsat
            println(io, "→ conflict at level 0: UNSATISFIABLE")
        end
    end
    count(s -> s.action === :conflict, steps) > 0 &&
        println(io, "(", count(s -> s.action === :decide, steps), " decisions, ",
                count(s -> s.action === :conflict, steps), " conflicts, ",
                count(s -> s.action === :learn, steps), " learned clauses)")
end
