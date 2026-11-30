# ════════════════════════════════════════════════════════════════════════════
#  LIMITS · optional bounds on time and size for the algorithms
# ════════════════════════════════════════════════════════════════════════════
#
# Propositional logic is decidable, so by default the algorithms have no limits
# and always answer true or false. The limits (keywords such as `max_time`,
# `max_steps`, `max_nodes`, `max_clauses`) are meant for interactive use, for
# instance a web application, where a request must not run forever. When a limit
# is reached the algorithm throws a `LimitExceeded` instead of returning an
# answer that could be wrong.

"""
    LimitExceeded(algorithm, limit, value)

Thrown when an algorithm reaches one of the limits given by the user:
`limit` is the keyword (`:max_time`, `:max_steps`, `:max_nodes`, `:max_clauses`)
and `value` its value.

```julia
try
    TS_SAT(Γ; max_time = 2)
catch e
    e isa LimitExceeded || rethrow()
    println("no answer within the limits: ", e)
end
```
"""
struct LimitExceeded <: Exception
    algorithm::String
    limit::Symbol
    value::Real
end

Base.showerror(io::IO, e::LimitExceeded) =
    print(io, "LimitExceeded: ", e.algorithm, " stopped after reaching ", e.limit, " = ", e.value)

# Counter of work done plus a deadline; `_tick!` is called once per unit of work
# (a DPLL call, a tableau node, a resolvent…).
mutable struct _Budget
    algorithm::String
    count::Int
    max_count::Int
    count_name::Symbol
    deadline::Float64
    max_time::Float64
end

_budget(algorithm, count_name, max_count, max_time) =
    _Budget(algorithm, 0, max_count, count_name, isfinite(max_time) ? time() + max_time : Inf, max_time)

function _tick!(b::_Budget)
    b.count += 1
    b.count > b.max_count && throw(LimitExceeded(b.algorithm, b.count_name, b.max_count))
    time() > b.deadline && throw(LimitExceeded(b.algorithm, :max_time, b.max_time))
    return nothing
end

_check_size(b::_Budget, n, max_n, name) = n > max_n && throw(LimitExceeded(b.algorithm, name, max_n))
_check_time(b::_Budget) = time() > b.deadline && throw(LimitExceeded(b.algorithm, :max_time, b.max_time))
