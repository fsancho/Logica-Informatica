# ════════════════════════════════════════════════════════════════════════════
#  SUBSTITUTIONS AND UNIFICATION
# ════════════════════════════════════════════════════════════════════════════

"""
    Substitution(Dict("x" => t, …))      Substitution(x => t, y => s)

A substitution σ = {x ↦ t, …} (applied simultaneously). Keys are variable
names (`String`); `Var_FOL` keys are also accepted by the constructors.
"""
struct Substitution
    bindings::Dict{String, Term}
end
Substitution() = Substitution(Dict{String, Term}())
Substitution(d::AbstractDict) = Substitution(Dict{String, Term}((k isa Var_FOL ? k.name : string(k)) => v for (k, v) in d))
Substitution(ps::Pair...) = Substitution(Dict(ps...))

Base.:(==)(a::Substitution, b::Substitution) = a.bindings == b.bindings
Base.hash(s::Substitution, h::UInt) = hash(s.bindings, h)
Base.isempty(s::Substitution) = isempty(s.bindings)
Base.show(io::IO, s::Substitution) =
    print(io, "{", join(("$k ↦ $(s.bindings[k])" for k in sort!(collect(keys(s.bindings)))), ", "), "}")

"""
    apply_substitution(x, σ)

Applies σ (simultaneously) to a term, atom, literal, clause or formula. In a
formula, bound variables are not replaced and are renamed if a variable of σ
would be captured.
"""
apply_substitution(t::Var_FOL, σ::Substitution)   = get(σ.bindings, t.name, t)
apply_substitution(t::Const_FOL, σ::Substitution) = t
apply_substitution(t::Func_FOL, σ::Substitution)  = Func_FOL(t.name, Term[apply_substitution(a, σ) for a in t.args])
apply_substitution(f::Predicate_FOL, σ::Substitution) = Predicate_FOL(f.name, Term[apply_substitution(a, σ) for a in f.args])
apply_substitution(f::NotFOL, σ::Substitution)    = NotFOL(apply_substitution(f.operand, σ))
apply_substitution(f::T, σ::Substitution) where {T <: BinaryFOL} = T(apply_substitution(f.left, σ), apply_substitution(f.right, σ))
function apply_substitution(f::T, σ::Substitution) where {T <: QuantifierFOL}
    inner = Dict(k => v for (k, v) in σ.bindings if k != f.var.name && Var_FOL(k) in free_vars(f.body))
    isempty(inner) && return f
    rng = reduce(∪, (free_vars(v) for v in values(inner)); init = Set{Var_FOL}())
    if f.var in rng                                   # would capture: rename the bound variable
        y = fresh_var(f.var, all_vars(f.body) ∪ rng ∪ Set(Var_FOL(k) for k in keys(inner)))
        return T(y, apply_substitution(substitute_var(f.body, f.var, y), Substitution(inner)))
    end
    return T(f.var, apply_substitution(f.body, Substitution(inner)))
end
apply_substitution(L::Literal, σ::Substitution) = Literal(apply_substitution(L.atom, σ), L.positive)
apply_substitution(c::Clause, σ::Substitution)  = Clause(apply_substitution(L, σ) for L in c)

"""
    compose_substitutions(σ, τ)

The composition σ ∘ τ (first σ, then τ): x(στ) = (xσ)τ.
"""
function compose_substitutions(σ::Substitution, τ::Substitution)
    d = Dict{String, Term}(k => apply_substitution(v, τ) for (k, v) in σ.bindings)
    for (k, v) in τ.bindings
        haskey(d, k) || (d[k] = v)
    end
    filter!(((k, v),) -> !(v isa Var_FOL && v.name == k), d)          # drop x ↦ x
    return Substitution(d)
end

"""`occurs_check(x, t)`: `true` if the variable `x` occurs in the term `t`."""
occurs_check(x::Var_FOL, t::Term) = x in free_vars(t)

"""
    UMG(s, t) -> Substitution or nothing

Most general unifier (Robinson's algorithm with occurs check) of two terms,
two atoms, or two literals of the same sign. `nothing` if they do not unify.

    UMG(P(x, f(y)), P(f(z), x))   ⟶   {x ↦ f(z), y ↦ z}
"""
UMG(s::Term, t::Term) = _unify(s, t, Substitution())
function UMG(p::Predicate_FOL, q::Predicate_FOL)
    (p.name == q.name && length(p.args) == length(q.args)) || return nothing
    return _unify_lists(p.args, q.args, Substitution())
end
UMG(L::Literal, K::Literal) = L.positive == K.positive ? UMG(L.atom, K.atom) : nothing

function _unify_lists(as, bs, σ)
    for (a, b) in zip(as, bs)
        σ = _unify(a, b, σ)
        σ === nothing && return nothing
    end
    return σ
end
function _unify(s::Term, t::Term, σ::Substitution)
    s, t = apply_substitution(s, σ), apply_substitution(t, σ)
    s == t && return σ
    s isa Var_FOL && return occurs_check(s, t) ? nothing : compose_substitutions(σ, Substitution(s.name => t))
    t isa Var_FOL && return occurs_check(t, s) ? nothing : compose_substitutions(σ, Substitution(t.name => s))
    (s isa Func_FOL && t isa Func_FOL && s.name == t.name && length(s.args) == length(t.args)) || return nothing
    return _unify_lists(s.args, t.args, σ)
end

"""
    rename_apart(c::Clause, avoid) -> Clause

The clause with its variables renamed so that none of them is in `avoid`.
"""
function rename_apart(c::Clause, avoid)
    vs = sort!(collect(free_vars(c)), by = v -> v.name)
    used = Set{Var_FOL}(avoid) ∪ Set(vs)
    σ = Dict{String, Term}()
    for v in vs
        v in avoid || continue
        y = fresh_var(v, used); push!(used, y); σ[v.name] = y
    end
    return isempty(σ) ? c : apply_substitution(c, Substitution(σ))
end
