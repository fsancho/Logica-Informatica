# ════════════════════════════════════════════════════════════════════════════
#  EXERCISE GENERATOR
# ════════════════════════════════════════════════════════════════════════════
#
# Random exercises with a known answer, for practice sheets and exams: generate and test. A random
# formula (or set) is built from the parameters (variables, size) and kept only if it has the property
# asked for, checked with the algorithms of the library (truth tables, tableaux, resolution, DPLL).
# Everything depends on a seed, so a sheet can be generated again.
#
#   :classify     a formula: tautology, contingent or contradiction
#   :models       a set of formulas with exactly k models (0: unsatisfiable)
#   :consequence  Γ ⊨ φ?  (yes or no), not trivial, with a minimum number of tableau branches
#   :equivalence  F ≡ G?  G comes from F by some laws (equivalent) or by a small change (not equivalent)
#   :normalform   a formula whose CNF (or DNF) has a number of clauses (cubes) in a range
#   :algorithm    a set to study with tableaux, resolution or DPLL, with the size of the run in a range
#
# The result is data (`Exercise`): the formulas, the answer and what explains it (a countermodel, the
# models, the laws applied, the size of the run). Writing the statements is left to the caller.

import Random

"""
    Exercise

A generated exercise: `kind`, `seed` (it generates the same exercise again), `formulas` (named
formulas: `:formula`, `:premises`, `:conclusion`, `:other`), `answer` and `details` (what explains the
answer: models, a countermodel, the laws applied, the size of a run…).
"""
struct Exercise
    kind::Symbol
    seed::UInt64
    formulas::Dict{Symbol, Any}
    answer::Any
    details::Dict{Symbol, Any}
end

const _EX_BINARY = Dict(:and => And_PL, :or => Or_PL, :imp => Imp_PL, :iff => Iff_PL)
const _EX_BINARY_TYPES = [And_PL, Or_PL, Imp_PL, Iff_PL]        # (a fixed order: the same seed, the same exercises)

"""
    random_formula(rng, vars; size = 3, connectives = [:and, :or, :imp, :iff], negation = 0.25) -> FormulaPL

A random formula over the variables `vars` with exactly `size` binary connectives (chosen among
`connectives`); each subformula is negated with probability `negation`.
"""
function random_formula(rng::Random.AbstractRNG, vars::AbstractVector{Var_PL}; size::Integer = 3,
                        connectives = [:and, :or, :imp, :iff], negation::Real = 0.25)
    function gen(k)
        f = if k == 0
            rand(rng, vars)
        else
            l = rand(rng, 0:k-1)
            _EX_BINARY[rand(rng, connectives)](gen(l), gen(k - 1 - l))
        end
        return rand(rng) < negation ? Neg_PL(f) : f
    end
    return gen(size)
end

_vars(n) = [Var_PL(string(c)) for c in "pqrstuvw"[1:n]]

"""A formula a teacher would not write: ¬¬A, or A ∘ A, A ∘ ¬A (both sides equal or complementary)."""
_redundant(F::Var_PL) = false
_redundant(F::Neg_PL) = F.operand isa Neg_PL || _redundant(F.operand)
_redundant(F::BinaryPL) = F.left == F.right || F.left == Neg_PL(F.right) || F.right == Neg_PL(F.left) ||
                          _repeated_operand(F) || _redundant(F.left) || _redundant(F.right)
_chain(F, T) = F isa T ? [_chain(F.left, T); _chain(F.right, T)] : [F]
"""In a chain of ∧ (or ∨), however grouped, an operand twice or with its negation: q ∨ (q ∨ r)."""
function _repeated_operand(F)
    F isa Union{And_PL, Or_PL} || return false
    ops = _chain(F, typeof(F))
    return length(unique(ops)) < length(ops) || any(G -> Neg_PL(G) in ops, ops)
end
_redundant(F::FormulaPL) = false
_redundant(fs::AbstractVector) = any(_redundant, fs)
_uses_all(f, vs) = Set(vars_of(f)) == Set(vs)
_uses_all(fs::AbstractVector, vs) = Set(reduce(union, (vars_of(f) for f in fs); init = Set{Var_PL}())) == Set(vs)
_valuations(vs) = collect(all_valuations_for(vs))
_models(fs, vs) = [v for v in _valuations(vs) if all(f -> evaluate(f, v), fs)]
_leaves(n) = isempty(n.children) ? 1 : sum(_leaves, n.children)

"""Tableau of Γ: (number of branches, closed?)."""
function _tableau_size(Γ)
    root, _ = TS(collect(FormulaPL, Γ))
    return _leaves(root), root.is_closed
end

function _classification(f, vs)
    vals = [evaluate(f, v) for v in _valuations(vs)]
    all(vals) ? :tautology : any(vals) ? :contingent : :contradiction
end

# ─── Laws (for equivalent formulas) and changes (for formulas that are not) ─

const _EX_LAWS = [
    ("→ elimination", F -> F isa Imp_PL ? Or_PL(Neg_PL(F.left), F.right) : nothing),
    ("contraposition", F -> F isa Imp_PL ? Imp_PL(Neg_PL(F.right), Neg_PL(F.left)) : nothing),
    ("↔ elimination", F -> F isa Iff_PL ? And_PL(Imp_PL(F.left, F.right), Imp_PL(F.right, F.left)) : nothing),
    ("De Morgan", F -> F isa Neg_PL && F.operand isa And_PL ? Or_PL(Neg_PL(F.operand.left), Neg_PL(F.operand.right)) :
                       F isa Neg_PL && F.operand isa Or_PL ? And_PL(Neg_PL(F.operand.left), Neg_PL(F.operand.right)) : nothing),
    ("De Morgan (backwards)", F -> F isa Or_PL && F.left isa Neg_PL && F.right isa Neg_PL ? Neg_PL(And_PL(F.left.operand, F.right.operand)) :
                                   F isa And_PL && F.left isa Neg_PL && F.right isa Neg_PL ? Neg_PL(Or_PL(F.left.operand, F.right.operand)) : nothing),
    ("double negation", F -> F isa Neg_PL && F.operand isa Neg_PL ? F.operand.operand : nothing),
    ("distributivity", F -> F isa Or_PL && F.right isa And_PL ? And_PL(Or_PL(F.left, F.right.left), Or_PL(F.left, F.right.right)) :
                            F isa And_PL && F.right isa Or_PL ? Or_PL(And_PL(F.left, F.right.left), And_PL(F.left, F.right.right)) : nothing),
    ("→ as ¬∧", F -> F isa Imp_PL ? Neg_PL(And_PL(F.left, Neg_PL(F.right))) : nothing),
]

_children(F::Neg_PL) = FormulaPL[F.operand]
_children(F::BinaryPL) = FormulaPL[F.left, F.right]
_children(F::FormulaPL) = FormulaPL[]
_rebuild(F::Neg_PL, a) = Neg_PL(a[1])
_rebuild(F::T, a) where {T <: BinaryPL} = T(a[1], a[2])

"""Every subformula with a function that puts a new one in its place: [(G, replace)]."""
function _places(F)
    out = Any[(F, G -> G)]
    cs = _children(F)
    for (i, c) in enumerate(cs), (G, put) in _places(c)
        push!(out, (G, H -> (a = copy(cs); a[i] = put(H); _rebuild(F, a))))
    end
    return out
end

"""Applies `steps` random laws, each at a random place where it applies: (formula, names of the laws)."""
function _apply_laws(rng, F, steps)
    names = String[]
    for _ in 1:steps
        options = [(name, put(r)) for (G, put) in _places(F) for (name, law) in _EX_LAWS for r in (law(G),) if r !== nothing]
        isempty(options) && break
        name, F = rand(rng, options)
        push!(names, name)
    end
    return F, names
end

_no_double_negations(F::Neg_PL) = F.operand isa Neg_PL ? _no_double_negations(F.operand.operand) : Neg_PL(_no_double_negations(F.operand))
_no_double_negations(F::T) where {T <: BinaryPL} = T(_no_double_negations(F.left), _no_double_negations(F.right))
_no_double_negations(F::FormulaPL) = F

"""A small change: another connective, a negation added or removed, or the sides of → swapped."""
function _mutate(rng, F)
    G, put = rand(rng, _places(F))
    choice = rand(rng, 1:3)
    if choice == 1 && G isa BinaryPL
        T = rand(rng, [T for T in _EX_BINARY_TYPES if T !== typeof(G)])
        return put(T(G.left, G.right))
    elseif choice == 2 && G isa Imp_PL
        return put(Imp_PL(G.right, G.left))
    end
    return put(G isa Neg_PL ? G.operand : Neg_PL(G))
end

# ─── Generators ─────────────────────────────────────────────────────────────

function _gen_classify(rng, seed; vars = 3, size = 4, target = :any, kw...)
    vs = _vars(vars)
    f = random_formula(rng, vs; size = size, kw...)
    (_uses_all(f, vs) && !_redundant(f)) || return nothing
    c = _classification(f, vs)
    (target === :any || c === target) || return nothing
    vals = _valuations(vs)
    ms = [v for v in vals if evaluate(f, v)]
    cms = [v for v in vals if !evaluate(f, v)]
    return Exercise(:classify, seed, Dict{Symbol, Any}(:formula => f), c,
                    Dict{Symbol, Any}(:models => length(ms), :valuations => length(vals),
                                      :model => isempty(ms) ? nothing : first(ms),
                                      :countermodel => isempty(cms) ? nothing : first(cms)))
end

function _gen_models(rng, seed; vars = 3, premises = 3, size = 2, models = -1, kw...)
    vs = _vars(vars)
    Γ = [random_formula(rng, vs; size = size, kw...) for _ in 1:premises]
    (_uses_all(Γ, vs) && !_redundant(Γ)) || return nothing
    ms = _models(Γ, vs)
    (models < 0 || length(ms) == models) || return nothing
    return Exercise(:models, seed, Dict{Symbol, Any}(:premises => Γ), length(ms), Dict{Symbol, Any}(:models => ms))
end

function _gen_consequence(rng, seed; vars = 3, premises = 3, size = 2, target = :any, min_branches = 0, kw...)
    vs = _vars(vars)
    Γ = [random_formula(rng, vs; size = size, kw...) for _ in 1:premises]
    φ = random_formula(rng, vs; size = max(1, size - 1), kw...)
    (_uses_all([Γ; φ], vs) && !_redundant([Γ; φ])) || return nothing
    isempty(_models(Γ, vs)) && return nothing                          # inconsistent premises: everything follows
    φ in Γ && return nothing
    cms = [v for v in _models(Γ, vs) if !evaluate(φ, v)]
    yes = isempty(cms)
    (target === :any || (target === :yes) == yes) || return nothing
    _classification(φ, vs) === :contingent || return nothing              # a tautology always follows
    yes && any(g -> all(v -> !evaluate(g, v) || evaluate(φ, v), _valuations(vs)), Γ) && return nothing   # one premise is enough
    branches, _ = _tableau_size([Γ; Neg_PL(φ)])
    branches >= min_branches || return nothing
    return Exercise(:consequence, seed, Dict{Symbol, Any}(:premises => Γ, :conclusion => φ), yes,
                    Dict{Symbol, Any}(:countermodel => yes ? nothing : first(cms), :branches => branches))
end

function _gen_equivalence(rng, seed; vars = 3, size = 3, steps = 2, target = :any, kw...)
    vs = _vars(vars)
    F = random_formula(rng, vs; size = size, kw...)
    (_uses_all(F, vs) && !_redundant(F)) || return nothing
    _classification(F, vs) === :contingent || return nothing
    yes = target === :any ? rand(rng, Bool) : target === :yes
    G, laws = _apply_laws(rng, F, steps)
    length(laws) == steps || return nothing
    G2 = _no_double_negations(G)                 # (as a teacher would write it: one more law)
    G2 == G || (G = G2; push!(laws, "double negation"))
    yes || (G = _mutate(rng, G))
    string(G) == string(F) && return nothing
    diff = findfirst(v -> evaluate(F, v) != evaluate(G, v), _valuations(vs))
    (diff === nothing) == yes || return nothing
    return Exercise(:equivalence, seed, Dict{Symbol, Any}(:formula => F, :other => G), yes,
                    Dict{Symbol, Any}(:laws => laws, :countermodel => diff === nothing ? nothing : _valuations(vs)[diff]))
end

function _gen_normalform(rng, seed; vars = 3, size = 3, goal = :cnf, min_clauses = 2, max_clauses = 4, kw...)
    vs = _vars(vars)
    F = random_formula(rng, vs; size = size, kw...)
    (_uses_all(F, vs) && !_redundant(F)) || return nothing
    _classification(F, vs) === :contingent || return nothing
    N = goal === :cnf ? to_CNF(F) : to_DNF(F)
    parts = goal === :cnf ? to_CF(F) : collect(extract_cubes_from_DNF(N))
    min_clauses <= length(parts) <= max_clauses || return nothing
    return Exercise(:normalform, seed, Dict{Symbol, Any}(:formula => F), N,
                    Dict{Symbol, Any}(:goal => goal, :parts => parts, :nnf => to_NNF(F)))
end

function _gen_algorithm(rng, seed; vars = 3, premises = 4, size = 2, method = :tableau, target = :any,
                        min_size = 1, max_size = 100, kw...)
    vs = _vars(vars)
    Γ = [random_formula(rng, vs; size = size, kw...) for _ in 1:premises]
    (_uses_all(Γ, vs) && !_redundant(Γ)) || return nothing
    sat = !isempty(_models(Γ, vs))
    (target === :any || (target === :sat) == sat) || return nothing
    measure = if method === :tableau
        first(_tableau_size(Γ))
    elseif method === :resolution
        r = try resolution_trace(collect(FormulaPL, Γ); max_steps = 5_000, max_time = 2) catch e
            e isa LimitExceeded ? nothing : rethrow()
        end
        r === nothing && return nothing
        s, _, steps = r
        s ? length(steps) : length(refutation(steps))
    else
        count(s -> s.action === :decide, DPLL_trace(collect(FormulaPL, Γ))[3])
    end
    min_size <= measure <= max_size || return nothing
    return Exercise(:algorithm, seed, Dict{Symbol, Any}(:premises => Γ), sat,
                    Dict{Symbol, Any}(:method => method, :size => measure))
end

const _EX_GENERATORS = Dict(:classify => _gen_classify, :models => _gen_models, :consequence => _gen_consequence,
                         :equivalence => _gen_equivalence, :normalform => _gen_normalform, :algorithm => _gen_algorithm)

_key(e::Exercise) = join(sort!([string(k) * "=" * string(v) for (k, v) in e.formulas]), ";")

"""
    generate_exercises(kind, n; seed = 1, max_tries = 50_000, max_time = 20, params...) -> Vector{Exercise}

Up to `n` different exercises of a kind (`:classify`, `:models`, `:consequence`, `:equivalence`,
`:normalform`, `:algorithm`), generated and tested; the same seed gives the same exercises. Fewer
than `n` come back when the limits are reached before (the parameters may ask for something rare).

Parameters (all optional): `vars` (number of variables, 1–8), `size` (binary connectives of each
formula), `premises`, `connectives` (subset of `[:and, :or, :imp, :iff]`), `negation` (probability), and
for each kind:

- `:classify`     `target` = `:tautology`, `:contingent`, `:contradiction` or `:any`
- `:models`       `models` = the exact number of models (`-1`: any)
- `:consequence`  `target` = `:yes`, `:no`, `:any`; `min_branches` (of the tableau of Γ ∪ {¬φ})
- `:equivalence`  `steps` (laws applied), `target` = `:yes`, `:no`, `:any`
- `:normalform`   `goal` = `:cnf` or `:dnf`; `min_clauses`, `max_clauses`
- `:algorithm`    `method` = `:tableau`, `:resolution`, `:dpll`; `target` = `:sat`, `:unsat`, `:any`;
                  `min_size`, `max_size` (branches, resolvents / refutation steps, or decisions)

```julia
generate_exercises(:consequence, 3; seed = 7, target = :yes, min_branches = 4)
```
"""
function generate_exercises(kind::Symbol, n::Integer; seed::Integer = 1, max_tries::Integer = 50_000,
                            max_time::Real = 20, params...)
    haskey(_EX_GENERATORS, kind) || throw(ArgumentError("unknown kind of exercise: $kind (one of $(join(sort!(collect(keys(_EX_GENERATORS))), ", ")))"))
    1 <= get(params, :vars, 3) <= 8 || throw(ArgumentError("vars must be between 1 and 8"))
    gen = _EX_GENERATORS[kind]
    out, seen = Exercise[], Set{String}()
    deadline = time() + max_time
    for t in 1:max_tries
        (length(out) >= n || time() > deadline) && break
        s = hash((seed, string(kind), t))                       # (strings and numbers: stable between sessions)
        e = gen(Random.Xoshiro(s), s; params...)
        e === nothing && continue
        k = _key(e)
        k in seen && continue
        push!(seen, k)
        push!(out, e)
    end
    return out
end
