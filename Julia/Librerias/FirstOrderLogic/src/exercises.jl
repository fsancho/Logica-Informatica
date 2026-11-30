# ════════════════════════════════════════════════════════════════════════════
#  EXERCISE GENERATOR (first-order logic)
# ════════════════════════════════════════════════════════════════════════════
#
# As in PropositionalLogic: random exercises with a known answer, generated and tested. First-order logic
# is undecidable, so the tests use small finite structures (every structure with 1, 2 or 3 elements is
# tried: a model, a countermodel) and resolution with limits; what cannot be decided is discarded.
#
#   :evaluate     a small structure and some sentences: the value of each one
#   :model        some sentences: give a model (or a countermodel); the smallest one has some elements
#   :consequence  Γ ⊨ φ?  yes (shown by resolution) or no (with a finite countermodel), not trivial
#   :normalform   a sentence (not prenex, with ∀ and ∃): prenex form, Skolem form and clauses
#   :unification  two atoms: their most general unifier, or why they do not unify (clash, occurs check)
#
# Without function symbols, except in :unification. Internal names start with _ex_ (this file is
# included in the module with the rest of the library).

import Random

"""
    Exercise

A generated exercise: `kind`, `seed`, `formulas` (named: `:sentences`, `:premises`, `:conclusion`,
`:formula`, `:left`, `:right`), `answer` and `details` (a structure, the values, the unifier…).
"""
struct Exercise
    kind::Symbol
    seed::UInt64
    formulas::Dict{Symbol, Any}
    answer::Any
    details::Dict{Symbol, Any}
end

const _EX_UNARY = ["P", "Q", "S"]
const _EX_BINARY = ["R", "T"]
const _EX_CONSTS = ["a", "b", "c"]
const _EX_VARS = ["x", "y", "z", "u"]

"""
    random_sentence(rng; unary = 2, binary = 1, constants = 1, quantifiers = 2, size = 1, negation = 0.2)

A random sentence with `quantifiers` quantifiers (none of them vacuous), `size` binary connectives,
predicates `P`, `Q`, `S` (unary) and `R`, `T` (binary), and constants `a`, `b`, `c`. Quantifiers can
appear inside connectives (the formula is not always prenex). `nothing` if the attempt fails.
"""
function random_sentence(rng::Random.AbstractRNG; unary::Integer = 2, binary::Integer = 1, constants::Integer = 1,
                         quantifiers::Integer = 2, size::Integer = 1, negation::Real = 0.2)
    preds = [[(p, 1) for p in _EX_UNARY[1:unary]]; [(p, 2) for p in _EX_BINARY[1:binary]]]
    isempty(preds) && throw(ArgumentError("at least one predicate"))
    consts = _EX_CONSTS[1:constants]
    left = Ref(quantifiers)
    used = Ref(0)
    function arg(bound)
        (isempty(bound) || (!isempty(consts) && rand(rng) < 0.2)) && return isempty(consts) ? nothing : Const_FOL(rand(rng, consts))
        return Var_FOL(rand(rng) < 0.6 ? bound[end] : rand(rng, bound))
    end
    function gen(k, bound)
        if left[] > 0 && rand(rng) < (k == 0 ? 0.7 : 0.45)
            left[] -= 1
            used[] += 1
            v = _EX_VARS[used[]]
            body = gen(k, [bound; v])
            body === nothing && return nothing
            f = (rand(rng, Bool) ? Forall : Exists)(Var_FOL(v), body)
        elseif k == 0
            name, ar = rand(rng, preds)
            args = [arg(bound) for _ in 1:ar]
            any(isnothing, args) && return nothing
            f = Predicate_FOL(name, Term[args...])
        else
            l = rand(rng, 0:k-1)
            a = gen(l, bound); a === nothing && return nothing
            b = gen(k - 1 - l, bound); b === nothing && return nothing
            f = rand(rng, [AndFOL, OrFOL, ImpliesFOL, IffFOL])(a, b)
        end
        return rand(rng) < negation ? NotFOL(f) : f
    end
    f = gen(size, String[])
    (f === nothing || left[] > 0 || !is_sentence(f) || _ex_vacuous(f) || _ex_redundant(f)) && return nothing
    return f
end

_ex_vacuous(f::QuantifierFOL) = !(f.var in free_vars(f.body)) || _ex_vacuous(f.body)
_ex_vacuous(f::NotFOL) = _ex_vacuous(f.operand)
_ex_vacuous(f::BinaryFOL) = _ex_vacuous(f.left) || _ex_vacuous(f.right)
_ex_vacuous(f::FOLFormula) = false
"""¬¬A, or A ∘ A, A ∘ ¬A: formulas a teacher would not write."""
_ex_redundant(f::NotFOL) = f.operand isa NotFOL || _ex_redundant(f.operand)
_ex_redundant(f::BinaryFOL) = f.left == f.right || f.left == NotFOL(f.right) || f.right == NotFOL(f.left) ||
                              _ex_redundant(f.left) || _ex_redundant(f.right)
_ex_redundant(f::QuantifierFOL) = _ex_redundant(f.body)
_ex_redundant(f::FOLFormula) = false
_ex_quantifiers(f::QuantifierFOL) = [f isa Forall ? :forall : :exists; _ex_quantifiers(f.body)]
_ex_quantifiers(f::NotFOL) = _ex_quantifiers(f.operand)
_ex_quantifiers(f::BinaryFOL) = [_ex_quantifiers(f.left); _ex_quantifiers(f.right)]
_ex_quantifiers(f::FOLFormula) = Symbol[]

# ─── Small structures ───────────────────────────────────────────────────────

"""
The first structure with at most `max_size` elements (1, 2, … elements, in order) where every formula
of `fs` is true, or `nothing`. Without function symbols. Gives up (`nothing`) when a size has more than
`max_structures` structures.
"""
function _ex_find_model(fs; max_size::Integer = 3, max_structures::Integer = 100_000)
    sig = signature(fs)
    isempty(sig.functions) || return nothing
    consts = sort!([c.name for c in sig.constants])
    preds = sort!([(p, k) for (p, k) in sig.predicates if p != "="])
    for n in 1:max_size
        U = collect(1:n)
        tuples = [(p, vec([Tuple(t) for t in Iterators.product(fill(U, k)...)])) for (p, k) in preds]
        bits = sum(length(t) for (_, t) in tuples; init = 0)
        n^length(consts) * 2.0^bits > max_structures && return nothing
        for cs in Iterators.product(fill(U, length(consts))...), mask in 0:(2^bits - 1)
            ext = Dict{String, Any}()
            i = 0                                        # bit i of the mask: is the i-th tuple in its predicate?
            for (p, ts) in tuples
                ext[p] = [t for (j, t) in enumerate(ts) if (mask >> (i + j - 1)) & 1 == 1]
                i += length(ts)
            end
            M = LStructure(U, ext, Dict(), Dict(zip(consts, cs)))
            all(f -> eval_formula(f, M), fs) && return M
        end
    end
    return nothing
end

function _ex_random_structure(rng, n, unary, binary, constants)
    U = collect(1:n)
    preds = Dict{String, Any}()
    for p in _EX_UNARY[1:unary]
        preds[p] = [(e,) for e in U if rand(rng) < 0.45]
    end
    for p in _EX_BINARY[1:binary]
        preds[p] = [(a, b) for a in U for b in U if rand(rng) < 0.35]
    end
    return LStructure(U, preds, Dict(), Dict(c => rand(rng, U) for c in _EX_CONSTS[1:constants]))
end

# ─── Unification with the reason of a failure ───────────────────────────────

"""
`(:ok, σ)`, `(:clash, s, t, k)` (different symbols) or `(:occurs, x, t, k)` (x occurs in t); `k` is the
number of variables bound before the failure.
"""
function _ex_unify(s, t)
    σ = Substitution()
    pending = Any[(s, t)]
    while !isempty(pending)
        a, b = popfirst!(pending)
        a, b = apply_substitution(a, σ), apply_substitution(b, σ)
        a == b && continue
        if b isa Var_FOL && !(a isa Var_FOL)
            a, b = b, a
        end
        if a isa Var_FOL
            occurs_check(a, b) && return (:occurs, a, b, length(σ.bindings))
            σ = compose_substitutions(σ, Substitution(a.name => b))
        elseif a isa Func_FOL && b isa Func_FOL && a.name == b.name && length(a.args) == length(b.args)
            append!(pending, zip(a.args, b.args))
        elseif a isa Predicate_FOL && b isa Predicate_FOL && a.name == b.name && length(a.args) == length(b.args)
            append!(pending, zip(a.args, b.args))
        else
            return (:clash, a, b, length(σ.bindings))
        end
    end
    return (:ok, σ)
end

function _ex_random_term(rng, depth, vars)
    (depth == 0 || rand(rng) < 0.35) && return rand(rng) < 0.7 ? Var_FOL(rand(rng, vars)) : Const_FOL(rand(rng, ["a", "b"]))
    return rand(rng, Bool) ? Func_FOL("f", Term[_ex_random_term(rng, depth - 1, vars)]) :
                             Func_FOL("g", Term[_ex_random_term(rng, depth - 1, vars), _ex_random_term(rng, depth - 1, vars)])
end

# ─── Generators ─────────────────────────────────────────────────────────────

function _ex_gen_evaluate(rng, seed; elements = 3, unary = 2, binary = 1, constants = 1, sentences = 4,
                          quantifiers = 2, size = 1, negation = 0.2, mixed = true)
    M = _ex_random_structure(rng, elements, unary, binary, constants)
    fs = FOLFormula[]
    for _ in 1:20 * sentences
        length(fs) >= sentences && break
        f = random_sentence(rng; unary, binary, constants, quantifiers, size, negation)
        f === nothing || f in fs || push!(fs, f)
    end
    length(fs) == sentences || return nothing
    vals = [eval_formula(f, M) for f in fs]
    (!mixed || length(fs) < 2 || (any(vals) && !all(vals))) || return nothing
    return Exercise(:evaluate, seed, Dict{Symbol, Any}(:sentences => fs), vals, Dict{Symbol, Any}(:structure => M))
end

function _ex_gen_model(rng, seed; unary = 2, binary = 1, constants = 0, sentences = 2, quantifiers = 2, size = 1,
                       negation = 0.2, ask = :model, min_size = 2, max_size = 3)
    fs = FOLFormula[]
    for _ in 1:20 * sentences
        length(fs) >= sentences && break
        f = random_sentence(rng; unary, binary, constants, quantifiers, size, negation)
        f === nothing || f in fs || push!(fs, f)
    end
    length(fs) == sentences || return nothing
    target = ask === :countermodel ? FOLFormula[NotFOL(foldl(AndFOL, fs))] : fs
    M = _ex_find_model(target; max_size = max_size)
    (M === nothing || length(M.universe) < min_size) && return nothing
    ask === :countermodel && _ex_find_model(fs; max_size = max_size) === nothing && return nothing   # satisfiable too
    return Exercise(:model, seed, Dict{Symbol, Any}(:sentences => fs), M, Dict{Symbol, Any}(:ask => ask, :size => length(M.universe)))
end

function _ex_gen_consequence(rng, seed; unary = 2, binary = 0, constants = 1, premises = 2, quantifiers = 1, size = 1,
                             negation = 0.2, target = :any, max_time = 1.0)
    Γ = FOLFormula[]
    for _ in 1:20 * premises
        length(Γ) >= premises && break
        f = random_sentence(rng; unary, binary, constants, quantifiers, size, negation)
        f === nothing || f in Γ || push!(Γ, f)
    end
    φ = random_sentence(rng; unary, binary, constants, quantifiers = max(0, quantifiers - rand(rng, 0:1)), size = max(0, size - 1), negation)
    (length(Γ) == premises && φ !== nothing && !(φ in Γ)) || return nothing
    _ex_find_model(Γ) === nothing && return nothing                          # satisfiable premises
    _ex_find_model(FOLFormula[NotFOL(φ)]) === nothing && return nothing      # φ is not valid
    cm = _ex_find_model([Γ; NotFOL(φ)])
    if cm === nothing                                                        # yes? it must be shown by resolution
        target === :no && return nothing
        RES_LC(Γ, φ; max_time = max_time) === true || return nothing
        all(g -> _ex_find_model(FOLFormula[g, NotFOL(φ)]) !== nothing, Γ) || return nothing   # no premise alone is enough
        return Exercise(:consequence, seed, Dict{Symbol, Any}(:premises => Γ, :conclusion => φ), true, Dict{Symbol, Any}())
    end
    target === :yes && return nothing
    return Exercise(:consequence, seed, Dict{Symbol, Any}(:premises => Γ, :conclusion => φ), false,
                    Dict{Symbol, Any}(:countermodel => cm))
end

function _ex_gen_normalform(rng, seed; unary = 2, binary = 1, constants = 0, quantifiers = 3, size = 2, negation = 0.25)
    f = random_sentence(rng; unary, binary, constants, quantifiers, size, negation)
    (f === nothing || is_prenex(f)) && return nothing
    qs = _ex_quantifiers(f)
    (:forall in qs && :exists in qs) || return nothing
    P = to_Px(f)
    S = to_Sk(f)
    return Exercise(:normalform, seed, Dict{Symbol, Any}(:formula => f), P,
                    Dict{Symbol, Any}(:prenex => P, :skolem => S, :clauses => to_CF(f)))
end

function _ex_gen_unification(rng, seed; target = :any, depth = 2, arity = 2, min_bindings = 2)
    vars = ["x", "y", "z"]
    L = Predicate_FOL("P", Term[_ex_random_term(rng, depth, vars) for _ in 1:arity])
    K = Predicate_FOL("P", Term[_ex_random_term(rng, depth, vars) for _ in 1:arity])
    L == K && return nothing
    r = _ex_unify(L, K)
    ok = r[1] === :ok
    (target === :any || (target === :yes) == ok) || return nothing
    (UMG(L, K) !== nothing) == ok || return nothing                        # (the same as the library)
    ok && length(r[2].bindings) < min_bindings && return nothing
    !ok && r[4] < 1 && return nothing                                     # (a failure after some work)
    return Exercise(:unification, seed, Dict{Symbol, Any}(:left => L, :right => K), ok ? UMG(L, K) : nothing,
                    Dict{Symbol, Any}(:result => r[1], :why => ok ? () : r[2:3], :vars => vars))
end

const _EX_GENERATORS = Dict(:evaluate => _ex_gen_evaluate, :model => _ex_gen_model, :consequence => _ex_gen_consequence,
                            :normalform => _ex_gen_normalform, :unification => _ex_gen_unification)

_ex_key(e::Exercise) = join(sort!([string(k) * "=" * string(v) for (k, v) in e.formulas]), ";")

"""
    generate_exercises(kind, n; seed = 1, max_tries = 20_000, max_time = 20, params...) -> Vector{Exercise}

Up to `n` different first-order exercises of a kind (`:evaluate`, `:model`, `:consequence`,
`:normalform`, `:unification`), generated and tested; the same seed gives the same exercises. Fewer
than `n` come back when the limits are reached before.

Parameters (optional): `unary` (0–3 predicates P, Q, S), `binary` (0–2: R, T), `constants` (0–3: a, b, c),
`quantifiers` (per sentence), `size` (binary connectives per sentence), `negation`, and

- `:evaluate`     `elements` (of the structure), `sentences`, `mixed` (some true and some false)
- `:model`        `sentences`, `ask` = `:model` or `:countermodel`, `min_size` (of the smallest one), `max_size` (≤ 3)
- `:consequence`  `premises`, `target` = `:yes`, `:no`, `:any`
- `:normalform`   (a sentence with ∀ and ∃, not prenex)
- `:unification`  `target` = `:yes`, `:no`, `:any`; `depth` (of the terms), `arity`, `min_bindings`
"""
function generate_exercises(kind::Symbol, n::Integer; seed::Integer = 1, max_tries::Integer = 20_000,
                            max_time::Real = 20, params...)
    haskey(_EX_GENERATORS, kind) ||
        throw(ArgumentError("unknown kind of exercise: $kind (one of $(join(sort!(collect(keys(_EX_GENERATORS))), ", ")))"))
    0 <= get(params, :unary, 2) <= 3 && 0 <= get(params, :binary, 1) <= 2 && 0 <= get(params, :constants, 1) <= 3 ||
        throw(ArgumentError("unary: 0 to 3, binary: 0 to 2, constants: 0 to 3"))
    get(params, :quantifiers, 1) <= length(_EX_VARS) || throw(ArgumentError("at most $(length(_EX_VARS)) quantifiers"))
    gen = _EX_GENERATORS[kind]
    out, seen = Exercise[], Set{String}()
    deadline = time() + max_time
    for t in 1:max_tries
        (length(out) >= n || time() > deadline) && break
        s = hash((seed, string(kind), t))                       # (strings and numbers: stable between sessions)
        e = gen(Random.Xoshiro(s), s; params...)
        e === nothing && continue
        k = _ex_key(e)
        k in seen && continue
        push!(seen, k)
        push!(out, e)
    end
    return out
end
