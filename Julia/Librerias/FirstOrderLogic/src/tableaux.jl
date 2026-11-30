# ════════════════════════════════════════════════════════════════════════════
#  SEMANTIC TABLEAUX FOR FIRST-ORDER LOGIC
# ════════════════════════════════════════════════════════════════════════════
#
#   α (one branch)                 β (two branches)
#   φ ∧ ψ     ⇒ φ, ψ               φ ∨ ψ      ⇒ φ | ψ
#   ¬(φ ∨ ψ)  ⇒ ¬φ, ¬ψ             ¬(φ ∧ ψ)   ⇒ ¬φ | ¬ψ
#   ¬(φ → ψ)  ⇒ φ, ¬ψ              φ → ψ      ⇒ ¬φ | ψ
#   ¬¬φ       ⇒ φ                  φ ↔ ψ      ⇒ φ, ψ | ¬φ, ¬ψ
#   ¬∀x φ     ⇒ ∃x ¬φ              ¬(φ ↔ ψ)   ⇒ φ, ¬ψ | ¬φ, ψ
#   ¬∃x φ     ⇒ ∀x ¬φ
#   δ:  ∃x φ  ⇒ φ[x := c]   (c a new constant)
#       with finite_models = true:  ∃x φ ⇒ φ[x := t₁] | … | φ[x := tₖ] | φ[x := c]
#       (t₁…tₖ the ground terms of the branch, shortest first; c a new constant)
#   γ:  ∀x φ  ⇒ φ[x := t]   (t a ground term of the branch; ∀x φ stays)
#
# Priority on each branch: closure, α, δ, β with a side that closes at once,
# γ, other β (those false in the closed-world reading of the branch first).
# The γ rule is applied fairly (shortest term first, every universal formula
# in turn) and the β steps wait only a bounded number of γ steps, so an open
# branch where no rule applies describes a model (a Herbrand structure).
# Tableaux may be infinite: with limits, a branch may end as :unknown.

# ─── Rules ──────────────────────────────────────────────────────────────────

_alpha(f::AndFOL)  = (FOLFormula[f.left, f.right], "α∧")
_alpha(f::NotFOL)  = _alpha_neg(f.operand)
_alpha(f::FOLFormula) = nothing
_alpha_neg(f::OrFOL)      = (FOLFormula[NotFOL(f.left), NotFOL(f.right)], "α¬∨")
_alpha_neg(f::ImpliesFOL) = (FOLFormula[f.left, NotFOL(f.right)], "α¬→")
_alpha_neg(f::NotFOL)     = (FOLFormula[f.operand], "α¬¬")
_alpha_neg(f::Forall)     = (FOLFormula[Exists(f.var, NotFOL(f.body))], "α¬∀")
_alpha_neg(f::Exists)     = (FOLFormula[Forall(f.var, NotFOL(f.body))], "α¬∃")
_alpha_neg(f::FOLFormula) = nothing

_beta(f::OrFOL)      = (FOLFormula[f.left], FOLFormula[f.right], "β∨")
_beta(f::ImpliesFOL) = (FOLFormula[NotFOL(f.left)], FOLFormula[f.right], "β→")
_beta(f::IffFOL)     = (FOLFormula[f.left, f.right], FOLFormula[NotFOL(f.left), NotFOL(f.right)], "β↔")
_beta(f::NotFOL)     = _beta_neg(f.operand)
_beta(f::FOLFormula) = nothing
_beta_neg(f::AndFOL)     = (FOLFormula[NotFOL(f.left)], FOLFormula[NotFOL(f.right)], "β¬∧")
_beta_neg(f::IffFOL)     = (FOLFormula[f.left, NotFOL(f.right)], FOLFormula[NotFOL(f.left), f.right], "β¬↔")
_beta_neg(f::FOLFormula) = nothing

"""
Contradiction in a branch (returns the reason or `nothing`): an atom and its negation, or, when the
branch has equalities, a contradiction modulo equality (congruence closure, see equality.jl).
"""
function _closure(Fs)
    pos = Set(F for F in Fs if F isa Predicate_FOL)
    for F in Fs
        F isa NotFOL && F.operand in pos && return "$(F.operand) and $F"
    end
    return _equality_closure(Fs)
end

# ─── Tree ───────────────────────────────────────────────────────────────────

"""
    TSNodeFOL

Node of a first-order tableau. Each node records one rule application:

- `derived`, `numbers`  formulas added by the rule and their numbers
- `rule`                "premise", "α∧", "β∨", "δ c1", "γ a", …
- `from`                number of the formula the rule was applied to
- `formulas`            all the formulas of the branch after the step
- `children`            next node (α, δ, γ) or the two branches (β)
- `status`              `:internal`, `:closed`, `:open` (model) or `:unknown` (limit)
- `closure_reason`, `branch_id`, `depth`, `is_closed`
"""
mutable struct TSNodeFOL
    derived::Vector{FOLFormula}
    numbers::Vector{Int}
    rule::String
    from::Int
    formulas::Vector{FOLFormula}
    children::Vector{TSNodeFOL}
    status::Symbol
    closure_reason::String
    branch_id::String
    depth::Int
    is_closed::Bool
end

mutable struct _TSState
    number::Int                       # last formula number used
    nodes::Int
    max_depth::Int
    max_nodes::Int
    fresh::Function                   # new constant names
    stop_at_model::Bool
    finite_models::Bool               # δ also tries the terms of the branch (finite models)
    found::Bool                       # a saturated open branch was found
    deadline::Float64                 # time() after which no node is expanded (Inf: no limit)
end

_ground_terms!(acc, t::Var_FOL) = acc
_ground_terms!(acc, t::Const_FOL) = (t in acc || push!(acc, t); acc)
function _ground_terms!(acc, t::Func_FOL)
    foreach(a -> _ground_terms!(acc, a), t.args)
    isempty(free_vars(t)) && !(t in acc) && push!(acc, t)
    return acc
end
_ground_terms!(acc, f::Predicate_FOL) = (foreach(a -> _ground_terms!(acc, a), f.args); acc)
_ground_terms!(acc, f::NotFOL)        = _ground_terms!(acc, f.operand)
_ground_terms!(acc, f::BinaryFOL)     = (_ground_terms!(acc, f.left); _ground_terms!(acc, f.right))
_ground_terms!(acc, f::QuantifierFOL) = _ground_terms!(acc, f.body)
_tsize(t::Func_FOL) = 1 + sum(_tsize, t.args; init = 0)
_tsize(t::Term) = 1

# A formula is refuted in a branch S when it is a literal whose complement is
# in S, an α formula with a refuted component or a β formula with both sides
# refuted (looking a few levels down). Used to prefer β steps where one of the
# branches closes at once.
_is_atom_neg(F) = F isa NotFOL && F.operand isa Predicate_FOL
function _refuted(F::FOLFormula, S::Set{FOLFormula}, d::Int = 0)
    F isa Predicate_FOL && return NotFOL(F) in S
    _is_atom_neg(F) && is_equality(F.operand) && F.operand.args[1] == F.operand.args[2] && return true   # t ≠ t
    _is_atom_neg(F) && return F.operand in S
    d >= 6 && return false
    a = _alpha(F)
    a === nothing || return any(c -> _refuted(c, S, d + 1), a[1])
    b = _beta(F)
    b === nothing || return any(c -> _refuted(c, S, d + 1), b[1]) && any(c -> _refuted(c, S, d + 1), b[2])
    return false
end

# Truth of a quantifier-free formula in the branch read with closed world
# (an atom is true iff it is in the branch), the model an open branch gives.
function _cwa(F::FOLFormula, S::Set{FOLFormula})
    F isa Predicate_FOL && return F in S
    _is_atom_neg(F) && return !(F.operand in S)
    a = _alpha(F)
    a === nothing || return all(c -> _cwa(c, S), a[1])
    b = _beta(F)
    b === nothing || return all(c -> _cwa(c, S), b[1]) || all(c -> _cwa(c, S), b[2])
    return false
end

function _expand(st::_TSState, node::TSNodeFOL, nums::Dict{FOLFormula, Int},
                 univs::Vector{Tuple{Forall, Int}}, done::Set{Tuple{Int, Term}}, terms::Vector{Term},
                 gs::Int = 0, gl::Int = 0)
    Fs = node.formulas
    st.nodes += 1
    why = _closure(Fs)
    if why !== nothing
        node.status, node.closure_reason, node.is_closed = :closed, why, true
        return node
    end
    if st.found
        node.status, node.closure_reason = :unknown, "not expanded (a model was already found)"
        return node
    end
    if node.depth >= st.max_depth || st.nodes >= st.max_nodes || time() > st.deadline
        node.status, node.closure_reason = :unknown, "limit reached"
        return node
    end
    function child!(newFs, derived, rule, from, id = node.branch_id; done0 = done, terms0 = terms,
                    gs0 = gs, gl0 = gl)
        numbers = Int[]
        nums1 = copy(nums)
        univs1 = univs
        for d in derived
            st.number += 1; push!(numbers, st.number); nums1[d] = st.number
            d isa Forall && (univs1 = [univs1; (d, st.number)])
        end
        terms1 = copy(terms0)
        foreach(d -> _ground_terms!(terms1, d), derived)
        c = TSNodeFOL(derived, numbers, rule, from, newFs, TSNodeFOL[], :internal, "", id, node.depth + 1, false)
        push!(node.children, c)
        return _expand(st, c, nums1, univs1, done0, terms1, gs0, gl0)
    end
    rest(i) = FOLFormula[Fs[j] for j in eachindex(Fs) if j != i]
    # α
    for (i, F) in enumerate(Fs)
        r = _alpha(F)
        r === nothing && continue
        comps, name = r
        child!([rest(i); comps], comps, name, get(nums, F, 0))
        return _finish!(node)
    end
    # δ
    for (i, F) in enumerate(Fs)
        F isa Exists || continue
        if st.finite_models && !isempty(terms)
            # reuse an element already named in the branch (shortest terms first), and as the last option a
            # new constant: sound and complete (if the new-constant branch closes, so do the others)
            k = 0
            for t in sort(terms; by = _tsize)
                k += 1
                inst = substitute_var(F.body, F.var, t)
                child!([rest(i); inst], FOLFormula[inst], "δ $t (reused)", get(nums, F, 0), node.branch_id * ".$k")
                st.found && return _finish!(node)          # a model: the other options are not needed
            end
            c = Const_FOL(st.fresh())
            inst = substitute_var(F.body, F.var, c)
            child!([rest(i); inst], FOLFormula[inst], "δ $c", get(nums, F, 0), node.branch_id * ".$(k + 1)")
            return _finish!(node)
        end
        c = Const_FOL(st.fresh())
        inst = substitute_var(F.body, F.var, c)
        child!([rest(i); inst], FOLFormula[inst], "δ $c", get(nums, F, 0))
        return _finish!(node)
    end
    # β and γ. Order of the β steps (the closed-world reading of a branch,
    # where an atom is true iff it is in the branch, is the model an open
    # branch gives):
    #  1. a β false in that reading with a side refuted at once (it closes):
    #     no real branching;
    #  2. another β false in that reading: it waits while γ adds instances
    #     that may close the branch, but only for a bounded number of γ steps,
    #     so it is eventually applied (fairness);
    #  3. a β already true in that reading: after γ is exhausted (those with a
    #     refuted side first).
    betas = Tuple{Int, Any}[(i, r) for (i, F) in enumerate(Fs) for r in (_beta(F),) if r !== nothing]
    S = Set{FOLFormula}(F for F in Fs if F isa Predicate_FOL || _is_atom_neg(F))   # literals
    islin(b) = any(c -> _refuted(c, S), b[2][1]) || any(c -> _refuted(c, S), b[2][2])
    false_cwa = [b for b in betas if !_cwa(Fs[b[1]], S)]
    lin = findfirst(islin, false_cwa)
    w = isempty(false_cwa) ? nothing : 1
    best, pending = nothing, 0
    for (j, t) in enumerate(isempty(terms) ? Term[Const_FOL("")] : terms), (k, (U, u)) in enumerate(univs)
        (u, t) in done && continue
        pending += 1
        key = (_tsize(t), j, k)
        (best === nothing || key < best[1]) && (best = (key, U, t, u))
    end
    function beta!(b, gs1, gl1)
        i, (l, rr, name) = b
        F = Fs[i]
        child!([rest(i); l], l, name, get(nums, F, 0), node.branch_id * ".1"; gs0 = gs1, gl0 = gl1)
        child!([rest(i); rr], rr, name, get(nums, F, 0), node.branch_id * ".2"; gs0 = gs1, gl0 = gl1)
        return _finish!(node)
    end
    lin === nothing || return beta!(false_cwa[lin], gs, gl)
    if w !== nothing && (best === nothing || (gs > 0 && gs >= gl))
        return beta!(false_cwa[w], 0, 0)
    end
    # γ (fair: smallest term first, universals in turn)
    if best !== nothing
        _, U, t, u = best
        isempty(terms) && (t = Const_FOL(st.fresh()))
        inst = substitute_var(U.body, U.var, t)
        done2 = push!(copy(done), (u, t))
        terms2 = t in terms ? terms : [terms; t]
        gs1, gl1 = w === nothing ? (0, 0) : (gs + 1, gs == 0 ? pending * max(1, length(terms))^2 : gl)
        child!([Fs; inst], FOLFormula[inst], "γ $t", u; done0 = done2, terms0 = terms2,
               gs0 = gs1, gl0 = gl1)
        return _finish!(node)
    end
    isempty(betas) || return beta!(betas[something(findfirst(islin, betas), 1)], 0, 0)
    node.status = :open                       # no rule applies: saturated open branch
    st.found = st.stop_at_model
    return node
end

function _finish!(node::TSNodeFOL)
    sts = [c.status for c in node.children]
    node.is_closed = all(==(:closed), sts)
    node.is_closed && (node.closure_reason = length(sts) == 1 ? "branch closes" : "both branches close")
    return node
end

"""
    TS_FOL(Γ; max_depth = 200, max_nodes = 20_000, max_time = Inf, stop_at_model = false,
           finite_models = false) -> TSNodeFOL
    TS_FOL(f; …)

Builds the semantic tableau of a set of sentences (or of one sentence).
With `stop_at_model = true` the construction stops at the first saturated open
branch (enough to know that the set is satisfiable and to get one model); the
nodes left unexpanded end as `:unknown`. The limits (depth of a branch, number
of nodes, seconds) also leave the remaining nodes as `:unknown`.
New constants are named `c1`, `c2`, … (avoiding the symbols already used).

With `finite_models = true` the δ rule branches: ∃x φ gives φ(t) for each ground term t of the
branch (shortest first) and, as the last option, φ(c) with a new constant. It finds finite models
that the usual δ rule misses (∀x ∃y R(x, y) with ∀x ¬R(x, x)… has a model with 3 elements, but a new
witness every time never closes the cycle). It is still sound and complete, but bigger when the set
is unsatisfiable; it implies `stop_at_model = true`. The rule appears as "δ t (reused)".
"""
function TS_FOL(Γ::AbstractVector; max_depth::Int = 200, max_nodes::Int = 20_000,
                max_time::Real = Inf, stop_at_model::Bool = false, finite_models::Bool = false)
    Fs = collect(FOLFormula, Γ)
    namer = let used = (sig = signature(Fs); Set{String}(c.name for c in sig.constants) ∪ keys(sig.functions) ∪ keys(sig.predicates)), k = Ref(0)
        () -> (while true; k[] += 1; n = "c$(k[])"; n in used || return n; end)
    end
    st = _TSState(length(Fs), 0, max_depth, max_nodes, namer, stop_at_model || finite_models, finite_models, false,
                  isfinite(max_time) ? time() + max_time : Inf)
    nums = Dict{FOLFormula, Int}(F => i for (i, F) in enumerate(Fs))
    root = TSNodeFOL(Fs, collect(1:length(Fs)), "premise", 0, Fs, TSNodeFOL[], :internal, "", "1", 0, false)
    terms = Term[]
    foreach(F -> _ground_terms!(terms, F), Fs)
    univs = Tuple{Forall, Int}[(F, i) for (i, F) in enumerate(Fs) if F isa Forall]
    _expand(st, root, nums, univs, Set{Tuple{Int, Term}}(), terms)
    return root
end
TS_FOL(f::FOLFormula; kw...) = TS_FOL(FOLFormula[f]; kw...)

"""
    tableau_status(t) -> :closed, :open or :unknown

`:closed` if every branch closes, `:open` if some branch is open and
saturated (there is a model), `:unknown` otherwise (limits reached).
"""
function tableau_status(t::TSNodeFOL)
    isempty(t.children) && return t.status
    sts = tableau_status.(t.children)
    any(==(:open), sts) && return :open
    all(==(:closed), sts) && return :closed
    return :unknown
end

_tri(s::Symbol, yes::Symbol) = s === :unknown ? nothing : s === yes

"""
    TS_SAT(f; verbose = false, kw...) -> true / false / nothing

Satisfiability by tableaux: `false` if the tableau closes, `true` if a branch
stays open (there is a model), `nothing` if the limits are reached.
"""
function TS_SAT(x; verbose::Bool = false, kw...)
    t = TS_FOL(x; kw...)
    verbose && print_TS_FOL(t)
    return _tri(tableau_status(t), :open)
end

"""
    TS_VALID(f; verbose = false, kw...) -> true / false / nothing

Validity by tableaux: `true` if the tableau of ¬f closes.
"""
function TS_VALID(f::FOLFormula; verbose::Bool = false, kw...)
    t = TS_FOL(NotFOL(f); kw...)
    verbose && print_TS_FOL(t)
    return _tri(tableau_status(t), :closed)
end

"""
    TS_LC(Γ, φ; verbose = false, kw...) -> true / false / nothing

Γ ⊨ φ iff the tableau of Γ ∪ {¬φ} closes. `Γ` can also be a single formula.
"""
function TS_LC(Γ::AbstractVector, φ::FOLFormula; verbose::Bool = false, kw...)
    t = TS_FOL(FOLFormula[Γ..., NotFOL(φ)]; kw...)
    verbose && print_TS_FOL(t)
    return _tri(tableau_status(t), :closed)
end
TS_LC(F::FOLFormula, φ::FOLFormula; kw...) = TS_LC([F], φ; kw...)

"""
    TS_solve(f; verbose = false, kw...) -> (satisfiable, valid)

Both answers (each `true`, `false` or `nothing`). With `verbose = true` prints
both tableaux and the classification.
"""
function TS_solve(f::FOLFormula; verbose::Bool = false, kw...)
    sat = TS_SAT(f; verbose = verbose, kw...)
    valid = TS_VALID(f; verbose = verbose, kw...)
    if verbose
        cls = valid === true ? "VALID" : sat === false ? "UNSATISFIABLE" :
              (sat === true && valid === false) ? "CONTINGENT" : "UNKNOWN (limits reached)"
        println("Satisfiable: ", something(sat, "?"), "    Valid: ", something(valid, "?"), "    → ", cls)
    end
    return sat, valid
end

# ─── Models ─────────────────────────────────────────────────────────────────

"""Leaves of the open (saturated) branches."""
open_branches(t::TSNodeFOL) = isempty(t.children) ? (t.status === :open ? [t] : TSNodeFOL[]) :
                              reduce(vcat, open_branches.(t.children); init = TSNodeFOL[])

"""
    branch_model(leaf) -> LStructure

Herbrand structure described by an open branch: its universe is the set of
ground terms of the branch (as strings), constants denote themselves,
functions map terms to terms (to the first element when the result is not in
the branch) and atoms are true exactly when they appear in the branch.
"""
function branch_model(leaf::TSNodeFOL)
    any(F -> _is_literal(F) && is_equality(_literal_atom(F)), leaf.formulas) && return _quotient_model(leaf.formulas)
    terms = Term[]
    foreach(F -> _ground_terms!(terms, F), leaf.formulas)
    isempty(terms) && push!(terms, Const_FOL("c0"))
    U = Set{Any}(string(t) for t in terms)
    d0 = string(first(terms))
    preds = Dict{String, Set{Tuple}}()
    for F in leaf.formulas
        F isa Predicate_FOL && push!(get!(preds, F.name, Set{Tuple}()), Tuple(string(a) for a in F.args))
    end
    sig = signature(leaf.formulas)
    funcs = Dict{String, Dict{Tuple, Any}}()
    strs = collect(U)
    for (fname, n) in sig.functions
        tab = Dict{Tuple, Any}()
        for args in Iterators.product(ntuple(_ -> strs, n)...)
            s = "$fname(" * join(args, ", ") * ")"
            tab[args] = s in U ? s : d0
        end
        funcs[fname] = tab
    end
    consts = Dict{String, Any}(c.name => c.name for c in sig.constants)
    for t in terms
        t isa Const_FOL && (consts[t.name] = t.name)
    end
    return LStructure(U, preds, funcs, consts)
end

"""`one_model(t)`: a model of the tableau's formulas from an open branch (or `nothing`)."""
one_model(t::TSNodeFOL) = (bs = open_branches(t); isempty(bs) ? nothing : branch_model(first(bs)))

"""`all_models(t; max_models = 10)`: models from the open branches."""
all_models(t::TSNodeFOL; max_models::Int = 10) = [branch_model(b) for b in first(open_branches(t), max_models)]

"""`to_LS(M)`: the structure itself (kept for compatibility: models are already `LStructure`s)."""
to_LS(M::LStructure) = M

"""`print_model(M)`: same as `show_LS(M)`."""
print_model(M::LStructure; io::IO = stdout) = show_LS(io, M)

# ─── Printing ───────────────────────────────────────────────────────────────

"""
    print_TS_FOL([io], t)

Prints the tableau: every formula with its number and, in brackets, the
number of the formula it comes from and the rule applied (`[2, γ a]`);
branches indented.
"""
print_TS_FOL(t::TSNodeFOL) = print_TS_FOL(stdout, t)
function print_TS_FOL(io::IO, t::TSNodeFOL, ind::String = "")
    if t.rule == "premise"
        for (n, F) in zip(t.numbers, t.derived)
            println(io, ind, lpad(n, 3), ": ", F, "   [premise]")
        end
    else
        for (n, F) in zip(t.numbers, t.derived)
            println(io, ind, lpad(n, 3), ": ", F, "   [", t.from, ", ", t.rule, "]")
        end
    end
    if isempty(t.children)
        msg = t.status === :closed ? "⊗ CLOSED: $(t.closure_reason)" :
              t.status === :open   ? "✓ OPEN (model)" : "… UNKNOWN (limit reached)"
        println(io, ind, "     ", msg)
    elseif length(t.children) == 1
        print_TS_FOL(io, t.children[1], ind)
    else
        for c in t.children
            println(io, ind, "  ├─ branch ", c.branch_id)
            print_TS_FOL(io, c, ind * "  │  ")
        end
    end
end
Base.show(io::IO, t::TSNodeFOL) = print(io, "TSNodeFOL(", tableau_status(t), ")")
Base.show(io::IO, ::MIME"text/plain", t::TSNodeFOL) = print_TS_FOL(io, t)
