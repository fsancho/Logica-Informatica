# ════════════════════════════════════════════════════════════════════════════
#  SEMANTIC TABLEAUX
# ════════════════════════════════════════════════════════════════════════════
#
#   α rules (one branch)            β rules (two branches)
#   φ ∧ ψ      ⇒ φ, ψ               φ ∨ ψ      ⇒ φ | ψ
#   ¬(φ ∨ ψ)   ⇒ ¬φ, ¬ψ             ¬(φ ∧ ψ)   ⇒ ¬φ | ¬ψ
#   ¬(φ → ψ)   ⇒ φ, ¬ψ              φ → ψ      ⇒ ¬φ | ψ
#   ¬¬φ        ⇒ φ                  φ ↔ ψ      ⇒ φ, ψ | ¬φ, ¬ψ
#   ⊤, ¬⊥      ⇒ (removed)          ¬(φ ↔ ψ)   ⇒ φ, ¬ψ | ¬φ, ψ
#
#   A branch closes when it contains p and ¬p, or ⊥ (or ¬⊤).
#   A branch is open (a model) when only literals remain and it is not closed.
#
# In every node the α rules are applied until no more apply, then the first β
# formula (in order) is used to branch.

# ─── Rules ──────────────────────────────────────────────────────────────────

"""
    α_rule(f) -> Vector{FormulaPL} or nothing

Formulas produced by the α rule for `f`, or `nothing` if `f` is not an α formula.
"""
α_rule(f::FormulaPL) = nothing
α_rule(f::And_PL)    = FormulaPL[f.left, f.right]
α_rule(::Top_PL)     = FormulaPL[]
α_rule(f::Neg_PL)    = _α_neg(f.operand)
_α_neg(f::FormulaPL) = nothing
_α_neg(f::Or_PL)     = FormulaPL[!f.left, !f.right]
_α_neg(f::Imp_PL)    = FormulaPL[f.left, !f.right]
_α_neg(f::Neg_PL)    = FormulaPL[f.operand]
_α_neg(::Bottom_PL)  = FormulaPL[]

"""
    β_rule(f) -> (left, right) or nothing

The two branches produced by the β rule for `f`, or `nothing`.
"""
β_rule(f::FormulaPL) = nothing
β_rule(f::Or_PL)     = (FormulaPL[f.left], FormulaPL[f.right])
β_rule(f::Imp_PL)    = (FormulaPL[!f.left], FormulaPL[f.right])
β_rule(f::Iff_PL)    = (FormulaPL[f.left, f.right], FormulaPL[!f.left, !f.right])
β_rule(f::Neg_PL)    = _β_neg(f.operand)
_β_neg(f::FormulaPL) = nothing
_β_neg(f::And_PL)    = (FormulaPL[!f.left], FormulaPL[!f.right])
_β_neg(f::Iff_PL)    = (FormulaPL[f.left, !f.right], FormulaPL[!f.left, f.right])

"""
    rule_type(f) -> String or nothing

Name of the tableau rule that applies to `f`: "α∧", "α¬∨", "α¬→", "α¬¬",
"α⊤", "α¬⊥" (one branch) or "β∨", "β→", "β↔", "β¬∧", "β¬↔" (two branches);
`nothing` for literals and ⊥.
"""
rule_type(f::FormulaPL) = nothing
rule_type(::And_PL)     = "α∧"
rule_type(::Top_PL)     = "α⊤"
rule_type(::Or_PL)      = "β∨"
rule_type(::Imp_PL)     = "β→"
rule_type(::Iff_PL)     = "β↔"
rule_type(f::Neg_PL)    = _rule_type_neg(f.operand)
_rule_type_neg(f::FormulaPL) = nothing
_rule_type_neg(::Or_PL)      = "α¬∨"
_rule_type_neg(::Imp_PL)     = "α¬→"
_rule_type_neg(::Neg_PL)     = "α¬¬"
_rule_type_neg(::Bottom_PL)  = "α¬⊥"
_rule_type_neg(::And_PL)     = "β¬∧"
_rule_type_neg(::Iff_PL)     = "β¬↔"

"""
    apply_α(Fs[, log]) -> (new_Fs, applied::Bool)

Applies the α rule to every α formula of `Fs` (one pass). If a vector `log` is
given, each application is pushed to it as `(formula, rule_type(formula), result)`.
"""
function apply_α(Fs::AbstractVector, log = nothing)
    out, applied = FormulaPL[], false
    for F in Fs
        r = α_rule(F)
        if r === nothing
            push!(out, F)
        else
            append!(out, r)
            applied = true
            log === nothing || push!(log, (F, rule_type(F), r))
        end
    end
    return out, applied
end

"""
    apply_β(Fs) -> (found::Bool, left_branch, right_branch, used_formula)

Applies the β rule to the first β formula of `Fs`.
"""
function apply_β(Fs::AbstractVector)
    for (i, F) in enumerate(Fs)
        r = β_rule(F)
        r === nothing && continue
        rest = FormulaPL[Fs[j] for j in eachindex(Fs) if j != i]
        return true, vcat(rest, r[1]), vcat(rest, r[2]), F
    end
    return false, FormulaPL[], FormulaPL[], nothing
end

"""
    has_contradiction(Fs) -> (Bool, reason::String)

Detects p and ¬p (or ⊥, ¬⊤) in a set of formulas.
"""
function has_contradiction(Fs::AbstractVector)
    any(F -> F isa Bottom_PL || F == !⊤, Fs) && return true, "⊥"
    pos = Set{Var_PL}(F for F in Fs if F isa Var_PL)
    neg = Set{Var_PL}(F.operand for F in Fs if F isa Neg_PL && F.operand isa Var_PL)
    both = pos ∩ neg
    isempty(both) && return false, ""
    x = minimum(both)
    return true, "$x and ¬$x"
end

"""Same as `is_literal` (name used in the tableaux literature)."""
is_atomic(f::FormulaPL) = is_literal(f)

# ─── Tableau tree ───────────────────────────────────────────────────────────

"""
    TableauNode

Node of a semantic tableau:

- `formulas`        formulas of the node after applying all the α rules
- `is_closed`       whether every branch below is closed
- `closure_reason`  "p and ¬p", "⊥" or "both branches close"
- `beta`            formula used to branch (`nothing` in leaves); its rule is `rule_type(beta)`
- `children`        the two sub-tableaux (empty in leaves)
- `branch_id`       "1", "1.1", "1.2", …
- `depth`
- `alpha_steps`     the α rules applied in this node, in order: `(formula, rule, result)`,
                    e.g. `(p ∧ q, "α∧", [p, q])`
"""
mutable struct TableauNode
    formulas::Vector{FormulaPL}
    is_closed::Bool
    closure_reason::String
    beta::Union{FormulaPL, Nothing}
    children::Vector{TableauNode}
    branch_id::String
    depth::Int
    alpha_steps::Vector{Tuple{FormulaPL, String, Vector{FormulaPL}}}
end
TableauNode(Fs, closed, reason, beta, children, id, depth) =
    TableauNode(Fs, closed, reason, beta, children, id, depth, Tuple{FormulaPL, String, Vector{FormulaPL}}[])

"""
    OpenBranch

An open branch of a tableau: its identifier and its literals (sorted, without
repetitions). `⋀(b.literals)` is the corresponding conjunction.
"""
struct OpenBranch
    branch_id::String
    literals::Vector{FormulaPL}
end
Base.getindex(b::OpenBranch, k::AbstractString) =       # compatibility with b["literals"]
    k == "literals" ? b.literals : k == "branch_id" ? b.branch_id : throw(KeyError(k))
Base.show(io::IO, b::OpenBranch) = print(io, "branch ", b.branch_id, ": ", ⋀(b.literals))

_litkey(f::Var_PL) = (f, false)
_litkey(f::Neg_PL) = (f.operand, true)

function _ts(Fs::Vector{FormulaPL}, depth::Int, id::String, open::Vector{OpenBranch}, b::_Budget)
    _tick!(b)
    node = TableauNode(Fs, false, "", nothing, TableauNode[], id, depth)
    current = Fs
    while true
        closed, why = has_contradiction(current)
        if closed
            node.formulas, node.is_closed, node.closure_reason = current, true, why
            return node
        end
        current, applied = apply_α(current, node.alpha_steps)
        applied || break
    end
    node.formulas = current
    found, left, right, F = apply_β(current)
    if !found                                     # only literals: open branch
        push!(open, OpenBranch(id, sort!(unique(current), by = _litkey)))
        return node
    end
    node.beta = F
    node.children = [_ts(left, depth + 1, id * ".1", open, b), _ts(right, depth + 1, id * ".2", open, b)]
    node.is_closed = all(c -> c.is_closed, node.children)
    node.is_closed && (node.closure_reason = "both branches close")
    return node
end

"""
    TS(f; max_nodes = typemax(Int), max_time = Inf)  -> (root::TableauNode, open_branches::Vector{OpenBranch})
    TS(Γ; …)                                         -> (root, open_branches)

Builds the complete semantic tableau of a formula or of a set of formulas.
The set is satisfiable iff `!root.is_closed`; each open branch describes
models of it. The optional limits (number of nodes and seconds) throw a
`LimitExceeded` when reached; all the `TS_*` functions accept them too.
"""
function TS(Γ::AbstractVector; max_nodes::Integer = typemax(Int), max_time::Real = Inf)
    open = OpenBranch[]
    root = _ts(collect(FormulaPL, Γ), 0, "1", open, _budget("tableau", :max_nodes, max_nodes, max_time))
    return root, open
end
TS(f::FormulaPL; kw...) = TS(FormulaPL[f]; kw...)

"""
    TS_SAT(f; verbose = false, max_nodes, max_time) -> (Bool, models::Vector{FormulaPL})

Satisfiability by tableaux. Returns the result and, for each open branch, the
conjunction of its literals. With `verbose = true` prints the tableau.
"""
function TS_SAT(x::Union{FormulaPL, AbstractVector}; verbose::Bool = false, kw...)
    root, open = TS(x; kw...)
    verbose && print_TS(root)
    return !root.is_closed, [⋀(b.literals) for b in open]
end

"""
    TS_TAUT(f; verbose = false, max_nodes, max_time) -> Bool

Validity by tableaux: `f` is a tautology iff the tableau of `¬f` closes.
"""
function TS_TAUT(f::FormulaPL; verbose::Bool = false, kw...)
    root, _ = TS(!f; kw...)
    verbose && print_TS(root)
    return root.is_closed
end

"""
    TS_LC(Γ, φ; verbose = false, max_nodes, max_time) -> Bool

Γ ⊨ φ iff the tableau of Γ ∪ {¬φ} closes. `Γ` can also be a single formula.
"""
function TS_LC(Γ::AbstractVector, φ::FormulaPL; verbose::Bool = false, kw...)
    root, _ = TS(FormulaPL[Γ..., !φ]; kw...)
    verbose && print_TS(root)
    return root.is_closed
end
TS_LC(F::FormulaPL, φ::FormulaPL; kw...) = TS_LC([F], φ; kw...)

"""
    TS_solve(f; verbose = false, max_nodes, max_time) -> (satisfiable, tautology)

Classifies `f` with two tableaux (for `f` and for `¬f`). With `verbose = true`
prints both tableaux and a summary. The limits apply to each tableau.
"""
function TS_solve(f::FormulaPL; verbose::Bool = false, kw...)
    verbose && println("Tableau for ", f, ":")
    sat, ms = TS_SAT(f; verbose = verbose, kw...)
    verbose && println("\nTableau for ¬(", f, "):")
    taut = TS_TAUT(f; verbose = verbose, kw...)
    if verbose
        println("\nSatisfiable: ", sat ? "YES" : "NO", "    Tautology: ", taut ? "YES" : "NO")
        println("Classification: ", taut ? "TAUTOLOGY" : sat ? "CONTINGENT" : "CONTRADICTION")
        foreach(((i, m),) -> println("  model $i: ", m), enumerate(ms))
    end
    return sat, taut
end

"""
    DNF_from_TS(f; max_nodes, max_time) -> FormulaPL

DNF read from the open branches of the tableau of `f` (⊥ if it closes).
"""
DNF_from_TS(f::FormulaPL; kw...) = ⋁([⋀(b.literals) for b in TS(f; kw...)[2]])

"""
    CNF_from_TS(f; max_nodes, max_time) -> FormulaPL

CNF read from the open branches of the tableau of `¬f`: each branch gives the
clause with the complementary literals (⊤ if the tableau of ¬f closes).
"""
CNF_from_TS(f::FormulaPL; kw...) =
    ⋀([⋁([move_negation_in(!l) for l in b.literals]) for b in TS(!f; kw...)[2]])

# ─── Printing ───────────────────────────────────────────────────────────────

"""
    print_TS([io], tableau)

Prints a tableau (a `TableauNode` or the result of `TS`) with one block per
node, indented by depth: the α rules applied in the node (`α∧: p ∧ q ⇒ p, q`),
its formulas, and how it ends (closed, open, or the β rule used to branch).
"""
print_TS(t) = print_TS(stdout, t)
print_TS(io::IO, t::Tuple{TableauNode, Any}) = print_TS(io, t[1])
function print_TS(io::IO, node::TableauNode)
    ind = "  "^node.depth
    println(io, ind, "Branch ", node.branch_id, ":")
    for (F, rule, result) in node.alpha_steps
        println(io, ind, "  ", rule, ": ", F, " ⇒ ", isempty(result) ? "(removed)" : join(result, ", "))
    end
    for F in node.formulas
        println(io, ind, "  ", F)
    end
    if node.is_closed && isempty(node.children)
        println(io, ind, "  ⊗ CLOSED: ", node.closure_reason)
    elseif isempty(node.children)
        lits = sort!(unique(node.formulas), by = _litkey)
        println(io, ind, "  ✓ OPEN: ", ⋀(lits))
    else
        println(io, ind, "  ", rule_type(node.beta), ": ", node.beta)
    end
    foreach(c -> print_TS(io, c), node.children)
end

Base.show(io::IO, node::TableauNode) =
    print(io, "TableauNode(", node.branch_id, ", ", node.is_closed ? "closed" : "open", ")")
Base.show(io::IO, ::MIME"text/plain", node::TableauNode) = print_TS(io, node)

# ─── Graphical display (needs Plots.jl) ─────────────────────────────────────

"""
    plot_TS(tableau; title = "Semantic Tableau", font_size = 12, figure_size = (1200, 1200))

Draws the tableau (a `TableauNode` or the result of `TS`) as a tree with
Plots.jl. Requires `using Plots` beforehand. Closed leaves in red, open leaves
in green, internal nodes in blue.

    using Plots
    p, q = vars(:p, :q)
    (p & q) | (!p & !q) |> TS |> plot_TS
"""
function plot_TS(t; kw...)
    isdefined(Main, :Plots) || error("plot_TS needs Plots.jl: run `using Plots` first")
    return _plot_TS(Main.Plots, t isa Tuple ? t[1] : t; kw...)
end

"""
    save_TS_plot(tableau, filename; kw...)

Draws the tableau with `plot_TS` and saves it (`.png`, `.pdf`, `.svg`, …).
"""
function save_TS_plot(t, filename::AbstractString; kw...)
    isdefined(Main, :Plots) || error("save_TS_plot needs Plots.jl: run `using Plots` first")
    plt = plot_TS(t; kw...)
    Main.Plots.savefig(plt, filename)
    return plt
end

# Layout: each node gets an x position inside the horizontal interval of its
# parent (split evenly among the children); y decreases with depth.
function _layout!(pos, node::TableauNode, x, y, width)
    pos[node] = (x, y)
    n = length(node.children)
    for (i, c) in enumerate(node.children)
        _layout!(pos, c, x - width / 2 + width / n * (i - 0.5), y - 2.5, width / n)
    end
    return pos
end

_short(s::AbstractString, n) = length(s) <= n ? s : first(s, n - 3) * "..."

function _node_label(node::TableauNode)
    maxf = isempty(node.children) ? 4 : 3
    lines = [_short(string(F), 20) for F in first(node.formulas, maxf)]
    length(node.formulas) > maxf && push!(lines, "... ($(length(node.formulas) - maxf) more)")
    if isempty(node.children)
        push!(lines, node.is_closed ? "⊗ ($(node.closure_reason))" : "✓ SAT")
    end
    return join(lines, "\n")
end

_node_color(node::TableauNode) = !isempty(node.children) ? :lightblue : node.is_closed ? :red : :green

# `P` is the Plots module: the drawing code does not depend on Plots at load time.
function _plot_TS(P::Module, root::TableauNode; title = "Semantic Tableau", font_size = 12,
                  figure_size = (1200, 1200), kw...)
    pos = _layout!(IdDict{TableauNode, Tuple{Float64, Float64}}(), root, 0.0, 0.0, 10.0)
    plt = P.plot(size = figure_size, title = title, titlefontsize = font_size + 6,
                 legend = :topright, framestyle = :none, aspect_ratio = :equal)
    for (node, (x, y)) in pos, c in node.children
        cx, cy = pos[c]
        P.plot!(plt, [x, cx], [y, cy], color = :black, linewidth = 1, alpha = 0.6, label = "")
    end
    pts = collect(values(pos))
    xs, ys = first.(pts), last.(pts)
    P.xlims!(plt, minimum(xs) - 1.0, maximum(xs) + 1.0)
    P.ylims!(plt, minimum(ys) - 1.5, maximum(ys) + 0.5)
    w, h = 0.8, 0.4
    for (node, (x, y)) in pos
        P.plot!(plt, [x - w/2, x + w/2, x + w/2, x - w/2, x - w/2], [y - h/2, y - h/2, y + h/2, y + h/2, y - h/2],
                seriestype = :shape, fillcolor = _node_color(node), linecolor = :black, linewidth = 2, label = "")
        P.annotate!(plt, x, y, P.text(node.branch_id, font_size, :center, :black))
        P.annotate!(plt, x, y - h/2 - 0.4, P.text(_node_label(node), font_size - 1, :center, :black))
    end
    P.scatter!(plt, [NaN], [NaN], color = :red, markersize = 6, label = "Closed branch")
    P.scatter!(plt, [NaN], [NaN], color = :green, markersize = 6, label = "Open branch")
    P.scatter!(plt, [NaN], [NaN], color = :lightblue, markersize = 6, label = "Internal node")
    return plt
end
