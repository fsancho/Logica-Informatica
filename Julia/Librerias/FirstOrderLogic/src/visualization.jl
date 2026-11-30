# ════════════════════════════════════════════════════════════════════════════
#  GRAPHS OF TABLEAUX AND REFUTATIONS (Graphviz)
# ════════════════════════════════════════════════════════════════════════════
#
# The algorithms only produce a neutral description of the graph (`GraphDesc`).
# From it:
#   · dot_source(x)   the Graphviz DOT text (no dependencies)
#   · to_dot(x)       a GraphvizDotLang graph, displayed as an image in VS Code,
#                     Jupyter or Pluto (GraphvizDotLang is loaded on demand: it
#                     only has to be installed)
#   · to_file(x, path; format = "svg")   writes path.dot and, if the `dot`
#                     program is installed, path.svg / .png / .pdf
# A future web or Term.jl front-end can use the same description.

"""Neutral description of a graph: nodes and edges with Graphviz attributes."""
struct GraphDesc
    title::String
    nodes::Vector{Tuple{String, Dict{Symbol, String}}}
    edges::Vector{Tuple{String, String, Dict{Symbol, String}}}
end

const _NODE_STYLE = Dict(
    :premise  => Dict(:shape => "box", :style => "filled", :fillcolor => "lightcyan"),
    :internal => Dict(:shape => "box", :style => "filled", :fillcolor => "white"),
    :closed   => Dict(:shape => "box", :style => "filled", :fillcolor => "mistyrose", :color => "red"),
    :open     => Dict(:shape => "box", :style => "filled", :fillcolor => "honeydew", :color => "darkgreen"),
    :unknown  => Dict(:shape => "box", :style => "filled,dashed", :fillcolor => "lightgray"),
)

"""
    graph_description(t::TSNodeFOL) / graph_description(h::RESHistory; only_proof = true)

The `GraphDesc` of a tableau (one box per rule application, with its numbered
formulas) or of a resolution derivation (the refutation, or every step).
"""
function graph_description(t::TSNodeFOL)
    nodes, edges = Tuple{String, Dict{Symbol, String}}[], Tuple{String, String, Dict{Symbol, String}}[]
    k = Ref(0)
    function visit(n, parent)
        k[] += 1; id = "n$(k[])"
        lines = [n.rule == "premise" ? "$num: $F" : "$num: $F  [$(n.from), $(n.rule)]" for (num, F) in zip(n.numbers, n.derived)]
        isempty(n.children) && push!(lines, n.status === :closed ? "⊗ $(n.closure_reason)" :
                                            n.status === :open ? "✓ open (model)" : "… unknown")
        kind = n.rule == "premise" && !isempty(n.children) ? :premise : isempty(n.children) ? n.status : :internal
        push!(nodes, (id, merge(Dict(:label => join(lines, "\n")), _NODE_STYLE[kind])))
        parent === nothing || push!(edges, (parent, id, length(n.branch_id) > 0 && n.rule[1] == 'β' ? Dict(:label => n.branch_id) : Dict{Symbol, String}()))
        foreach(c -> visit(c, id), n.children)
    end
    visit(t, nothing)
    return GraphDesc("Semantic tableau: $(tableau_status(t))", nodes, edges)
end

function graph_description(h::RESHistory; only_proof::Bool = true)
    steps = only_proof && h.final_result === :unsat ? refutation(h) : h.steps
    ids = Dict{Clause, String}()
    nodes, edges = Tuple{String, Dict{Symbol, String}}[], Tuple{String, String, Dict{Symbol, String}}[]
    used = Set{Clause}(c for s in steps for c in (s.parent1, s.parent2) if c !== nothing)
    for C in h.initial_clauses
        (only_proof && !(C in used) && !isempty(steps)) && continue
        id = "c$(length(ids) + 1)"; ids[C] = id
        push!(nodes, (id, Dict(:label => "C$(length(ids)): $C", :shape => "box", :style => "filled", :fillcolor => "lightcyan")))
    end
    for s in steps
        id = "c$(length(ids) + 1)"; ids[s.resolvent] = id
        attrs = isempty(s.resolvent) ?
            Dict(:label => "☐", :shape => "circle", :style => "filled", :fillcolor => "red", :fontcolor => "white") :
            Dict(:label => "C$(length(ids)): $(s.resolvent)", :shape => "box", :style => "filled", :fillcolor => "honeydew")
        push!(nodes, (id, attrs))
        lab = isempty(s.mgu) ? Dict{Symbol, String}() : Dict(:label => string(s.mgu), :fontcolor => "blue")
        push!(edges, (ids[s.parent1], id, lab))
        s.parent2 === nothing || push!(edges, (ids[s.parent2], id, Dict(:style => "dashed")))
    end
    return GraphDesc("Resolution: $(h.final_result)", nodes, edges)
end

_dotq(s) = "\"" * replace(s, "\\" => "\\\\", "\"" => "\\\"", "\n" => "\\n") * "\""
_dotattrs(d) = isempty(d) ? "" : " [" * join(("$k=$(_dotq(v))" for (k, v) in sort!(collect(d), by = first)), ", ") * "]"

"""
    dot_source(x) -> String

Graphviz DOT text of a tableau (`TSNodeFOL`), a derivation (`RESHistory`),
a formula (its refutation by resolution) or a `GraphDesc`.
"""
dot_source(x) = dot_source(graph_description(x))
dot_source(f::FOLFormula) = dot_source(resolution_trace(f))
function dot_source(g::GraphDesc)
    io = IOBuffer()
    println(io, "digraph G {")
    println(io, "  rankdir=TB; labelloc=\"t\"; label=", _dotq(g.title), "; fontname=\"sans-serif\";")
    println(io, "  node [fontname=\"sans-serif\", fontsize=\"11\"]; edge [fontname=\"sans-serif\", fontsize=\"9\"];")
    foreach(((id, a),) -> println(io, "  ", id, _dotattrs(a), ";"), g.nodes)
    foreach(((p, c, a),) -> println(io, "  ", p, " -> ", c, _dotattrs(a), ";"), g.edges)
    println(io, "}")
    return String(take!(io))
end

function _gvl(G::Module, g::GraphDesc)
    gr = G.digraph(rankdir = "TB")
    gr = gr |> G.attr(:graph; label = g.title, labelloc = "t", fontname = "sans-serif")
    gr = gr |> G.attr(:node; fontname = "sans-serif", fontsize = "11")
    gr = gr |> G.attr(:edge; fontname = "sans-serif", fontsize = "9")
    for (id, a) in g.nodes
        gr = gr |> G.node(id; a...)
    end
    for (p, c, a) in g.edges
        gr = gr |> G.edge(p, c; a...)
    end
    return gr
end

"""
    to_dot(x)

Graph of a tableau (`TSNodeFOL`) or of a resolution derivation (`RESHistory`,
or a formula: its refutation) as a GraphvizDotLang object, which notebooks and
VS Code display as an image. GraphvizDotLang must be installed (it is loaded
on demand); otherwise use `dot_source(x)`.
"""
function to_dot(x)
    desc = x isa FOLFormula ? graph_description(resolution_trace(x)) : graph_description(x)
    if !isdefined(Main, :GraphvizDotLang)
        Base.find_package("GraphvizDotLang") === nothing &&
            error("to_dot needs GraphvizDotLang (] add GraphvizDotLang); dot_source(x) gives the DOT text")
        Core.eval(Main, :(import GraphvizDotLang))
    end
    G = Base.invokelatest(getglobal, Main, :GraphvizDotLang)    # module loaded in a newer world
    return Base.invokelatest(_gvl, G, desc)
end

"""
    to_file(x, path; format = "svg") -> String

Writes `path.dot` and, if Graphviz's `dot` program is available, renders
`path.format`. Returns the name of the file written last.
"""
function to_file(x, path::AbstractString; format::AbstractString = "svg")
    src = dot_source(x)
    write("$path.dot", src)
    Sys.which("dot") === nothing && return "$path.dot"
    run(`dot -T$format $path.dot -o $path.$format`)
    return "$path.$format"
end

"""
    proof_of_insat_graph(f; kw...)

Graph of the refutation of the clauses of `f` (same as `to_dot(resolution_trace(f))`;
name kept from version 1).
"""
proof_of_insat_graph(f; kw...) = to_dot(resolution_trace(f; kw...))
