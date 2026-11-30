# board.jl - Reading a model at a glance: the true variables of a family r(i,j,…) laid out by their
# indices (board), and the opposite direction, premises from a matrix of data (fix).

"""
    Board

A model (or several families of variables of a model) laid out as a table; built by [`board`](@ref).

Fields:
- `families`: the names of the families (`["r"]`, or `["color", "pet"]`);
- `rows`, `cols`: the labels of the rows and columns (numbers or names);
- `pages`: one tuple of labels per page (`[()]` when there is a single table);
- `cells`: an array `rows × cols × pages…` (a `Matrix` when there is a single table). Each cell is
  `true`/`false` (marks), the value written in it, `nothing` (no value) or a vector (several values);
- `value`: the index written in the cells (`nothing`: marks);
- `marks`, `format`: how the cells are written.

`show` draws it as text; `g.cells` gives the data, to compare with an expected solution.
"""
struct Board
    families::Vector{String}
    rows::Vector{Any}
    cols::Vector{Any}
    pages::Vector{Tuple}
    cells::Array{Any}
    value::Union{Nothing, Int}
    marks::Tuple{String, String}
    format::Any
end

# "r(1,2)" ⇒ ("r", Any[1, 2]); names without parentheses ⇒ nothing.
function _board_split(name::AbstractString)
    i = findfirst('(', name)
    (i === nothing || !endswith(name, ")") || i == 1) && return nothing
    inner = name[nextind(name, i):prevind(name, lastindex(name))]
    args, depth, start = Any[], 0, 1
    for (k, c) in pairs(inner)
        if c == '('; depth += 1
        elseif c == ')'; depth -= 1
        elseif c == ',' && depth == 0
            push!(args, _board_label(inner[start:prevind(inner, k)])); start = nextind(inner, k)
        end
    end
    push!(args, _board_label(inner[start:end]))
    return (name[1:prevind(name, i)], args)
end

_board_label(s) = (t = strip(s); n = tryparse(Int, t); n === nothing ? String(t) : n)

# Labels in order: numbers first (numerically), then names (alphabetically).
_board_sort(labels) = sort!(unique(labels); by = x -> x isa Integer ? (0, x, "") : (1, 0, string(x)))

# (indices, truth) of every variable of a family, from the names or from an array of variables.
function _board_entries(v::AbstractDict, family::Union{AbstractString, Symbol})
    name = string(family)
    out = Tuple{Vector{Any}, Bool}[]
    for (x, b) in v
        parts = _board_split(x.name)
        parts === nothing || parts[1] == name || continue
        parts === nothing || push!(out, (parts[2], b))
    end
    isempty(out) && throw(ArgumentError("the model has no variables $(name)(…)"))
    length(unique(length(first(e)) for e in out)) == 1 ||
        throw(ArgumentError("the variables $(name)(…) do not all have the same number of indices"))
    return name, out
end

function _board_entries(v::AbstractDict, family::AbstractArray{Var_PL})
    out = [(Any[Tuple(I)...], Base.get(v, family[I], false)) for I in CartesianIndices(family)]
    name = (p = _board_split(first(family).name)) === nothing ? first(family).name : p[1]
    return name, out
end

"""
    board(model, r; value, rows, cols, marks = ("■", "·"), format = nothing) -> Board
    board(model, family₁, family₂, …; …)

Lays out the variables `r(i,j,…)` of a model (a `Valuation`, as given by `DPLL` or `CDCL`) as a table, so
that a solution can be checked at a glance. `r` is the name of the family (`:r` or `"r"`) or an array of
variables (then the indices are the positions in the array).

**The rule:** the first two indices are the row and the column; if there is a third, it is what is
written in the cell.

| variables  | shows                                    | e.g.                     |
|:-----------|:-----------------------------------------|:-------------------------|
| `r(i,j)`   | a board with a mark where `r(i,j)` is true | N queens, graphs        |
| `s(i,j,k)` | an i × j board with k in each cell        | Sudoku, Latin squares    |
| `c(x)`     | a column with a mark for each true `c(x)` | subsets                  |

- `value = k`: index `k` is written in the cell (`value = nothing`: marks). By default, the last index when
  there are three or more, or when several families are given.
- With more indices left than two, the rest make **pages** (as Julia shows `A[:, :, k]`).
- With **several families** (`board(m, :color, :pet, :drink)`), each family is a column, and the rows are
  their first index (the Einstein puzzle: one row per house).
- A cell with **no true value** shows `·`, and one with **several** shows them all, `{3,7}`: a missing
  «exactly one» shows at once.
- `rows`, `cols`: the labels to show and their order (by default all of them, numbers before names).
- `marks`: the text of true and false cells; `format`: how a value is written (a `Dict` or a function).

```julia
sat, m = DPLL(reinas(r4))
board(m, :r; marks = ("♕", "·"))
board(m, :s)                                   # Sudoku: s(i,j,k) ⇒ k in the cell (i,j)
board(m, :c; value = 2)                        # c(country, colour): a column with the colour
board(m, :c; value = 2, format = Dict(1 => "red", 2 => "green"))
g = board(m, :s); g.cells == solution          # the data, to compare
```

See also [`fix`](@ref), the opposite direction.
"""
function board(v::AbstractDict, families...; value = :auto, rows = nothing, cols = nothing,
              marks::Tuple{AbstractString, AbstractString} = ("■", "·"), format = nothing)
    isempty(families) && throw(ArgumentError("board(model, r): say which family of variables to show"))
    data = [_board_entries(v, f) for f in families]
    several = length(data) > 1
    dims = [length(first(first(d[2]))) for d in data]
    vi = value === :auto ? (several || dims[1] >= 3 ? :last : nothing) : value
    if vi !== nothing && vi !== :last
        (vi isa Integer && all(1 <= vi <= d for d in dims)) ||
            throw(ArgumentError("value = $(repr(vi)): it must be the position of an index (1…$(minimum(dims)))"))
    end
    pos(d) = vi === :last ? d : vi                    # the index that is written in the cell (or nothing)
    axes_of(d) = [k for k in 1:d if k != pos(d)]      # the other indices: row, column, pages
    if several
        all(length(axes_of(d)) == 1 for d in dims) ||
            throw(ArgumentError("with several families, each one needs two indices (row and value), as color(house, c)"))
    end
    nax = several ? 1 : length(axes_of(dims[1]))
    labels(k) = _board_sort(reduce(vcat, [[e[1][axes_of(dims[j])[k]] for e in data[j][2]] for j in eachindex(data)]))
    rl = rows === nothing ? (nax >= 1 ? labels(1) : Any[""]) : collect(Any, rows)
    cl = cols === nothing ? (several ? Any[d[1] for d in data] : nax >= 2 ? labels(2) : Any[data[1][1]]) : collect(Any, cols)
    pl = nax >= 3 ? vec(collect(Iterators.product((labels(k) for k in 3:nax)...))) : Tuple[()]
    pl = Tuple[Tuple(p) for p in pl]
    cells = Array{Any}(nothing, length(rl), length(cl), length(pl))
    rix = Dict(x => i for (i, x) in enumerate(rl)); cix = Dict(x => i for (i, x) in enumerate(cl))
    pix = Dict(x => i for (i, x) in enumerate(pl))
    for (j, (name, entries)) in enumerate(data)
        d = dims[j]; ax = axes_of(d)
        for (idx, b) in entries
            i = Base.get(rix, nax >= 1 ? idx[ax[1]] : "", 0)
            c = several ? cix[name] : nax >= 2 ? Base.get(cix, idx[ax[2]], 0) : 1
            p = Base.get(pix, Tuple(idx[ax[k]] for k in 3:nax), 0)
            (i == 0 || c == 0 || p == 0) && continue          # outside the rows/cols asked for
            if pos(d) === nothing
                cells[i, c, p] = something(cells[i, c, p], false) | b
            elseif b
                x = idx[pos(d)]
                old = cells[i, c, p]
                cells[i, c, p] = old === nothing ? x : old isa Vector ? push!(old, x) : Any[old, x]
            end
        end
    end
    for k in eachindex(cells)
        cells[k] isa Vector && (cells[k] = _board_sort(cells[k]))
    end
    out = nax >= 3 ? cells : reshape(cells, length(rl), length(cl))
    return Board([d[1] for d in data], rl, cl, pl, out, pos(dims[1]), (String(marks[1]), String(marks[2])), format)
end

# The text of a cell.
function _board_text(g::Board, x)
    x === nothing && return "·"
    x isa Bool && return x ? g.marks[1] : g.marks[2]
    x isa Vector && return "{" * join((_board_text(g, y) for y in x), ",") * "}"
    f = g.format
    f === nothing && return string(x)
    f isa AbstractDict && return string(Base.get(f, x, x))
    return string(f(x))
end

"""The text of every cell of a page (a `Matrix{String}`), as `show` writes them; used by the web."""
board_texts(g::Board, p::Integer = 1) =
    [_board_text(g, ndims(g.cells) == 2 ? g.cells[i, j] : g.cells[i, j, p]) for i in eachindex(g.rows), j in eachindex(g.cols)]

function Base.show(io::IO, ::MIME"text/plain", g::Board)
    for (p, page) in enumerate(g.pages)
        p > 1 && println(io)
        if !isempty(page)                           # r(·,·,2,·): which indices the page fixes
            idx = Any[string.(page)...]
            insert!(idx, 1, "·"); insert!(idx, 2, "·")
            g.value === nothing || insert!(idx, min(g.value, length(idx) + 1), "·")
            println(io, g.families[1], "(", join(idx, ","), ")")
        end
        texts = board_texts(g, p)
        rl = string.(g.rows); cl = string.(g.cols)
        # a board (short cells): all columns as wide and centred; a table of names: each its width, to the left
        board = maximum(textwidth, vec(texts); init = 1) <= 2
        all_w = maximum(textwidth, [cl; vec(texts)]; init = 1)
        ws = board ? fill(all_w, length(cl)) : [maximum(textwidth, [cl[j]; texts[:, j]]) for j in eachindex(cl)]
        gap = board ? " " : "  "
        corner = length(g.families) == 1 && length(g.cols) > 1 ? g.families[1] : ""
        lw = maximum(textwidth, [rl; corner]; init = 0)
        cell(s, w) = (n = w - textwidth(s); board ? " "^(n ÷ 2) * s * " "^(n - n ÷ 2) : s * " "^n)
        row(label, xs) = label * " "^(lw - textwidth(label)) * " │ " * join(cell.(xs, ws), gap)
        println(io, rstrip(row(corner, cl)))
        println(io, "─"^lw, "─┼─", "─"^(sum(ws) + textwidth(gap) * (length(cl) - 1)))
        for i in eachindex(rl)
            print(io, rstrip(row(rl[i], texts[i, :])))
            (i < length(rl) || p < length(g.pages)) && println(io)
        end
    end
end

Base.show(io::IO, g::Board) = print(io, "Board(", join(g.families, ", "), ": ", length(g.rows), "×", length(g.cols),
                                   length(g.pages) > 1 ? "×$(length(g.pages))" : "", ")")

"""
    fix(r, data) -> Vector{FormulaPL}

The opposite of [`board`](@ref): premises that fix the variables of family `r` from a table of data, such as
the given numbers of a Sudoku.

- **Matrix (or array) of values**: each cell `M[i,j] = k` gives the premise `r(i,j,k)`; empty cells are `0`,
  `nothing`, `missing` or `""`.
- **Matrix of `Bool`**: `true` gives `r(i,j)` and `false` gives `¬r(i,j)` (a whole board).
- **Dictionary**: `key => value` gives `r(key…, value)`, as `fix(:c, Dict("Spain" => "red"))` ⇒ `c(Spain,red)`;
  a tuple key gives several indices.

The names are the ones that the parametric formulas use (`r(1,2,3)`), so they are the same variables.

```julia
S = [1 0 0 4; 0 0 1 0; 0 1 0 0; 4 0 0 1]       # 0 = empty
sat, m = DPLL([sudoku(4); fix(:s, S)])
board(m, :s)
```
"""
function fix(family::Union{AbstractString, Symbol}, data::AbstractArray)
    name = string(family)
    out = FormulaPL[]
    for I in CartesianIndices(data)
        x = data[I]
        idx = join(Tuple(I), ",")
        if x isa Bool
            push!(out, x ? Var_PL("$name($idx)") : Neg_PL(Var_PL("$name($idx)")))
        elseif !(x === nothing || x === missing || x == 0 || x == "")
            push!(out, Var_PL("$name($idx,$(_fix_text(x)))"))
        end
    end
    return out
end

function fix(family::Union{AbstractString, Symbol}, data::AbstractDict)
    name = string(family)
    keys_ = _board_sort(collect(keys(data)))
    return FormulaPL[Var_PL("$name($(join(_fix_text.(k isa Tuple ? k : (k,)), ",")),$(_fix_text(data[k])))") for k in keys_]
end

function _fix_text(x)
    (x isa Integer || x isa AbstractString || x isa Symbol) ||
        throw(ArgumentError("fix: an index must be a number or a name, but this is $(repr(x))"))
    return string(x)
end
