# ════════════════════════════════════════════════════════════════════════════
#  HERBRAND UNIVERSE AND EXTENSION
# ════════════════════════════════════════════════════════════════════════════

"""
    H_Un(f; max_depth = 3) / H_Un(Γ; max_depth = 3) -> Vector{Term}

Herbrand universe up to `max_depth` nested function applications: the
constants (a new constant `a` if there are none) and the terms obtained by
applying each function symbol (with its arity) to terms already built.
Sorted by depth and then alphabetically.
"""
function H_Un(x; max_depth::Int = 3)
    sig = signature(x)
    consts = isempty(sig.constants) ? Term[Const_FOL("a")] : Term[c for c in sort!(collect(sig.constants), by = c -> c.name)]
    universe = copy(consts)
    seen = Set{Term}(universe)
    for _ in 1:max_depth
        new = Term[]
        for (fname, n) in sort!(collect(sig.functions), by = first), args in Iterators.product(ntuple(_ -> universe, n)...)
            t = Func_FOL(fname, Term[args...])
            t in seen || (push!(seen, t); push!(new, t))
        end
        isempty(new) && break
        append!(universe, sort!(new, by = string))
    end
    return universe
end
H_Un(Γ::AbstractSet; kw...) = H_Un(collect(Γ); kw...)

"""
    HerbrandExtension

Result of `H_Ex`:
- `universe`         Herbrand universe (up to `max_depth`)
- `constants`, `functions`  its constants and its compound terms
- `interpretations`  Herbrand base: predicate ⇒ all its ground atoms
- `ground_formulas`  ground instances of the (Skolemized, quantifier-free) formulas
- `max_depth`
"""
struct HerbrandExtension
    universe::Vector{Term}
    constants::Vector{Const_FOL}
    functions::Vector{Func_FOL}
    interpretations::Dict{String, Vector{Predicate_FOL}}
    ground_formulas::Vector{FOLFormula}
    max_depth::Int
end

"""
    H_Ex(f; max_depth = 3) / H_Ex(Γ; max_depth = 3) -> HerbrandExtension

Herbrand extension: the formulas are skolemized together (`to_Sk(Γ)`), their
universal prefix removed, and every free variable instantiated with every
term of the Herbrand universe.
"""
function H_Ex(x; max_depth::Int = 3)
    Γ = x isa FOLFormula ? FOLFormula[x] : collect(FOLFormula, x)
    open = [remove_∀_prefix(g) for g in to_Sk(Γ)]
    U = H_Un(open; max_depth = max_depth)
    sig = signature(open)
    base = Dict{String, Vector{Predicate_FOL}}()
    for (P, n) in sig.predicates
        base[P] = [Predicate_FOL(P, Term[args...]) for args in Iterators.product(ntuple(_ -> U, n)...)][:]
    end
    ground = FOLFormula[]
    for g in open
        vs = sort!(collect(free_vars(g)), by = v -> v.name)
        for ts in Iterators.product(ntuple(_ -> U, length(vs))...)
            push!(ground, apply_substitution(g, Substitution(Dict(v.name => t for (v, t) in zip(vs, ts)))))
        end
    end
    return HerbrandExtension(U, Const_FOL[t for t in U if t isa Const_FOL], Func_FOL[t for t in U if t isa Func_FOL],
                             base, unique(ground), max_depth)
end
H_Ex(Γ::AbstractSet; kw...) = H_Ex(collect(Γ); kw...)

"""
    show_H_ex([io], h; max_show = 100)

Prints a Herbrand extension (truncating long lists).
"""
show_H_ex(h::HerbrandExtension; kw...) = show_H_ex(stdout, h; kw...)
function show_H_ex(io::IO, h::HerbrandExtension; max_show::Int = 100)
    cut(v) = length(v) <= max_show ? join(v, ", ") : join(first(v, max_show), ", ") * ", … ($(length(v) - max_show) more)"
    println(io, "Herbrand universe (depth ≤ $(h.max_depth)): {", cut(h.universe), "}")
    println(io, "Herbrand base:")
    for (P, atoms) in sort!(collect(h.interpretations), by = first)
        println(io, "  ", P, ": ", cut(atoms))
    end
    println(io, "Ground instances ($(length(h.ground_formulas))):")
    for (i, g) in enumerate(first(h.ground_formulas, max_show))
        println(io, "  ", i, ". ", g)
    end
    length(h.ground_formulas) > max_show && println(io, "  … ($(length(h.ground_formulas) - max_show) more)")
    return nothing
end
Base.show(io::IO, ::MIME"text/plain", h::HerbrandExtension) = show_H_ex(io, h)

"""
    herbrand_structure(constants, true_atoms = Dict()) -> LStructure

Herbrand structure whose universe is the given constant names (each one
denoting itself) and where `true_atoms[P]` lists the argument tuples that
make `P` true: `herbrand_structure(["a", "b"], Dict("P" => [["a"]]))`.
"""
herbrand_structure(constants::AbstractVector, true_atoms::AbstractDict = Dict()) =
    LStructure(Set{Any}(string.(constants)),
               Dict(string(P) => Set(Tuple(string.(t)) for t in ts) for (P, ts) in true_atoms),
               Dict(), Dict(string(c) => string(c) for c in constants))

"""Same as `show_LS` (name kept from previous versions)."""
print_LS(M::LStructure; io::IO = stdout) = show_LS(io, M)

"""`extract_constants(x)`: the constants of a formula (or of a vector of formulas); see `signature`."""
extract_constants(x) = signature(x).constants
"""`extract_functions(x)`: the function symbols of a formula, as name ⇒ arity; see `signature`."""
extract_functions(x) = signature(x).functions
"""`extract_predicates(x)`: the predicates of a formula, as name ⇒ arity; see `signature`."""
extract_predicates(x) = signature(x).predicates
