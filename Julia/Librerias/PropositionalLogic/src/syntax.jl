# ════════════════════════════════════════════════════════════════════════════
#  SYNTAX · formulas, constructors, operators and display
# ════════════════════════════════════════════════════════════════════════════

# ─── Types ──────────────────────────────────────────────────────────────────

"""
    FormulaPL

Abstract supertype of every propositional formula.

The hierarchy is:

    FormulaPL
    ├── Var_PL            propositional variable          p
    ├── Top_PL            constant true                   ⊤
    ├── Bottom_PL         constant false                  ⊥
    ├── Neg_PL            negation                        ¬φ
    └── BinaryPL          binary connectives (fields `left`, `right`)
        ├── And_PL        conjunction                     φ ∧ ψ
        ├── Or_PL         disjunction                     φ ∨ ψ
        ├── Imp_PL        implication                     φ → ψ
        └── Iff_PL        biconditional                   φ ↔ ψ
"""
abstract type FormulaPL end

"""
    Var_PL(name)

Propositional variable. `name` can be a `String` or a `Symbol`.
"""
struct Var_PL <: FormulaPL
    name::String
end
Var_PL(s::Symbol) = Var_PL(string(s))

"""Constant *true* (⊤). Use the global constant `⊤`."""
struct Top_PL <: FormulaPL end

"""Constant *false* (⊥). Use the global constant `⊥`."""
struct Bottom_PL <: FormulaPL end

"""`⊤` (typed `\\top<TAB>`): the constant *true*, `Top_PL()`."""
const ⊤ = Top_PL()
"""`⊥` (typed `\\bot<TAB>`): the constant *false*, `Bottom_PL()`."""
const ⊥ = Bottom_PL()

"""Negation ¬φ."""
struct Neg_PL <: FormulaPL
    operand::FormulaPL
end

"""
    BinaryPL

Abstract supertype of the binary connectives. Every subtype has the fields
`left` and `right`, so generic code can traverse any binary formula.
"""
abstract type BinaryPL <: FormulaPL end

"""Conjunction φ ∧ ψ."""
struct And_PL <: BinaryPL
    left::FormulaPL
    right::FormulaPL
end

"""Disjunction φ ∨ ψ."""
struct Or_PL <: BinaryPL
    left::FormulaPL
    right::FormulaPL
end

"""Implication φ → ψ."""
struct Imp_PL <: BinaryPL
    left::FormulaPL
    right::FormulaPL
end

"""Biconditional φ ↔ ψ."""
struct Iff_PL <: BinaryPL
    left::FormulaPL
    right::FormulaPL
end

"""Symbol used to display each binary connective."""
connective(::And_PL) = "∧"
connective(::Or_PL)  = "∨"
connective(::Imp_PL) = "→"
connective(::Iff_PL) = "↔"

# ─── Operators ──────────────────────────────────────────────────────────────

#   ¬φ :  !φ   or  -φ
#   φ∧ψ:  φ & ψ
#   φ∨ψ:  φ | ψ
#   φ→ψ:  φ → ψ   (\to<TAB>)            or  φ > ψ
#   φ↔ψ:  φ ↔ ψ   (\leftrightarrow<TAB>) or  φ ~ ψ
#
# Julia gives → and ↔ the lowest precedence among these operators, and → is
# right-associative, which matches the usual logical conventions:
#   p & q → r   ≡  (p ∧ q) → r
#   p → q → r   ≡  p → (q → r)
# With `>` the chain `p > q > r` is a Julia *comparison chain* and fails:
# use `→` or parentheses.

Base.:!(f::FormulaPL) = Neg_PL(f)
Base.:-(f::FormulaPL) = Neg_PL(f)
Base.:&(f::FormulaPL, g::FormulaPL) = And_PL(f, g)
Base.:|(f::FormulaPL, g::FormulaPL) = Or_PL(f, g)
Base.:>(f::FormulaPL, g::FormulaPL) = Imp_PL(f, g)
Base.:~(f::FormulaPL, g::FormulaPL) = Iff_PL(f, g)

"""
    φ → ψ

Implication. Typed as `\\to<TAB>`. Right-associative and with lower precedence
than `&` and `|`, so `p & q → r` is `(p ∧ q) → r`.
"""
→(f::FormulaPL, g::FormulaPL) = Imp_PL(f, g)

"""
    φ ↔ ψ

Biconditional. Typed as `\\leftrightarrow<TAB>`. It has the same precedence as
`→`, so mixing both requires parentheses: `(p → q) ↔ r`.
"""
↔(f::FormulaPL, g::FormulaPL) = Iff_PL(f, g)

"""
    ¬φ,  φ ∧ ψ,  φ ∨ ψ

The usual symbols as Julia operators, the same as `!`, `&` and `|` (typed as `\\neg<TAB>`, `\\wedge<TAB>`,
`\\vee<TAB>`). Julia gives `∧` the precedence of `*` and `∨` that of `+`, so `¬p ∧ q ∨ r → s` is
`((¬p ∧ q) ∨ r) → s`, as in the parser.
"""
¬(f::FormulaPL) = Neg_PL(f)
"""`φ ∧ ψ` (typed `\\wedge<TAB>`): the conjunction, the same as `φ & ψ`. See `¬`."""
∧(f::FormulaPL, g::FormulaPL) = And_PL(f, g)
"""`φ ∨ ψ` (typed `\\vee<TAB>`): the disjunction, the same as `φ | ψ`. See `¬`."""
∨(f::FormulaPL, g::FormulaPL) = Or_PL(f, g)

# ─── Constructors and helpers ───────────────────────────────────────────────

"""
    vars(names...) -> Vector{Var_PL}

Creates several variables at once.

```julia
p, q, r = vars(:p, :q, :r)
p, q, r = vars("p", "q", "r")
```
"""
vars(names...) = [Var_PL(string(n)) for n in names]

"""
    ⋀(Γ)

Conjunction of all the formulas in `Γ` (`\\bigwedge<TAB>`). The empty
conjunction is `⊤`.
"""
⋀(Γ::AbstractVector{<:FormulaPL}) = isempty(Γ) ? ⊤ : reduce(&, Γ)
⋀(Γ) = ⋀(collect(FormulaPL, Γ))

"""
    ⋁(Γ)

Disjunction of all the formulas in `Γ` (`\\bigvee<TAB>`). The empty
disjunction is `⊥`.
"""
⋁(Γ::AbstractVector{<:FormulaPL}) = isempty(Γ) ? ⊥ : reduce(|, Γ)
⋁(Γ) = ⋁(collect(FormulaPL, Γ))

"""
    is_literal(f) -> Bool

`true` if `f` is a variable or the negation of a variable.
"""
is_literal(::Var_PL)    = true
is_literal(f::Neg_PL)   = f.operand isa Var_PL
is_literal(::FormulaPL) = false

"""Variables are ordered alphabetically by name (used in tables and outputs)."""
Base.isless(a::Var_PL, b::Var_PL) = isless(a.name, b.name)

# ─── Syntactic analysis ─────────────────────────────────────────────────────

"""
    vars_of(f)  -> Set{Var_PL}
    vars_of(Γ)  -> Set{Var_PL}

Variables occurring in a formula, or in any formula of the collection `Γ`.
"""
vars_of(f::Var_PL)                     = Set([f])
vars_of(f::Neg_PL)                     = vars_of(f.operand)
vars_of(f::BinaryPL)                   = vars_of(f.left) ∪ vars_of(f.right)
vars_of(::Union{Top_PL, Bottom_PL})    = Set{Var_PL}()
vars_of(Γ::AbstractVector)             = reduce(∪, (vars_of(f) for f in Γ); init = Set{Var_PL}())

"""Sorted vector of the variables of a formula or collection."""
sorted_vars(x) = sort!(collect(vars_of(x)))

"""
    subformulas(f) -> Set{FormulaPL}

All the subformulas of `f`, including `f` itself.
"""
subformulas(f::FormulaPL) = Set{FormulaPL}([f])
subformulas(f::Neg_PL)    = push!(subformulas(f.operand), f)
subformulas(f::BinaryPL)  = push!(subformulas(f.left) ∪ subformulas(f.right), f)

# ─── Display ────────────────────────────────────────────────────────────────
#
# Rules (chosen for readability in class):
#   · chains of the same ∧ or ∨ are printed flat:      p ∧ q ∧ r
#   · any other binary subformula gets parentheses:    (p ∧ q) ∨ r,  p → (q → r)
#   · a negation of a binary formula gets parentheses: ¬(p ∧ q)

Base.show(io::IO, f::Var_PL)    = print(io, f.name)
Base.show(io::IO, ::Top_PL)     = print(io, "⊤")
Base.show(io::IO, ::Bottom_PL)  = print(io, "⊥")
Base.show(io::IO, f::Neg_PL)    = f.operand isa BinaryPL ? print(io, "¬(", f.operand, ")") :
                                                           print(io, "¬", f.operand)

# Operands of a chain of the same associative connective
_operands(f::T, ::Type{T}) where {T <: Union{And_PL, Or_PL}} = [_operands(f.left, T); _operands(f.right, T)]
_operands(f::FormulaPL, ::Type) = FormulaPL[f]

function Base.show(io::IO, f::BinaryPL)
    parts = f isa Union{And_PL, Or_PL} ? _operands(f, typeof(f)) : FormulaPL[f.left, f.right]
    join(io, (g isa BinaryPL ? "($g)" : string(g) for g in parts), " $(connective(f)) ")
end

"""
    formation_tree([io], f)

Prints the formation (syntactic) tree of `f`:

```
∨
├── ∧
│   ├── p
│   └── q
└── r
```
"""
formation_tree(io::IO, f::FormulaPL) = println(io, _tree(f, ""))
formation_tree(f::FormulaPL) = formation_tree(stdout, f)

_tree(f::FormulaPL, prefix) = string(f)                     # variables and constants
function _tree(f::Neg_PL, prefix)
    f.operand isa Union{Var_PL, Top_PL, Bottom_PL} && return "¬$(f.operand)"
    return "¬\n$(prefix)└── " * _tree(f.operand, prefix * "    ")
end
function _tree(f::BinaryPL, prefix)
    l = _tree(f.left,  prefix * "│   ")
    r = _tree(f.right, prefix * "    ")
    return "$(connective(f))\n$(prefix)├── $l\n$(prefix)└── $r"
end

# ─── @formula ───────────────────────────────────────────────────────────────

"""
    @formula expr

Builds a formula from an expression, turning every name into a variable:

```julia
@formula (p & q) → r
@formula p > q > r          # chains of > are read as p → (q → r)
@formula !(p | ⊥) ↔ q
```

Accepted: `!`/`-`/`¬`, `&`/`&&`/`∧`, `|`/`||`/`∨`, `→`/`>`, `↔`/`~`, `⊤`/`true`, `⊥`/`false`.
"""
macro formula(expr)
    return _formula_expr(expr)
end

const _BINARY = Dict(:& => :And_PL, :| => :Or_PL, :> => :Imp_PL, :→ => :Imp_PL,
                     :~ => :Iff_PL, :↔ => :Iff_PL, :∧ => :And_PL, :∨ => :Or_PL)

function _formula_expr(ex)
    (ex === :⊤ || ex === true)  && return :(Top_PL())
    (ex === :⊥ || ex === false) && return :(Bottom_PL())
    ex isa Symbol && return :(Var_PL($(string(ex))))
    ex isa Expr || error("@formula: unrecognized expression $ex")
    if ex.head === :&&
        return :(And_PL($(_formula_expr(ex.args[1])), $(_formula_expr(ex.args[2]))))
    elseif ex.head === :||
        return :(Or_PL($(_formula_expr(ex.args[1])), $(_formula_expr(ex.args[2]))))
    elseif ex.head === :comparison && all(==(:>), ex.args[2:2:end])
        # p > q > r  ⇒  p → (q → r)
        return foldr((a, b) -> :(Imp_PL($a, $b)), map(_formula_expr, ex.args[1:2:end]))
    elseif ex.head === :call
        op, args = ex.args[1], ex.args[2:end]
        if op in (:!, :-, :¬) && length(args) == 1
            return :(Neg_PL($(_formula_expr(args[1]))))
        elseif op in (:&, :|) && length(args) >= 2
            return foldl((a, b) -> Expr(:call, _BINARY[op], a, b), map(_formula_expr, args))
        elseif haskey(_BINARY, op) && length(args) == 2
            return Expr(:call, _BINARY[op], _formula_expr(args[1]), _formula_expr(args[2]))
        end
    end
    error("@formula: unrecognized expression $ex")
end
