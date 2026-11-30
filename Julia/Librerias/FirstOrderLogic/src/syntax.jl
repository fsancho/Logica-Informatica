# ════════════════════════════════════════════════════════════════════════════
#  SYNTAX · terms, formulas, constructors, operators and display
# ════════════════════════════════════════════════════════════════════════════

# ─── Terms ──────────────────────────────────────────────────────────────────

"""
    Term

Abstract supertype of terms: `Var_FOL` (variable), `Const_FOL` (constant) and
`Func_FOL` (function applied to terms).
"""
abstract type Term end

"""Variable."""
struct Var_FOL <: Term
    name::String
end

"""Constant."""
struct Const_FOL <: Term
    name::String
end

"""Function symbol applied to a list of terms: f(t₁, …, tₙ)."""
struct Func_FOL <: Term
    name::String
    args::Vector{Term}
end

Var_FOL(s::Symbol)   = Var_FOL(string(s))
Const_FOL(s::Symbol) = Const_FOL(string(s))

# ─── Formulas ───────────────────────────────────────────────────────────────

"""
    FOLFormula

Abstract supertype of first-order formulas:

    FOLFormula
    ├── Predicate_FOL     atom P(t₁, …, tₙ)  (n = 0 allowed: P)
    ├── NotFOL            ¬φ
    ├── BinaryFOL         fields `left`, `right`
    │   ├── AndFOL        φ ∧ ψ
    │   ├── OrFOL         φ ∨ ψ
    │   ├── ImpliesFOL    φ → ψ
    │   └── IffFOL        φ ↔ ψ
    └── QuantifierFOL     fields `var`, `body`
        ├── Forall        ∀x φ
        └── Exists        ∃x φ
"""
abstract type FOLFormula end

"""Atomic formula P(t₁, …, tₙ)."""
struct Predicate_FOL <: FOLFormula
    name::String
    args::Vector{Term}
end
Predicate_FOL(name::AbstractString) = Predicate_FOL(String(name), Term[])

"""Negation ¬φ."""
struct NotFOL <: FOLFormula
    operand::FOLFormula
end

"""Abstract supertype of the binary connectives (fields `left`, `right`)."""
abstract type BinaryFOL <: FOLFormula end

"""Conjunction φ ∧ ψ."""
struct AndFOL <: BinaryFOL
    left::FOLFormula
    right::FOLFormula
end

"""Disjunction φ ∨ ψ."""
struct OrFOL <: BinaryFOL
    left::FOLFormula
    right::FOLFormula
end

"""Implication φ → ψ."""
struct ImpliesFOL <: BinaryFOL
    left::FOLFormula
    right::FOLFormula
end

"""Biconditional φ ↔ ψ."""
struct IffFOL <: BinaryFOL
    left::FOLFormula
    right::FOLFormula
end

"""Abstract supertype of the quantifiers (fields `var`, `body`)."""
abstract type QuantifierFOL <: FOLFormula end

"""Universal quantification ∀x φ."""
struct Forall <: QuantifierFOL
    var::Var_FOL
    body::FOLFormula
end

"""Existential quantification ∃x φ."""
struct Exists <: QuantifierFOL
    var::Var_FOL
    body::FOLFormula
end

connective(::AndFOL)     = "∧"
connective(::OrFOL)      = "∨"
connective(::ImpliesFOL) = "→"
connective(::IffFOL)     = "↔"
quantifier(::Forall)     = "∀"
quantifier(::Exists)     = "∃"

# Structural equality and hashing (terms and formulas contain vectors, so
# the default `===` is not enough)
for T in (Var_FOL, Const_FOL, Func_FOL, Predicate_FOL, NotFOL, AndFOL, OrFOL, ImpliesFOL, IffFOL, Forall, Exists)
    fs = fieldnames(T)
    cmp = [:(isequal(a.$f, b.$f)) for f in fs]
    @eval Base.:(==)(a::$T, b::$T) = $(length(cmp) == 1 ? cmp[1] : Expr(:&&, cmp...))
    @eval Base.hash(a::$T, h::UInt) = hash(($(QuoteNode(nameof(T))), $([:(a.$f) for f in fs]...)), h)
end

# ─── Operators ──────────────────────────────────────────────────────────────
#
#   ¬φ :  !φ  or -φ        φ∧ψ:  φ & ψ        φ∨ψ:  φ | ψ
#   φ→ψ:  φ → ψ (\to)  or  φ > ψ             φ↔ψ:  φ ↔ ψ (\leftrightarrow) or φ ~ ψ or iff(φ, ψ)
#   ∀x φ: ∀(x, φ)  (\forall)   ∃x φ: ∃(x, φ)  (\exists)   ∀(x, y, φ) = ∀x ∀y φ

Base.:!(f::FOLFormula) = NotFOL(f)
Base.:-(f::FOLFormula) = NotFOL(f)
Base.:&(f::FOLFormula, g::FOLFormula) = AndFOL(f, g)
Base.:|(f::FOLFormula, g::FOLFormula) = OrFOL(f, g)
Base.:>(f::FOLFormula, g::FOLFormula) = ImpliesFOL(f, g)
Base.:~(f::FOLFormula, g::FOLFormula) = IffFOL(f, g)

"""`φ → ψ`: implication (`\\to<TAB>`). Right-associative, lower precedence than `&` and `|`."""
→(f::FOLFormula, g::FOLFormula) = ImpliesFOL(f, g)

"""`φ ↔ ψ`: biconditional (`\\leftrightarrow<TAB>`). Same precedence as `→`."""
↔(f::FOLFormula, g::FOLFormula) = IffFOL(f, g)

"""
    s ≐ t

Equality of two terms: the atom `s = t` (the predicate `=`, whose meaning is fixed: the identity of the
universe). Typed as `\\doteq<TAB>`; in `parse_formula`, `s = t` and `s ≠ t` (that is, `¬(s = t)`).
"""
≐(s::Term, t::Term) = Predicate_FOL("=", Term[s, t])

"""`is_equality(f)`: is `f` an equality atom `s = t`?"""
is_equality(f::Predicate_FOL) = f.name == "=" && length(f.args) == 2
is_equality(::Any) = false

"""`¬φ`, `φ ∧ ψ`, `φ ∨ ψ`: the same as `!`, `&` and `|` (`∧` has the precedence of `*` and `∨` that of `+`)."""
¬(f::FOLFormula) = NotFOL(f)
∧(f::FOLFormula, g::FOLFormula) = AndFOL(f, g)
∨(f::FOLFormula, g::FOLFormula) = OrFOL(f, g)

"""`iff(φ, ψ)`: biconditional."""
iff(f::FOLFormula, g::FOLFormula) = IffFOL(f, g)

"""
    ∀(x, φ)        ∀(x, y, …, φ)

Universal quantification (`\\forall<TAB>`). With several variables, nests.
"""
∀(x::Var_FOL, body::FOLFormula) = Forall(x, body)
∀(x::Var_FOL, y::Var_FOL, rest...) = Forall(x, ∀(y, rest...))

"""
    ∃(x, φ)        ∃(x, y, …, φ)

Existential quantification (`\\exists<TAB>`). With several variables, nests.
"""
∃(x::Var_FOL, body::FOLFormula) = Exists(x, body)
∃(x::Var_FOL, y::Var_FOL, rest...) = Exists(x, ∃(y, rest...))

# ─── Constructors ───────────────────────────────────────────────────────────

"""`var("x")`: a variable."""
var(name) = Var_FOL(string(name))

"""`const_("a")`: a constant."""
const_(name) = Const_FOL(string(name))

"""`func("f", t₁, …)`: a function applied to terms."""
func(name, args::Term...) = Func_FOL(string(name), collect(Term, args))

"""`pred("P", t₁, …)`: an atomic formula."""
pred(name, args::Term...) = Predicate_FOL(string(name), collect(Term, args))

"""`x, y = vars(:x, :y)`: several variables (tuple)."""
vars(names...) = Tuple(var(n) for n in names)

"""`a, b = constants(:a, :b)`: several constants (tuple)."""
constants(names...) = Tuple(const_(n) for n in names)

"""
    PredicateWrapper(name, arity = nothing)

A predicate symbol that can be applied to terms: `P(x, a)`. If `arity` is
given, applying it to a different number of terms is an error.
"""
struct PredicateWrapper
    name::String
    arity::Union{Int, Nothing}
end
PredicateWrapper(name::AbstractString) = PredicateWrapper(String(name), nothing)

"""
    FunctionWrapper(name, arity = nothing)

A function symbol that can be applied to terms: `f(x)`. If `arity` is given,
applying it to a different number of terms is an error.
"""
struct FunctionWrapper
    name::String
    arity::Union{Int, Nothing}
end
FunctionWrapper(name::AbstractString) = FunctionWrapper(String(name), nothing)

function _check_arity(kind, name, arity, n)
    arity === nothing || arity == n ||
        throw(ArgumentError("$kind $name has arity $arity but was applied to $n argument(s)"))
end
function (P::PredicateWrapper)(args::Term...)
    _check_arity("predicate", P.name, P.arity, length(args))
    return Predicate_FOL(P.name, collect(Term, args))
end
function (f::FunctionWrapper)(args::Term...)
    _check_arity("function", f.name, f.arity, length(args))
    return Func_FOL(f.name, collect(Term, args))
end
Base.show(io::IO, P::PredicateWrapper) = print(io, P.name, P.arity === nothing ? "" : "/$(P.arity)")
Base.show(io::IO, f::FunctionWrapper)  = print(io, f.name, f.arity === nothing ? "" : "/$(f.arity)")

"""
    predicate("P")      predicate("P", 2)

A predicate symbol, optionally with its arity (recommended: it is checked).
"""
predicate(name, arity::Union{Int, Nothing} = nothing) = PredicateWrapper(string(name), arity)

"""
    function_("f")      function_("f", 1)

A function symbol, optionally with its arity (recommended: it is checked).
"""
function_(name, arity::Union{Int, Nothing} = nothing) = FunctionWrapper(string(name), arity)

"""
    P, Q = predicates(:P, :Q)
    P, R = predicates(:P => 1, :R => 2)

Several predicate symbols, optionally with arities.
"""
predicates(specs...) = Tuple(s isa Pair ? predicate(s.first, s.second) : predicate(s) for s in specs)

"""
    f, g = functions(:f, :g)
    f, g = functions(:f => 1, :g => 2)

Several function symbols, optionally with arities.
"""
functions(specs...) = Tuple(s isa Pair ? function_(s.first, s.second) : function_(s) for s in specs)

# ─── Display ────────────────────────────────────────────────────────────────
#
# Same rules as PropositionalLogic (chains of ∧ / ∨ grouped to the left are printed
# flat), plus:
#   · a quantifier is written  ∀x φ ; its body gets parentheses if it is binary:
#       ∀x (P(x) → Q(x))      ∀x ∀y R(x, y)      ∃x ¬P(x)
#   · a quantified formula inside a binary connective gets parentheses:
#       (∀x P(x)) ∧ Q(a)
# so every printed formula is read back unambiguously by `parse_formula`.

Base.show(io::IO, t::Union{Var_FOL, Const_FOL}) = print(io, t.name)
Base.show(io::IO, t::Func_FOL) = print(io, t.name, "(", join(t.args, ", "), ")")
Base.show(io::IO, p::Predicate_FOL) = is_equality(p) ? print(io, p.args[1], " = ", p.args[2]) :
                                      isempty(p.args) ? print(io, p.name) :
                                      print(io, p.name, "(", join(p.args, ", "), ")")
Base.show(io::IO, f::NotFOL) = is_equality(f.operand) ? print(io, f.operand.args[1], " ≠ ", f.operand.args[2]) :
                               f.operand isa BinaryFOL ? print(io, "¬(", f.operand, ")") :
                                                        print(io, "¬", f.operand)
Base.show(io::IO, f::QuantifierFOL) = f.body isa BinaryFOL ?
    print(io, quantifier(f), f.var, " (", f.body, ")") : print(io, quantifier(f), f.var, " ", f.body)

# Only left-nested chains are printed flat (that is how the parser builds them), so
# p ∧ q ∧ r is ((p ∧ q) ∧ r) and p ∧ (q ∧ r) keeps its parentheses: what is printed
# is read back as exactly the same formula.
_operands(f::T, ::Type{T}) where {T <: Union{AndFOL, OrFOL}} = push!(_operands(f.left, T), f.right)
_operands(f::FOLFormula, ::Type) = FOLFormula[f]

function Base.show(io::IO, f::BinaryFOL)
    parts = f isa Union{AndFOL, OrFOL} ? _operands(f, typeof(f)) : FOLFormula[f.left, f.right]
    join(io, (g isa Union{BinaryFOL, QuantifierFOL} ? "($g)" : string(g) for g in parts), " $(connective(f)) ")
end

"""
    formation_tree([io], f)

Prints the formation tree of `f`:

```
∀x
└── →
    ├── P(x)
    └── Q(x)
```
"""
formation_tree(io::IO, f::FOLFormula) = println(io, _tree(f, ""))
formation_tree(f::FOLFormula) = formation_tree(stdout, f)

_tree(f::Predicate_FOL, prefix) = string(f)
function _tree(f::NotFOL, prefix)
    f.operand isa Predicate_FOL && return "¬ $(f.operand)"
    return "¬\n$(prefix)└── " * _tree(f.operand, prefix * "    ")
end
_tree(f::QuantifierFOL, prefix) = "$(quantifier(f))$(f.var)\n$(prefix)└── " * _tree(f.body, prefix * "    ")
function _tree(f::BinaryFOL, prefix)
    l = _tree(f.left,  prefix * "│   ")
    r = _tree(f.right, prefix * "    ")
    return "$(connective(f))\n$(prefix)├── $l\n$(prefix)└── $r"
end

# ─── Syntactic analysis ─────────────────────────────────────────────────────

"""
    free_vars(f) -> Set{Var_FOL}
    free_vars(t::Term) -> Set{Var_FOL}

Variables with a free occurrence in a formula (or occurring in a term).
"""
free_vars(t::Var_FOL)          = Set([t])
free_vars(t::Const_FOL)        = Set{Var_FOL}()
free_vars(t::Func_FOL)         = reduce(∪, (free_vars(a) for a in t.args); init = Set{Var_FOL}())
free_vars(f::Predicate_FOL)    = reduce(∪, (free_vars(a) for a in f.args); init = Set{Var_FOL}())
free_vars(f::NotFOL)           = free_vars(f.operand)
free_vars(f::BinaryFOL)        = free_vars(f.left) ∪ free_vars(f.right)
free_vars(f::QuantifierFOL)    = setdiff(free_vars(f.body), (f.var,))
free_vars(Γ::AbstractVector)   = reduce(∪, (free_vars(f) for f in Γ); init = Set{Var_FOL}())

"""`true` if `f` has no free variables (it is a sentence)."""
is_sentence(f::FOLFormula) = isempty(free_vars(f))

"""All the variables (free or bound) occurring in a term or formula."""
all_vars(t::Term)               = free_vars(t)
all_vars(f::Predicate_FOL)      = free_vars(f)
all_vars(f::NotFOL)             = all_vars(f.operand)
all_vars(f::BinaryFOL)          = all_vars(f.left) ∪ all_vars(f.right)
all_vars(f::QuantifierFOL)      = push!(all_vars(f.body), f.var)

"""
    subformulas(f) -> Set{FOLFormula}

All the subformulas of `f`, including `f`.
"""
subformulas(f::Predicate_FOL)  = Set{FOLFormula}([f])
subformulas(f::NotFOL)         = push!(subformulas(f.operand), f)
subformulas(f::BinaryFOL)      = push!(subformulas(f.left) ∪ subformulas(f.right), f)
subformulas(f::QuantifierFOL)  = push!(subformulas(f.body), f)

"""
    signature(f) / signature(Γ) -> (constants, functions, predicates)

Symbols used: the set of constants and two dictionaries name ⇒ arity.
Throws an error if a symbol is used with two different arities.
"""
function signature(x)
    cs, fs, ps = Set{Const_FOL}(), Dict{String, Int}(), Dict{String, Int}()
    add!(d, kind, name, n) = (get!(d, name, n) == n ||
        throw(ArgumentError("$kind $name is used with arities $(d[name]) and $n")))
    term!(t::Var_FOL)   = nothing
    term!(t::Const_FOL) = push!(cs, t)
    term!(t::Func_FOL)  = (add!(fs, "function", t.name, length(t.args)); foreach(term!, t.args))
    form!(f::Predicate_FOL) = (is_equality(f) || add!(ps, "predicate", f.name, length(f.args)); foreach(term!, f.args))
    form!(f::NotFOL)        = form!(f.operand)
    form!(f::BinaryFOL)     = (form!(f.left); form!(f.right))
    form!(f::QuantifierFOL) = form!(f.body)
    x isa FOLFormula ? form!(x) : foreach(form!, x)
    return (constants = cs, functions = fs, predicates = ps)
end

# ─── Substitution ───────────────────────────────────────────────────────────

"""
    substitute_var(f, x, t)

Replaces the free occurrences of the variable `x` by the term `t`, renaming
bound variables when needed so that no variable of `t` gets captured:

    substitute_var(∀y R(x, y), x, y)   ⟶   ∀y_1 R(y, y_1)
"""
substitute_var(t::Var_FOL, x::Var_FOL, s::Term)   = t == x ? s : t
substitute_var(t::Const_FOL, x::Var_FOL, s::Term) = t
substitute_var(t::Func_FOL, x::Var_FOL, s::Term)  = Func_FOL(t.name, Term[substitute_var(a, x, s) for a in t.args])
substitute_var(f::Predicate_FOL, x::Var_FOL, s::Term) = Predicate_FOL(f.name, Term[substitute_var(a, x, s) for a in f.args])
substitute_var(f::NotFOL, x::Var_FOL, s::Term)    = NotFOL(substitute_var(f.operand, x, s))
substitute_var(f::T, x::Var_FOL, s::Term) where {T <: BinaryFOL} = T(substitute_var(f.left, x, s), substitute_var(f.right, x, s))
function substitute_var(f::T, x::Var_FOL, s::Term) where {T <: QuantifierFOL}
    (f.var == x || !(x in free_vars(f.body))) && return f
    if f.var in free_vars(s)                       # would capture: rename the bound variable
        avoid = all_vars(f.body) ∪ free_vars(s) ∪ Set([x])
        y = fresh_var(f.var, avoid)
        return T(y, substitute_var(substitute_var(f.body, f.var, y), x, s))
    end
    return T(f.var, substitute_var(f.body, x, s))
end

"""
    fresh_var(x, avoid) -> Var_FOL

A variable named `x_1`, `x_2`, … that is not in `avoid`.
"""
function fresh_var(x::Var_FOL, avoid)
    base = replace(x.name, r"_\d+$" => "")
    names = Set(v.name for v in avoid)
    i = 1
    while "$(base)_$i" in names
        i += 1
    end
    return Var_FOL("$(base)_$i")
end
