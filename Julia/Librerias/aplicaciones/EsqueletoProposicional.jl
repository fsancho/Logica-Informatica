"""
╔══════════════════════════════════════════════════════════════════════════════╗
║            ESQUELETO PROPOSICIONAL · de primer orden a proposicional          ║
╚══════════════════════════════════════════════════════════════════════════════╝

Puente entre las dos librerías mediante el teorema de Herbrand:

    Γ (fórmulas de primer orden)
        ↓ to_Sk (forma de Skolem conjunta) y eliminación del prefijo ∀
    fórmulas abiertas
        ↓ instanciación con el universo de Herbrand (H_Ex)
    instancias básicas (ground)
        ↓ cada átomo básico ↦ una variable proposicional p₁, p₂, …
    esqueleto proposicional (conjunción de las instancias)
        ↓ DPLL (PropositionalLogic), o CDCL con `solver = :cdcl`
    SAT / UNSAT  →  conclusión sobre Γ

Teorema de Herbrand: Γ es insatisfacible ⟺ algún conjunto finito de instancias
básicas es insatisfacible (proposicionalmente). El procedimiento de Gilmore
(`gilmore`) aumenta la profundidad del universo hasta encontrarlo.

Por defecto el esqueleto se resuelve con DPLL; con `solver = :cdcl` (en `check_satisfiability_skeleton`,
`dpll_modulo_equality`, `gilmore` y `herbrand_LC`) se usa CDCL, DPLL con aprendizaje de cláusulas: misma
respuesta, mucho más rápido cuando el esqueleto es grande (muchas instancias).

Con igualdad (`s = t`), «insatisfacible» se entiende módulo la teoría de la igualdad: DPLL trata
cada `s = t` como una variable más, y `dpll_modulo_equality` añade lemas de igualdad cuando el
modelo que encuentra es imposible (clausura por congruencia), hasta que no lo es.

Uso:
    include("aplicaciones/EsqueletoProposicional.jl")
    using .FirstOrderLogic, .EsqueletoProposicional

    x = var("x");  a = const_("a");  P, Q = predicates(:P => 1, :Q => 1)
    sk = build_herbrand_skeleton([∀(x, P(x) → Q(x)), P(a)])
    show_skeleton_report(sk)
    check_satisfiability_skeleton(sk)
    gilmore([∀(x, P(x) → Q(x)), P(a), ¬Q(a)])        # (result = :unsat, …)

Las dos librerías comparten nombres (vars, Literal, Clause, →, …), así que este
fichero carga FirstOrderLogic con `using` y usa PropositionalLogic con nombre
cualificado (`PL.DPLL`, `PL.Var_PL`, …).
"""

# Se carga en el módulo que hace el include (normalmente Main) y reutiliza las librerías
# si ya están cargadas en él; las referencias relativas (..) permiten incluirlo también
# fuera de Main (por ejemplo, al ejecutar un cuaderno con Literate).
isdefined(@__MODULE__, :FirstOrderLogic)   || include(joinpath(@__DIR__, "..", "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
isdefined(@__MODULE__, :PropositionalLogic) || include(joinpath(@__DIR__, "..", "PropositionalLogic", "src", "PropositionalLogic.jl"))

module EsqueletoProposicional

using ..FirstOrderLogic
import ..PropositionalLogic as PL

export HerbrandSkeleton, build_herbrand_skeleton, show_skeleton_report
export ground_formula_to_proposition, find_atom_for_proposition, find_proposition_for_atom
export check_satisfiability_skeleton, dpll_modulo_equality, interpret_propositional_model, gilmore, herbrand_LC

# ─── Esqueleto ──────────────────────────────────────────────────────────────

"""
    HerbrandSkeleton

- `fol_formulas`     fórmulas de partida
- `herbrand`         extensión de Herbrand (`H_Ex`): universo, base e instancias
- `atoms`            átomos básicos que aparecen en las instancias (ordenados)
- `prop_of`          átomo básico ⇒ variable proposicional
- `atom_of`          variable proposicional ⇒ átomo básico
- `pl_formulas`      cada instancia traducida a proposicional
- `formula`          conjunción de `pl_formulas` (el esqueleto)
"""
struct HerbrandSkeleton
    fol_formulas::Vector{FOLFormula}
    herbrand::HerbrandExtension
    atoms::Vector{Predicate_FOL}
    prop_of::Dict{Predicate_FOL, PL.Var_PL}
    atom_of::Dict{PL.Var_PL, Predicate_FOL}
    pl_formulas::Vector{PL.FormulaPL}
    formula::PL.FormulaPL
end

_atoms!(acc, f::Predicate_FOL) = (f in acc || push!(acc, f); acc)
_atoms!(acc, f::NotFOL)        = _atoms!(acc, f.operand)
_atoms!(acc, f::BinaryFOL)     = (_atoms!(acc, f.left); _atoms!(acc, f.right))
_atoms!(acc, f::QuantifierFOL) = throw(ArgumentError("quantifier in a ground formula: $f"))

"""
    ground_formula_to_proposition(f, prop_of) -> FormulaPL

Traduce una fórmula básica (sin variables ni cuantificadores) a proposicional,
sustituyendo cada átomo por su variable.
"""
ground_formula_to_proposition(f::Predicate_FOL, m) = m[f]
ground_formula_to_proposition(f::NotFOL, m)     = PL.Neg_PL(ground_formula_to_proposition(f.operand, m))
ground_formula_to_proposition(f::AndFOL, m)     = PL.And_PL(ground_formula_to_proposition(f.left, m), ground_formula_to_proposition(f.right, m))
ground_formula_to_proposition(f::OrFOL, m)      = PL.Or_PL(ground_formula_to_proposition(f.left, m), ground_formula_to_proposition(f.right, m))
ground_formula_to_proposition(f::ImpliesFOL, m) = PL.Imp_PL(ground_formula_to_proposition(f.left, m), ground_formula_to_proposition(f.right, m))
ground_formula_to_proposition(f::IffFOL, m)     = PL.Iff_PL(ground_formula_to_proposition(f.left, m), ground_formula_to_proposition(f.right, m))

"""
    build_herbrand_skeleton(f or Γ; max_depth = 1) -> HerbrandSkeleton

Esqueleto proposicional de las instancias básicas de Γ con el universo de
Herbrand hasta profundidad `max_depth` (0: solo constantes).
"""
function build_herbrand_skeleton(x; max_depth::Int = 1)
    Γ = x isa FOLFormula ? FOLFormula[x] : collect(FOLFormula, x)
    h = H_Ex(Γ; max_depth = max_depth)
    atoms = Predicate_FOL[]
    foreach(g -> _atoms!(atoms, g), h.ground_formulas)
    sort!(atoms, by = string)
    prop_of = Dict(A => PL.Var_PL("p$i") for (i, A) in enumerate(atoms))
    atom_of = Dict(p => A for (A, p) in prop_of)
    pls = PL.FormulaPL[ground_formula_to_proposition(g, prop_of) for g in h.ground_formulas]
    formula = isempty(pls) ? PL.Top_PL() : foldl(PL.And_PL, pls)
    return HerbrandSkeleton(Γ, h, atoms, prop_of, atom_of, pls, formula)
end

find_atom_for_proposition(sk::HerbrandSkeleton, p::PL.Var_PL) = sk.atom_of[p]
find_atom_for_proposition(sk::HerbrandSkeleton, p::AbstractString) = sk.atom_of[PL.Var_PL(p)]
find_proposition_for_atom(sk::HerbrandSkeleton, A::Predicate_FOL) = sk.prop_of[A]

"""
    show_skeleton_report([io], sk; max_show = 10)

Muestra el universo, las instancias básicas, la correspondencia átomo ↔
variable y las fórmulas proposicionales.
"""
show_skeleton_report(sk::HerbrandSkeleton; kw...) = show_skeleton_report(stdout, sk; kw...)
function show_skeleton_report(io::IO, sk::HerbrandSkeleton; max_show::Int = 10)
    cut(v) = length(v) <= max_show ? v : [first(v, max_show); "… ($(length(v) - max_show) más)"]
    println(io, "Fórmulas:")
    foreach(F -> println(io, "  ", F), sk.fol_formulas)
    println(io, "Universo de Herbrand (profundidad ≤ $(sk.herbrand.max_depth)): {",
            join(cut(string.(sk.herbrand.universe)), ", "), "}")
    println(io, "Átomos básicos ↔ variables:")
    for A in cut(sk.atoms)
        println(io, "  ", A isa Predicate_FOL ? "$(sk.prop_of[A]) = $A" : A)
    end
    println(io, "Instancias básicas ($(length(sk.pl_formulas))):")
    for (i, (g, p)) in enumerate(first(zip(sk.herbrand.ground_formulas, sk.pl_formulas), max_show))
        println(io, "  ", rpad("$i. $g", 50), "  ⇝  ", p)
    end
    length(sk.pl_formulas) > max_show && println(io, "  … ($(length(sk.pl_formulas) - max_show) más)")
end
Base.show(io::IO, ::MIME"text/plain", sk::HerbrandSkeleton) = show_skeleton_report(io, sk)

# ─── Satisfacibilidad ───────────────────────────────────────────────────────

"""
    check_satisfiability_skeleton(sk; solver = :dpll, verbose = false) -> (Bool, Dict{Predicate_FOL, Bool})

DPLL (o CDCL, con `solver = :cdcl`) sobre el esqueleto. Si es satisfacible devuelve el valor de cada
átomo básico; si no, un diccionario vacío (como `DPLL`, que da `(false, ∅)`): el conjunto de instancias (y por
tanto Γ) es insatisfacible.
"""
function check_satisfiability_skeleton(sk::HerbrandSkeleton; solver::Symbol = :dpll, verbose::Bool = false)
    sat, v, _ = dpll_modulo_equality(sk; solver = solver, verbose = verbose)
    sat || return false, Dict{Predicate_FOL, Bool}()                 # (no model to give)
    model = Dict{Predicate_FOL, Bool}(A => get(v, p, false) for (A, p) in sk.prop_of)
    return sat, model
end

"""
    dpll_modulo_equality(sk; solver = :dpll, max_time = Inf, max_rounds = 10_000, verbose = false)
        -> (Bool, Valuation, lemas)

DPLL sobre el esqueleto teniendo en cuenta la igualdad. Para DPLL, un átomo `s = t` es una variable
más, así que puede dar un modelo imposible (`a = b`, `P(a)` y `¬P(b)` a la vez). Cada vez que eso
ocurre (lo detecta la clausura por congruencia, `congruence_conflict`), se añade al esqueleto un
**lema de igualdad**: la disyunción de las negaciones de los literales en conflicto, que es válida
en la teoría de la igualdad (`a ≠ b ∨ ¬P(a) ∨ P(b)`), y se vuelve a llamar a DPLL. Al final, o el
esqueleto es insatisfacible, o el modelo es consistente con la igualdad (y describe una estructura de
Herbrand cociente). Sin igualdades es una sola llamada a DPLL.

Con `solver = :cdcl` cada llamada a DPLL se hace con CDCL (aprendizaje de cláusulas), que da la misma
respuesta y es mucho más rápido en esqueletos grandes.

Devuelve si es satisfacible, la valoración proposicional y los lemas añadidos (fórmulas básicas).
"""
function dpll_modulo_equality(sk::HerbrandSkeleton; solver::Symbol = :dpll, max_time::Real = Inf,
                              max_rounds::Int = 10_000, verbose::Bool = false)
    solve = _solver(solver)
    pls = copy(sk.pl_formulas)
    lemmas = FOLFormula[]
    has_eq = any(is_equality, sk.atoms)
    deadline = time() + max_time
    for _ in 1:max_rounds
        left = isfinite(max_time) ? max(deadline - time(), 0.01) : Inf
        sat, v = isfinite(left) ? solve(pls; max_time = left, verbose = verbose) : solve(pls; verbose = verbose)
        (sat && has_eq) || return sat, v, lemmas
        lits = FOLFormula[get(v, p, false) ? A : NotFOL(A) for (A, p) in sk.prop_of]
        c = congruence_conflict(lits)
        c === nothing && return true, v, lemmas
        lemma = foldl(OrFOL, FOLFormula[L isa NotFOL ? L.operand : NotFOL(L) for L in c])
        push!(lemmas, lemma)
        push!(pls, ground_formula_to_proposition(lemma, sk.prop_of))
    end
    throw(ArgumentError("dpll_modulo_equality: more than $max_rounds equality lemmas"))
end

_solver(s::Symbol) = s === :dpll ? PL.DPLL : s === :cdcl ? PL.CDCL :
    throw(ArgumentError("solver must be :dpll or :cdcl (got :$s)"))

"""
    interpret_propositional_model(sk, model; io = stdout) -> Dict{String, Bool}

Lee un modelo proposicional como interpretación de Herbrand: qué átomos
básicos son verdaderos y cuáles falsos. `model` puede ser el de
`check_satisfiability_skeleton` o una valoración de PropositionalLogic.
"""
function interpret_propositional_model(sk::HerbrandSkeleton, model::AbstractDict; io::IO = stdout)
    val(A) = haskey(model, A) ? model[A] : get(model, sk.prop_of[A], false)
    res = Dict(string(A) => val(A) for A in sk.atoms)
    println(io, "Verdaderos: ", join([string(A) for A in sk.atoms if val(A)], ", "))
    println(io, "Falsos:     ", join([string(A) for A in sk.atoms if !val(A)], ", "))
    return res
end

"""
    gilmore(f or Γ; max_depth = 3, solver = :dpll, verbose = false) -> NamedTuple

Procedimiento de Gilmore: construye el esqueleto con profundidad 0, 1, …,
`max_depth` y aplica DPLL a cada uno (CDCL con `solver = :cdcl`).

- `result = :unsat`   el esqueleto de profundidad `depth` es insatisfacible ⇒ Γ es insatisfacible
- `result = :sat`     sin símbolos de función el universo es finito: el modelo del
                      esqueleto es un modelo de Herbrand de Γ
- `result = :unknown` satisfacible hasta `max_depth` (con funciones no se puede concluir)

Campos: `result`, `depth`, `skeleton`, `model` (átomo ⇒ valor; vacío si `:unsat`).
"""
function gilmore(x; max_depth::Int = 3, solver::Symbol = :dpll, verbose::Bool = false)
    _solver(solver)                                       # (check it before the loop)
    Γ = x isa FOLFormula ? FOLFormula[x] : collect(FOLFormula, x)
    finite = isempty(signature(to_Sk(Γ)).functions)
    sk = nothing
    for d in 0:max_depth
        sk = build_herbrand_skeleton(Γ; max_depth = d)
        sat, v, lemmas = dpll_modulo_equality(sk; solver = solver)
        model = Dict{Predicate_FOL, Bool}(A => get(v, p, false) for (A, p) in sk.prop_of)
        verbose && println("profundidad $d: $(length(sk.herbrand.universe)) términos, ",
                           "$(length(sk.pl_formulas)) instancias, $(length(sk.atoms)) átomos",
                           isempty(lemmas) ? "" : ", $(length(lemmas)) lemas de igualdad", " → ",
                           sat ? "SAT" : "UNSAT")
        sat || return (result = :unsat, depth = d, skeleton = sk, model = Dict{Predicate_FOL, Bool}())
        finite && return (result = :sat, depth = d, skeleton = sk, model = model)
    end
    return (result = :unknown, depth = max_depth, skeleton = sk, model = Dict{Predicate_FOL, Bool}())
end

"""
    herbrand_LC(Γ, φ; max_depth = 3, solver = :dpll, verbose = false) -> true / false / nothing

Consecuencia lógica por refutación con el procedimiento de Gilmore:
`true` si Γ ∪ {¬φ} es insatisfacible, `false` si tiene modelo (sin funciones),
`nothing` si no se decide hasta `max_depth`.
"""
function herbrand_LC(Γ, φ::FOLFormula; kw...)
    Γ1 = Γ isa FOLFormula ? FOLFormula[Γ] : collect(FOLFormula, Γ)
    r = gilmore([Γ1; NotFOL(φ)]; kw...).result
    return r === :unsat ? true : r === :sat ? false : nothing
end

end # module EsqueletoProposicional

# ─── Demostración (al ejecutar el fichero directamente) ─────────────────────

if abspath(PROGRAM_FILE) == @__FILE__
    using .FirstOrderLogic, .EsqueletoProposicional
    x, y = vars("x", "y")
    a, s = constants("a", "socrates")
    f = function_("f", 1)
    Humano, Mortal, P, Q, R = predicates(:Humano => 1, :Mortal => 1, :P => 1, :Q => 1, :R => 2)

    println("── 1. Esqueleto de {∀x (Humano(x) → Mortal(x)), Humano(socrates)}")
    Γ = [∀(x, Humano(x) → Mortal(x)), Humano(s)]
    sk = build_herbrand_skeleton(Γ)
    show_skeleton_report(sk)
    sat, model = check_satisfiability_skeleton(sk)
    println("Satisfacible: ", sat)
    interpret_propositional_model(sk, model)

    println("\n── 2. Consecuencia: Γ ⊨ Mortal(socrates)")
    println(herbrand_LC(Γ, Mortal(s); verbose = true))

    println("\n── 3. Con funciones: {∀x P(x), ¬P(f(f(a)))} (hace falta profundidad 2)")
    g = gilmore([∀(x, P(x)), !P(f(f(a)))]; verbose = true)
    println("Resultado: ", g.result, " en profundidad ", g.depth)

    println("\n── 4. Satisfacible con universo infinito: {∀x (P(x) → P(f(x))), P(a)}")
    g = gilmore([∀(x, P(x) → P(f(x))), P(a)]; max_depth = 3, verbose = true)
    println("Resultado: ", g.result, "  (con funciones Gilmore no puede afirmar :sat)")

    println("\n── 5. Skolem: {∀x ∃y R(x, y), ∀x ¬R(x, x)}")
    g = gilmore([∀(x, ∃(y, R(x, y))), ∀(x, !R(x, x))]; max_depth = 2, verbose = true)
    show_skeleton_report(g.skeleton; max_show = 6)
end
