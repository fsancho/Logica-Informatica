# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P3_formas_normales_PL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 3 · Lógica proposicional: equivalencias y formas normales
#
# **Objetivos.** Transformar fórmulas por equivalencias y comprobar cada paso;
# programar la forma normal negativa; decidir la validez y la satisfacibilidad
# leyendo una forma normal; medir el tamaño de las formas normales; simplificarlas;
# y obtener las formas normales canónicas de una tabla de verdad.
#
# **Antes de empezar.** Repasa la sección 3 del tutorial
# `tutoriales/1_logica_proposicional.jl` (formas normales); en el libro de la
# asignatura, el capítulo «Equivalencias y Formas Normales».
#
# **Cómo trabajar.** El ejercicio 1 está resuelto: léelo y ejecútalo. En los
# demás, escribe tu solución en la celda vacía que hay tras cada enunciado. Los
# ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de la librería

include(joinpath(@__DIR__, "..", "..", "Librerias", "PropositionalLogic", "src", "PropositionalLogic.jl"))
using .PropositionalLogic
p, q, r, s = vars(:p, :q, :r, :s)

# %%
# ## Ejercicio 1 · Una transformación por equivalencias, paso a paso (resuelto)
#
# En el libro se simplifica B ∨ (A ∧ (A → B)) hasta B con las leyes del álgebra
# proposicional. Con A = p y B = q, escribimos cada paso como una fórmula y
# comprobamos con `EQUIV` que cada uno es equivalente al siguiente:
#
# 1. q ∨ (p ∧ (p → q)): de partida
# 2. q ∨ (p ∧ (¬p ∨ q)): implicación, A → B ≡ ¬A ∨ B
# 3. q ∨ (p ∧ ¬p) ∨ (p ∧ q): distributiva
# 4. q ∨ (p ∧ q): p ∧ ¬p es insatisfacible (ley de inconsistencia)
# 5. q: absorción

pasos = [q | (p & (p → q)), q | (p & (!p | q)), q | ((p & !p) | (p & q)), q | (p & q), q]
[(pasos[i], pasos[i+1], EQUIV(pasos[i], pasos[i+1])) for i in 1:length(pasos)-1]

# %%
# `EQUIV(F, G)` comprueba que F ↔ G es una tautología. El lema de equivalencia da
# otras caracterizaciones: que tengan los mismos modelos (`EQUIV_models`) y que
# cada una sea consecuencia de la otra (`LC_Def`). Las tres coinciden:

F, G = pasos[1], pasos[end]
(EQUIV(F, G), EQUIV_models(F, G), LC_Def(F, G) && LC_Def(G, F))

# %%
# Por el teorema de sustitución, cambiar una subfórmula por otra equivalente da
# una fórmula equivalente. Por ejemplo, dentro de r → (…):

EQUIV(r → (q | (p & (p → q))), r → q)

# %%
# ## Ejercicio 2 · Programar la forma normal negativa
#
# Una fórmula está en **forma normal negativa** (FNN) si no tiene → ni ↔ y las
# negaciones solo afectan a variables. Se obtiene eliminando ↔ y →, y metiendo las
# negaciones hacia dentro con De Morgan y la doble negación.
#
# 1. Programa `mi_FNN(f)` de forma recursiva, con el despacho múltiple. Pista: es
#    cómodo tener dos funciones, `mi_FNN(f)` (la FNN de f) y `neg_FNN(g)` (la FNN
#    de ¬g), que se llaman entre sí. Elimina ↔ como (A → B) ∧ (B → A).
# 2. Programa `es_FNN(f)`, que diga si una fórmula está en FNN.
# 3. Comprueba con estas fórmulas que tu resultado está en FNN, es equivalente a la
#    fórmula y coincide con `to_NNF`:
#    ¬(p → q), ¬((p ∧ q) → r), ¬(p ↔ q), (p → q) ↔ r, ¬¬(¬p ∨ ¬¬q), ¬(p ∨ ¬(q ∧ ¬r)).

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Leer la validez y la satisfacibilidad en una forma normal
#
# Una FNC es una tautología si y solo si **todas** sus cláusulas tienen un par de
# literales complementarios; una FND es satisfacible si y solo si **alguno** de sus
# cubos no lo tiene. La librería descarta esas cláusulas y cubos al calcular las
# formas normales: `extract_clauses_from_CNF(to_CNF(F))` da las cláusulas que
# quedan y `extract_cubes_from_DNF(to_DNF(F))`, los cubos.
#
# 1. Programa `es_tautologia(F)` y `es_satisfacible(F)` a partir de esas formas
#    normales, y compruébalas contra `TAUT` y `SAT` con estas fórmulas:
#    p ∨ ¬p, (p → q) ∨ (q → p), (p → q) → (¬q → ¬p), p ∧ ¬p, (p ∨ q) ∧ ¬p ∧ ¬q,
#    (p → q) ∧ p ∧ ¬q, p → q.
# 2. ¿Se puede decidir la **satisfacibilidad** mirando solo la FNC? ¿Y la
#    validez mirando solo la FND? Busca un contraejemplo y explica qué haría falta.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · La explosión de la FNC
#
# Pasar a FNC puede hacer crecer la fórmula exponencialmente.
#
# 1. Para n = 1, …, 8, sea Fₙ = (p₁ ∧ q₁) ∨ (p₂ ∧ q₂) ∨ … ∨ (pₙ ∧ qₙ). Cuenta las
#    cláusulas de su FNC (`to_CNF`) y mide el tiempo (`@elapsed`). ¿Cuántas
#    cláusulas tiene en función de n? ¿Por qué?
# 2. ¿Cuántos símbolos tiene Fₙ y cuántos su FNC? (Cuenta los literales: n
#    disyunciones de 2 literales frente a … cláusulas de … literales.)
# 3. Haz lo mismo con la FND de Gₙ = (p₁ ∨ q₁) ∧ … ∧ (pₙ ∨ qₙ).

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Simplificar una FNC
#
# `to_CNF` quita las cláusulas tautológicas, pero no todo lo que sobra:
#
# - **subsunción**: si C ⊆ C′, la cláusula C′ sobra (C ∧ C′ ≡ C, por absorción);
# - **fusión**: (C ∨ x) ∧ (C ∨ ¬x) ≡ C (distributiva y ley de inconsistencia).
#
# Cada cláusula es un `Clause`; `c.literals` es el conjunto de sus literales,
# `Clause(lits)` construye una a partir de un vector de literales y
# `complement(L)` da el complementario de un literal.
#
# 1. Programa `quita_subsumidas(S)` (S, un vector de cláusulas) y compárala con
#    `remove_subsumed!` de la librería.
# 2. Programa `fusiona(S)`, que aplique la fusión mientras se pueda (y quite las
#    subsumidas tras cada paso).
# 3. Aplica las dos a la FNC de estas fórmulas y cuenta las cláusulas antes y
#    después: (p ∨ q) ∧ (p ∨ q ∨ r) ∧ (p ∨ ¬q), (p ∨ q) ∧ (p → r) ∧ (q → r) ∧ r,
#    (p ∧ q) ∨ (p ∧ r) ∨ (q ∧ r). Comprueba con `EQUIV` que el resultado es
#    equivalente.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · Formas normales canónicas
#
# Toda función booleana (una tabla de verdad) tiene una **FND canónica**: un cubo
# por cada fila verdadera (un *minterm*, con todas las variables), y una **FNC
# canónica**: una cláusula por cada fila falsa (un *maxterm*).
#
# 1. Programa `fnd_canonica(F)` y `fnc_canonica(F)` a partir de `models(F)` y
#    `countermodels(F)` (cada valoración es un diccionario `v[x]`; ordena las
#    variables con `sort(collect(vars_of(F)))`). Compruébalas con `EQUIV`.
# 2. La función **mayoría** de tres variables vale 1 cuando al menos dos lo valen.
#    Escríbela, calcula sus formas canónicas y compáralas con `to_DNF` y `to_CNF`:
#    ¿cuántos cubos y cláusulas tiene cada una?
# 3. ¿Cuántos términos tiene la FND canónica de p₁ ⊕ p₂ ⊕ … ⊕ pₙ (o exclusivo,
#    a ⊕ b = ¬(a ↔ b))? ¿Se puede encontrar una FND más corta? Pruébalo para n = 3
#    y 4 con `to_DNF`.

# %%
# Escribe aquí tu solución
