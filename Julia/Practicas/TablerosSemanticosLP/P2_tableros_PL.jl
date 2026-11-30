# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P2_tableros_PL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 2 · Lógica proposicional: tableros semánticos
#
# **Objetivos.** Construir y leer tableros semánticos; clasificar las fórmulas
# según sus reglas; decidir la consecuencia lógica con tableros y leer los
# contraejemplos; programar un tablero propio para ver cómo influye el orden de
# las reglas; y obtener modelos y formas normales de las ramas abiertas.
#
# **Antes de empezar.** Repasa las secciones 4 y 5 del tutorial
# `tutoriales/1_logica_proposicional.jl` (los tableros junto a los otros
# algoritmos); en el libro de la asignatura, el capítulo «Tableros Semánticos LP».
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
# ## Ejercicio 1 · Construir y leer un tablero (resuelto)
#
# Construimos el tablero de F = (p ∨ q) ∧ (¬p ∨ r) ∧ ¬(q ∧ r). `TS(F)` devuelve
# el árbol y la lista de ramas abiertas; `print_TS` lo muestra (en el Cuaderno,
# como un tablero dibujado, con el botón «◇ Graph»).

F = (p | q) & (!p | r) & !(q & r)
t = TS(F)
print_TS(t)

# %%
# Cada caja es un nodo: arriba, las reglas α aplicadas (α∧ descompone las
# conjunciones); después, las fórmulas de la rama; y al final, cómo termina: se
# cierra (⊗, hay un literal y su complementario), queda abierta (✓, solo
# literales sin contradicción) o se ramifica con una regla β (β∨, β¬∧…).
#
# La librería aplica primero todas las reglas α y después la primera fórmula β.
# Aquí hay 7 hojas: 5 cerradas y 2 abiertas. Las ramas abiertas son:

t[2]

# %%
# Cada rama abierta describe modelos: p ∧ ¬q ∧ r da la valoración
# {p = 1, q = 0, r = 1} y ¬p ∧ q ∧ ¬r da {p = 0, q = 1, r = 0}. Son exactamente los
# modelos que da la tabla de verdad:

models(F)

# %%
# Como F tiene un tablero abierto, es satisfacible; no es una tautología, porque
# el tablero de ¬F también queda abierto (`TS_TAUT(F)` es `false`). `TS_solve`
# hace las dos cosas:

TS_solve(F)

# %%
# ## Ejercicio 2 · Clasificar fórmulas: α, β y doble negación
#
# Los tableros clasifican las fórmulas por cómo se descomponen. En el libro:
#
# | Tipo | Fórmula | Componentes |
# |:--|:--|:--|
# | dN | ¬¬F | F |
# | α | F₁ ∧ F₂, ¬(F₁ ∨ F₂), ¬(F₁ → F₂), F₁ ↔ F₂ | F₁, F₂ · ¬F₁, ¬F₂ · F₁, ¬F₂ · F₁ → F₂, F₂ → F₁ |
# | β | F₁ ∨ F₂, ¬(F₁ ∧ F₂), F₁ → F₂, ¬(F₁ ↔ F₂) | F₁ \| F₂ · ¬F₁ \| ¬F₂ · ¬F₁ \| F₂ · ¬(F₁ → F₂) \| ¬(F₂ → F₁) |
#
# 1. Programa `tipo(f)`, que devuelva `:dN`, `:α`, `:β` o `:literal`, y
#    `componentes(f)`, que devuelva un vector con las componentes (para las β, un
#    vector con las dos), **siguiendo la tabla del libro**. Usa el despacho
#    múltiple como en la práctica 1 (`f::And_PL`, `f::Neg_PL`…; la negación de una
#    fórmula `g` es `!g`).
# 2. Compáralo con lo que hace la librería (`rule_type`, `α_rule`, `β_rule`) en
#    las fórmulas de la tabla con F₁ = p y F₂ = q. ¿En qué fórmulas no coinciden?
# 3. Explica por qué las dos clasificaciones son correctas: ¿qué tienen que
#    cumplir las componentes de una α y las de una β?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Consecuencia lógica con tableros
#
# Γ ⊨ φ si y solo si el tablero de Γ ∪ {¬φ} se cierra (`TS_LC(Γ, φ)`). Si queda
# abierto, cada rama abierta es un **contraejemplo**: una valoración que hace
# verdaderas las premisas y falsa la conclusión.
#
# Decide cuáles de estos razonamientos son válidos y, para los que no lo son, da
# un contraejemplo leído de las ramas abiertas:
#
# 1. modus ponens: {p → q, p} ⊨ q
# 2. modus tollens: {p → q, ¬q} ⊨ ¬p
# 3. silogismo hipotético: {p → q, q → r} ⊨ p → r
# 4. afirmación del consecuente: {p → q, q} ⊨ p
# 5. negación del antecedente: {p → q, ¬p} ⊨ ¬q
# 6. dilema constructivo: {p → r, q → r, p ∨ q} ⊨ r
# 7. {p → q, q → r} ⊨ r → p
#
# ¿Por qué en el 4 aparecen dos ramas abiertas con el mismo contraejemplo?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · Tu propio tablero: ¿importa el orden de las reglas?
#
# El tablero completo siempre da la misma respuesta, pero su **tamaño** depende del
# orden en que se aplican las reglas.
#
# 1. Programa `mi_TS(Fs; α_primero = true)`, que devuelva `(cerrado, nodos)`:
#    si el tablero del conjunto `Fs` se cierra y cuántos nodos tiene. En cada nodo:
#    si `has_contradiction(Fs)` es cierto, se cierra (un nodo); si no, se aplica
#    una regla y se sigue. Con `α_primero = true` se aplica una regla α
#    (`α_rule`) si la hay y, si no, una β (`β_rule`); con `α_primero = false`, al
#    revés: primero las β. Si no queda ninguna regla, la rama está abierta.
# 2. Comprueba que `mi_TS` da la misma respuesta que `TS_SAT` (con los dos
#    órdenes) en algunas fórmulas satisfacibles e insatisfacibles.
# 3. Para n = 1, …, 8 y Γₙ = {p₁ ∨ q₁, …, pₙ ∨ qₙ, s ∧ ¬s}, cuenta los nodos con
#    los dos órdenes. Encuentra la fórmula del número de nodos y explica la
#    diferencia.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Modelos desde las ramas abiertas
#
# Una rama abierta fija el valor de las variables que aparecen en ella y deja
# libres las demás: describe todas las valoraciones que dan a cada uno de sus
# literales el valor 1.
#
# 1. Programa `valoraciones(rama, F)`, que dé las valoraciones de las variables de
#    `F` que describe una rama abierta (pista: `all_valuations_for(F)` las da todas,
#    `rama.literals` son sus literales y `evaluate(l, v)` evalúa un literal).
# 2. Para G = (p ∨ q) ∧ (q ∨ r), comprueba que la unión de las valoraciones de las
#    ramas abiertas son exactamente los modelos de G (`models(G)`).
# 3. Suma cuántas valoraciones describe cada rama. ¿Coincide con el número de
#    modelos? ¿Por qué? ¿Pasaría lo mismo con las ramas de DPLL (las de
#    `DPLL_models`)?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · Formas normales a partir del tablero
#
# Las ramas abiertas del tablero de F dan una FND de F (cada rama, un cubo):
# `DNF_from_TS(F)`. Las del tablero de ¬F dan una FNC de F: `CNF_from_TS(F)`.
#
# 1. Explica por qué la FNC se lee del tablero de ¬F, y con los literales
#    complementarios.
# 2. Calcula `DNF_from_TS` de H = (p ∨ q) ∧ (p ∨ r) ∧ (q ∨ r). ¿Cuántos cubos
#    tiene? ¿Sobra alguno?
# 3. Programa `simplifica(cubos)`, que reciba los conjuntos de literales de las
#    ramas abiertas (`[Set(b.literals) for b in TS(H)[2]]`) y quite los repetidos y
#    los que contienen a otro cubo (un cubo que contiene a otro es redundante:
#    C ⊆ C′ implica C′ ⊨ C). Comprueba con `EQUIV` que la FND simplificada es
#    equivalente a H.

# %%
# Escribe aquí tu solución
