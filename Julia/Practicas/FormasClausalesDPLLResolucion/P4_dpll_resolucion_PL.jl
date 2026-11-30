# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P4_dpll_resolucion_PL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 4 · Lógica proposicional: formas clausales, DPLL y resolución
#
# **Objetivos.** Seguir a mano los algoritmos (DPLL y resolución) y comprobar
# los resultados; entender la completitud de las estrategias; programar la
# transformación de Tseitin; y estudiar experimentalmente la dificultad de SAT.
#
# **Antes de empezar.** Repasa las secciones 3 a 5 del tutorial
# `tutoriales/1_logica_proposicional.jl` (formas normales y los algoritmos DPLL,
# tableros y resolución); en el libro de la asignatura, el capítulo «Formas Clausales, DPLL
# y Resolución».
#
# **Cómo trabajar.** Escribe tu solución en la celda vacía que hay tras cada
# enunciado. Los ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de la librería

include(joinpath(@__DIR__, "..", "..", "Librerias", "PropositionalLogic", "src", "PropositionalLogic.jl"))
using .PropositionalLogic
using Random
p, q, r, s = vars(:p, :q, :r, :s)

# %%
# ## Ejercicio 1 · DPLL a mano
#
# La implementación de DPLL de la librería es determinista: aplica primero la
# propagación unitaria, después el literal puro y, si no puede, ramifica en la
# variable menor (alfabéticamente), probando primero el valor 1.
#
# Para cada conjunto de cláusulas, **escribe en papel** la ejecución completa
# (conjunto de cláusulas y valoración en cada paso), y después compárala con
# `DPLL(S; verbose = true)`. ¿Cuántas decisiones (ramificaciones) hace en cada
# caso? Cuéntalas también con `DPLL_trace`.
#
# 1. S₁ = {p ∨ q ∨ r, ¬p ∨ q, ¬q ∨ r, ¬r ∨ p, ¬p ∨ ¬q ∨ ¬r}
# 2. S₂ = {p ∨ q, ¬p ∨ r, ¬q ∨ r, ¬r ∨ s, ¬s ∨ p, ¬p ∨ ¬q}
#
# ★ ¿Hay algún orden de variables con el que S₁ se resuelva con menos
# decisiones? Razónalo.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 2 · ¿Cuándo falla una estrategia de resolución?
#
# Las estrategias unitaria y de entrada solo son completas para **cláusulas de
# Horn** (con a lo sumo un literal positivo).
#
# 1. Escribe una función `es_horn(Cs)` que diga si un vector de cláusulas es de Horn
#    (`to_CF` da las cláusulas; cada cláusula se recorre como un conjunto de
#    literales `L`, con `L.positive`).
# 2. Considera X = {p ∨ q, p ∨ ¬q, ¬p ∨ q, ¬p ∨ ¬q}. ¿Es satisfacible? ¿Es de Horn?
# 3. Aplica `RES_SAT(X; strategy = …)` con todas las estrategias. ¿Cuál da una
#    respuesta incorrecta? Explica por qué esa estrategia no puede ni empezar.
# 4. Con la estrategia de entrada sí se llega a ☐. Busca la refutación con
#    `verbose = true` y explica por qué no contradice que no sea completa.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · La transformación de Tseitin
#
# En el tutorial vimos que la FNC de (x₁ ∧ y₁) ∨ … ∨ (xₙ ∧ yₙ) tiene 2ⁿ
# cláusulas. La **transformación de Tseitin** lo evita introduciendo una variable
# nueva t_G por cada subfórmula G que no sea una variable, con cláusulas que
# dicen t_G ↔ (conectiva aplicada a las variables de sus hijos). Por ejemplo,
# para G = A ∧ B:
#
#     t_G ↔ (t_A ∧ t_B)   ⟶   (¬t_G ∨ t_A), (¬t_G ∨ t_B), (t_G ∨ ¬t_A ∨ ¬t_B)
#
# y al final se añade la cláusula unitaria t_F de la fórmula completa.
#
# 1. Programa `tseitin(F)`, que devuelva un vector de fórmulas cuya conjunción
#    sea **equisatisfacible** con F y cuyo tamaño crezca linealmente con F.
#    (Puedes generar t_G ↔ … y pasarlo a cláusulas con `to_CF`: cada una da
#    como mucho 4 cláusulas.)
# 2. Compara el número de cláusulas de `to_CF(F)` y de `to_CF(tseitin(F))` para la
#    familia del tutorial con n = 1, …, 10.
# 3. Comprueba con varias fórmulas (satisfacibles e insatisfacibles) que F y su
#    transformada son equisatisfacibles, y que el modelo que da DPLL para la
#    transformada, restringido a las variables de F, es un modelo de F.
# 4. ★ ¿Por qué no son equivalentes F y su transformada?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · La transición de fase de 3-SAT
#
# Una fórmula **3-SAT aleatoria** con n variables y m cláusulas tiene m cláusulas
# de 3 literales, cada una con 3 variables distintas elegidas al azar y signos
# al azar.
#
# 1. Programa `aleatoria(n, m)`. Usa `Random.seed!(…)` para que los resultados
#    se puedan repetir.
# 2. Con n = 20 y α = m/n entre 1 y 8 (de 0,5 en 0,5), genera 30 fórmulas para
#    cada α y calcula la proporción de satisfacibles y el número medio de pasos
#    de DPLL (`length(DPLL_trace(F)[3])`).
# 3. Describe lo que observas. ¿Dónde están los problemas más difíciles? ¿Por qué
#    son fáciles los extremos?
# 4. ★ Repite con n = 30 (más lento). ¿Se desplaza o se afila la transición?
#    (Para n grande, la transición está en α ≈ 4,27.)

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Todos los modelos con DPLL
#
# `DPLL_models(F)` recorre el árbol de DPLL **entero** (sin pararse en la primera
# rama abierta y sin la regla del literal puro) y da una valoración **parcial** por
# cada rama abierta: las variables que no asigna pueden tomar cualquier valor.
#
# 1. Para F = (p ∨ q) ∧ (q ∨ r) ∧ (¬p ∨ s), calcula `DPLL_models(F)` y programa
#    `completa(v, F)`, que dé las valoraciones de todas las variables de F que
#    extienden la valoración parcial v (pista: `all_valuations_for(F)` y `keys(v)`).
# 2. Comprueba que, sumando las extensiones de todas las ramas, sale exactamente el
#    número de modelos de F (`models(F)`), y que ningún modelo aparece en dos ramas.
# 3. ¿Por qué `DPLL_models` no usa la regla del literal puro? Busca una fórmula en
#    la que esa regla haría perder modelos.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 · CDCL: aprender de los conflictos
#
# CDCL (en el libro, «Más allá de DPLL: CDCL») aprende una cláusula de cada
# conflicto y salta atrás varios niveles. `CDCL_trace(S)` devuelve los pasos (campo
# `action`: `:decide`, `:propagate`, `:conflict`, `:learn`…; `level`, `literal` y
# `clause`), y `print_CDCL_trace` los muestra.
#
# 1. Con S₁ (`S1`, del ejercicio 1), sigue la traza de CDCL: ¿qué decide, qué propaga, qué
#    cláusula aprende y a qué nivel salta? Explica por qué esa cláusula es
#    consecuencia de S₁.
# 2. Programa `cuenta_decisiones(pasos)` y compara cuántas decisiones toman DPLL
#    (`DPLL_trace`, acción `:decide`) y CDCL en S₁ y S₂.
# 3. Genera, con `aleatoria` del ejercicio 4 y una semilla fija, 5 fórmulas 3-SAT con
#    n = 30, 50 y 60 variables y α ≈ 4,26, y compara el tiempo total de `DPLL` y de
#    `CDCL`. Comprueba que dan las mismas respuestas.

# %%
# Escribe aquí tu solución
