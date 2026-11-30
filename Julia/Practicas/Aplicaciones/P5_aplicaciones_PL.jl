# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P5_aplicaciones_PL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 5 · Lógica proposicional: aplicaciones
#
# **Objetivos.** Modelar problemas con variables proposicionales y restricciones
# de cardinalidad («a lo sumo», «al menos», «exactamente»), escritas en Julia o
# como fórmulas paramétricas, y resolverlos con DPLL: deducir, buscar soluciones y
# optimizar; comparar codificaciones y ver qué problemas son difíciles.
#
# **Antes de empezar.** Repasa las secciones 6 a 8 del tutorial
# `tutoriales/1_logica_proposicional.jl` (modelado: las N reinas, CDCL y el
# acertijo de Einstein); en el libro de la asignatura, el capítulo «Aplicaciones de
# la LP».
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
# ## Ejercicio 1 · Un Sudoku 4 × 4 con fórmulas paramétricas (resuelto)
#
# Las restricciones de un problema se pueden escribir como **texto**, con
# generadores al estilo de Julia: es lo que se escribe en las cajas de JuLIus y del
# libro. `parse_premises` lee cada línea (un `⋀(…)` exterior da una premisa por
# elemento) con unos **parámetros**, también en texto. Las variables s(i,j,k)
# dicen que en la casilla (i, j) está la cifra k.

premisas(texto; kw...) = reduce(vcat, [parse_premises(linea; kw...) for linea in split(texto, "\n") if !isempty(linea)])

sudoku = """
⋀(exactly_one(s(i,j,k) for k in 1:n) for i in 1:n, j in 1:n)
⋀(exactly_one(s(i,j,k) for j in 1:n) for i in 1:n, k in 1:n)
⋀(exactly_one(s(i,j,k) for i in 1:n) for j in 1:n, k in 1:n)
⋀(exactly_one(s(i,j,k) for i in 1:n, j in 1:n if (i-1)÷b == f and (j-1)÷b == c) for f in 0:b-1, c in 0:b-1, k in 1:n)
"""
Γ = premisas(sudoku; params = "n = 4; b = 2")
length(Γ)

# %%
# Las cuatro líneas dicen: una cifra por casilla; cada cifra una vez por fila; una
# vez por columna; y una vez por bloque de b × b (la casilla (i, j) está en el
# bloque ((i−1)÷b, (j−1)÷b)). Son 16 + 16 + 16 + 16 = 64 premisas. Los datos de
# partida se dan con una matriz (0 = vacía), que `fix` convierte en premisas, y
# `board` coloca el modelo en el tablero:

datos = [1 0 0 0;
         0 0 3 0;
         0 4 0 0;
         0 0 0 2]
sat, modelo = DPLL([Γ; fix(:s, datos)])
board(modelo, :s)

# %%
# Un Sudoku bien planteado tiene **una sola** solución. `DPLL_models` da todas
# (una valoración parcial por rama abierta, y ramas distintas dan modelos
# distintos), así que basta contarlas:

length(DPLL_models([Γ; fix(:s, datos)]))

# %%
# ## Ejercicio 2 · Buscaminas
#
# En este tablero de 5 × 5, los números indican cuántas minas hay en las
# casillas vecinas (hasta 8, contando diagonales) y `?` son las casillas sin
# descubrir:
#
#     ? ? ? ? 1
#     ? ? ? 1 1
#     ? ? 2 1 1
#     ? 2 1 1 ?
#     ? 1 0 1 ?
#
# 1. Programa `combinaciones(v, k)`, que dé todos los subconjuntos de k
#    elementos de un vector, y con ella `al_menos(k, vs)` y `a_lo_sumo(k, vs)` en
#    **forma clausal directa**:
#    - a lo sumo k son verdaderas ⟺ en cada subconjunto de k + 1 hay una falsa;
#    - al menos k son verdaderas ⟺ en cada subconjunto de n − k + 1 hay una verdadera.
# 2. Modela el tablero con una variable m(i,j) = «hay mina en (i,j)» para cada
#    casilla sin descubrir (las descubiertas no tienen mina).
# 3. Para cada casilla sin descubrir, decide con `DPLL_LC` si **seguro** que hay
#    mina, si **seguro** que no la hay, o si no se puede saber. Dibuja el resultado.
# 4. ★ Te dicen además que en total hay 5 minas. ¿Qué casillas más quedan
#    determinadas?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Calendario de exámenes
#
# Hay que fijar los exámenes de 8 asignaturas. Dos asignaturas con alumnos en
# común no pueden examinarse el mismo día:
#
#     LI–MD, LI–CAL, LI–PROG, LI–BD, MD–ALG, MD–PROG, MD–CAL, CAL–ALG,
#     CAL–FIS, ALG–EST, EST–FIS, FIS–PROG, PROG–BD, ALG–BD
#
# 1. Modela el problema con variables e(a, d) = «la asignatura a se examina el
#    día d» y encuentra el **mínimo número de días** necesario.
# 2. Además, el aula solo admite **dos exámenes por día**. ¿Cuántos días hacen
#    falta ahora? Muestra un calendario.
# 3. ★ Los alumnos de LI piden que su examen no sea el primer día y que MD sea
#    antes que ALG. Añade estas restricciones.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · «A lo sumo uno»: por pares o secuencial
#
# «A lo sumo uno de x₁, …, xₙ» se escribe **por pares** con una cláusula ¬xᵢ ∨ ¬xⱼ
# por cada par, o con la **codificación secuencial**, que añade variables
# auxiliares (`at_most_one(vs; encoding = :sequential)`; en las fórmulas
# paramétricas, `cardinality = :sequential`).
#
# 1. Cuenta las cláusulas (`to_CF`) de las dos codificaciones para n = 5, 10, 20 y
#    40. ¿Qué fórmula sigue cada una?
# 2. Escribe las N reinas como fórmulas paramétricas (filas y columnas con
#    `exactly_one`, diagonales con `at_most_one`) y, para n = 6, 8 y 10, compara con
#    las dos codificaciones el número de cláusulas y el tiempo de `DPLL` y de
#    `CDCL` (mide con `@elapsed`, después de una primera llamada).
# 3. ¿Es equivalente la codificación secuencial a la original? ¿Por qué sirve para
#    buscar soluciones?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · El número cromático de un grafo
#
# El número cromático de un grafo es el menor número de colores con el que se
# pueden colorear sus nodos sin que dos vecinos tengan el mismo color.
#
# 1. Programa `colorea(nodos, aristas, k)`: las variables c(v,i) («el nodo v tiene
#    el color i»), exactamente un color por nodo y, para cada arista, que sus
#    extremos no compartan color. Devuelve el resultado de `DPLL`.
# 2. Programa `cromatico(nodos, aristas)`, que pruebe k = 1, 2, … hasta que haya
#    solución.
# 3. Calcula el número cromático de: el ciclo de 5 nodos; la rueda W₅ (ese ciclo
#    más un nodo central unido a los cinco); y el grafo de Petersen (un pentágono
#    exterior 1–5, una estrella interior 6–10 con las aristas 6–8, 8–10, 10–7, 7–9,
#    9–6, y los «radios» i — i + 5). Explica cada resultado.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · El palomar: un problema difícil para DPLL y CDCL
#
# No se pueden meter n + 1 palomas en n huecos sin que dos compartan hueco: el
# conjunto «cada paloma en algún hueco» + «en cada hueco, a lo sumo una paloma» es
# insatisfacible.
#
# 1. Escríbelo como fórmulas paramétricas, con las variables x(p,h) («la paloma p
#    está en el hueco h»).
# 2. Para n = 3, …, 7, mide el tiempo de `DPLL` y de `CDCL`, y cuenta los pasos de
#    DPLL (`length(DPLL_trace(Γ)[3])`) hasta n = 6. ¿Cómo crecen?
# 3. CDCL aprende cláusulas y es mucho más rápido en casi todos los problemas: ¿por
#    qué no lo es aquí? (Pista: busca en el libro qué se sabe del tamaño de las
#    refutaciones por resolución del palomar.)

# %%
# Escribe aquí tu solución
