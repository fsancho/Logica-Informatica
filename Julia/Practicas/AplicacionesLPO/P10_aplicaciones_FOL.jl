# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P10_aplicaciones_FOL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 10 · Lógica de primer orden: aplicaciones
#
# **Objetivos.** Representar conocimiento con hechos y reglas y consultarlo
# (también con preguntas que tienen respuesta); razonar con reglas recursivas;
# tener en cuenta la igualdad y el supuesto de nombres únicos; decidir
# propiedades de grafos; distinguir lo que no se sabe de lo que es falso (el
# mundo abierto); y ver un límite de lo que se puede expresar en primer orden.
#
# **Antes de empezar.** Repasa las secciones 7 y 8 del tutorial
# `tutoriales/2_logica_primer_orden.jl` (una base de conocimiento familiar y
# grafos); en el libro de la asignatura, el capítulo «Aplicaciones de la LPO».
#
# **Cómo trabajar.** El ejercicio 1 está resuelto: léelo y ejecútalo. En los
# demás, escribe tu solución en la celda vacía que hay tras cada enunciado. Los
# ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de las librerías
#
# Para el procedimiento de Gilmore (`gilmore`, `herbrand_LC`) usamos
# `aplicaciones/EsqueletoProposicional.jl`.

include(joinpath(@__DIR__, "..", "..", "Librerias", "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
using .FirstOrderLogic
include(joinpath(@__DIR__, "..", "..", "Librerias", "aplicaciones", "EsqueletoProposicional.jl"))
using .EsqueletoProposicional
x, y, z = vars(:x, :y, :z)

# %%
# ## Ejercicio 1 · Un plan de estudios (resuelto)
#
# Los **hechos** dicen qué asignatura es requisito directo de cuál
# (`Requisito(x, y)`: hay que aprobar x antes de cursar y). Una **regla recursiva**
# define los requisitos indirectos: un requisito directo lo es, y también lo es un
# requisito de un requisito.

Requisito, RequisitoIndirecto = predicates(:Requisito => 2, :RequisitoIndirecto => 2)
LI, MD, CAL, PROG, ALG, IA = constants(:LI, :MD, :CAL, :PROG, :ALG, :IA)
asignaturas = [LI, MD, CAL, PROG, ALG, IA]
hechos = [Requisito(LI, IA), Requisito(ALG, IA), Requisito(PROG, ALG), Requisito(MD, ALG), Requisito(CAL, MD)]
reglas = [∀(x, y, Requisito(x, y) → RequisitoIndirecto(x, y)),
          ∀(x, y, z, Requisito(x, y) & RequisitoIndirecto(y, z) → RequisitoIndirecto(x, z))]
plan = vcat(hechos, reglas)

# %%
# Una consulta es una pregunta de consecuencia lógica, que la resolución decide por
# refutación. CAL es requisito indirecto de IA (CAL → MD → ALG → IA); IA no lo es
# de LI:

RES_LC(plan, RequisitoIndirecto(CAL, IA)), RES_LC(plan, RequisitoIndirecto(IA, LI))

# %%
# Las dos respuestas son seguras, también la negativa: las cláusulas son de Horn y
# sin funciones (como en Datalog), y en ese caso la librería usa la resolución
# positiva, cuya saturación termina.
#
# **Preguntas con respuesta.** «¿Qué hay que aprobar antes de IA?» se contesta
# preguntando por cada constante:

[c for c in asignaturas if RES_LC(plan, RequisitoIndirecto(c, IA))]

# %%
# También se puede hacer una sola consulta existencial: para refutar
# ¬∃x RequisitoIndirecto(x, IA), la resolución tiene que unificar x con alguna
# asignatura. La respuesta es solo `true`; con `verbose = true` se ve la
# refutación y, en sus unificadores, el valor que ha tomado x.

RES_LC(plan, ∃(x, RequisitoIndirecto(x, IA)))

# %%
# ## Ejercicio 2 · Ciclos en el plan de estudios
#
# Alguien añade, por error, que IA es requisito de CAL.
#
# 1. Escribe una consulta que detecte si el plan tiene algún **ciclo** de
#    requisitos y compruébala con el plan original y con el modificado.
# 2. ¿Qué asignaturas están en el ciclo? ¿Cuáles son requisito de sí mismas?
# 3. Repite la consulta del ciclo, con el plan original, usando
#    `strategy = :none` (resolución sin la estrategia positiva) y `max_time = 3`.
#    ¿Qué responde y por qué?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Parentescos e igualdad
#
# Dos personas son hermanas si tienen un progenitor común **y son distintas**:
# ∀x ∀y ∀z (Progenitor(z, x) ∧ Progenitor(z, y) ∧ x ≠ y → Hermano(x, y)).
# En Julia, x ≠ y se escribe `!(x ≐ y)`.
#
# Con los hechos Padre(juan, pedro), Padre(juan, eva), Madre(rosa, pedro),
# Madre(rosa, eva), Madre(maria, luis) y las reglas de Progenitor:
#
# 1. ¿Es consecuencia Hermano(pedro, eva)? Pruébalo con `RES_LC(…; max_time = 3)`.
#    ¿Por qué no se puede deducir? (Piensa en un modelo raro.)
# 2. Añade el **supuesto de nombres únicos**: dos constantes distintas nombran
#    personas distintas (una desigualdad por cada par). Decide con `herbrand_LC`
#    (Gilmore) Hermano(pedro, eva), Hermano(pedro, pedro) y Hermano(eva, luis).

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · Colorear un grafo con dos colores
#
# Un grafo es **bipartito** si se pueden colorear sus nodos con dos colores de
# forma que los extremos de cada arista tengan colores distintos. Con un predicado
# `Rojo` (los nodos que no son rojos son azules), basta una fórmula:
# ∀x ∀y (Arista(x, y) → (Rojo(x) ↔ ¬Rojo(y))).
#
# 1. Programa `grafo(aristas)`, que dé los hechos de las aristas (con constantes
#    n1, n2…) junto con esa fórmula, y decide con `gilmore(Γ; max_depth = 1)` si
#    son bipartitos los ciclos de 3 a 8 nodos. ¿Qué regla observas?
# 2. Para un ciclo bipartito, lee el coloreo en el modelo que da Gilmore (su campo
#    `model` dice qué átomos son verdaderos).
# 3. ¿Por qué no hace falta escribir que las aristas son simétricas? ¿Y por qué
#    Gilmore puede afirmar que un conjunto es **satisfacible**?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Una taxonomía y el mundo abierto
#
# Una base de conocimiento solo sabe lo que se le dice: si no puede deducir φ, no
# por eso es verdad ¬φ (**mundo abierto**).
#
# 1. Con las reglas «toda ave es un animal», «todo pez es un animal», «todo pez
#    nada», «todo pingüino es un ave», «todo pingüino nada» y los hechos Ave(piolin),
#    Pez(nemo) y Pinguino(pingu), decide si son consecuencia: Animal(piolin),
#    Pez(piolin), ¬Pez(piolin), Nada(pingu), Ave(nemo) y ¬Ave(nemo). ¿Qué pasa con
#    piolin y los peces?
# 2. Añade la regla que falta para poder deducir ¬Pez(piolin) y ¬Ave(nemo).
# 3. Vuelve al plan de estudios: Ana ha aprobado PROG y MD, que son requisitos de
#    ALG, y la regla dice que puede cursar ALG quien haya aprobado todos sus
#    requisitos: ∀x (∀z (Requisito(z, ALG) → Aprobada(x, z)) → PuedeCursar(x, ALG)).
#    ¿Se deduce PuedeCursar(ana, ALG)? ¿Qué falta? Arréglalo con la igualdad.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · La conectividad no se puede expresar
#
# «Hay un camino de longitud ≤ k entre x e y» sí se puede escribir en primer
# orden, para cada k fijo: Camino₁(x, y) = Arista(x, y) y
# Caminoₖ(x, y) = Caminoₖ₋₁(x, y) ∨ ∃w (Arista(x, w) ∧ Caminoₖ₋₁(w, y)).
#
# 1. Programa `camino(k, a, b)`, que construya la fórmula (usa una variable
#    nueva en cada nivel: `var(Symbol("w$k"))`), y `conexo(k)` =
#    ∀x ∀y (x ≠ y → Caminoₖ(x, y)).
# 2. Programa `camino_grafo(m)`: la L-estructura del grafo camino 1 — 2 — … — m
#    (universo `Set(1:m)` y aristas en los dos sentidos; mira cómo se construye un
#    grafo en la sección 8 del tutorial).
# 3. Evalúa `conexo(k)` en los grafos camino de 2 a 8 nodos, para k = 1, …, 4. Todos
#    esos grafos son conexos: ¿para qué m falla cada fórmula?
# 4. Explica por qué ninguna fórmula `conexo(k)` expresa la conectividad, y por qué
#    eso no es una prueba de que no se pueda expresar con **ninguna** fórmula.

# %%
# Escribe aquí tu solución
