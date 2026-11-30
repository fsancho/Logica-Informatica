# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P6_sintaxis_semantica_FOL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 6 · Lógica de primer orden: formalización y semántica
#
# **Objetivos.** Traducir enunciados al lenguaje de primer orden, construir
# L-estructuras y evaluar fórmulas en ellas, y usar la evaluación para explorar
# propiedades de relaciones y buscar modelos.
#
# **Antes de empezar.** Repasa las secciones 1 y 2 del tutorial
# `tutoriales/2_logica_primer_orden.jl` (lenguaje, parser, L-estructuras); en el
# libro de la asignatura, el capítulo «Sintaxis y Semántica LPO».
#
# **Cómo trabajar.** Escribe tu solución en la celda vacía que hay tras cada
# enunciado. Los ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de la librería

include(joinpath(@__DIR__, "..", "..", "Librerias", "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
using .FirstOrderLogic
x, y, z = vars(:x, :y, :z)

# %%
# ## Ejercicio 1 · Formalizar y evaluar
#
# En un pequeño departamento hay cinco personas. Esta estructura dice quién es
# estudiante, quién es profesor y quién conoce a quién (`Conoce(x, y)`: x
# conoce a y; no tiene por qué ser simétrica):

mundo = herbrand_structure(
    ["ana", "bea", "carlos", "dani", "eva"],
    Dict("Estudiante" => [["ana"], ["bea"], ["carlos"]],
         "Profesor"   => [["dani"], ["eva"]],
         "Conoce"     => [["ana", "dani"], ["bea", "dani"], ["carlos", "eva"], ["carlos", "ana"],
                          ["dani", "ana"], ["dani", "bea"], ["eva", "dani"], ["bea", "ana"]]))
show_LS(mundo)

# %%
# Formaliza cada frase (con `fol"…"` o con los constructores) y di si es verdadera
# en `mundo`. **Antes de evaluar, piensa la respuesta** mirando la estructura.
#
# 1. Todo estudiante conoce a algún profesor.
# 2. Hay un profesor al que conocen todos los estudiantes.
# 3. Ningún profesor es estudiante.
# 4. Nadie se conoce a sí mismo.
# 5. Algún estudiante solo conoce a estudiantes.
# 6. Todo el que conoce a Ana es conocido por Ana.
# 7. Cada profesor conoce a alguien que le conoce.
# 8. Hay alguien a quien no conoce nadie.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 2 · Errores clásicos de formalización
#
# Cada par contiene una formalización correcta de la frase y un error frecuente.
# Para cada par, construye con `herbrand_structure` una estructura **lo más
# pequeña posible** en la que las dos fórmulas tengan distinto valor, y explica
# por qué la incorrecta no dice lo que la frase.
#
# 1. «Algún estudiante es profesor»: ∃x (E(x) ∧ P(x))  frente a  ∃x (E(x) → P(x))
# 2. «Todo estudiante es profesor»: ∀x (E(x) → P(x))  frente a  ∀x (E(x) ∧ P(x))
# 3. «Todos conocen a alguien»: ∀x ∃y C(x, y)  frente a  ∃y ∀x C(x, y)
# 4. «No todos los estudiantes son profesores»: ¬∀x (E(x) → P(x))  frente a  ∀x (E(x) → ¬P(x))

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Variables, constantes y ámbito
#
# Al leer texto, un nombre es variable solo si lo liga un cuantificador, y un
# cuantificador sin punto ni paréntesis afecta solo a lo que le sigue
# inmediatamente. Para cada cadena, predice qué nombres son variables y cuáles
# constantes, cuáles son las variables libres y si es una sentencia. Después
# compruébalo con `parse_formula`, `free_vars`, `is_sentence` y `formation_tree`.
#
# 1. `"∀x P(x) → Q(x)"`
# 2. `"∀x. P(x) → Q(x)"`
# 3. `"∃x (P(x) ∧ ∀x R(x, x))"`
# 4. `"P(y) ∧ ∀y R(y, z)"`
# 5. el mismo texto que 4, pero declarando `vars = ["y", "z"]`

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · La igualdad y las propiedades de las relaciones
#
# La igualdad tiene un significado fijo: `s = t` (en Julia, `s ≐ t`) es verdadero
# cuando `s` y `t` son el mismo elemento del universo, así que una L-estructura no
# tiene que interpretarla (sección 5.5 del tutorial).
#
# 1. Escribe fórmulas para: R es reflexiva, simétrica, transitiva, antisimétrica
#    (usa la igualdad) y total (dos elementos cualesquiera están relacionados en algún sentido).
# 2. Programa `estructura(n, pares)`, que construya la L-estructura con universo
#    1:n y la relación R dada por `pares`.
# 3. Recorre **todas** las relaciones binarias sobre {1, 2, 3} (hay 2⁹ = 512) y
#    cuenta cuántas son relaciones de equivalencia, órdenes parciales (reflexivos)
#    y órdenes totales. ¿Reconoces los números?
# 4. ★ Repite el recuento con 4 elementos. Hay 2¹⁶ = 65 536 relaciones, pero las
#    tres clases son reflexivas: ¿cuántas relaciones basta recorrer? Aprovéchalo.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · ¿Cuál es el modelo más pequeño?
#
# Sea Γ = { ∀x ∃y R(x, y),  ∀x ¬R(x, x),  ∀x ∀y (R(x, y) → ¬R(y, x)) }.
#
# 1. Busca, recorriendo todas las relaciones (ejercicio 4), el **menor n** para
#    el que hay un modelo de Γ con universo 1:n. Muestra uno y descríbelo.
# 2. Añade la transitividad. ¿Hay modelos con n ≤ 3? Razona por qué no puede haber
#    ningún modelo finito y busca uno infinito.
# 3. Relaciónalo con lo que vimos en la sección 5.4 del tutorial: ¿qué esperas que
#    respondan `TS_SAT` y `RES_SAT` para cada uno de los dos conjuntos?
#    Compruébalo. ¿Te sorprende alguna respuesta?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · Hablar de grafos
#
# Un grafo no dirigido es una estructura con una relación `A` (arista) simétrica
# e irreflexiva. Escribe fórmulas (con la igualdad donde haga falta) que digan:
#
# 1. todo vértice tiene al menos dos vecinos distintos;
# 2. hay un vértice conectado con todos los demás;
# 3. el grafo tiene un triángulo;
# 4. dos vértices cualesquiera están a distancia ≤ 2.
#
# Compruébalas en el ciclo de 5 vértices, en la estrella de 5 vértices y en el
# grafo completo de 4 vértices. ¿Qué propiedad distingue el ciclo de la estrella?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 7 · El juego de evaluación
#
# En el juego de evaluación (en el libro, «La evaluación como un juego»), un
# **verificador** defiende que una fórmula cerrada es verdadera en una estructura y
# un **falsador**, que es falsa. En F₁ ∨ F₂ y ∃x F elige el verificador (una de las
# dos, o un elemento para x); en F₁ ∧ F₂ y ∀x F elige el falsador; en ¬F se
# intercambian los papeles, y en un átomo gana el verificador si es verdadero. La
# fórmula es verdadera si y solo si el verificador tiene una **estrategia
# ganadora**.
#
# 1. Programa `gana(F, M)`: si el verificador tiene estrategia ganadora con F en la
#    estructura M (con despacho múltiple sobre `Predicate_FOL`, `NotFOL`, `AndFOL`,
#    `OrFOL`, `ImpliesFOL`, `IffFOL`, `Exists` y `Forall`; → y ↔ se reescriben con
#    ¬, ∧ y ∨). En un cuantificador, el campo `var` es la variable y `body`, el
#    cuerpo; para jugar un elemento e, sustitúyelo con
#    `substitute_var(F.body, F.var, const_(e))` (en `mundo`, cada elemento es una
#    constante que se nombra a sí misma).
# 2. Comprueba que coincide con `eval_formula` en las frases 1, 2, 7 y 8 del
#    ejercicio 1.
# 3. Programa `jugada(F, M)` para una fórmula ∃x G: los elementos con los que gana
#    el verificador; y `refutacion(F, M)` para ∀x G: los elementos con los que gana
#    el falsador. ¿Qué elige cada uno en las frases 7 y 8?

# %%
# Escribe aquí tu solución
