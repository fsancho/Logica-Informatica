# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P9_resolucion_FOL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 9 · Lógica de primer orden: resolución
#
# **Objetivos.** Unificar (y programar la unificación), demostrar con resolución
# y tableros, interpretar las respuestas `nothing` y aplicar todo a problemas de
# razonamiento.
#
# **Antes de empezar.** Repasa las secciones 4 a 6 del tutorial
# `tutoriales/2_logica_primer_orden.jl`; en el libro de la asignatura, el
# capítulo «Resolución LPO».
#
# **Cómo trabajar.** Escribe tu solución en la celda vacía que hay tras cada
# enunciado. Los ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de las librerías
#
# Para el procedimiento de Gilmore usamos `aplicaciones/EsqueletoProposicional.jl`,
# que carga también PropositionalLogic (con nombre cualificado, sin choques).

include(joinpath(@__DIR__, "..", "..", "Librerias", "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
using .FirstOrderLogic
include(joinpath(@__DIR__, "..", "..", "Librerias", "aplicaciones", "EsqueletoProposicional.jl"))
using .EsqueletoProposicional
x, y, z, u, v, w = vars(:x, :y, :z, :u, :v, :w)
a, b, c = constants(:a, :b, :c)
f, g = function_("f", 1), function_("g", 2)
P, Q = predicates(:P => 1, :Q => 1)
R, T = predicates(:R => 2, :T => 2)

# %%
# ## Ejercicio 1 · Unificación
#
# 1. Calcula a mano el unificador de máxima generalidad (o explica por qué no
#    existe) y compruébalo con `UMG`:
#    - R(x, f(a))  y  R(g(y, z), y)
#    - R(f(x), g(x, y))  y  R(f(g(a, z)), g(u, f(u)))
#    - R(x, y)  y  R(f(y), f(x))
#    - R(g(x, f(x)), z)  y  R(z, g(f(a), y))
# 2. ★ Programa tu propio algoritmo de unificación `mi_umg(s, t)` (algoritmo de
#    Robinson, con comprobación de ocurrencia) para términos y átomos. Los
#    términos son `Var_FOL` (campo `name`), `Const_FOL` (campo `name`) y
#    `Func_FOL` (campos `name` y `args`); los átomos, `Predicate_FOL` (campos
#    `name` y `args`). Devuelve un `Dict` nombre de variable ⇒ término, o
#    `nothing`. Compruébalo con los pares del apartado 1: si `UMG` falla, el tuyo
#    también debe fallar, y si no, tu unificador debe igualar los dos lados.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 2 · Silogismos
#
# Formaliza y comprueba con `RES_LC` (o `verify_argument_detailed`, que da un
# contramodelo cuando el razonamiento no es válido) estos silogismos clásicos.
# M es el término medio:
#
# | Nombre | Premisas | Conclusión |
# |:--|:--|:--|
# | Barbara | Todo M es P. Todo S es M. | Todo S es P. |
# | Celarent | Ningún M es P. Todo S es M. | Ningún S es P. |
# | Darii | Todo M es P. Algún S es M. | Algún S es P. |
# | Ferio | Ningún M es P. Algún S es M. | Algún S no es P. |
# | Darapti | Todo M es P. Todo M es S. | Algún S es P. |
#
# Uno de ellos **no** es válido en la lógica de primer orden actual, aunque
# Aristóteles lo aceptaba. ¿Cuál, y qué premisa implícita hace falta añadir?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Demostrar teoremas de una teoría
#
# Usa `RES_LC` (y, si quieres ver la demostración, `verbose = true`) para
# decidir si se cumple cada afirmación. Si no se cumple, busca un contramodelo
# (con `verify_argument_detailed` o construyéndolo tú).
#
# 1. Toda relación irreflexiva y transitiva es asimétrica.
# 2. Toda relación simétrica y transitiva es reflexiva.
#    (Es un «teorema» que aparece a menudo con una demostración incorrecta: «de
#    R(x, y) y R(y, x) se sigue R(x, x)».)
# 3. Toda relación simétrica, transitiva y **serial** (∀x ∃y R(x, y)) es reflexiva.
# 4. ★ Inventa tú una propiedad de una teoría pequeña (por ejemplo, de los
#    órdenes o de las relaciones de equivalencia) y demuéstrala o refútala.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · ¿Quién mató a la tía Agatha?
#
# (Problema 55 de la colección de Pelletier, un clásico de la demostración automática.)
#
# Alguien que vive en la mansión Dreadbury mató a la tía Agatha. Agatha, el
# mayordomo y Charles viven en la mansión y son los únicos que viven en ella. Un
# asesino siempre odia a su víctima y nunca es más rico que ella. Charles no odia
# a nadie de quien Agatha odie. Agatha odia a todo el mundo excepto al mayordomo.
# El mayordomo odia a todo el que no es más rico que la tía Agatha. El mayordomo
# odia a todos los que odia Agatha. Nadie odia a todo el mundo. Agatha no es el
# mayordomo. **¿Quién mató a la tía Agatha?**
#
# 1. Formaliza el problema **sin usar la igualdad**. Sugerencias: usa las constantes
#    `agatha`, `mayordomo` y `charles`; «el asesino es uno de los tres» se puede
#    escribir como una disyunción; «excepto el mayordomo» y «agatha no es el
#    mayordomo» con un predicado `EsMayordomo`; y «nadie odia a todo el mundo»,
#    como que nadie odia a la vez a los tres.
# 2. Comprueba que las premisas son consistentes (busca un modelo con tableros).
# 3. Demuestra quién fue el asesino y que los otros dos no lo fueron.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Tres métodos y sus límites
#
# Para cada conjunto, predice primero qué contestarán `RES_SAT`, `TS_SAT` y el
# procedimiento de Gilmore (`gilmore(Γ; max_depth = 3).result`), y después
# compruébalo (usa `max_time = 2` en la resolución). Explica cada `nothing` o
# `:unknown`.
#
# 1. Γ₁ = {∀x (P(x) → P(f(x))), P(a), ¬P(f(f(f(a))))}
# 2. Γ₂ = {∀x (P(x) → P(f(x))), P(a), ¬Q(a)}
# 3. Γ₃ = {∀x ∃y R(x, y), ∀x ¬R(x, x)}
# 4. Γ₄ = {∀x ∀y (R(x, y) → R(y, x)), R(a, b), ¬R(b, a)}
#
# ★ En Γ₁, ¿a qué profundidad encuentra Gilmore la contradicción y cuántas
# instancias básicas necesita? ¿Cómo crece el número de instancias con la
# profundidad si, en vez de f, la función tiene dos argumentos?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · Paramodulación: teoremas de grupos
#
# Con igualdad, la resolución usa la **paramodulación** (sustituir iguales por
# iguales dentro de una cláusula). La librería usa por defecto la paramodulación
# **ordenada**, que solo reescribe los términos «grandes» con los «pequeños»
# (`equality = :unrestricted` es la versión sin restricciones).
#
# Con los axiomas de grupo G = {∀x m(e, x) = x, ∀x m(i(x), x) = e,
# ∀x ∀y ∀z m(m(x, y), z) = m(x, m(y, z))} (escritos con `parse_formula`):
#
# 1. Demuestra con `RES_LC` (y `max_time = 5`): el inverso del inverso es el
#    elemento, ∀x i(i(x)) = x; el inverso lo es también por la derecha; la ley de
#    cancelación, ∀x ∀y ∀z (m(x, y) = m(x, z) → y = z); y que un elemento
#    idempotente (m(x, x) = x) es el neutro.
# 2. Añade a G que todo elemento es su propio inverso (∀x m(x, x) = e) y demuestra
#    que entonces el grupo es conmutativo.
# 3. ¿Qué responde `RES_LC` para la conmutatividad con G solo? ¿Por qué no puede
#    responder `false`?
# 4. Repite la primera demostración con `equality = :unrestricted`. ¿Qué pasa?

# %%
# Escribe aquí tu solución
