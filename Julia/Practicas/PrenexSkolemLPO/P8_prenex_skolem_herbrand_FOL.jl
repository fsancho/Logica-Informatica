# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P8_prenex_skolem_herbrand_FOL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 8 · Lógica de primer orden: formas prenexa y de Skolem, Herbrand
#
# **Objetivos.** Pasar una fórmula a forma clausal (prenexa, Skolem, cláusulas) y
# elegir entre las formas prenexas; construir el universo y la extensión de
# Herbrand; seguir el procedimiento de Gilmore; encontrar el subconjunto finito
# contradictorio que promete la compacidad; y ver por qué la forma de Skolem no es
# equivalente a la fórmula.
#
# **Antes de empezar.** Repasa las secciones 3 y 6 del tutorial
# `tutoriales/2_logica_primer_orden.jl`; en el libro de la asignatura, el
# capítulo «Formas Normales: Prenex y Skolem».
#
# **Cómo trabajar.** El ejercicio 1 está resuelto: léelo y ejecútalo. En los
# demás, escribe tu solución en la celda vacía que hay tras cada enunciado. Los
# ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de las librerías
#
# Para el procedimiento de Gilmore usamos `aplicaciones/EsqueletoProposicional.jl`.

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
# ## Ejercicio 1 · De una fórmula a su forma clausal (resuelto)
#
# Seguimos el ejemplo del libro: F = ∀x (∀y H(x, y) → ∃z ∀u (u ≠ z → P(z, u))).
# La escribimos como texto con `fol"…"` (P y H son aquí símbolos de aridad 2).

F = fol"∀x (∀y H(x, y) → ∃z ∀u (u ≠ z → P(z, u)))"

# %%
# **Forma prenexa.** Se eliminan las implicaciones y se sacan los cuantificadores.
# El ∀y del antecedente pasa a ser ∃y (la implicación cambia el cuantificador):

to_Px(F)

# %%
# **Forma de Skolem.** Cada ∃ se sustituye por un término nuevo que depende de los
# ∀ que tiene delante: y y z están tras ∀x, así que pasan a ser sk1(x) y sk2(x).
# El resultado solo tiene cuantificadores universales:

to_Sk(F)

# %%
# **Forma clausal.** Se quitan los ∀ (las variables libres se leen como
# universales) y se pasa la matriz a FNC. Aquí queda una sola cláusula, la misma
# que en el libro (con f₁ y f₂ en lugar de sk1 y sk2):

to_CF(F)

# %%
# La forma clausal no es equivalente a F (usa símbolos nuevos), pero sí
# **equisatisfacible**: F tiene un modelo si y solo si lo tienen sus cláusulas.
# Basta para la resolución, que estudia la insatisfacibilidad.

# %%
# ## Ejercicio 2 · Formas prenexa y de Skolem a mano
#
# Para cada fórmula, calcula **a mano** una forma prenexa y una forma de Skolem
# (con las funciones de Skolem de menor aridad que puedas), y compara con
# `prenex_forms_sorted` y `to_Sk`:
#
# 1. ∀x P(x) → ∃y Q(y)
# 2. ∀x ∃y R(x, y) ∧ ∃z ∀w T(w, z)
# 3. ¬∃x (P(x) ∧ ∀y (Q(y) → R(x, y)))
# 4. ∀x (∃y R(x, y) → ∃z T(x, z))
#
# En la 2, ¿qué forma prenexa elegirías y por qué? ¿Qué pasaría con la
# satisfacibilidad si eligieras otra?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Universo y extensión de Herbrand
#
# Sea Σ = {P(x), ¬Q(f(x)), P(f(x)) → Q(x)} (fórmulas abiertas: sus variables se
# leen como universales), el ejemplo del libro.
#
# 1. Calcula con `H_Un(Σ; max_depth = d)` el universo de Herbrand hasta la
#    profundidad d = 0, 1, 2, 3. ¿Cuántos términos tiene cada uno? ¿Y si en lugar
#    de f hubiera una función g de dos argumentos?
# 2. Muestra la extensión de Herbrand de profundidad 1 (`show_H_ex(H_Ex(Σ;
#    max_depth = 1))`). ¿Es ya contradictoria? Compruébalo con `RES_SAT` sobre sus
#    instancias (`H_Ex(…).ground_formulas`).
# 3. Busca **a mano** tres instancias de Σ que se contradigan y compruébalo.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · El procedimiento de Gilmore
#
# Gilmore construye la extensión de Herbrand por profundidades (0, 1, 2…) y decide
# cada esqueleto proposicional con DPLL; se para en cuanto uno es insatisfacible.
#
# Para cada conjunto, **predice** a qué profundidad encontrará la contradicción y
# compruébalo con `gilmore(Γ; max_depth = 5)` (campos `result` y `depth`):
#
# 1. G₁ = {∀x (P(x) → P(f(f(x)))), P(a), ¬P(f(f(f(f(a)))))}
# 2. G₂ = {∀x (P(x) → P(f(x))), P(a), ¬P(f(f(f(a))))}
# 3. G₃ = {∀x (P(x) → Q(f(x))), ∀x (Q(x) → ¬P(f(x))), P(a), ∀x (P(x) → P(f(f(x))))}
#
# ¿Por qué en G₂ basta la profundidad 2, si ¬P(f(f(f(a)))) tiene profundidad 3?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Compacidad: el subconjunto finito contradictorio
#
# La extensión de Herbrand puede ser infinita, pero si es contradictoria, lo es
# alguna parte **finita** (compacidad). La de G₁ hasta la profundidad 4 tiene 7
# instancias (`H_Ex(G₁; max_depth = 4).ground_formulas`).
#
# 1. Programa `minimo(fs)`: recorre las instancias y quita cada una si las demás
#    siguen siendo contradictorias (`RES_SAT(resto) == false`). El resultado es un
#    subconjunto contradictorio **mínimo** (si se quita cualquiera, deja de serlo).
# 2. Aplícalo a las instancias de G₁. ¿Cuántas quedan? Explica la cadena que forman.
# 3. ¿Es único el subconjunto mínimo? ¿Depende del orden en que se recorren?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · La forma de Skolem no es equivalente
#
# 1. Comprueba con `TS_VALID` que ∃x P(x) y su forma de Skolem P(sk1) no son
#    equivalentes, aunque sí equisatisfacibles (`TS_SAT` de las dos). ¿Por qué no
#    son equivalentes, si «existe un x con P» y «sk1 cumple P» parecen decir lo
#    mismo?
# 2. Sea S = ∀x ∃y H(x, y) y S′ = to_Sk(S). Comprueba que S′ → S es válida. Para
#    ver que S → S′ no lo es, construye a mano un **contramodelo**: una
#    `LStructure` con universo {1, 2}, una relación H y una interpretación de la
#    función de Skolem `sk1` (un diccionario `(x,) => valor`) en la que S sea
#    verdadera y S′ falsa. Compruébalo con `eval_formula`.

# %%
# Escribe aquí tu solución
