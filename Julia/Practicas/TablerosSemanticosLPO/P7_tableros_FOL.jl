# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P7_tableros_FOL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 7 · Lógica de primer orden: tableros semánticos
#
# **Objetivos.** Leer tableros de primer orden (reglas γ y δ); decidir la validez
# de las leyes de los cuantificadores y leer contramodelos; entender por qué la
# regla δ introduce una constante nueva; usar la igualdad en los tableros; y
# aplicar todo a razonamientos y a la búsqueda de modelos pequeños.
#
# **Antes de empezar.** Repasa la sección 5 del tutorial
# `tutoriales/2_logica_primer_orden.jl` (demostración automática: resolución y
# tableros); en el libro de la asignatura, el capítulo «Tableros Semánticos LPO».
#
# **Cómo trabajar.** El ejercicio 1 está resuelto: léelo y ejecútalo. En los
# demás, escribe tu solución en la celda vacía que hay tras cada enunciado. Los
# ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de la librería

include(joinpath(@__DIR__, "..", "..", "Librerias", "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
using .FirstOrderLogic
x, y, z = vars(:x, :y, :z)
a, b = constants(:a, :b)
f = function_("f", 1)
P, Q = predicates(:P => 1, :Q => 1)
R = predicate("R", 2)

# %%
# ## Ejercicio 1 · Leer un tablero de primer orden (resuelto)
#
# Comprobamos que Γ = {∀x (P(x) → Q(x)), ∃x P(x), ∀x ¬Q(x)} es insatisfacible.
# `print_TS_FOL` numera cada fórmula y dice entre corchetes de dónde sale y con qué
# regla: `[2, δ c1]` es la regla δ aplicada a la fórmula 2 con la constante nueva
# c1; `[1, γ c1]`, la regla γ aplicada a la fórmula 1 con el término c1.

Γ = [∀(x, P(x) → Q(x)), ∃(x, P(x)), ∀(x, !Q(x))]
t = TS_FOL(Γ)
print_TS_FOL(t)

# %%
# El tablero aplica primero la δ (∃x P(x) da P(c1), con c1 nueva) y después
# instancia la fórmula universal 1 con ese término (γ c1). La implicación ramifica:
# la rama de ¬P(c1) se cierra con P(c1), y la de Q(c1) se cierra al instanciar la
# fórmula 3 también con c1. Todas las ramas se cierran: Γ es insatisfacible.

tableau_status(t)

# %%
# Si una rama queda abierta y **saturada** (no se puede aplicar ninguna regla
# nueva), describe un modelo. Con Δ = {∀x (P(x) ∨ Q(x)), ∃x ¬P(x)}:

Δ = [∀(x, P(x) | Q(x)), ∃(x, !P(x))]
t2 = TS_FOL(Δ)
print_TS_FOL(t2)

# %%
# La rama 1.2 queda abierta con ¬P(c1) y Q(c1). `one_model` construye el modelo de
# Herbrand de esa rama (universo {c1}, Q verdadero en c1, P falso) y `is_model_of`
# comprueba que lo es:

M = one_model(t2)
show_LS(M)
is_model_of(M, Δ)

# %%
# ## Ejercicio 2 · Las leyes de los cuantificadores
#
# Decide con `TS_VALID` cuáles de estas fórmulas son válidas. Para las que no lo
# sean, busca un contramodelo: un modelo de su negación (`TS_FOL([¬F];
# finite_models = true)` y `one_model`), y comprueba con `eval_formula` que la
# fórmula es falsa en él.
#
# 1. ∀x (P(x) ∧ Q(x)) ↔ (∀x P(x) ∧ ∀x Q(x))
# 2. ∀x (P(x) ∨ Q(x)) → (∀x P(x) ∨ ∀x Q(x))
# 3. (∀x P(x) ∨ ∀x Q(x)) → ∀x (P(x) ∨ Q(x))
# 4. ∃x (P(x) ∧ Q(x)) → (∃x P(x) ∧ ∃x Q(x))
# 5. (∃x P(x) ∧ ∃x Q(x)) → ∃x (P(x) ∧ Q(x))
# 6. ¬∀x P(x) ↔ ∃x ¬P(x)
# 7. ∃y ∀x R(x, y) → ∀x ∃y R(x, y)
# 8. ∀x ∃y R(x, y) → ∃y ∀x R(x, y)
#
# ¿Qué responde `TS_VALID` en la 8 y por qué? Describe con palabras cada
# contramodelo.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · ¿Por qué la regla δ usa una constante nueva?
#
# 1. E = {∃x P(x), ∃x ¬P(x)} es satisfacible: ¿por qué? ¿Qué pasaría si la regla δ
#    usara la **misma** constante para las dos fórmulas existenciales?
# 2. Construye su tablero con `finite_models = true` y míralo con `print_TS_FOL`.
#    ¿Qué hace esta versión de la regla δ con la segunda fórmula? ¿Por qué sigue
#    siendo correcta, aunque reutilice términos?
# 3. Explica en qué se diferencian la regla γ y la δ: ¿por qué γ puede (y debe)
#    usar cualquier término y δ no?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · La igualdad en los tableros
#
# Con igualdad, una rama se cierra también si contiene literales que se
# contradicen **sustituyendo iguales** (cierre por congruencia), y los modelos de
# las ramas abiertas identifican los términos iguales. En Julia, la igualdad entre
# términos se escribe `≐` (`a ≐ b`), y la desigualdad, `!(a ≐ b)`.
#
# 1. Decide si es satisfacible {a = b, P(a), ¬P(b)}.
# 2. Comprueba que {∀x f(f(x)) = x, a = f(b)} ⊨ b = f(a) y cuenta los nodos del
#    tablero de las premisas con la conclusión negada (programa `nodos(t)`, que
#    recorra el árbol por `t.children`).
# 3. ¿Qué pasaría sin la igualdad incorporada? Escribe lo mismo con un predicado
#    ordinario `Igual` en lugar de =. Decide la consecuencia primero sin más
#    premisas y después añadiendo los axiomas que hacen de Igual una igualdad para
#    este lenguaje: reflexiva, simétrica, transitiva y ∀x ∀y (Igual(x, y) →
#    Igual(f(x), f(y))). ¿Qué responde `TS_LC` con los límites por defecto? ¿Y con
#    `max_depth = 1000`? ¿Cuántos nodos tiene ahora el tablero?
# 4. Halla un modelo de {∀x (x = a ∨ x = b), P(a), ¬P(b), ∃x Q(x)}. ¿Cuántos
#    elementos tiene? ¿Qué ha pasado con la constante que introduce la regla δ?
# 5. ¿Es satisfacible {∀x (x = a ∨ x = b), a ≠ b, ∃x (x ≠ a ∧ x ≠ b)}? ¿Qué dice?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Razonamientos en lenguaje natural
#
# Formaliza cada razonamiento (usa los predicados `Estudiante`, `Estudia`,
# `Aprueba`, `Profesor`, de aridad 1, y `Conoce`, de aridad 2, y la constante
# `ana`) y decide con `TS_LC` si es válido. Si no lo es, da un contramodelo y
# compruébalo con `is_model_of` (las premisas) y `eval_formula` (la conclusión).
#
# 1. Todo estudiante que aprueba estudia. Ana es estudiante y no estudia. Por
#    tanto, Ana no aprueba.
# 2. Todo el que estudia aprueba. Algún estudiante no aprueba. Por tanto, algún
#    estudiante no estudia.
# 3. Todo el que estudia aprueba. Algún estudiante aprueba. Por tanto, algún
#    estudiante estudia.
# 4. Ningún profesor es estudiante. Algún estudiante conoce a un profesor. Por
#    tanto, alguien conoce a alguien que no es estudiante.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 ★ · Modelos pequeños con la δ con reutilización
#
# Con `finite_models = true` el tablero se para en la primera rama abierta, y como
# la regla δ prueba antes los términos que ya existen, tiende a encontrar modelos
# con pocos elementos.
#
# Para cada conjunto, razona primero cuál es el **menor** tamaño de un modelo y
# compáralo con el número de elementos del modelo que encuentra el tablero
# (`length(M.universe)`):
#
# - S₁ = {∀x ∃y R(x, y), ∀x ¬R(x, x)}
# - S₂ = S₁ ∪ {∀x ∀y (R(x, y) → ¬R(y, x))}
# - S₃ = {∃x (P(x) ∧ ¬Q(x)), ∃x (Q(x) ∧ ¬P(x)), ∃x (P(x) ∧ Q(x))}
# - S₄ = {∃x P(x), ∃x Q(x), ∀x (P(x) → ¬Q(x))}
# - S₅ = {∃x P(x), ∀x (P(x) → ∃y (R(x, y) ∧ ¬P(y))), ∀x (¬P(x) → ∃y (R(x, y) ∧ P(y)))}
#
# Describe el modelo que encuentra para S₂ y para S₅.

# %%
# Escribe aquí tu solución
