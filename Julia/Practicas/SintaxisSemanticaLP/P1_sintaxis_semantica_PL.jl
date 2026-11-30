# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────
# CÓMO USARLO EN VS CODE
#   Abre la carpeta del libro (o la del paquete de prácticas) en VS Code, con la extensión de Julia instalada.
#   Cada celda empieza con una línea «# %%». Mayús+Intro ejecuta la celda en la que está el cursor y pasa a la
#   siguiente; Ctrl+Intro ejecuta solo la línea (o la selección). Empieza por la primera celda: carga la librería.
#
#   Escribe tu solución en la celda «Escribe aquí tu solución» que hay tras cada enunciado (añade más celdas, con
#   «# %%», si las necesitas). Guarda tu trabajo con otro nombre, o en tu carpeta mis_practicas: este fichero se
#   sustituye cuando sale una versión nueva del paquete.
#   (Esta práctica es una copia de la de JuLIus, practicas/P1_sintaxis_semantica_PL.jl; se mantiene allí.)
# ──────────────────────────────────────────────────────────────────────────────────────────────────────────────

# # Práctica 1 · Lógica proposicional: sintaxis y semántica
#
# **Objetivos.** Escribir fórmulas y entender su estructura; programar funciones
# recursivas sobre ellas; usar tablas de verdad, modelos, equivalencia y
# consecuencia lógica para resolver problemas.
#
# **Antes de empezar.** Repasa las secciones 1 y 2 del tutorial
# `tutoriales/1_logica_proposicional.jl`; en el libro de la asignatura, el capítulo
# «Sintaxis y Semántica LP». Aquí no se repite la explicación de la librería: cada
# ejercicio indica las funciones que conviene usar.
#
# **Cómo trabajar.** Escribe tu solución en la celda vacía que hay tras cada
# enunciado. Si una pregunta pide una explicación, escríbela como comentario.
# Los ejercicios marcados con ★ son de ampliación.

# %%
# ## Carga de la librería

include(joinpath(@__DIR__, "..", "..", "Librerias", "PropositionalLogic", "src", "PropositionalLogic.jl"))
using .PropositionalLogic
p, q, r, s = vars(:p, :q, :r, :s)

# %%
# ## Ejercicio 1 · Precedencia y árboles de formación
#
# Sin ejecutar nada, escribe con **todos los paréntesis** cómo crees que lee la
# librería cada una de estas fórmulas. Después compruébalo con `formation_tree`
# y con `EQUIV` contra tu versión con paréntesis.
#
# 1. `p | q & r`
# 2. `!p & q`
# 3. `p → q → r`
# 4. `p & q ↔ r | s`
# 5. `!(p → q) | r → s`
#
# Para terminar, prueba a evaluar `p > q > r` y explica qué ocurre (pista: en
# Julia, `a > b > c` significa `a > b && b > c`).

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 2 · De la definición recursiva al código
#
# Las fórmulas son árboles cuyos nodos tienen estos tipos: `Var_PL` (campo
# `name`), `Neg_PL` (campo `operand`), los binarios `And_PL`, `Or_PL`, `Imp_PL`,
# `Iff_PL` (todos subtipos de `BinaryPL`, con campos `left` y `right`) y las
# constantes `⊤` y `⊥` (tipos `Top_PL` y `Bottom_PL`).
#
# Con el despacho múltiple de Julia, una definición recursiva se escribe casi
# igual que en matemáticas. Por ejemplo:
#
#     num_conectivas(f::Var_PL)   = 0
#     num_conectivas(f::Neg_PL)   = 1 + num_conectivas(f.operand)
#     num_conectivas(f::BinaryPL) = 1 + num_conectivas(f.left) + num_conectivas(f.right)
#
# Programa de la misma forma:
#
# 1. `num_conectivas(f)` (completa la definición con `⊤` y `⊥`);
# 2. `profundidad(f)`: altura del árbol de formación (una variable tiene profundidad 0);
# 3. `variables(f)`: conjunto de variables de `f` (compáralo con `vars_of`);
# 4. `mi_evaluar(f, v)`: valor de `f` en la valoración `v` (un diccionario
#    variable ⇒ `Bool`). Comprueba que coincide con `evaluate` en todas las
#    valoraciones de varias fórmulas (`all_valuations_for(f)` las da todas).

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 3 · Contar modelos
#
# Para n = 1, …, 6 y variables x₁, …, xₙ, cuenta los modelos (sobre esas n
# variables) de cada familia de fórmulas, **conjetura una fórmula** para el
# número de modelos en función de n y razona por qué es correcta:
#
# 1. x₁ ∨ x₂ ∨ … ∨ xₙ
# 2. «exactamente una es verdadera» (escribe tu propia función `Ex1`)
# 3. x₁ ⊕ x₂ ⊕ … ⊕ xₙ, donde ⊕ es el *o exclusivo*: a ⊕ b = ¬(a ↔ b)
# 4. (x₁ → x₂) ∧ (x₂ → x₃) ∧ … ∧ (xₙ₋₁ → xₙ)
#
# Pista: `models(F; over = xs)` cuenta sobre las variables `xs` aunque alguna no
# aparezca en `F`, y `foldl(op, lista)` combina una lista con una operación.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 4 · ¿Leyes lógicas o errores frecuentes?
#
# Algunas de estas «equivalencias» son ciertas y otras son errores frecuentes.
# Decide cuáles son ciertas y, para las falsas, da una valoración en la que las
# dos fórmulas tengan distinto valor (pista: los modelos de ¬(F ↔ G)).
#
# 1. p → q ≡ ¬q → ¬p
# 2. p → q ≡ q → p
# 3. p → (q → r) ≡ (p ∧ q) → r
# 4. (p → q) → r ≡ p → (q → r)
# 5. ¬(p ↔ q) ≡ ¬p ↔ q
# 6. p ∨ (q ∧ r) ≡ (p ∨ q) ∧ (p ∨ r)
# 7. (p → r) ∧ (q → r) ≡ (p ∨ q) → r
# 8. (p ∧ q) → r ≡ (p → r) ∧ (q → r)
# 9. p ↔ (q ↔ r) ≡ (p ↔ q) ↔ r
# 10. (p → q) ∨ (q → p) ≡ ⊤

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 5 · Basta con una conectiva
#
# La conectiva NAND se define como p ↑ q = ¬(p ∧ q). Define `nand(a, b)` y
# escribe fórmulas que usen **solo** `nand` y sean equivalentes a ¬p, p ∧ q,
# p ∨ q y p → q. Compruébalo con `EQUIV`.
#
# ★ Explica por qué, en cambio, {∧, ∨} no basta para expresar ¬p. (Pista: ¿qué
# valor toma una fórmula construida solo con ∧ y ∨ cuando todas sus variables
# son verdaderas?) Compruébalo con varias fórmulas.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 6 · Caballeros y escuderos
#
# En una isla viven **caballeros**, que siempre dicen la verdad, y **escuderos**,
# que siempre mienten. Si a = «A es caballero» y A afirma S, entonces se cumple
# a ↔ S. Resuelve cada caso encontrando los modelos (y di si la solución es única):
#
# 1. A dice: «Los dos somos escuderos».
# 2. A dice: «Al menos uno de nosotros dos es escudero».
# 3. A dice: «Si yo soy caballero, B también lo es».
# 4. A dice: «B es escudero». B dice: «A y C son del mismo tipo». C dice: «A es caballero».
# 5. A dice: «Soy escudero». ¿Qué ocurre? ¿Puede alguien de la isla decir eso?
#
# ★ Inventa un enigma con tres personajes que tenga exactamente una solución y
# compruébalo.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 7 · Un argumento y sus premisas
#
# «Si continúa la investigación, surgirán nuevas evidencias. Si surgen nuevas
# evidencias, varios dirigentes se verán implicados. Si varios dirigentes están
# implicados, los periódicos dejarán de hablar del caso. Si la continuación de la
# investigación implica que los periódicos dejen de hablar del caso, entonces el
# surgimiento de nuevas evidencias implica que la investigación continúa. La
# investigación no continúa. Por tanto, no surgirán nuevas evidencias.»
#
# 1. Formaliza el argumento y comprueba si es correcto con `LC_Def`.
# 2. ¿Sobra alguna premisa? Encuentra todos los subconjuntos **mínimos** de
#    premisas de los que se sigue la conclusión.
# 3. Si quitas la premisa «La investigación no continúa», ¿qué contraejemplo
#    muestra que el argumento deja de ser correcto?

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 8 · Verificar un circuito
#
# Un **sumador completo** suma tres bits a, b y e (el acarreo de entrada) y
# produce el bit de suma y el acarreo de salida:
#
#     suma    = a ⊕ b ⊕ e
#     acarreo = (a ∧ b) ∨ (e ∧ (a ⊕ b))
#
# 1. Un fabricante propone calcular el acarreo como «mayoría»:
#    (a ∧ b) ∨ (a ∧ e) ∨ (b ∧ e). ¿Es correcto?
# 2. Otro propone (a ∧ b) ∨ (e ∧ ¬(a ∧ b)). Encuentra una entrada en la que falla.
# 3. ★ Encadena dos sumadores completos para sumar números de dos bits
#    (a₁a₀ + b₁b₀) y comprueba, recorriendo las 16 entradas, que el resultado de
#    tres bits coincide con la suma de los dos números en Julia.

# %%
# Escribe aquí tu solución

# %%
# ## Ejercicio 9 ★ · Premisas contradictorias
#
# 1. Comprueba que de {p, ¬p} se deduce cualquier fórmula, por ejemplo q y ¬q.
#    Explica por qué con la definición de consecuencia lógica.
# 2. Demuestra (y compruébalo con ejemplos) que Γ ⊨ φ y Γ ⊨ ¬φ a la vez si y
#    solo si Γ es insatisfacible.

# %%
# Escribe aquí tu solución
