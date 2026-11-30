# Figuras propias del capítulo «Tableros Semánticos» (LP). Desde la raíz del libro:
#     julia --project=. Temas/TablerosSemanticosLP/img/figuras.jl
include(joinpath(@__DIR__, "..", "..", "..", "herramientas", "libro", "diagramas.jl"))

# ── TS.png: un tablero pequeño, de {(p ∨ q) ∧ ¬r, p → r}: una regla α, dos β, tres ramas cerradas y una abierta
#    (sustituye a una ilustración de origen desconocido)
f(x, y, t; kw...) = nodo(x, y, t; caja = false, tam = 14, fuente = "Computer Modern", kw...)
const ROJO, VERDE = RGB(0.8, 0.1, 0.1), RGB(0.1, 0.55, 0.2)
nodos = Dict(
    :u  => f(50, 92, "(p ∨ q) ∧ ¬r,  p → r"),
    :a  => f(50, 74, "p ∨ q,  ¬r,  p → r"),
    :p  => f(26, 56, "p"),       :q  => f(74, 56, "q"),
    :p1 => f(13, 36, "¬p"),      :p2 => f(39, 36, "r"),
    :q1 => f(61, 36, "¬p"),      :q2 => f(87, 36, "r"),
    :x1 => f(13, 20, "✗"; color = ROJO, tam = 20, fuente = "sans-serif"), :x2 => f(39, 20, "✗"; color = ROJO, tam = 20, fuente = "sans-serif"),
    :o  => f(61, 20, "○"; color = VERDE, tam = 20, fuente = "sans-serif"), :x3 => f(87, 20, "✗"; color = ROJO, tam = 20, fuente = "sans-serif"),
)
aristas = [arista(:u, :a; flecha = false), arista(:a, :p; flecha = false), arista(:a, :q; flecha = false),
           arista(:p, :p1; flecha = false), arista(:p, :p2; flecha = false),
           arista(:q, :q1; flecha = false), arista(:q, :q2; flecha = false)]
diagrama(nodos, aristas; xlims = (0, 100), ylims = (12, 100), tamaño = (460, 420), margen = 8,
         archivo = joinpath(@__DIR__, "TS.png"))
println("TS.png")
