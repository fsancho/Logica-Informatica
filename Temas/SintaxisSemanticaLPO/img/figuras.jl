# Figuras propias del capítulo «Sintaxis y Semántica de la Lógica de Primer Orden». Desde la raíz del libro:
#     julia --project=. Temas/SintaxisSemanticaLPO/img/figuras.jl
include(joinpath(@__DIR__, "..", "..", "..", "herramientas", "libro", "diagramas.jl"))

# ── t1img4.png: árbol de formación de ∀x (R(x) → (L(x, César) ∨ O(x, César)))
f(x, y, t) = nodo(x, y, t; caja = false, tam = 13, fuente = "Computer Modern")
nodos = Dict(
    :r  => f(50, 90, "∀x (R(x) → (L(x, César) ∨ O(x, César)))"),
    :i  => f(50, 64, "R(x) → (L(x, César) ∨ O(x, César))"),
    :rx => f(24, 38, "R(x)"),
    :o  => f(66, 38, "L(x, César) ∨ O(x, César)"),
    :l1 => f(48, 12, "L(x, César)"),
    :l2 => f(84, 12, "O(x, César)"),
)
aristas = [arista(:r, :i; flecha = false), arista(:i, :rx; flecha = false), arista(:i, :o; flecha = false),
           arista(:o, :l1; flecha = false), arista(:o, :l2; flecha = false)]
diagrama(nodos, aristas; xlims = (0, 100), ylims = (2, 100), tamaño = (620, 420), margen = 10,
         archivo = joinpath(@__DIR__, "t1img4.png"))
println("t1img4.png")

# ── representacion.png: mapa conceptual de la representación con predicados (rehace el de CmapTools, sin erratas)
const AZUL = RGB(0.90, 0.95, 1.0)
c(x, y, t) = nodo(x, y, t; relleno = AZUL, tam = 10)
nodos = Dict(
    :prop => c(30, 95, "PROPOSICIONES"),
    :pred => c(30, 78, "PREDICADOS"),
    :lpo  => c(12, 61, "LÓGICA DE PRIMER ORDEN"),
    :lpr  => c(50, 61, "LÓGICA DE PREDICADOS"),
    :rel  => c(18, 40, "RELACIONES Y\nPREDICADOS"),
    :form => c(50, 40, "FÓRMULAS DE\nPREDICADOS"),
    :int  => c(84, 40, "INTERPRETACIÓN DE\nPREDICADOS"),
    :fun  => c(50, 8, "FUNCIONES Y TÉRMINOS"),
)
aristas = [arista(:prop, :pred; etiqueta = "contienen", flecha = false),
           arista(:pred, :lpo; etiqueta = "cumple", flecha = false), arista(:pred, :lpr; etiqueta = "cumple", flecha = false),
           arista(:lpr, :rel; etiqueta = "contiene", flecha = false), arista(:lpr, :form; etiqueta = "elabora", flecha = false),
           arista(:lpr, :int; etiqueta = "desarrolla", flecha = false),
           arista(:rel, :fun; etiqueta = "que forman", flecha = false), arista(:form, :fun; etiqueta = "que forman", flecha = false),
           arista(:int, :fun; etiqueta = "que forman", flecha = false)]
diagrama(nodos, aristas; xlims = (-6, 104), ylims = (0, 102), tamaño = (640, 500), margen = 11,
         archivo = joinpath(@__DIR__, "representacion.png"))
println("representacion.png")
