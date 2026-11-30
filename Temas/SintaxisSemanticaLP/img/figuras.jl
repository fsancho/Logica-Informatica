# Figuras propias del capítulo «Sintaxis y Semántica» (LP). Desde la raíz del libro:
#     julia --project=. Temas/SintaxisSemanticaLP/img/figuras.jl
include(joinpath(@__DIR__, "..", "..", "..", "herramientas", "libro", "diagramas.jl"))

# ── logica-proposicional.png: mapa conceptual de la lógica proposicional (rehace el de CmapTools que había)
const VERDE = RGB(0.82, 0.95, 0.66)
c(x, y, t; kw...) = nodo(x, y, t; relleno = VERDE, kw...)
nodos = Dict(
    :lp   => c(46, 76, "LÓGICA PROPOSICIONAL"; tam = 14),
    :sint => c(12, 62, "Sintaxis"; tam = 10),
    :sem  => c(42, 62, "Semántica"; tam = 10),
    :inf  => c(100, 62, "Inferencia"; tam = 10),
    :deri => c(100, 77, "derivar nuevas sentencias
a partir de las ya existentes"),
    :estr => c(-1, 50, "estructura de
las sentencias"),
    :atom => c(7, 32, "Atómicas"),
    :comp => c(29, 32, "Complejas"),
    :simb => c(5, 17, "símbolos
proposicionales"),
    :con  => c(30, 17, "conectivas lógicas"),
    :prin => c(30, 2, "Negación · Conjunción · Disyunción
Implicación · Bicondicional"),
    :regl => c(48, 44, "definir las reglas que dan
el valor de verdad de una sentencia"),
    :rec  => c(48, 26, "proceso recursivo"),
    :equi => c(78, 40, "Equivalencia"),
    :val  => c(100, 40, "Validez"),
    :sat  => c(119, 40, "Satisfactibilidad"),
    :mism => c(76, 20, "mismos valores
de verdad"),
    :verd => c(100, 20, "verdadera"),
    :mod  => c(100, 2, "modelos"; tam = 10),
)
aristas = [
    arista(:lp, :sint; etiqueta = "elementos"), arista(:lp, :sem; etiqueta = "elementos"),
    arista(:lp, :inf; etiqueta = "utiliza", pos = 0.6),
    arista(:inf, :deri; etiqueta = "consiste en"),
    arista(:sint, :estr; etiqueta = "especifica"),
    arista(:sint, :atom; etiqueta = "tipos de\nsentencias", pos = 0.45), arista(:sint, :comp),
    arista(:atom, :simb; etiqueta = "contienen"),
    arista(:comp, :con; etiqueta = "se construyen\nmediante"),
    arista(:con, :prin; etiqueta = "las principales"),
    arista(:sem, :regl; etiqueta = "permite"), arista(:regl, :rec; etiqueta = "mediante"),
    arista(:inf, :equi; etiqueta = "tiene", pos = 0.4), arista(:inf, :val), arista(:inf, :sat),
    arista(:equi, :mism), arista(:mism, :mod; etiqueta = "en los mismos", pos = 0.45),
    arista(:val, :verd; etiqueta = "cuando es"), arista(:verd, :mod; etiqueta = "en todos los"),
    arista(:sat, :mod; etiqueta = "verdadera en\nalgunos", pos = 0.35),
]
diagrama(nodos, aristas; xlims = (-13, 133), ylims = (-3, 82), tamaño = (1150, 680),
         archivo = joinpath(@__DIR__, "logica-proposicional.png"))
println("logica-proposicional.png")
