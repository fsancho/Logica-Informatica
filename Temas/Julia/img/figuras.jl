# Figuras propias del capítulo «Lógica en Julia». Desde la raíz del libro:
#     julia --project=. Temas/Julia/img/figuras.jl
include(joinpath(@__DIR__, "..", "..", "..", "herramientas", "libro", "diagramas.jl"))

# ── tipos.png: una parte del árbol de tipos de Julia (abstractos con borde discontinuo; concretos, continuo).
#    Cada arista se COMPRUEBA en Julia (hijo <: padre), para que el dibujo no diga nada falso.
const AZUL = RGB(0.72, 0.84, 0.93)
abst(x, y, t) = nodo(x, y, t; relleno = AZUL, trazo = :dash, tam = 10)
conc(x, y, t) = nodo(x, y, t; relleno = AZUL, tam = 10)
nodos = Dict(
    "Any" => abst(50, 96, "Any"),
    "Number" => abst(16, 80, "Number"), "AbstractString" => abst(50, 80, "AbstractString"),
    "AbstractArray" => abst(84, 80, "AbstractArray{T, N}"),
    "Real" => abst(7, 64, "Real"), "Complex" => conc(23, 64, "Complex{T}"),
    "String" => conc(42, 64, "String"), "SubString" => conc(58, 64, "SubString{T}"),
    "DenseArray" => abst(76, 64, "DenseArray{T, N}"), "Diagonal" => conc(94, 64, "Diagonal{T, V}"),
    "Integer" => abst(7, 44, "Integer"), "AbstractFloat" => abst(40, 44, "AbstractFloat"),
    "Array" => conc(73, 44, "Array{T, N}"), "BitArray" => conc(91, 44, "BitArray{N}"),
    "Signed" => abst(7, 26, "Signed"), "Unsigned" => abst(30, 26, "Unsigned"),
    "Float32" => conc(46, 26, "Float32"), "Float64" => conc(60, 26, "Float64"),
    "Int64" => conc(4, 8, "Int64"), "Int32" => conc(16, 8, "Int32"),
    "UInt64" => conc(30, 8, "UInt64"), "UInt32" => conc(42, 8, "UInt32"),
    "leyenda_a" => abst(80, 18, "tipo abstracto"), "leyenda_c" => conc(80, 8, "tipo concreto"),
)
padres = ["Number" => "Any", "AbstractString" => "Any", "AbstractArray" => "Any",
          "Real" => "Number", "Complex" => "Number", "String" => "AbstractString", "SubString" => "AbstractString",
          "DenseArray" => "AbstractArray", "Diagonal" => "AbstractArray",
          "Integer" => "Real", "AbstractFloat" => "Real", "Array" => "DenseArray", "BitArray" => "AbstractArray",
          "Signed" => "Integer", "Unsigned" => "Integer", "Float32" => "AbstractFloat", "Float64" => "AbstractFloat",
          "Int64" => "Signed", "Int32" => "Signed", "UInt64" => "Unsigned", "UInt32" => "Unsigned"]
using LinearAlgebra: Diagonal
for (h, p) in padres                         # (comprobado: cada hijo es subtipo de su padre)
    T, S = eval(Symbol(h)), eval(Symbol(p))
    T <: S || error("$h no es subtipo de $p")
    isabstracttype(T) == (nodos[h].trazo == :dash) || (T isa UnionAll && !isabstracttype(T)) || error("$h: abstracto/concreto mal marcado")
end
diagrama(nodos, [arista(p, h) for (h, p) in padres]; xlims = (-4, 104), ylims = (2, 101), tamaño = (900, 700),
         archivo = joinpath(@__DIR__, "tipos.png"))
println("tipos.png")
