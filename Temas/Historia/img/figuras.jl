# Figuras propias del capítulo «Historia de la Lógica». Desde la raíz del libro:
#     julia --project=. Temas/Historia/img/figuras.jl
include(joinpath(@__DIR__, "..", "..", "..", "herramientas", "libro", "diagramas.jl"))

# ── sistema-experto.png: arquitectura habitual de un sistema experto (sustituye a un recorte de una figura ajena)
const CREMA, GRIS = RGB(1.0, 0.97, 0.88), RGB(0.93, 0.93, 0.93)
c(x, y, t; kw...) = nodo(x, y, t; relleno = CREMA, tam = 10, kw...)
nodos = Dict(
    :usu  => nodo(8, 50, "Usuario"; caja = false, tam = 11),
    :int  => c(28, 50, "Interfaz\nde usuario"),
    :exp  => c(58, 80, "Sistema de\nexplicación"),
    :mot  => c(58, 50, "Motor de\ninferencia"),
    :edi  => c(58, 20, "Editor de la base\nde conocimiento"),
    :bc   => c(90, 62, "Base de\nconocimiento"; relleno = GRIS),
    :hech => c(90, 36, "Hechos\ndel caso"; relleno = GRIS),
    :shell => nodo(58, 97, "Entorno del sistema experto (shell)"; caja = false, tam = 9),
)
aristas = [arista(:usu, :int), arista(:int, :usu), arista(:int, :exp), arista(:int, :mot), arista(:int, :edi),
           arista(:mot, :bc), arista(:mot, :hech), arista(:edi, :bc), arista(:exp, :mot; estilo = :dash)]
p = diagrama(nodos, aristas; xlims = (0, 102), ylims = (8, 101), tamaño = (560, 400))
plot!(p, Shape([44, 72, 72, 44], [11, 11, 93, 93]); fillcolor = nothing, fillalpha = 0, linecolor = :gray, linestyle = :dash)
savefig(p, joinpath(@__DIR__, "sistema-experto.png"))
println("sistema-experto.png")

# ── prolog.png: un programa lógico pequeño y su consulta (sustituye a un logotipo de origen desconocido).
# Letra de paso fijo y texto alineado a la izquierda: las cajas se dibujan a mano.
function caja_codigo!(p, x0, y0, ancho, lineas; relleno = CREMA, alto_linea = 7)
    y1 = y0 - alto_linea * length(lineas) - 4
    plot!(p, Shape([x0, x0 + ancho, x0 + ancho, x0], [y1, y1, y0, y0]); fillcolor = relleno, linecolor = :black)
    for (k, l) in enumerate(lineas)
        annotate!(p, x0 + 2, y0 - 2 - alto_linea * (k - 0.5), text(l, 10, :left, "Courier"))
    end
    return y1
end
p = plot(; xlims = (0, 100), ylims = (14, 72), size = (640, 245), axis = false, grid = false, legend = false,
         ticks = false)
annotate!(p, 24, 68, text("Programa: hechos y reglas", 10, :center, "sans-serif"))
caja_codigo!(p, 1, 63, 47, ["padre(abraham, isaac).", "padre(isaac, jacob).", "", "abuelo(X, Z) :-",
                            "    padre(X, Y),", "    padre(Y, Z)."])
annotate!(p, 76, 68, text("Consulta", 10, :center, "sans-serif"))
y = caja_codigo!(p, 52, 63, 47, ["?- abuelo(abraham, Q)."]; relleno = GRIS)
plot!(p, [76, 76], [y - 1, 33]; arrow = arrow(:closed, :head, 0.6, 0.6), color = :black)
annotate!(p, 77.5, (y + 33) / 2, text("resolución", 8, :left, "sans-serif"))
caja_codigo!(p, 52, 32, 47, ["Q = jacob."]; relleno = GRIS)
savefig(p, joinpath(@__DIR__, "prolog.png"))
println("prolog.png")
