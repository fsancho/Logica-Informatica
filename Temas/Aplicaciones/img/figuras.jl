# Figuras propias del capítulo «Aplicaciones». Desde la raíz del libro:
#     julia --project=. Temas/Aplicaciones/img/figuras.jl
using Plots
gr()

# ── 8reinas.png: una solución del problema de las 8 reinas (la primera que encuentra una búsqueda con vuelta atrás,
#    fila a fila; el capítulo la obtiene con DPLL a partir de la formalización)
function reinas(n)
    col = zeros(Int, n)
    libre(f, c) = all(col[g] != c && abs(col[g] - c) != f - g for g in 1:f-1)
    function poner(f)
        f > n && return true
        for c in 1:n
            libre(f, c) || continue
            col[f] = c
            poner(f + 1) && return true
        end
        return false
    end
    poner(1)
    return col
end
let n = 8, sol = reinas(n)
    p = plot(; aspect_ratio = 1, axis = false, grid = false, legend = false, ticks = false, framestyle = :none,
             size = (420, 420), xlims = (-0.8, n + 0.1), ylims = (-0.1, n + 0.8), margin = 0Plots.mm)
    for f in 1:n, c in 1:n                          # fila f (arriba, 0) y columna c (izquierda, 0)
        x, y = c - 1, n - f
        plot!(p, Shape([x, x + 1, x + 1, x], [y, y, y + 1, y + 1]);
              fillcolor = iseven(f + c) ? RGB(0.94, 0.94, 0.94) : RGB(0.62, 0.62, 0.62), linecolor = :black, linewidth = 0.5)
    end
    for f in 1:n
        annotate!(p, sol[f] - 0.5, n - f + 0.5, text("♛", 22, :black))
        annotate!(p, -0.4, n - f + 0.5, text(string(f - 1), 10, :black))
        annotate!(p, f - 0.5, n + 0.4, text(string(f - 1), 10, :black))
    end
    savefig(p, joinpath(@__DIR__, "8reinas.png"))
    println("8reinas.png: ", sol .- 1)
end

# ── cebra.png: el tablero del puzle de la cebra (5 casas × 5 características) con las dos pistas que dan una casilla
#    directamente: el noruego vive en la primera casa (9) y en la casa del medio se bebe leche (8)
let filas = ["Color", "Nacionalidad", "Bebida", "Cigarrillos", "Mascota"], n = 5
    p = plot(; axis = false, grid = false, legend = false, ticks = false, framestyle = :none, size = (560, 300),
             xlims = (-2.3, n + 0.05), ylims = (-0.05, length(filas) + 0.9), margin = 0Plots.mm)
    for (i, nombre) in enumerate(filas), c in 1:n
        y = length(filas) - i
        plot!(p, Shape([c - 1, c, c, c - 1], [y, y, y + 1, y + 1]); fillcolor = :white, linecolor = :black, linewidth = 0.8)
    end
    for (i, nombre) in enumerate(filas)
        annotate!(p, -0.15, length(filas) - i + 0.5, text(nombre, 11, :black, :right))
    end
    for c in 1:n
        annotate!(p, c - 0.5, length(filas) + 0.45, text("Casa $c", 11, :black))
    end
    pista(c, fila, t) = annotate!(p, c - 0.5, length(filas) - findfirst(==(fila), filas) + 0.5, text(t, 10, RGB(0.15, 0.35, 0.75)))
    pista(1, "Nacionalidad", "Noruego")
    pista(3, "Bebida", "Leche")
    savefig(p, joinpath(@__DIR__, "cebra.png"))
    println("cebra.png")
end
