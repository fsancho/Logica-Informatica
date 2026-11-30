# PropositionalLogic.jl — entrada a la librería de LÓGICA PROPOSICIONAL de este libro
#
# La librería es una COPIA SINCRONIZADA de la de JuLIus (JuLIus/PropositionalLogic/src y JuLIus/shared): no se edita
# aquí, sino en JuLIus, y la tarea «Sincronizar las librerías de JuLIus» del panel la vuelve a copiar.
# Desde un capítulo (libroLive = {folder: 'Julia/Librerias'}):   include("PropositionalLogic.jl")
# Desde una práctica de Julia/Practicas/<capítulo>/:               include("../../Librerias/PropositionalLogic.jl")
#
# OJO: no cargues en la misma sesión esta librería y FirstOrderLogic.jl: exportan nombres iguales (Literal, Clause,
# vars, models…) y chocarían.

include(joinpath(@__DIR__, "PropositionalLogic", "src", "PropositionalLogic.jl"))
using .PropositionalLogic
