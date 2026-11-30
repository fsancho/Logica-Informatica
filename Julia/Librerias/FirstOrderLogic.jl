# FirstOrderLogic.jl — entrada a la librería de LÓGICA DE PRIMER ORDEN de este libro
#
# La librería es una COPIA SINCRONIZADA de la de JuLIus (JuLIus/FirstOrderLogic/src y JuLIus/shared): no se edita
# aquí, sino en JuLIus, y la tarea «Sincronizar las librerías de JuLIus» del panel la vuelve a copiar.
# Desde un capítulo (libroLive = {folder: 'Julia/Librerias'}):   include("FirstOrderLogic.jl")
# Desde una práctica de Julia/Practicas/<capítulo>/:               include("../../Librerias/FirstOrderLogic.jl")
#
# OJO: no cargues en la misma sesión esta librería y PropositionalLogic.jl: exportan nombres iguales (Literal, Clause,
# vars, models…) y chocarían.

include(joinpath(@__DIR__, "FirstOrderLogic", "src", "FirstOrderLogic.jl"))
using .FirstOrderLogic
