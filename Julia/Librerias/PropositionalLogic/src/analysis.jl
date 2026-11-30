# ════════════════════════════════════════════════════════════════════════════
#  ANALYSIS REPORT · everything the library can say about one formula
# ════════════════════════════════════════════════════════════════════════════

"""
    analyze([io], f; verbose = false) -> (satisfiable, tautology)

Prints a complete report of `f`: variables, formation tree, subformulas, CNF
and DNF, classification, truth table (up to 4 variables), models and
countermodels, and the result of DPLL, tableaux and resolution. With
`verbose = true` the three algorithms also print their runs.
"""
analyze(f::FormulaPL; kw...) = analyze(stdout, f; kw...)
function analyze(io::IO, f::FormulaPL; verbose::Bool = false)
    rule = "="^60
    vs = sorted_vars(f)
    println(io, rule, "\nANALYSIS OF  ", f, "\n", rule)
    println(io, "\n1. SYNTAX\n")
    println(io, "   Variables ($(length(vs))): ", join(vs, ", "))
    println(io, "\n   Formation tree:")
    print(io, replace(sprint(formation_tree, f), r"^"m => "      "))
    subs = sort!(collect(subformulas(f)), by = g -> (length(string(g)), string(g)))
    println(io, "\n   Subformulas ($(length(subs))):")
    foreach(g -> println(io, "      ", g), subs)
    println(io, "\n   CNF: ", to_CNF(f))
    println(io, "   DNF: ", to_DNF(f))

    sat, taut = SAT(f), TAUT(f)
    println(io, "\n2. SEMANTICS\n")
    println(io, "   Satisfiable: ", sat ? "YES" : "NO", "    Tautology: ", taut ? "YES" : "NO")
    println(io, "   Classification: ", taut ? "TAUTOLOGY" : sat ? "CONTINGENT" : "CONTRADICTION")
    if length(vs) <= 4
        println(io, "\n   Truth table:")
        print_table(io, truth_table(f); tabs = "      ")
    else
        println(io, "\n   Truth table omitted ($(length(vs)) variables)")
    end
    ms, cms = models(f), countermodels(f)
    println(io, "\n   Models ($(length(ms))):")
    foreach(m -> println(io, "      ", m), ms)
    println(io, "   Countermodels ($(length(cms))):")
    foreach(m -> println(io, "      ", m), cms)

    println(io, "\n3. ALGORITHMS\n")
    d = DPLL(f; verbose = verbose)
    println(io, "   DPLL:       ", d[1] ? "SATISFIABLE, model $(d[2])" : "UNSATISFIABLE")
    t, open = TS(f)
    verbose && print_TS(io, t)
    println(io, "   Tableaux:   ", t.is_closed ? "UNSATISFIABLE" : "SATISFIABLE")
    foreach(b -> println(io, "      open ", b), open)
    r = resolution_saturation(f; verbose = verbose)
    println(io, "   Resolution: ", r ? "SATISFIABLE" : "UNSATISFIABLE")
    println(io, rule)
    return sat, taut
end
