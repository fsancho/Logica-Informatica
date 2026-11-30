# ════════════════════════════════════════════════════════════════════════════
#  ARGUMENTS · is the conclusion a consequence of the premises?
# ════════════════════════════════════════════════════════════════════════════

"""
    verify_argument(Γ, φ; kw...) -> (valid, entails, resolution, tableaux)

Checks Γ ⊨ φ with resolution and, if it does not decide, with tableaux.
`valid` and `entails` are the same answer (`true`, `false` or `nothing` if
neither method decides within its limits); `resolution` and `tableaux` are
the answers of each method (`nothing` if it was not run or did not decide).
"""
function verify_argument(Γ::AbstractVector, φ::FOLFormula; max_time::Real = 5.0)
    r = RES_LC(Γ, φ; max_time = max_time)
    t = r === nothing ? TS_LC(Γ, φ) : nothing
    ans = r === nothing ? t : r
    return (valid = ans, entails = ans, resolution = r, tableaux = t)
end
verify_argument(F::FOLFormula, φ::FOLFormula; kw...) = verify_argument([F], φ; kw...)

"""
    verify_argument_detailed(Γ, φ; kw...) -> (valid, entails, resolution, tableaux, countermodel)

Like `verify_argument`, but runs both methods, prints the premises, the
conclusion, both answers, the refutation (if any) and, when the argument is
not valid and the tableau finds an open branch, a countermodel.
"""
function verify_argument_detailed(Γ::AbstractVector, φ::FOLFormula; max_time::Real = 5.0, io::IO = stdout)
    println(io, "Premises:")
    foreach(((i, g),) -> println(io, "  ", i, ". ", g), enumerate(Γ))
    println(io, "Conclusion: ", φ)
    h = resolution_trace(FOLFormula[Γ..., NotFOL(φ)]; max_time = max_time)
    r = _bool(h.final_result, :unsat)
    t_tab = TS_FOL(FOLFormula[Γ..., NotFOL(φ)])
    t = _tri(tableau_status(t_tab), :closed)
    say(x) = x === nothing ? "unknown" : x ? "valid" : "NOT valid"
    println(io, "Resolution: ", say(r), "    Tableaux: ", say(t))
    r === true && (println(io, "Refutation of premises + ¬conclusion:"); print_resolution(io, h))
    cm = t === false ? one_model(t_tab) : nothing
    if cm !== nothing
        println(io, "Countermodel (premises true, conclusion false):")
        show_LS(io, cm)
    end
    ans = r === nothing ? t : r
    return (valid = ans, entails = ans, resolution = r, tableaux = t, countermodel = cm)
end
verify_argument_detailed(F::FOLFormula, φ::FOLFormula; kw...) = verify_argument_detailed([F], φ; kw...)
