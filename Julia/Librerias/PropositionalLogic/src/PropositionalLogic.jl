"""
# PropositionalLogic

Educational library for Propositional Logic in Julia.

| File               | Contents                                                   |
|:-------------------|:-----------------------------------------------------------|
| `syntax.jl`        | formula types, operators, `@formula`, display, subformulas |
| `parser.jl`        | `parse_formula`, `pl"…"`: formulas from text (no `eval`)   |
| `limits.jl`        | optional time/size limits, `LimitExceeded`                 |
| `parametric.jl`    | parametric formulas: ⋀(… for …), `exactly_one`, parameters |
| (`../../shared/parametric_core.jl`: tokens, expressions, parameters and generators, shared with FirstOrderLogic) | |
| `semantics.jl`     | valuations, truth tables, models, SAT/TAUT, consequence    |
| `normalforms.jl`   | literals, clauses/cubes, NNF, CNF, DNF, clausal form       |
| `dpll.jl`          | DPLL algorithm, consequence with DPLL, step-by-step trace  |
| `cdcl.jl`          | CDCL (clause learning): a faster alternative to DPLL       |
| `tableaux.jl`      | semantic tableaux, models, DNF/CNF from tableaux, drawing  |
| `resolution.jl`    | resolution: saturation, strategies, regular resolution     |
| `analysis.jl`      | `analyze(f)`: complete report of a formula                 |
| `exercises.jl`     | `generate_exercises`, `random_formula`: exercises with known answers |
| `board.jl`         | `board(model, :r)`: a model as a board or table; `fix`      |

Author: Fernando Sancho Caparrini
"""
module PropositionalLogic

include("syntax.jl")
include(joinpath(@__DIR__, "..", "..", "shared", "parametric_core.jl"))   # shared with FirstOrderLogic
include("parser.jl")
include("limits.jl")
include("parametric.jl")
include("semantics.jl")
include("normalforms.jl")
include("dpll.jl")
include("cdcl.jl")
include("tableaux.jl")
include("resolution.jl")
include("analysis.jl")
include("exercises.jl")
include("board.jl")

# Syntax
export FormulaPL, Var_PL, Top_PL, Bottom_PL, Neg_PL, BinaryPL, And_PL, Or_PL, Imp_PL, Iff_PL
export ⊤, ⊥, →, ↔, ¬, ∧, ∨, ⋀, ⋁, vars, @formula
export is_literal, vars_of, subformulas, formation_tree
export parse_formula, parse_premises, parse_params, @pl_str, exactly_one, at_most_one

# Limits
export LimitExceeded

# Semantics
export Valuation, evaluate, all_valuations_for, truth_table, print_table
export models, countermodels, SAT, UNSAT, TAUT
export LC_Def, LC_TAUT, LC_RA, EQUIV, EQUIV_models

# Normal forms
export Literal, LitSet, Clause, Cube
export complement, are_complementary, formula_from_literal
export has_complementary_literals, is_tautological, is_contradictory
export simplify_constants, remove_imp, move_negation_in, to_NNF, dist_and_or, dist_or_and
export extract_clauses_from_CNF, extract_cubes_from_DNF, build_CNF_from_clauses, build_DNF_from_cubes
export to_CNF, to_DNF, to_CF

# DPLL
export apply_val, unit_clauses, pure_literals, clean_CF
export DPLL, DPLL_LC, DPLL_trace, DPLL_models, DPLLStep, print_DPLL_trace
export CDCL, CDCL_LC, CDCL_trace, CDCLStep, print_CDCL_trace

# Semantic tableaux
export α_rule, β_rule, rule_type, apply_α, apply_β, has_contradiction, is_atomic
export TableauNode, OpenBranch, TS, TS_SAT, TS_TAUT, TS_LC, TS_solve, DNF_from_TS, CNF_from_TS
export print_TS, plot_TS, save_TS_plot

# Resolution
export is_empty_clause, subsumes, remove_tautologies!, remove_subsumed!, simplify!
export can_resolve, resolve, resolvents
export ResolutionStrategy, NoStrategy, PositiveStrategy, NegativeStrategy, UnitStrategy, InputStrategy, LinearStrategy
export StrategyContext, can_resolve_with_strategy, get_strategy_info, list_strategies
export ResolutionStep, resolution_trace, refutation, print_resolution
export resolution_saturation, resolution_saturacion, resolution_with_strategy
export RES_SAT, RES_TAUT, RES_LC
export resolution_regular, resolution_regular_auto, order_by_frequency, order_by_polarity_balance

# Report
export analyze
export Exercise, random_formula, generate_exercises
export Board, board, board_texts, fix

export version

"""
    version([io])

Prints the version of the library.
"""
version(io::IO = stdout) = println(io, "PropositionalLogic.jl v2.1.0 · Fernando Sancho Caparrini")

end # module
