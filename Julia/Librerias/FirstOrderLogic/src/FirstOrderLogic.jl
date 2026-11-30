"""
# FirstOrderLogic

Educational library for First-Order Logic in Julia.

| File          | Contents                                                        |
|:--------------|:----------------------------------------------------------------|
| `syntax.jl`   | terms, formulas, operators, symbols with arity, display, substitution |
| `parser.jl`   | `parse_formula`, `fol"…"`                                       |
| `parametric.jl` | parametric formulas: ⋀(… for …), `exactly_one`, `parse_premises` (with `../../shared/parametric_core.jl`) |
| `semantics.jl`| L-structures, evaluation of terms and formulas                  |
| `equality.jl` | equality `s = t` (identity of the universe), `equality_axioms`       |
| `normalforms.jl` | NNF, prenex, Skolem, CNF, literals and clauses               |
| `unification.jl` | substitutions, most general unifier, renaming apart          |
| `resolution.jl`  | resolution + factoring, subsumption, RES_SAT/VALID/LC, refutations |
| `tableaux.jl`    | semantic tableaux (α, β, γ, δ), TS_SAT/VALID/LC, models      |
| `herbrand.jl`    | Herbrand universe and extension, Herbrand structures         |
| `visualization.jl` | graphs of tableaux and refutations (DOT / GraphvizDotLang) |
| `arguments.jl`   | `verify_argument`, `verify_argument_detailed`                |

Author: Fernando Sancho Caparrini
"""
module FirstOrderLogic

include("syntax.jl")
include(joinpath(@__DIR__, "..", "..", "shared", "parametric_core.jl"))   # shared with PropositionalLogic
include("parser.jl")
include("parametric.jl")
include("semantics.jl")
include("normalforms.jl")
include("unification.jl")
include("resolution.jl")
include("equality.jl")              # (uses the clauses and RESStep of resolution.jl)
include("tableaux.jl")
include("herbrand.jl")
include("visualization.jl")
include("arguments.jl")
include("exercises.jl")             # exercise generator (uses the whole library)

# Syntax
export Term, Var_FOL, Const_FOL, Func_FOL
export FOLFormula, Predicate_FOL, NotFOL, BinaryFOL, AndFOL, OrFOL, ImpliesFOL, IffFOL
export QuantifierFOL, Forall, Exists
export →, ↔, ¬, ∧, ∨, iff, ∀, ∃, ≐, is_equality, equality_axioms, congruence_conflict, paramodulants, reflexivity_resolvents,
       kbo_greater, equality_factors, demodulate
export var, vars, const_, constants, func, pred
export PredicateWrapper, FunctionWrapper, predicate, predicates, function_, functions
export formation_tree, free_vars, all_vars, is_sentence, subformulas, signature
export substitute_var, fresh_var

# Parser
export parse_formula, parse_premises, parse_params, @fol_str, exactly_one, at_most_one

# Semantics
export LStructure, validate, validate_constants, validate_predicates, validate_functions
export eval_term, eval_formula, is_model_of, show_LS

# Normal forms
export remove_imp, move_negation_in, move_!_in, to_NNF, rename_vars
export to_Px, prenex_forms, prenex_forms_sorted, skolem_arity, is_prenex, extract_matrix
export to_Sk, is_Sk_form, has_∃, remove_∀_prefix
export to_cnf, Literal, Clause, complement, formula_from_literal, is_tautological, to_clauses, to_CF
export reset_counters!, reset_skolem_counter!, reset_var_rename_counter!, reset_TS_constant_counter!

# Unification
export Substitution, apply_substitution, compose_substitutions, occurs_check, UMG, rename_apart

# Resolution
export factors, resolvents, subsumes, RESStep, RESHistory
export resolution_trace, RES_FOL, RES_FOL_with_tracking, refutation, extract_proof_path
export RES_SAT, RES_VALID, RES_LC, print_resolution, proof_of_insat_text

# Tableaux
export TSNodeFOL, TS_FOL, tableau_status, TS_SAT, TS_VALID, TS_LC, TS_solve
export open_branches, branch_model, one_model, all_models, to_LS, print_model, print_TS_FOL

# Herbrand
export H_Un, H_Ex, HerbrandExtension, show_H_ex, herbrand_structure, print_LS
export extract_constants, extract_functions, extract_predicates

# Graphs
export GraphDesc, graph_description, dot_source, to_dot, to_file, proof_of_insat_graph

# Arguments
export verify_argument, verify_argument_detailed

export version
export Exercise, random_sentence, generate_exercises

"""`version([io])`: prints the version of the library."""
version(io::IO = stdout) = println(io, "FirstOrderLogic.jl v2.1.0 · Fernando Sancho Caparrini")

end # module
