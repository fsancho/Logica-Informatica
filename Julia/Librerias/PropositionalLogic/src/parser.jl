# ════════════════════════════════════════════════════════════════════════════
#  PARSER · from text to formulas (no `eval`: safe for untrusted input)
# ════════════════════════════════════════════════════════════════════════════
#
# Grammar of formulas, from lowest to highest precedence (the same as FirstOrderLogic):
#
#   formula := iff
#   iff     := imp  ( ("↔" | "<->" | "<=>" | "~") iff )?        right-associative
#   imp     := or   ( ("→" | "->" | "=>" | ">") imp )?           right-associative
#   or      := and  ( ("∨" | "|" | "||") and )*
#   and     := unary ( ("∧" | "&" | "&&") unary )*
#   unary   := ("¬" | "!" | "-") unary | "(" formula ")" | constant | big | variable
#   constant:= "⊤" | "true" | "⊥" | "false"
#   variable:= Name | Name "(" index ("," index)* ")"           p, x1, hoy_llueve, r(1,2), C(ES,2)
#   index   := expr                                             r(i, j+1), has(h, color, red)
#
# `big` (⋀(F for i in 1:n) …), `expr` and the tokens are shared with FirstOrderLogic: see
# shared/parametric_core.jl. The expansion of the tree into a formula is in parametric.jl.
#
# · Spaces are optional:  ¬p∧q→r  is accepted. `#` starts a comment that runs to the end of the line.
# · A name followed by parentheses is ONE variable whose name includes them, so
#   the names produced when modelling problems (Var_PL("r(1,2)")) can be read back.
# · Unlike the Julia operators, here ↔ binds less than →:  p → q ↔ r  is
#   (p → q) ↔ r. The library always prints parentheses when mixing them, so any
#   printed formula is read back as the same formula.

function _pl_iff(p)
    left = _pl_imp(p)
    _peek(p).kind === :iff || return left
    t = _next!(p)
    return _PNode(:iff, Any[left, _pl_iff(p)], t.pos)
end

function _pl_imp(p)
    left = _pl_or(p)
    _peek(p).kind === :imp || return left
    t = _next!(p)
    return _PNode(:imp, Any[left, _pl_imp(p)], t.pos)
end

function _pl_or(p)
    f = _pl_and(p)
    while _peek(p).kind === :or
        t = _next!(p); f = _PNode(:or, Any[f, _pl_and(p)], t.pos)
    end
    return f
end

function _pl_and(p)
    f = _pl_unary(p)
    while _peek(p).kind === :and
        t = _next!(p); f = _PNode(:and, Any[f, _pl_unary(p)], t.pos)
    end
    return f
end

function _pl_unary(p)
    t = _next!(p)
    t.kind in (:not, :minus) && return _PNode(:not, Any[_pl_unary(p)], t.pos)
    t.kind === :top    && return _PNode(:top, Any[], t.pos)
    t.kind === :bottom && return _PNode(:bottom, Any[], t.pos)
    if t.kind in (:lpar, :lbrack)
        f = _pl_iff(p)
        _pexpect!(p, t.kind === :lpar ? :rpar : :rbrack, t.kind === :lpar ? "')'" : "']'")
        return f
    end
    _is_big(p, t) && return _pbig(p, t, _pl_iff)
    t.kind in (:name, :int) || _pfail(t, "a formula")
    _peek(p).kind in (:lpar, :lbrack) || return _PNode(:var, Any[t.text, nothing], t.pos)
    close = _next!(p).kind === :lpar ? :rpar : :rbrack      # indexed variable: r(1,2), r(i, j+1)
    idx = _PNode[_pe_expr(p)]
    while _peek(p).kind === :comma
        _next!(p); push!(idx, _pe_expr(p))
    end
    _pexpect!(p, close, "',' or ')'")
    return _PNode(:var, Any[t.text, idx], t.pos)
end

# Reads the whole text as one formula (syntax tree).
function _pl_parse_tree(s::AbstractString)
    p = _PParser(_ptokenize(s), 1)
    f = _pl_iff(p)
    _peek(p).kind === :end || _pfail(_peek(p), "end of input")
    return f
end
