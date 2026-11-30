# ════════════════════════════════════════════════════════════════════════════
#  PARSER · from text to formulas (no `eval`: safe for untrusted input)
# ════════════════════════════════════════════════════════════════════════════
#
# Grammar, from lowest to highest precedence:
#
#   formula  := iff
#   iff      := imp  ( ("↔" | "<->" | "<=>" | "~") iff )?        right-associative
#   imp      := or   ( ("→" | "->" | "=>" | ">") imp )?           right-associative
#   or       := and  ( ("∨" | "|" | "||") and )*
#   and      := unary ( ("∧" | "&" | "&&") unary )*
#   unary    := ("¬" | "!" | "-") unary
#             | quantifier variables ( "." formula | unary )      ∀x. φ  /  ∀x φ
#             | "(" formula ")" | "⊤" | "⊥" | big | atom
#   atom     := Name "(" term ("," term)* ")" | Name             (Name alone: 0-ary predicate)
#             | term ("=" | "≠" | "!=") term                       equality: s = t, s ≠ t (= ¬(s = t))
#   term     := expr                                              x, a, f(x, g(y)), i+1, attrs[a]
#
# `big` (⋀(F for i in 1:n) …), `expr` and the tokens are shared with PropositionalLogic: see
# shared/parametric_core.jl. The expansion of the tree into a formula (and the decision of which name is
# a variable, a constant or the value of a parameter) is in parametric.jl.
#
# · Quantifiers: "∀", "∃", "forall", "exists"; several variables: ∀x,y. φ  or  ∀x ∀y φ.
#   With "." the scope is everything that follows; without it, only the next
#   unary formula:   ∀x P(x) → Q(x)  is  (∀x P(x)) → Q(x),
#                    ∀x. P(x) → Q(x)  and  ∀x (P(x) → Q(x))  quantify the implication.
# · A name inside a term is a VARIABLE if an enclosing quantifier binds it, and a
#   CONSTANT otherwise (names listed in the keyword `vars` are always variables).
# · Spaces are optional:  ¬P(a)∧Q(a)→R(a)  is accepted. `#` starts a comment.

function _fol_iff(p)
    left = _fol_imp(p)
    _peek(p).kind === :iff || return left
    t = _next!(p)
    return _PNode(:iff, Any[left, _fol_iff(p)], t.pos)
end

function _fol_imp(p)
    left = _fol_or(p)
    _peek(p).kind === :imp || return left
    t = _next!(p)
    return _PNode(:imp, Any[left, _fol_imp(p)], t.pos)
end

function _fol_or(p)
    f = _fol_and(p)
    while _peek(p).kind === :or
        t = _next!(p); f = _PNode(:or, Any[f, _fol_and(p)], t.pos)
    end
    return f
end

function _fol_and(p)
    f = _fol_unary(p)
    while _peek(p).kind === :and
        t = _next!(p); f = _PNode(:and, Any[f, _fol_unary(p)], t.pos)
    end
    return f
end

function _fol_unary(p)
    t = _next!(p)
    t.kind in (:not, :minus) && return _PNode(:not, Any[_fol_unary(p)], t.pos)
    t.kind === :top    && return _PNode(:top, Any[], t.pos)
    t.kind === :bottom && return _PNode(:bottom, Any[], t.pos)
    if t.kind in (:forall, :exists)
        names = [_pexpect!(p, :name, "a variable after $(t.text)").text]
        while _peek(p).kind === :comma
            _next!(p); push!(names, _pexpect!(p, :name, "a variable").text)
        end
        body = if _peek(p).kind === :dot
            _next!(p); _fol_iff(p)                  # ∀x. φ : maximal scope
        else
            _fol_unary(p)                           # ∀x φ : minimal scope
        end
        return _PNode(:quant, Any[t.kind, names, body], t.pos)
    end
    if t.kind in (:lpar, :lbrack)
        f = _fol_iff(p)
        _pexpect!(p, t.kind === :lpar ? :rpar : :rbrack, t.kind === :lpar ? "')'" : "']'")
        return f
    end
    _is_big(p, t) && return _pbig(p, t, _fol_iff)
    t.kind in (:name, :int) || _pfail(t, "a formula")
    args = nothing
    if _peek(p).kind in (:lpar, :lbrack)
        close = _next!(p).kind === :lpar ? :rpar : :rbrack  # atom P(t1, …, tn)
        args = _PNode[_pe_expr(p)]
        while _peek(p).kind === :comma
            _next!(p); push!(args, _pe_expr(p))
        end
        _pexpect!(p, close, "',' or ')'")
    end
    if _peek(p).kind in (:assign, :eq, :ne)                  # equality: what was read is a term
        op = _next!(p)
        left = args !== nothing ? _PNode(:call, Any[t.text, args], t.pos) :
               t.kind === :int ? _PNode(:int, Any[parse(Int, t.text), t.text], t.pos) : _PNode(:name, Any[t.text], t.pos)
        return _PNode(:eq, Any[left, _pe_arith(p), op.kind === :ne], op.pos)
    end
    return _PNode(:pred, Any[t.text, args], t.pos)
end

# Reads the whole text as one formula (syntax tree).
function _fol_parse_tree(s::AbstractString)
    p = _PParser(_ptokenize(s; quantifiers = true), 1)
    f = _fol_iff(p)
    _peek(p).kind === :end || _pfail(_peek(p), "end of input")
    return f
end

"""
    fol"…"

String macro: `fol"∀x P(x)"` is `parse_formula("∀x P(x)")`.
"""
macro fol_str(s)
    return :(parse_formula($s))
end
