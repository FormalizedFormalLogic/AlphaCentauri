module

public import Foundation.FirstOrder.Syntax.Classical.BinderNotation
public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew

@[expose] public section
/-!
# Binder notation for intuitionistic formulas

`ᵢ“ φ ”` is the literal notation `“ φ ”` for `Semiformulaᵢ`. Connectives, quantifiers, terms and
substitutions `!φ t₁ … tₖ` are read as in `“ φ ”`; the atomic formulas `=` and `<` are the relation
symbols of the language, `t ≤ u` is `t = u ∨ t < u` and `t ≠ u` is `¬t = u`.
-/

namespace FFL.FirstOrder.BinderNotation

syntax:max "intuitionistic" : first_order.quote_type

macro_rules
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* | !$φ:term $vs:first_order_term* ]) =>
    do
    let v ← vs.foldrM (β := Lean.TSyntax _) (init := ← `(![]))
      (fun a s ↦ `(⤫term(lit)[ $binders* | $fbinders* | $a ] :> $s))
    `($φ ⇜ $v)
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      !$φ:term $vs:first_order_term* ⋯ ]) => do
    let length := Lean.Syntax.mkNumLit (toString binders.size)
    let v ← vs.foldrM (β := Lean.TSyntax _) (init := ← `(fun x ↦ #(finSuccItr x $length)))
      (fun a s ↦ `(⤫term(lit)[ $binders* | $fbinders* | $a] :> $s))
    `($φ ⇜ $v)

macro_rules
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term = $u:first_order_term ]) =>
    `(Semiformulaᵢ.rel Language.Eq.eq
      ![⤫term(lit)[ $binders* | $fbinders* | $t ], ⤫term(lit)[ $binders* | $fbinders* | $u ]])
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term < $u:first_order_term ]) =>
    `(Semiformulaᵢ.rel Language.LT.lt
      ![⤫term(lit)[ $binders* | $fbinders* | $t ], ⤫term(lit)[ $binders* | $fbinders* | $u ]])
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term ≤ $u:first_order_term ]) =>
    `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term = $u:first_order_term ∨ $t:first_order_term < $u:first_order_term ])
  | `(⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term ≠ $u:first_order_term ]) =>
    `(∼⤫formula(intuitionistic)[ $binders* | $fbinders* |
      $t:first_order_term = $u:first_order_term ])

syntax "ᵢ“" ident* "| " first_order_formula:0 "”" : term
syntax "ᵢ“" ident* ". " first_order_formula:0 "”" : term
syntax "ᵢ“" first_order_formula:0 "”" : term

macro_rules
  | `(ᵢ“ $e:first_order_formula ”) => `(⤫formula(intuitionistic)[ | | $e ])
  | `(ᵢ“ $binders*. $e:first_order_formula ”) => `(⤫formula(intuitionistic)[ $binders* | | $e ])
  | `(ᵢ“ $fbinders* | $e:first_order_formula ”) => `(⤫formula(intuitionistic)[ | $fbinders* | $e ])

end FFL.FirstOrder.BinderNotation
