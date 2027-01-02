module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Syntax.FreeVariables
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic

/-!
# Derivations in models of `𝗘𝗔`

Codes of derivations in models of `𝗘𝗔`.

- [HP98, §V.3]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace EA.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
  {L : Language} [L.Encodable] [L.LORDefinable] {Γ : Polarity} {m : ℕ} {d dp p q s s' t : V}

variable (L) in
/-- The predicate that every element of `s` is the code of a formula. -/
def IsFormulaSet (s : V) : Prop := ∀ p ∈ s, IsFormula L p

namespace IsFormulaSet

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (isFormulaSet)

instance defined : 𝚫ᴬ₁-Predicate[V] IsFormulaSet L via isFormulaSet L := .mk
  ⟨by intro v; simp [isFormulaSet], by intro v; simp [isFormulaSet]; rfl⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsFormulaSet L := defined.to_definable

instance definable' : Γᴬ_[m + 1]-Predicate[V] IsFormulaSet L :=
  .of_deltaOne definable

@[simp]
lemma empty : IsFormulaSet L (∅ : V) := fun p ↦ by simp

@[simp]
lemma singleton : IsFormulaSet L ({p} : V) ↔ IsFormula L p := by
  simp [IsFormulaSet]

@[simp]
lemma insert_iff : IsFormulaSet L (insert p s) ↔ IsFormula L p ∧ IsFormulaSet L s := by
  simp [IsFormulaSet]

alias ⟨insert, _⟩ := insert_iff

@[simp]
lemma union {s₁ s₂ : V} : IsFormulaSet L (s₁ ∪ s₂) ↔ IsFormulaSet L s₁ ∧ IsFormulaSet L s₂ := by
  simp [IsFormulaSet, mem_cup_iff]; grind

end IsFormulaSet

lemma isFormulaSet_locallyDelta0 : LocallyDelta0Pred (IsFormulaSet (V := V) L) :=
  (LocallyDelta0.ball_lt_function (LocallyDelta0Function.var (0 : Fin 1)) <|
    (LocallyDelta0.mem (LocallyDelta0Function.var 0) (LocallyDelta0Function.var 1)).imp <|
      isSemiformula_locallyDelta0.rel_comp₂ (LocallyDelta0Function.const 0)
        (LocallyDelta0Function.var 0)).of_iff fun _ ↦
    ⟨fun h x _ hx ↦ h x hx, fun h x hx ↦ h x (lt_of_mem hx) hx⟩

variable (L) in
lemma setShift_existsUnique (s : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x ∈ s, y = shift L x := by
  obtain ⟨Y, hY⟩ := (shift_locallyDelta0 (V := V) (L := L)).bounded s
  have : LocallyDelta0Pred fun y ↦ ∃ x ∈ s, y = shift L x :=
    (LocallyDelta0.bexs_lt_function (LocallyDelta0Function.const s) <|
      (LocallyDelta0.mem (LocallyDelta0Function.var 0) (LocallyDelta0Function.const s)).and <|
        LocallyDelta0.eq (LocallyDelta0Function.var 1) <|
          shift_locallyDelta0.comp₁ (LocallyDelta0Function.var 0)).of_iff fun v ↦
      ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, lt_of_mem hx, hx, h⟩, fun ⟨x, _, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  apply this.finite_comprehension!
  use Y + 1
  rintro _ ⟨x, hx, rfl⟩
  have : ∀ i, ![x] i ≤ s := by
    intro i
    simpa using (lt_of_mem hx).le
  exact lt_succ_iff_le.mpr <| hY ![x] this

variable (L) in
/-- The set of the shifts of the elements of `s`. -/
noncomputable def setShift (s : V) : V := Classical.choose! (setShift_existsUnique L s)

lemma mem_setShift_iff {y : V} : y ∈ setShift L s ↔ ∃ x ∈ s, y = shift L x :=
  Classical.choose!_spec (setShift_existsUnique L s) y

lemma IsFormulaSet.setShift (h : IsFormulaSet L s) : IsFormulaSet L (setShift L s) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_setShift_iff.mp hq
  exact (h p hp).shift

lemma shift_mem_setShift (h : p ∈ s) : shift L p ∈ setShift L s :=
  mem_setShift_iff.mpr ⟨p, h, rfl⟩

@[simp]
lemma IsFormulaSet.setShift_iff : IsFormulaSet L (Bootstrapping.setShift L s) ↔ IsFormulaSet L s :=
  ⟨by intro h p hp; simpa using h (shift L p) (shift_mem_setShift hp), IsFormulaSet.setShift⟩

@[simp]
lemma mem_setShift_union : setShift L (s ∪ t) = setShift L s ∪ setShift L t := mem_ext <| by
  simp [mem_setShift_iff, mem_cup_iff]; grind

@[simp]
lemma mem_setShift_insert {x : V} :
    setShift L (insert x s) = insert (shift L x) (setShift L s) := mem_ext <| by
  simp [mem_setShift_iff]

@[simp]
lemma setShift_empty : setShift L (∅ : V) = ∅ := mem_ext <| by simp [mem_setShift_iff]

private lemma setShift_graph (t s : V) :
    t = setShift L s ↔ (∀ y ∈ t, ∃ x ∈ s, y = shift L x) ∧ (∀ x ∈ s, shift L x ∈ t) := by
  constructor
  · rintro rfl
    grind [mem_setShift_iff]
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    grind [mem_setShift_iff]

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (setShiftGraph) in
instance setShift.defined : 𝚺ᴬ₁-Function₁[V] setShift L via setShiftGraph L :=
  .mk fun v ↦ by simp [setShiftGraph, setShift_graph]

instance setShift.definable : 𝚺ᴬ₁-Function₁[V] setShift L := setShift.defined.to_definable

lemma setShift_locallyDelta0 : LocallyDelta0Function₁ (setShift (V := V) L) where
  graph := by
    have h₁ : LocallyDelta0 fun w : Fin 2 → V ↦
        ∀ y < w 0, y ∈ w 0 → ∃ x < w 1, x ∈ w 1 ∧ y = shift L x :=
      LocallyDelta0.ball_lt_function (LocallyDelta0Function.var (V := V) (0 : Fin 2)) <|
        (LocallyDelta0.mem (LocallyDelta0Function.var 0) (LocallyDelta0Function.var 1)).imp <|
          LocallyDelta0.bexs_lt_function (LocallyDelta0Function.var 2) <|
            (LocallyDelta0.mem (LocallyDelta0Function.var 0) (LocallyDelta0Function.var 3)).and <|
              LocallyDelta0.eq (LocallyDelta0Function.var 1) <|
                (shift_locallyDelta0 (L := L)).comp₁ (LocallyDelta0Function.var 0)
    have h₂ : LocallyDelta0 fun w : Fin 2 → V ↦ ∀ x < w 1, x ∈ w 1 → shift L x ∈ w 0 :=
      LocallyDelta0.ball_lt_function (LocallyDelta0Function.var (V := V) (1 : Fin 2)) <|
        (LocallyDelta0.mem (LocallyDelta0Function.var 0) (LocallyDelta0Function.var 2)).imp <|
          LocallyDelta0.mem ((shift_locallyDelta0 (L := L)).comp₁ (LocallyDelta0Function.var 0))
            (LocallyDelta0Function.var 1)
    apply (h₁.and h₂).of_iff
    intro v
    apply (setShift_graph (v 0) (v 1)).trans
    grind [lt_of_mem]
  bounded X := by
    obtain ⟨Y, hY⟩ := (shift_locallyDelta0 (V := V) (L := L)).bounded X
    use Exp.exp (Y + 1)
    intro v hv
    apply le_of_lt
    apply lt_exp_iff.mpr
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_setShift_iff.mp hy
    have : ∀ i, ![x] i ≤ X := by
      intro i
      simpa using le_trans (lt_of_mem hx).le (hv 0)
    exact lt_succ_iff_le.mpr <| hY ![x] this

section code

/-- The code of the derivation of `s` by the axiom `p, ¬p`. -/
noncomputable def axL (s p : V) : V := ⟪s, 0, p⟫ + 1

/-- The code of the derivation of `s` by the axiom `⊤`. -/
noncomputable def verumIntro (s : V) : V := ⟪s, 1, 0⟫ + 1

/-- The code of the derivation of `s` by the rule for `p ⋏ q` from `dp` and `dq`. -/
noncomputable def andIntro (s p q dp dq : V) : V := ⟪s, 2, p, q, dp, dq⟫ + 1

/-- The code of the derivation of `s` by the rule for `p ⋎ q` from `d`. -/
noncomputable def orIntro (s p q d : V) : V := ⟪s, 3, p, q, d⟫ + 1

/-- The code of the derivation of `s` by the rule for `∀ p` from `d`. -/
noncomputable def allIntro (s p d : V) : V := ⟪s, 4, p, d⟫ + 1

/-- The code of the derivation of `s` by the rule for `∃ p` with the witness `t` from `d`. -/
noncomputable def exsIntro (s p t d : V) : V := ⟪s, 5, p, t, d⟫ + 1

/-- The code of the derivation of `s` by weakening from `d`. -/
noncomputable def wkRule (s d : V) : V := ⟪s, 6, d⟫ + 1

/-- The code of the derivation of `s` by shifting the free variables of `d`. -/
noncomputable def shiftRule (s d : V) : V := ⟪s, 7, d⟫ + 1

/-- The code of the derivation of `s` by the cut on `p` from `d₁` and `d₂`. -/
noncomputable def cutRule (s p d₁ d₂ : V) : V := ⟪s, 8, p, d₁, d₂⟫ + 1

/-- The code of the derivation of `s` by the nonlogical axiom `p` with the witness `w`. -/
noncomputable def axm (s p w : V) : V := ⟪s, 9, p, w⟫ + 1

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (axLGraph verumIntroGraph andIntroGraph
  orIntroGraph allIntroGraph exsIntroGraph wkRuleGraph shiftRuleGraph cutRuleGraph axmGraph)

instance axL.defined : 𝚺ᴬ₀-Function₂[V] axL via axLGraph := .mk fun v ↦ by simp_all [axLGraph, axL]

instance verumIntro.defined : 𝚺ᴬ₀-Function₁[V] verumIntro via verumIntroGraph :=
  .mk fun v ↦ by simp_all [verumIntroGraph, verumIntro]

instance andIntro.defined :
    𝚺ᴬ₀-Function₅ (andIntro : V → V → V → V → V → V) via andIntroGraph :=
  .mk fun v ↦ by simp_all [andIntroGraph, andIntro]

instance orIntro.defined : 𝚺ᴬ₀-Function₄ (orIntro : V → V → V → V → V) via orIntroGraph :=
  .mk fun v ↦ by simp_all [orIntroGraph, orIntro]

instance allIntro.defined : 𝚺ᴬ₀-Function₃ (allIntro : V → V → V → V) via allIntroGraph :=
  .mk fun v ↦ by simp_all [allIntroGraph, allIntro]

instance exsIntro.defined : 𝚺ᴬ₀-Function₄ (exsIntro : V → V → V → V → V) via exsIntroGraph :=
  .mk fun v ↦ by simp_all [exsIntroGraph, numeral_eq_natCast, exsIntro]

instance wkRule.defined : 𝚺ᴬ₀-Function₂ (wkRule : V → V → V) via wkRuleGraph :=
  .mk fun v ↦ by simp_all [wkRuleGraph, numeral_eq_natCast, wkRule]

instance shiftRule.defined : 𝚺ᴬ₀-Function₂ (shiftRule : V → V → V) via shiftRuleGraph :=
  .mk fun v ↦ by simp_all [shiftRuleGraph, numeral_eq_natCast, shiftRule]

instance cutRule.defined : 𝚺ᴬ₀-Function₄ (cutRule : V → V → V → V → V) via cutRuleGraph :=
  .mk fun v ↦ by simp_all [cutRuleGraph, numeral_eq_natCast, cutRule]

instance axm.defined : 𝚺ᴬ₀-Function₃ (axm : V → V → V → V) via axmGraph :=
  .mk fun v ↦ by simp_all [axmGraph, numeral_eq_natCast, axm]

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₄ (orIntro : V → V → V → V → V) :=
  .of_zero orIntro.defined.to_definable

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (axm : V → V → V → V) :=
  .of_zero axm.defined.to_definable

@[simp]
lemma seq_lt_axL (s p : V) : s < axL s p := by
  grind [axL, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_axL (s p : V) : p < axL s p := by
  grind [axL, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_verumIntro (s : V) : s < verumIntro s := by
  grind [verumIntro, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_andIntro (s p q dp dq : V) : s < andIntro s p q dp dq := by
  grind [andIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_andIntro (s p q dp dq : V) : p < andIntro s p q dp dq := by
  grind [andIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma q_lt_andIntro (s p q dp dq : V) : q < andIntro s p q dp dq := by
  grind [andIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma dp_lt_andIntro (s p q dp dq : V) : dp < andIntro s p q dp dq := by
  grind [andIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma dq_lt_andIntro (s p q dp dq : V) : dq < andIntro s p q dp dq := by
  grind [andIntro, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_orIntro (s p q d : V) : s < orIntro s p q d := by
  grind [orIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_orIntro (s p q d : V) : p < orIntro s p q d := by
  grind [orIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma q_lt_orIntro (s p q d : V) : q < orIntro s p q d := by
  grind [orIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d_lt_orIntro (s p q d : V) : d < orIntro s p q d := by
  grind [orIntro, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_allIntro (s p d : V) : s < allIntro s p d := by
  grind [allIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_allIntro (s p d : V) : p < allIntro s p d := by
  grind [allIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma s_lt_allIntro (s p d : V) : d < allIntro s p d := by
  grind [allIntro, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_exsIntro (s p t d : V) : s < exsIntro s p t d := by
  grind [exsIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_exsIntro (s p t d : V) : p < exsIntro s p t d := by
  grind [exsIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma t_lt_exsIntro (s p t d : V) : t < exsIntro s p t d := by
  grind [exsIntro, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d_lt_exsIntro (s p t d : V) : d < exsIntro s p t d := by
  grind [exsIntro, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_wkRule (s d : V) : s < wkRule s d := by
  grind [wkRule, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d_lt_wkRule (s d : V) : d < wkRule s d := by
  grind [wkRule, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_shiftRule (s d : V) : s < shiftRule s d := by
  grind [shiftRule, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d_lt_shiftRule (s d : V) : d < shiftRule s d := by
  grind [shiftRule, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_cutRule (s p d₁ d₂ : V) : s < cutRule s p d₁ d₂ := by
  grind [cutRule, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_cutRule (s p d₁ d₂ : V) : p < cutRule s p d₁ d₂ := by
  grind [cutRule, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d₁_lt_cutRule (s p d₁ d₂ : V) : d₁ < cutRule s p d₁ d₂ := by
  grind [cutRule, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma d₂_lt_cutRule (s p d₁ d₂ : V) : d₂ < cutRule s p d₁ d₂ := by
  grind [cutRule, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma seq_lt_axm (s p w : V) : s < axm s p w := by
  grind [axm, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma p_lt_axm (s p w : V) : p < axm s p w := by
  grind [axm, lt_succ_iff_le, le_pair_left, le_pair_right]
@[simp]
lemma w_lt_axm (s p w : V) : w < axm s p w := by
  grind [axm, lt_succ_iff_le, le_pair_left, le_pair_right]

@[simp]
lemma fstIdx_axL (s p : V) : fstIdx (axL s p) = s := by simp [fstIdx, axL]
@[simp]
lemma fstIdx_verumIntro (s : V) : fstIdx (verumIntro s) = s := by simp [fstIdx, verumIntro]
@[simp]
lemma fstIdx_andIntro (s p q dp dq : V) : fstIdx (andIntro s p q dp dq) = s := by
  simp [fstIdx, andIntro]
@[simp]
lemma fstIdx_orIntro (s p q dpq : V) : fstIdx (orIntro s p q dpq) = s := by
  simp [fstIdx, orIntro]
@[simp]
lemma fstIdx_allIntro (s p d : V) : fstIdx (allIntro s p d) = s := by
  simp [fstIdx, allIntro]
@[simp]
lemma fstIdx_exsIntro (s p t d : V) : fstIdx (exsIntro s p t d) = s := by
  simp [fstIdx, exsIntro]
@[simp]
lemma fstIdx_wkRule (s d : V) : fstIdx (wkRule s d) = s := by simp [fstIdx, wkRule]
@[simp]
lemma fstIdx_shiftRule (s d : V) : fstIdx (shiftRule s d) = s := by simp [fstIdx, shiftRule]
@[simp]
lemma fstIdx_cutRule (s p d₁ d₂ : V) : fstIdx (cutRule s p d₁ d₂) = s := by
  simp [fstIdx, cutRule]
@[simp]
lemma fstIdx_axm (s p w : V) : fstIdx (axm s p w) = s := by simp [fstIdx, axm]

end code

variable {T U : Theory L} [T.Presentation 𝚺 1] [U.Presentation 𝚺 1]

namespace Derivation

variable (T) in
/-- The operator generating the codes of derivations from the axioms of `T`. -/
def Phi (C : Set V) (d : V) : Prop :=
  IsFormulaSet L (fstIdx d) ∧
  ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
    (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
    (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
      (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
    (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
      fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
    (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
      fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
    (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
      fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
    (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
    (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
    (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧
      (fstIdx d₁ = insert p s ∧ d₁ ∈ C) ∧ (fstIdx d₂ = insert (neg L p) s ∧ d₂ ∈ C)) ∨
    (∃ s p w, d = axm s p w ∧ p ∈ s ∧ IsSentence L p ∧ T.IsAxiomWitness w p) )

variable (T) in
private lemma phi_iff (C d : V) :
    Phi T {x | x ∈ C} d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s < d, ∃ p < d, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s < d, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
          (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧ fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        d = allIntro s p dp ∧ ^∀ p ∈ s ∧ fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
          fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        d = cutRule s p d₁ d₂ ∧
          (fstIdx d₁ = insert p s ∧ d₁ ∈ C) ∧ (fstIdx d₂ = insert (neg L p) s ∧ d₂ ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ w < d,
        d = axm s p w ∧ p ∈ s ∧ IsSentence L p ∧ T.IsAxiomWitness w p) ) := by
  constructor
  · rintro ⟨hs, H⟩
    apply And.intro hs
    rcases H with (⟨s, p, rfl, h⟩ | ⟨s, rfl, h⟩ | ⟨s, p, q, dp, dq, rfl, h⟩ |
      ⟨s, p, q, dpq, rfl, h⟩ |
      ⟨s, p, dp, rfl, h⟩ | ⟨s, p, t, dp, rfl, h⟩ | ⟨s, d', rfl, h⟩ | ⟨s, d', rfl, h⟩ |
      ⟨s, p, d₁, d₂, rfl, h⟩ | ⟨s, p, w, rfl, h⟩)
    · disj 1; exact ⟨s, by simp, p, by simp, rfl, h⟩
    · disj 2; exact ⟨s, by simp, rfl, h⟩
    · disj 3; exact ⟨s, by simp, p, by simp, q, by simp, dp, by simp, dq, by simp, rfl, h⟩
    · disj 4; exact ⟨s, by simp, p, by simp, q, by simp, dpq, by simp, rfl, h⟩
    · disj 5; exact ⟨s, by simp, p, by simp, dp, by simp, rfl, h⟩
    · disj 6; exact ⟨s, by simp, p, by simp, t, by simp, dp, by simp, rfl, h⟩
    · disj 7; exact ⟨s, by simp, d', by simp, rfl, h⟩
    · disj 8; exact ⟨s, by simp, d', by simp, rfl, h⟩
    · disj 9; exact ⟨s, by simp, p, by simp, d₁, by simp, d₂, by simp, rfl, h⟩
    · disj 10; exact ⟨s, by simp, p, by simp, w, by simp, rfl, h⟩
  · rintro ⟨hs, H⟩
    apply And.intro hs
    rcases H with (⟨s, _, p, _, rfl, h⟩ | ⟨s, _, rfl, h⟩ |
      ⟨s, _, p, _, q, _, dp, _, dq, _, rfl, h⟩ |
      ⟨s, _, p, _, q, _, dpq, _, rfl, h⟩ |
      ⟨s, _, p, _, dp, _, rfl, h⟩ | ⟨s, _, p, _, t, _, dp, _, rfl, h⟩ | ⟨s, _, d', _, rfl, h⟩ |
      ⟨s, _, d', _, rfl, h⟩ | ⟨s, _, p, _, d₁, _, d₂, _, rfl, h⟩ | ⟨s, _, p, _, w, _, h⟩)
    · disj 1; use s, p
    · disj 2; use s
    · disj 3; use s, p, q, dp, dq; exact ⟨rfl, h⟩
    · disj 4; use s, p, q, dpq; exact ⟨rfl, h⟩
    · disj 5; use s, p, dp; exact ⟨rfl, h⟩
    · disj 6; use s, p, t, dp; exact ⟨rfl, h⟩
    · disj 7; use s, d'; exact ⟨rfl, h⟩
    · disj 8; use s, d'; exact ⟨rfl, h⟩
    · disj 9; use s, p, d₁, d₂; exact ⟨rfl, h⟩
    · disj 10; use s, p, w

open LocallyDelta0 LocallyDelta0Function in
lemma phi_locallyDelta0 :
    LocallyDelta0 fun w : Fin 2 → V ↦ Phi T {x | x ∈ w 1} (w 0) := by
  have hv₀ := var (V := V) (0 : Fin 2)
  have hfs : LocallyDelta0 fun w : Fin 2 → V ↦ IsFormulaSet L (fstIdx (w 0)) :=
    isFormulaSet_locallyDelta0.pred_comp (fstIdx_locallyDelta0.comp₁ hv₀)
  have h₁ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, w 0 = axL s p ∧ p ∈ s ∧ neg L p ∈ s :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <|
      (eq (var 2) (pairing.comp₂ (var 1) (pairing.comp₂ (const 0) (var 0))).add_one).and <|
      (mem (var 0) (var 1)).and <| mem ((neg_locallyDelta0 (L := L)).comp₁ (var 0)) (var 1)
  have h₂ : LocallyDelta0 fun w : Fin 2 → V ↦ ∃ s < w 0, w 0 = verumIntro s ∧ ^⊤ ∈ s :=
    bexs_lt_function hv₀ <|
      (eq (var 1) (pairing.comp₂ (var 0) (pairing.comp₂ (const 1) (const 0))).add_one).and <|
      mem (const (^⊤ : V)) (var 0)
  have h₃ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, ∃ q < w 0, ∃ dp < w 0, ∃ dq < w 0,
        w 0 = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
          (fstIdx dp = insert p s ∧ dp ∈ w 1) ∧ (fstIdx dq = insert q s ∧ dq ∈ w 1) :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      bexs_lt_function (var 3) <| bexs_lt_function (var 4) <|
      (eq (var 5) (pairing.comp₂ (var 4) <| pairing.comp₂ (const 2) <| pairing.comp₂ (var 3) <|
        pairing.comp₂ (var 2) <| pairing.comp₂ (var 1) (var 0)).add_one).and <|
      (mem (qqAnd_locallyDelta0.comp₂ (var 3) (var 2)) (var 4)).and <|
      ((eq (fstIdx_locallyDelta0.comp₁ (var 1)) (insert.comp₂ (var 3) (var 4))).and
        (mem (var 1) (var 6))).and <|
      (eq (fstIdx_locallyDelta0.comp₁ (var 0)) (insert.comp₂ (var 2) (var 4))).and
        (mem (var 0) (var 6))
  have h₄ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, ∃ q < w 0, ∃ dpq < w 0,
        w 0 = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧ fstIdx dpq = insert p (insert q s) ∧
          dpq ∈ w 1 :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      bexs_lt_function (var 3) <|
      (eq (var 4) (pairing.comp₂ (var 3) <| pairing.comp₂ (const 3) <| pairing.comp₂ (var 2) <|
        pairing.comp₂ (var 1) (var 0)).add_one).and <|
      (mem (qqOr_locallyDelta0.comp₂ (var 2) (var 1)) (var 3)).and <|
      (eq (fstIdx_locallyDelta0.comp₁ (var 0))
        (insert.comp₂ (var 2) (insert.comp₂ (var 1) (var 3)))).and (mem (var 0) (var 5))
  have h₅ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, ∃ dp < w 0,
        w 0 = allIntro s p dp ∧ ^∀ p ∈ s ∧ fstIdx dp = insert (free L p) (setShift L s) ∧
          dp ∈ w 1 :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      (eq (var 3) (pairing.comp₂ (var 2) <| pairing.comp₂ (const 4) <|
        pairing.comp₂ (var 1) (var 0)).add_one).and <|
      (mem (qqAll_locallyDelta0.comp₁ (var 1)) (var 2)).and <|
      (eq (fstIdx_locallyDelta0.comp₁ (var 0)) <|
        insert.comp₂ ((free_locallyDelta0 (L := L)).comp₁ (var 1))
          ((setShift_locallyDelta0 (L := L)).comp₁ (var 2))).and <|
      mem (var 0) (var 4)
  have h₆ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, ∃ t < w 0, ∃ dp < w 0,
        w 0 = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
          fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ w 1 :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      bexs_lt_function (var 3) <|
      (eq (var 4) (pairing.comp₂ (var 3) <| pairing.comp₂ (const 5) <| pairing.comp₂ (var 2) <|
        pairing.comp₂ (var 1) (var 0)).add_one).and <|
      (mem (qqExs_locallyDelta0.comp₁ (var 2)) (var 3)).and <|
      ((isSemiterm_locallyDelta0 (L := L)).rel_comp₂ (const 0) (var 1)).and <|
      (eq (fstIdx_locallyDelta0.comp₁ (var 0)) <|
        insert.comp₂ ((substs1_locallyDelta0 (L := L)).comp₂ (var 1) (var 2)) (var 3)).and <|
      mem (var 0) (var 5)
  have h₇ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ d' < w 0, w 0 = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ w 1 := by
    have hsub := of_definable (R := fun w : Fin 2 → V ↦ w 0 ⊆ w 1) (by definability)
    exact bexs_lt_function hv₀ <| bexs_lt_function (var 1) <|
      (eq (var 2) (pairing.comp₂ (var 1) (pairing.comp₂ (const 6) (var 0))).add_one).and <|
      (hsub.comp₂ (fstIdx_locallyDelta0.comp₁ (var 0)) (var 1)).and (mem (var 0) (var 3))
  have h₈ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ d' < w 0, w 0 = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ w 1 :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <|
      (eq (var 2) (pairing.comp₂ (var 1) (pairing.comp₂ (const 7) (var 0))).add_one).and <|
      (eq (var 1) ((setShift_locallyDelta0 (L := L)).comp₁ <|
        fstIdx_locallyDelta0.comp₁ (var 0))).and <|
      mem (var 0) (var 3)
  have h₉ : LocallyDelta0 fun w : Fin 2 → V ↦
      ∃ s < w 0, ∃ p < w 0, ∃ d₁ < w 0, ∃ d₂ < w 0,
        w 0 = cutRule s p d₁ d₂ ∧ (fstIdx d₁ = insert p s ∧ d₁ ∈ w 1) ∧
          (fstIdx d₂ = insert (neg L p) s ∧ d₂ ∈ w 1) :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      bexs_lt_function (var 3) <|
      (eq (var 4) (pairing.comp₂ (var 3) <| pairing.comp₂ (const 8) <| pairing.comp₂ (var 2) <|
        pairing.comp₂ (var 1) (var 0)).add_one).and <|
      ((eq (fstIdx_locallyDelta0.comp₁ (var 1)) (insert.comp₂ (var 2) (var 3))).and
        (mem (var 1) (var 5))).and <|
      (eq (fstIdx_locallyDelta0.comp₁ (var 0)) <|
        insert.comp₂ ((neg_locallyDelta0 (L := L)).comp₁ (var 2)) (var 3)).and <|
      mem (var 0) (var 5)
  have h₁₀ : LocallyDelta0 fun w : Fin 2 → V ↦ ∃ s < w 0, ∃ p < w 0, ∃ x < w 0,
      w 0 = axm s p x ∧ p ∈ s ∧ IsSentence L p ∧ T.IsAxiomWitness x p :=
    bexs_lt_function hv₀ <| bexs_lt_function (var 1) <| bexs_lt_function (var 2) <|
      (eq (var 3) (pairing.comp₂ (var 2) <| pairing.comp₂ (const 9) <|
        pairing.comp₂ (var 1) (var 0)).add_one).and <|
      (mem (var 1) (var 2)).and <|
      (isSentence_locallyDelta0.pred_comp (var 1)).and <|
      LocallyDelta0.rel_comp₂ (.of_definable (Theory.IsAxiomWitness.definable _)) (var 0) (var 1)
  exact (hfs.and <| h₁.or <| h₂.or <| h₃.or <| h₄.or <| h₅.or <| h₆.or <| h₇.or <| h₈.or <|
    h₉.or h₁₀).of_iff fun w ↦ phi_iff T (w 1) (w 0)

variable (T) in
open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation (blueprint) in
/-- The construction of the codes of derivations from the axioms of `T`. -/
def construction : Fixpoint.Construction V (blueprint T) where
  Φ := fun _ ↦ Phi T
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, Bounding.HierarchySymbol.Semiformula.val_sigma]
    · intro v
      simp [phi_iff, blueprint, Bounding.HierarchySymbol.Semiformula.val_sigma]
  monotone := by
    rintro C C' hC _ d ⟨hs, H⟩
    apply And.intro hs
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ |
      ⟨s, p, dp, rfl, hp, h, hdC⟩ | ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C⟩, ⟨h₂, hd₂C⟩⟩ |
      ⟨s, p, w, h⟩)
    · disj 1; exact h
    · disj 2; exact h
    · disj 3; exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hC hpC⟩, ⟨hq, hC hqC⟩⟩
    · disj 4; exact ⟨s, p, q, dpq, rfl, hpq, h, hC hdC⟩
    · disj 5; exact ⟨s, p, dp, rfl, hp, h, hC hdC⟩
    · disj 6; exact ⟨s, p, t, dp, rfl, hp, ht, h, hC hdC⟩
    · disj 7; exact ⟨s, d', rfl, ss, hC hdC⟩
    · disj 8; exact ⟨s, d', rfl, ss, hC hdC⟩
    · disj 9; exact ⟨s, p, d₁, d₂, rfl, ⟨h₁, hC hd₁C⟩, ⟨h₂, hC hd₂C⟩⟩
    · disj 10; exact ⟨s, p, w, h⟩
  Φ_locallyDelta0 := phi_locallyDelta0

instance : (construction T).StrongFinite V where
  strong_finite := by
    rintro C _ d ⟨hs, H⟩
    apply And.intro hs
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ |
      ⟨s, p, dp, rfl, hp, h, hdC⟩ | ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C⟩, ⟨h₂, hd₂C⟩⟩ |
      ⟨s, p, w, h⟩)
    · disj 1; exact h
    · disj 2; exact h
    · disj 3; exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC, by simp⟩, ⟨hq, hqC, by simp⟩⟩
    · disj 4; exact ⟨s, p, q, dpq, rfl, hpq, h, hdC, by simp⟩
    · disj 5; exact ⟨s, p, dp, rfl, hp, h, hdC, by simp⟩
    · disj 6; exact ⟨s, p, t, dp, rfl, hp, ht, h, hdC, by simp⟩
    · disj 7; exact ⟨s, d', rfl, ss, hdC, by simp⟩
    · disj 8; exact ⟨s, d', rfl, ss, hdC, by simp⟩
    · disj 9; exact ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C, by simp⟩, ⟨h₂, hd₂C, by simp⟩⟩
    · disj 10; exact ⟨s, p, w, h⟩

end Derivation

variable (T) in
/-- The predicate that `d` is the code of a derivation from the axioms of `T`. -/
def Derivation : V → Prop := (Derivation.construction T).Fixpoint ![]

variable (T) in
/-- The predicate that `d` is the code of a derivation of the set `s` from the axioms of `T`. -/
def DerivationOf (d s : V) : Prop := fstIdx d = s ∧ Derivation T d

variable (T) in
/-- The predicate that the set `s` has a derivation from the axioms of `T`. -/
def Derivable (s : V) : Prop := ∃ d, DerivationOf T d s

variable (T) in
/-- The predicate that `d` is the code of a proof of `φ` from the axioms of `T`. -/
def Proof (d φ : V) : Prop := DerivationOf T d {φ}

variable (T) in
/-- The predicate that `φ` has a proof from the axioms of `T`. -/
def Provable (φ : V) : Prop := ∃ d, Proof T d φ

section

open _root_.FFL.FirstOrder.Arithmetic.Bootstrapping (derivation derivationOf derivable proof
  provable)

instance Derivation.defined : 𝚫ᴬ₁-Predicate[V] Derivation T via derivation T :=
  (Derivation.construction T).fixpoint_definedΔ₁

instance Derivation.definable : 𝚫ᴬ₁-Predicate[V] Derivation T := Derivation.defined.to_definable

instance Derivation.definable' : Γᴬ_[m + 1]-Predicate[V] Derivation T :=
  Derivation.definable.of_deltaOne

instance DerivationOf.defined : 𝚫ᴬ₁-Relation[V] DerivationOf T via derivationOf T := .mk
  ⟨by intro v; simp [derivationOf],
    by intro v; simp [derivationOf, eq_comm (b := fstIdx (v 0))]; rfl⟩

instance DerivationOf.definable : 𝚫ᴬ₁-Relation[V] DerivationOf T :=
  DerivationOf.defined.to_definable

instance DerivationOf.definable' : Γᴬ_[m + 1]-Relation[V] DerivationOf T :=
  DerivationOf.definable.of_deltaOne

instance Derivable.defined : 𝚺ᴬ₁-Predicate[V] Derivable T via derivable T :=
  .mk fun v ↦ by simp [derivable, Derivable]

instance Derivable.definable : 𝚺ᴬ₁-Predicate[V] Derivable T := Derivable.defined.to_definable

instance Derivable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Derivable T := Derivable.definable

instance Proof.defined : 𝚫ᴬ₁-Relation[V] Proof T via proof T := .mk
  ⟨by intro v; simp [proof], by intro v; simp [Proof, proof, singleton_eq_insert, emptyset_def]⟩

instance Proof.definable : 𝚫ᴬ₁-Relation[V] Proof T := Proof.defined.to_definable

instance Proof.definable' : Γᴬ_[m + 1]-Relation[V] Proof T :=
  Proof.definable.of_deltaOne

instance Provable.defined : 𝚺ᴬ₁-Predicate[V] Provable T via provable T :=
  .mk fun v ↦ by simp [provable, Provable]

instance Provable.definable : 𝚺ᴬ₁-Predicate[V] Provable T := Provable.defined.to_definable

instance Provable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Provable T := Provable.definable

end

lemma derivation_locallyDelta0 : LocallyDelta0Pred (Derivation (V := V) T) :=
  (Derivation.construction T).fixpoint_locallyDelta0.of_iff fun w ↦
    iff_of_eq <| congrArg (fun u ↦ (Derivation.construction T).Fixpoint u (w 0))
      (Subsingleton.elim _ _)

namespace Derivation

lemma case_iff :
    Derivation T d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s p, d = Bootstrapping.axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        DerivationOf T dp (insert p s) ∧ DerivationOf T dq (insert q s)) ∨
      (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
        DerivationOf T dpq (insert p (insert q s))) ∨
      (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
        DerivationOf T dp (insert (free L p) (setShift L s))) ∨
      (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        DerivationOf T dp (insert (substs1 L t p) s)) ∨
      (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ Derivation T d') ∨
      (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ Derivation T d') ∨
      (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧
        DerivationOf T d₁ (insert p s) ∧ DerivationOf T d₂ (insert (neg L p) s)) ∨
      (∃ s p w, d = axm s p w ∧ p ∈ s ∧ IsSentence L p ∧ T.IsAxiomWitness w p) ) :=
  (construction T).case

alias ⟨case, mk⟩ := case_iff

lemma isFormulaSet (h : Derivation T d) : IsFormulaSet L (fstIdx d) :=
  (h : Derivation T d).case.1

lemma
    _root_.FFL.FirstOrder.Arithmetic.EA.Bootstrapping.DerivationOf.isFormulaSet
    (h : DerivationOf T d s) : IsFormulaSet L s := by
  simpa [h.1] using h.2.case.1

lemma axL (hs : IsFormulaSet L s) (h : p ∈ s) (hn : neg L p ∈ s) : Derivation T (axL s p) :=
  Bootstrapping.Derivation.mk ⟨by simpa using hs, by disj 1; use s, p⟩

lemma verumIntro (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) : Derivation T (verumIntro s) :=
  Bootstrapping.Derivation.mk ⟨by simpa using hs, by disj 2; use s⟩

lemma andIntro {dq : V} (h : p ^⋏ q ∈ s) (hdp : DerivationOf T dp (insert p s))
    (hdq : DerivationOf T dq (insert q s)) :
    Derivation T (andIntro s p q dp dq) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_andIntro]; intro r hr; exact hdp.isFormulaSet r (by simp [hr]),
      by disj 3; use s, p, q, dp, dq⟩

lemma orIntro {dpq : V} (h : p ^⋎ q ∈ s) (hdpq : DerivationOf T dpq (insert p (insert q s))) :
    Derivation T (orIntro s p q dpq) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_orIntro]; intro r hr; exact hdpq.isFormulaSet r (by simp [hr]),
      by disj 4; use s, p, q, dpq⟩

lemma allIntro (h : ^∀ p ∈ s) (hdp : DerivationOf T dp (insert (free L p) (setShift L s))) :
    Derivation T (allIntro s p dp) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_allIntro]; intro q hq; simpa using
          hdp.isFormulaSet (shift L q) (by simp [shift_mem_setShift hq]),
      by disj 5; use s, p, dp⟩

lemma exsIntro (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hdp : DerivationOf T dp (insert (substs1 L t p) s)) :
    Derivation T (exsIntro s p t dp) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_exsIntro]; intro q hq; exact hdp.isFormulaSet q (by simp [hq]),
      by disj 6; use s, p, t, dp⟩

lemma wkRule (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : DerivationOf T d s') :
    Derivation T (wkRule s d) :=
  Bootstrapping.Derivation.mk
    ⟨by simpa using hs, by disj 7; exact ⟨s, d, rfl, by simp [hd.1, h], hd.2⟩⟩

lemma shiftRule (hd : DerivationOf T d s) : Derivation T (shiftRule (setShift L s) d) :=
  Bootstrapping.Derivation.mk
    ⟨by simp [hd.isFormulaSet], by disj 8; exact ⟨setShift L s, d, rfl, by simp [hd.1], hd.2⟩⟩

lemma cutRule {d₁ d₂ : V} (hd₁ : DerivationOf T d₁ (insert p s))
    (hd₂ : DerivationOf T d₂ (insert (neg L p) s)) :
    Derivation T (cutRule s p d₁ d₂) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_cutRule]; intro q hq; exact hd₁.isFormulaSet q (by simp [hq]),
      by disj 9; use s, p, d₁, d₂⟩

lemma axm {w : V} (hs : IsFormulaSet L s) (hp : p ∈ s) (hσ : IsSentence L p)
    (hw : T.IsAxiomWitness w p) : Derivation T (axm s p w) :=
  Bootstrapping.Derivation.mk
    ⟨by simpa using hs, by disj 10; use s, p, w⟩

@[elab_as_elim]
lemma induction {motive : (d : V) → Derivation T d → Prop}
    (definable : LocallyDelta0Pred fun d ↦ ∀ h : Derivation T d, motive d h)
    (hAxL : ∀ s (hs : IsFormulaSet L s) p (hp : p ∈ s) (hn : neg L p ∈ s),
      motive (Bootstrapping.axL s p) (.axL hs hp hn))
    (hVerumIntro : ∀ s (hs : IsFormulaSet L s) (h : ^⊤ ∈ s),
      motive (Bootstrapping.verumIntro s) (.verumIntro hs h))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq (h : p ^⋏ q ∈ s)
      (hdp : DerivationOf T dp (insert p s)) (hdq : DerivationOf T dq (insert q s)),
      motive dp hdp.2 → motive dq hdq.2 →
        motive (Bootstrapping.andIntro s p q dp dq) (.andIntro h hdp hdq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d (h : p ^⋎ q ∈ s)
      (hd : DerivationOf T d (insert p (insert q s))),
      motive d hd.2 → motive (Bootstrapping.orIntro s p q d) (.orIntro h hd))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d (h : ^∀ p ∈ s)
      (hd : DerivationOf T d (insert (free L p) (setShift L s))),
      motive d hd.2 → motive (Bootstrapping.allIntro s p d) (.allIntro h hd))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d (h : ^∃ p ∈ s) (ht : IsTerm L t)
      (hd : DerivationOf T d (insert (substs1 L t p) s)),
      motive d hd.2 → motive (Bootstrapping.exsIntro s p t d) (.exsIntro h ht hd))
    (hWk : ∀ s (hs : IsFormulaSet L s) d (h : fstIdx d ⊆ s) (hd : Derivation T d),
      motive d hd → motive (Bootstrapping.wkRule s d) (.wkRule hs h ⟨rfl, hd⟩))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d (h : s = setShift L (fstIdx d)) (hd : Derivation T d),
      motive d hd → motive (Bootstrapping.shiftRule s d) (by subst h; exact .shiftRule ⟨rfl, hd⟩))
    (hCut : ∀ s, IsFormulaSet L s → ∀ p d₁ d₂ (hd₁ : DerivationOf T d₁ (insert p s))
      (hd₂ : DerivationOf T d₂ (insert (neg L p) s)),
      motive d₁ hd₁.2 → motive d₂ hd₂.2 →
        motive (Bootstrapping.cutRule s p d₁ d₂) (.cutRule hd₁ hd₂))
    (hRoot : ∀ s (hs : IsFormulaSet L s) p w (hp : p ∈ s) (hσ : IsSentence L p)
      (hw : T.IsAxiomWitness w p), motive (Bootstrapping.axm s p w) (.axm hs hp hσ hw))
    {d : V} (hd : Derivation T d) : motive d hd :=
  (construction T).induction (v := ![]) definable (by
    intro C hC ih d hd _
    rcases hd with ⟨hds,
      (⟨s, p, rfl, hps, hnps⟩ | ⟨s, rfl, hs⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, h₁, h₂⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h, hd⟩ | ⟨s, p, t, d, rfl, hp, ht, h, hd⟩ |
        ⟨s, d, rfl, h, hd⟩ | ⟨s, d, rfl, h, hd⟩ |
        ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁⟩, ⟨h₂, hd₂⟩⟩ | ⟨s, p, w, rfl, hs, hσ, hw⟩)⟩
    · exact hAxL s (by simpa using hds) p hps hnps
    · exact hVerumIntro s (by simpa using hds) hs
    · exact hAnd s (by simpa using hds) p q dp dq hpq ⟨h₁.1, hC dp h₁.2⟩ ⟨h₂.1, hC dq h₂.2⟩
        (ih dp h₁.2) (ih dq h₂.2)
    · exact hOr s (by simpa using hds) p q d hpq ⟨h.1, hC d h.2⟩ (ih d h.2)
    · exact hAll s (by simpa using hds) p d hp ⟨h, hC d hd⟩ (ih d hd)
    · exact hExs s (by simpa using hds) p t d hp ht ⟨h, hC d hd⟩ (ih d hd)
    · exact hWk s (by simpa using hds) d h (hC d hd) (ih d hd)
    · exact hShift s (by simpa using hds) d h (hC d hd) (ih d hd)
    · exact hCut s (by simpa using hds) p d₁ d₂ ⟨h₁, hC d₁ hd₁⟩ ⟨h₂, hC d₂ hd₂⟩
        (ih d₁ hd₁) (ih d₂ hd₂)
    · exact hRoot s (by simpa using hds) p w hs hσ hw) hd

lemma of_ss (h : ∀ w p : V, T.IsAxiomWitness w p → U.IsAxiomWitness w p) (hd : Derivation T d) :
    Derivation U d := by
  induction hd using Bootstrapping.Derivation.induction with
  | definable => exact derivation_locallyDelta0.imp derivation_locallyDelta0
  | hAxL s hs p hp hn => exact Derivation.axL hs hp hn
  | hVerumIntro s hs hv => exact Derivation.verumIntro hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    exact Derivation.andIntro hpq ⟨hdp.1, ihp⟩ ⟨hdq.1, ihq⟩
  | hOr s _ p q d hpq hd ih => exact Derivation.orIntro hpq ⟨hd.1, ih⟩
  | hAll s _ p d hp hd ih => exact Derivation.allIntro hp ⟨hd.1, ih⟩
  | hExs s _ p t d hp ht hd ih => exact Derivation.exsIntro hp ht ⟨hd.1, ih⟩
  | hWk s hs d h _ ih => exact Derivation.wkRule hs h ⟨rfl, ih⟩
  | hShift s hs d h _ ih => subst h; exact Derivation.shiftRule ⟨rfl, ih⟩
  | hCut s _ p d₁ d₂ h₁ h₂ ih₁ ih₂ => exact Derivation.cutRule ⟨h₁.1, ih₁⟩ ⟨h₂.1, ih₂⟩
  | hRoot s hs p w hps hσ hw => exact Derivation.axm hs hps hσ (h w p hw)

end Derivation

namespace Derivable

lemma isFormulaSet (h : Derivable T s) : IsFormulaSet L s := by
  rcases h with ⟨d, hd⟩; exact hd.isFormulaSet

lemma em (hs : IsFormulaSet L s) (p) (h : p ∈ s) (hn : neg L p ∈ s) :
    Derivable T s := ⟨axL s p, by simp, Derivation.axL hs h hn⟩

lemma verum (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) :
    Derivable T s := ⟨verumIntro s, by simp, Derivation.verumIntro hs h⟩

lemma and_m (h : p ^⋏ q ∈ s) (hp : Derivable T (insert p s)) (hq : Derivable T (insert q s)) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩; rcases hq with ⟨dq, hdq⟩
  exact ⟨andIntro s p q dp dq, by simp, Derivation.andIntro h hdp hdq⟩

lemma or_m (h : p ^⋎ q ∈ s) (hpq : Derivable T (insert p (insert q s))) : Derivable T s := by
  rcases hpq with ⟨dpq, hdpq⟩
  exact ⟨orIntro s p q dpq, by simp, Derivation.orIntro h hdpq⟩

lemma all_m (h : ^∀ p ∈ s) (hp : Derivable T (insert (free L p) (setShift L s))) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩
  exact ⟨allIntro s p dp, by simp, Derivation.allIntro h hdp⟩

lemma ex_m (h : ^∃ p ∈ s) (ht : IsTerm L t) (hp : Derivable T (insert (substs1 L t p) s)) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩
  exact ⟨exsIntro s p t dp, by simp, Derivation.exsIntro h ht hdp⟩

lemma wk (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : Derivable T s') : Derivable T s := by
  rcases hd with ⟨d, hd⟩
  exact ⟨wkRule s d, by simp, Derivation.wkRule hs h hd⟩

lemma shift (hd : Derivable T s) : Derivable T (setShift L s) := by
  rcases hd with ⟨d, hd⟩
  exact ⟨shiftRule (setShift L s) d, by simp, Derivation.shiftRule hd⟩

lemma ofSetEq (h : ∀ x, x ∈ s' ↔ x ∈ s) (hd : Derivable T s') : Derivable T s := by
  rw [← mem_ext h]
  exact hd

lemma exchange (h : Derivable T (insert p <| insert q s)) :
    Derivable T (insert q <| insert p s) := h.ofSetEq (fun x ↦ by grind [mem_bitInsert_iff])

lemma cut (p) (hd₁ : Derivable T (insert p s)) (hd₂ : Derivable T (insert (neg L p) s)) :
    Derivable T s := by
  rcases hd₁ with ⟨d₁, hd₁⟩; rcases hd₂ with ⟨d₂, hd₂⟩
  exact ⟨cutRule s p d₁ d₂, by simp, Derivation.cutRule hd₁ hd₂⟩

lemma by_axm (hs : IsFormulaSet L s) (p) (hp : p ∈ s) (hσ : IsSentence L p)
    (hT : p ∈ T.axiomClass) : Derivable T s := by
  obtain ⟨w, hw⟩ := Theory.mem_axiomClass_iff.mp hT
  exact ⟨Bootstrapping.axm s p w, by simp, Derivation.axm hs hp hσ hw⟩

lemma of_ss (h : ∀ w p : V, T.IsAxiomWitness w p → U.IsAxiomWitness w p) :
    Derivable T s → Derivable U s := by
  rintro ⟨d, hd⟩; exact ⟨d, hd.1, hd.2.of_ss h⟩

lemma and (hp : Derivable T (insert p s)) (hq : Derivable T (insert q s)) :
    Derivable T (insert (p ^⋏ q) s) :=
  and_m (p := p) (q := q) (by simp)
    (wk (by simp [hp.isFormulaSet.insert, hq.isFormulaSet.insert])
      (insert_subset_insert_of_subset _ <| by simp) hp)
    (wk (by simp [hp.isFormulaSet.insert, hq.isFormulaSet.insert])
      (insert_subset_insert_of_subset _ <| by simp) hq)

lemma or (hpq : Derivable T (insert p (insert q s))) : Derivable T (insert (p ^⋎ q) s) :=
  or_m (p := p) (q := q) (by simp)
    (wk (by simp [hpq.isFormulaSet.insert, hpq.isFormulaSet.insert.2.insert])
      (insert_subset_insert_of_subset _ <| insert_subset_insert_of_subset _ <| by simp) hpq)

lemma all (hp : IsSemiformula L 1 p) (dp : Derivable T (insert (free L p) (setShift L s))) :
    Derivable T (insert (^∀ p) s) :=
  all_m (p := p) (by simp)
    (wk (by simp [hp, by simpa using dp.isFormulaSet]) (by intro x; simp; tauto) dp)

lemma exs (hp : IsSemiformula L 1 p) (ht : IsTerm L t)
    (dp : Derivable T (insert (substs1 L t p) s)) : Derivable T (insert (^∃ p) s) :=
  ex_m (p := p) (by simp) ht <|
    wk (by simp [hp, by simpa using dp.isFormulaSet]) (by intro x; grind [mem_bitInsert_iff]) dp

end Derivable

lemma internal_provable_iff_internal_derivable {φ : V} :
    Provable T φ ↔ Derivable T (insert φ ∅ : V) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using! hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using! hb⟩

alias ⟨Provable.toDerivable, Derivable.toProvable⟩ := internal_provable_iff_internal_derivable

end EA.Bootstrapping
end FFL.FirstOrder.Arithmetic
