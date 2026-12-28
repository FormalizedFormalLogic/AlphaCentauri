module

public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
# Extending a language by constants

Languages, formulas and structures extended by new constant symbols.
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula

universe u

section

variable {L : Language} {ι : Type*} {k : ℕ}

/-- The new constant symbol `i` of `L.add (Language.constant ι)`. -/
def cst {ξ n} (i : ι) : Semiterm (L.add (Language.constant ι)) ξ n :=
  Semiterm.func (arity := 0) (Sum.inr (Language.Constant.Func.const i)) ![]

/-- `φ` as a sentence of `L` extended by `k` constants, with its bound variables filled by the
constants. -/
def lift (φ : Semisentence L k) : Sentence (L.add (Language.constant (Fin k))) :=
  Rew.subst cst ▹ Semiformula.lMap (Language.Hom.add₁ L (Language.constant (Fin k))) φ

/-- `φ` as a formula of `L` extended by constants indexed by `ι`, with its free variables replaced
by the constants. -/
def liftParameters (φ : Semiformula L ι k) : Semisentence (L.add (Language.constant ι)) k :=
  Rew.rewrite cst ▹ Semiformula.lMap (Language.Hom.add₁ L (Language.constant ι)) φ

lemma rew_cst {ξ₁ ξ₂ n₁ n₂} (ω : Rew (L.add (Language.constant ι)) ξ₁ n₁ ξ₂ n₂) (i : ι) :
    ω (cst i) = cst i :=
  (Rew.func ω _ _).trans <| congrArg _ <| Subsingleton.elim _ _

lemma liftParameters_surjective :
    Function.Surjective (liftParameters (L := L) (ι := ι) (k := k)) := by
  have ht {n : ℕ} (t : Semiterm (L.add (Language.constant ι)) Empty n) : ∃ u : Semiterm L ι n,
      Rew.rewrite cst (u.lMap (Language.Hom.add₁ L (Language.constant ι))) = t := by
    induction t with
    | bvar i => exact ⟨#i, by simp⟩
    | fvar x => exact x.elim
    | func f v ih =>
      choose u hu using ih
      obtain rfl := funext hu
      rcases f with f | ⟨⟨i⟩⟩
      · exact ⟨.func f u, rfl⟩
      · exact ⟨&i, by simp [cst, Matrix.empty_eq]⟩
  intro φ
  induction φ using Semiformula.rec' with
  | hverum => exact ⟨⊤, by simp [liftParameters]⟩
  | hfalsum => exact ⟨⊥, by simp [liftParameters]⟩
  | hrel r v =>
    choose u hu using fun i ↦ ht (v i)
    obtain rfl := funext hu
    rcases r with r | r
    · exact ⟨.rel r u, rfl⟩
    · exact r.elim
  | hnrel r v =>
    choose u hu using fun i ↦ ht (v i)
    obtain rfl := funext hu
    rcases r with r | r
    · exact ⟨.nrel r u, rfl⟩
    · exact r.elim
  | hand φ ψ ihφ ihψ =>
    obtain ⟨φ, rfl⟩ := ihφ
    obtain ⟨ψ, rfl⟩ := ihψ
    exact ⟨φ ⋏ ψ, by simp [liftParameters]⟩
  | hor φ ψ ihφ ihψ =>
    obtain ⟨φ, rfl⟩ := ihφ
    obtain ⟨ψ, rfl⟩ := ihψ
    exact ⟨φ ⋎ ψ, by simp [liftParameters]⟩
  | hall φ ih =>
    obtain ⟨φ, rfl⟩ := ih
    exact ⟨∀¹ φ, by simp [liftParameters, Rew.q_rewrite, Function.comp_def, rew_cst]⟩
  | hexs φ ih =>
    obtain ⟨φ, rfl⟩ := ih
    exact ⟨∃¹ φ, by simp [liftParameters, Rew.q_rewrite, Function.comp_def, rew_cst]⟩

section

variable (M : Type u) [Tarski.Structure L M] (a : ι → M)

/-- The structure for `L.add (Language.constant ι)` on `M` reading the constant `i` as `a i`. -/
abbrev structureOfTuple : Tarski.Structure (L.add (Language.constant ι)) M :=
  letI : Tarski.Structure (Language.constant ι) M :=
    { func := fun _ c _ ↦ match c with | .const i => a i
      rel := fun _ r _ ↦ r.elim }
  Tarski.Structure.add L (Language.constant ι) M

@[simp]
lemma eval_strucOfTuple_liftParameters (φ : Semiformula L ι k) (e : Fin k → M) :
    (liftParameters φ).Eval (s := structureOfTuple M a) e Empty.elim ↔ φ.Eval e a := by
  rw [liftParameters, eval_rew]
  simp only [Function.comp_def, Rew.rewrite_bvar, Rew.rewrite_fvar,
    Tarski.Structure.eval_lMap_add₁]
  exact Iff.rfl

variable [Nonempty M]

/-- `M` as a structure for `L.add (Language.constant ι)`, reading the constant `i` as `a i`. -/
abbrev strucOfTuple : Tarski.Struc (L.add (Language.constant ι)) := (structureOfTuple M a).toStruc

@[simp]
lemma strucOfTuple_models_lift_iff (a : Fin k → M) (φ : Semisentence L k) :
    strucOfTuple M a ⊧ lift φ ↔ φ.Evalb a := by
  simp only [lift, strucOfTuple, models_iff, Semiformula.Realize, eval_substs,
    Tarski.Structure.eval_lMap_add₁]
  exact Iff.rfl

omit [Nonempty M] in
lemma structureOfTuple_eq [L.Eq] [Tarski.Structure.Eq L M] :
    letI : Tarski.Structure (L.add (Language.constant ι)) M := structureOfTuple M a
    Tarski.Structure.Eq (L.add (Language.constant ι)) M :=
  letI : Tarski.Structure (L.add (Language.constant ι)) M := structureOfTuple M a
  ⟨fun x y ↦ Tarski.Structure.Eq.eq (L := L) x y⟩

lemma strucOfTuple_models_eq [L.Eq] [Tarski.Structure.Eq L M] :
    strucOfTuple M a ⊧* 𝗘𝗤 (L.add (Language.constant ι)) := by
  let s : Tarski.Structure (L.add (Language.constant ι)) M := structureOfTuple M a
  have : Tarski.Structure.Eq (L.add (Language.constant ι)) M := structureOfTuple_eq M a
  change M↓[L.add (Language.constant ι)] ⊧* 𝗘𝗤 (L.add (Language.constant ι))
  infer_instance

lemma strucOfTuple_models_lMap_image {T : Theory L} (h : M↓[L] ⊧* T) :
    strucOfTuple M a ⊧* Semiformula.lMap (Language.Hom.add₁ L (Language.constant ι)) '' T := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨σ, hσ, rfl⟩
  simpa [strucOfTuple, models_iff, Semiformula.Realize] using Semantics.modelsSet_iff.mp h hσ

end

section

variable (N : Tarski.Struc (L.add (Language.constant ι)))

/-- The reduct of `N` to `L`. -/
abbrev Tarski.Struc.reduct : Tarski.Struc L :=
  (N.struc.lMap (Language.Hom.add₁ L (Language.constant ι))).toStruc

/-- The element of `N` named by the constant `i`. -/
noncomputable def Tarski.Struc.cstVal (i : ι) : N :=
  Semiterm.valb ![] (cst (L := L) i : Semiterm (L.add (Language.constant ι)) Empty 0)

lemma Tarski.Struc.models_lMap_iff (σ : Sentence L) :
    N ⊧ Semiformula.lMap (Language.Hom.add₁ L (Language.constant ι)) σ ↔ N.reduct ⊧ σ :=
  Semiformula.models_lMap

lemma Tarski.Struc.models_lift_iff (N : Tarski.Struc (L.add (Language.constant (Fin k))))
    (φ : Semisentence L k) : N ⊧ lift φ ↔ φ.Evalb (s := N.reduct.struc) N.cstVal := by
  change (lift φ).Eval ![] Empty.elim ↔ _
  simp only [lift, eval_substs, Semiformula.eval_lMap]
  exact Iff.rfl

lemma Tarski.Struc.eval_liftParameters_iff (φ : Semiformula L ι k) (e : Fin k → N) :
    (liftParameters φ).Eval e Empty.elim ↔ φ.Eval (s := N.reduct.struc) e N.cstVal := by
  have h₁ (i : ι) : (cst (L := L) i).val e Empty.elim = N.cstVal i :=
    congrArg (Tarski.Structure.func _) (Subsingleton.elim _ _)
  simp only [liftParameters, eval_rew, eval_lMap, Function.comp_def, Rew.rewrite_bvar,
    Rew.rewrite_fvar, h₁]
  exact Iff.rfl

end

end

/-! ## The language of ordered rings with finitely many extra constants -/

/-- `ℒₒᵣ` extended by `k` new constant symbols. -/
abbrev Language.oringConst (k : ℕ) : Language := Language.add ℒₒᵣ (Language.constant (Fin k))

namespace Arithmetic

variable {k : ℕ}

section

/-- A closed term of `ℒₒᵣ` in `k` variables dominating every such term with code below `n`. -/
def dominatingTerm (k : ℕ) : ℕ → ClosedSemiterm ℒₒᵣ k
  | 0 => ‘0’
  | n + 1 => ‘!!(dominatingTerm k n) + !!((Encodable.decode n).getD ‘0’)’

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma valb_le_valb_dominatingTerm {n : ℕ} {t : ClosedSemiterm ℒₒᵣ k}
    (ht : Encodable.encode t < n) (e : Fin k → M) : t.valb e ≤ (dominatingTerm k n).valb e := by
  induction n with
  | zero => simp at ht
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · exact le_trans (ih h) (by simp [dominatingTerm])
    · have : (Encodable.decode n : Option (ClosedSemiterm ℒₒᵣ k)) = some t :=
        h ▸ Encodable.encodek t
      simp [dominatingTerm, this]

end

variable {T : Theory (Language.oringConst k)} [𝗘𝗤 (Language.oringConst k) ⪯ T]
  (sat : Semantics.Satisfiable (Tarski.Struc (Language.oringConst k)) T)

/-- The tuple of elements of `ModelOfSatEq sat` named by the adjoined constants. -/
noncomputable def cstVal (i : Fin k) : ModelOfSatEq sat := Semiterm.valb ![] (cst (L := ℒₒᵣ) i)

lemma reduct_eq :
    (ModelOfSatEq.struc sat).lMap (Language.Hom.add₁ ℒₒᵣ (Language.constant (Fin k))) =
      standardModel (ModelOfSatEq sat) :=
  letI s : Tarski.Structure ℒₒᵣ (ModelOfSatEq sat) :=
    (ModelOfSatEq.struc sat).lMap (Language.Hom.add₁ ℒₒᵣ (Language.constant (Fin k)))
  have : Tarski.Structure.Zero ℒₒᵣ (ModelOfSatEq sat) := ⟨rfl⟩
  have : Tarski.Structure.One ℒₒᵣ (ModelOfSatEq sat) := ⟨rfl⟩
  have : Tarski.Structure.Add ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩
  have : Tarski.Structure.Mul ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ rfl⟩
  have : Tarski.Structure.Eq ℒₒᵣ (ModelOfSatEq sat) :=
    ⟨fun _ _ ↦ by
      simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq, Matrix.fun_eq_vec_two]⟩
  have : Tarski.Structure.LT ℒₒᵣ (ModelOfSatEq sat) := ⟨fun _ _ ↦ iff_of_eq rfl⟩
  standardModel_unique _ _

lemma models_lift_iff (φ : ArithmeticSemisentence k) :
    (ModelOfSatEq sat)↓[Language.oringConst k] ⊧ lift φ ↔ φ.Evalb (cstVal sat) := by
  simp only [lift, models_iff, Semiformula.Realize, eval_substs, Semiformula.eval_lMap]
  rw [reduct_eq]
  exact Iff.rfl

lemma models_of_lMap_image_subset {U : ArithmeticTheory}
    (h : Semiformula.lMap (Language.Hom.add₁ ℒₒᵣ (Language.constant (Fin k))) '' U ⊆ T) :
    (ModelOfSatEq sat)↓[ℒₒᵣ] ⊧* U := ⟨fun _ hσ ↦
  reduct_eq sat ▸ Semiformula.models_lMap.mp
    ((ModelOfSatEq.models sat).models _ (h (Set.mem_image_of_mem _ hσ)))⟩

end Arithmetic

end FFL.FirstOrder
