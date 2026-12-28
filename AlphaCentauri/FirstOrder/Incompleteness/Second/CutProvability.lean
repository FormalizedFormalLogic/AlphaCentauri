module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.D3
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound
public import Foundation.FirstOrder.Incompleteness.Consistency
/-! # Provability along closed cuts in models of `𝗜𝚺₀` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.Entailment

variable (U : ArithmeticTheory) [U.Presentation 𝚺 1] {k : ℕ}

private instance : 𝗕𝚺₁ ⪯ 𝗘𝗔 ∪ 𝗕𝚺₁ := WeakerThan.ofSubset Set.subset_union_right

/-- A bounded matrix `φ₀(w, x⃗)` of the `𝚺ᴬ₁` formula `φ`: `𝗘𝗔 ∪ 𝗕𝚺₁` proves `φ(x⃗)` if and only if
`∃ w, φ₀(w, x⃗)`. -/
noncomputable def sigmaOneMatrix (φ : 𝚺ᴬ₁.Semisentence k) : ℬ[<, ℒₒᵣ].Semisentence (k + 1) :=
  (exists_matrix_provable (𝗘𝗔 ∪ 𝗕𝚺₁) φ.sigma_prop).choose

lemma evalb_iff_exists_sigmaOneMatrix {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁]
    (φ : 𝚺ᴬ₁.Semisentence k) (x : Fin k → V) :
    φ.val.Evalb x ↔ ∃ w, (sigmaOneMatrix φ).val.Evalb (w :> x) := by
  have := models_of_provable (M := V) inferInstance
    (exists_matrix_provable (𝗘𝗔 ∪ 𝗕𝚺₁) φ.sigma_prop).choose_spec
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq] at this
  simpa [sigmaOneMatrix] using this x

/-- A bounded matrix `φ₀(v, x)` of the provability of `U`. -/
noncomputable abbrev provabilityMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  sigmaOneMatrix (Bootstrapping.provable U)

variable {U}

lemma provable_iff_exists_provabilityMatrix {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁] (x : V) :
    (Bootstrapping.provable U).val.Evalb ![x] ↔
      ∃ v, (provabilityMatrix U).val.Evalb ![v, x] := by
  simpa [Matrix.fun_eq_vec_two] using evalb_iff_exists_sigmaOneMatrix _ ![x]

lemma evalb_subst_bvars {V : Type*} [ORingStructure V] {m : ℕ} (φ : ArithmeticSemisentence m)
    (f : Fin m → Fin k) (x : Fin k → V) :
    (Rew.subst (fun i ↦ (#(f i) : ArithmeticSemiterm Empty k)) ▹ φ).Evalb x ↔
      φ.Evalb fun i ↦ x (f i) := by
  rw [Semiformula.eval_substs]
  rfl

lemma evalb_subst_bvar_natCast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (φ : ArithmeticSemisentence 2) (n : ℕ) (x : Fin 1 → V) :
    (Rew.subst ![#0, ↑n] ▹ φ).Evalb x ↔ φ.Evalb ![x 0, (n : V)] := by
  have e : (Semiterm.val x Empty.elim ∘ ![(#0 : ArithmeticSemiterm Empty 1), ↑n]) =
      ![x 0, (n : V)] := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [numeral_eq_natCast]
  rw [Semiformula.eval_substs, e]

section IDelta0

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma ClosedCut.natCast_mem (I : ClosedCut M) (n : ℕ) : (n : M) ∈ I.carrier := by
  induction n with
  | zero => simpa using I.zero_mem
  | succ n ih => simpa using I.succ_mem ih

lemma ClosedCut.log_iterate_subset (I : ClosedCut M) {m m' : ℕ} (h : m ≤ m') :
    (ClosedCut.log^[m'] I).carrier ⊆ (ClosedCut.log^[m] I).carrier := by
  intro x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Function.iterate_add_apply] at hx
  obtain ⟨y, hy, hxy⟩ := ClosedCut.exists_iteratedExponential_of_mem_log_iterate k hx
  rcases hxy.le.lt_or_eq with hlt | rfl
  · exact (ClosedCut.log^[m] I).mem_of_lt hlt hy
  · exact hy

/-- A bounded formula true in `ℕ` at standard arguments is true at them in a model of `𝗜𝚺₀`. -/
lemma evalb_natCast_of_evalb (θ : ℬ[<, ℒₒᵣ].Semisentence k) {a : Fin k → ℕ}
    (h : θ.val.Evalb a) : θ.val.Evalb (M := M) fun i ↦ (a i : M) := by
  have := (R0.models_iff_of_Sigma0 (M := M)
    (Bounding.Hierarchy.zero_iff_bounded.mpr θ.bounded) (bv := a)).mpr h
  simpa [numeral_eq_natCast, Function.comp_def] using this

end IDelta0

/-- For a theorem `σ` of `U`, a standard `v` satisfies `φ₀(v, ⌜σ⌝)` in every model of `𝗜𝚺₀`. -/
lemma exists_provabilityMatrix_of_provable {σ : ArithmeticSentence} (h : U ⊢ σ) :
    ∃ v : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀],
      (provabilityMatrix U).val.Evalb ![(v : M), ((⌜σ⌝ : ℕ) : M)] := by
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩
  have hℕ : (Bootstrapping.provable U).val.Evalb ![(⌜σ⌝ : ℕ)] :=
    (EA.Bootstrapping.Provable.defined.df _).mpr
      (by simpa only [natCast_nat, Matrix.cons_val_fin_one] using
        EA.Bootstrapping.provable_natCast_quote_of_provable (V := ℕ) h)
  obtain ⟨v, hv⟩ := (provable_iff_exists_provabilityMatrix _).mp hℕ
  use v
  intro M _ _
  simpa [Matrix.fun_eq_vec_two] using evalb_natCast_of_evalb (M := M) _ hv

/-- If `𝗘𝗔 ∪ 𝗕𝚺₁` proves the consistency of `U`, then for some `m`, in every model of `𝗜𝚺₀`, no `v`
in the `m`-th logarithm of a closed cut satisfies `φ₀(v, ⌜⊥⌝)`. -/
lemma exists_forall_not_provabilityMatrix_falsum (h : 𝗘𝗔 ∪ 𝗕𝚺₁ ⊢ U.consistent.val) :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M),
      ∀ v ∈ (ClosedCut.log^[m] I).carrier,
        ¬(provabilityMatrix U).val.Evalb ![v, ((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : M)] := by
  set H : ℬ[<, ℒₒᵣ].Semisentence 1 :=
    (provabilityMatrix U).rew (Rew.subst ![#0, ↑(⌜(⊥ : ArithmeticSentence)⌝ : ℕ)])
  obtain ⟨m, hm⟩ := exists_not_evalb_of_models_ElementaryArithmetic_union_BSigma1 H <| by
    intro V _ hV x hx
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := (Semantics.ModelsSet.union_iff.mp hV).1
    have hcon : ¬(Bootstrapping.provable U).val.Evalb
        ![((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V)] := by
      have := models_of_provable (M := V) inferInstance h
      simp only [models_iff, Bootstrapping.consistent_val, Bootstrapping.provabilityPred,
        LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
        Semiformula.eval_substs] at this
      have e : (Semiterm.val (L := ℒₒᵣ) ![] Empty.elim ∘
          ![(⌜(⊥ : ArithmeticSentence)⌝ : ArithmeticSemiterm Empty 0)]) =
          ![((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V)] := by
        funext i
        simp [Arithmetic.gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat,
          numeral_eq_natCast, -Sentence.coe_quote]
      rwa [e] at this
    apply hcon
    apply (provable_iff_exists_provabilityMatrix _).mpr
    use x 0
    simp only [H, Bounding.Semiformula.val_rew] at hx
    exact (evalb_subst_bvar_natCast _ _ _).mp hx
  use m
  intro M _ _ I v hv hφ
  apply hm M I ![v] (by simpa using hv)
  simp only [H, Bounding.Semiformula.val_rew]
  exact (evalb_subst_bvar_natCast _ _ _).mpr hφ

/-- `c` is the code of `a → b` for codes `a` and `b` of formulas. -/
private noncomputable def impFormulaGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “c a b. !(Bootstrapping.impGraph ℒₒᵣ) c a b ∧ !(Bootstrapping.isSemiformula ℒₒᵣ).sigma 0 a ∧
    !(Bootstrapping.isSemiformula ℒₒᵣ).sigma 0 b”

private lemma evalb_impFormulaGraph {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (c a b : V) :
    impFormulaGraph.val.Evalb ![c, a, b] ↔ c = EA.Bootstrapping.imp ℒₒᵣ a b ∧
      EA.Bootstrapping.IsFormula ℒₒᵣ a ∧ EA.Bootstrapping.IsFormula ℒₒᵣ b := by
  simp [impFormulaGraph]

variable (U) in
/-- The formula `∃ v, J(v) ∧ φ₀(v, x)` of provability in `U` along the cut defined by `J`. -/
noncomputable def cutProvability (J : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  ∃¹ ((Rew.subst ![#0] ▹ J) ⋏ (provabilityMatrix U).val)

lemma evalb_cutProvability {V : Type*} [ORingStructure V] (J : ArithmeticSemisentence 1)
    (x : V) : (cutProvability U J).Evalb ![x] ↔
      ∃ v, J.Evalb ![v] ∧ (provabilityMatrix U).val.Evalb ![v, x] := by
  simp [cutProvability, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

lemma models_cutProvability_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (J : ArithmeticSemisentence 1) (σ : ArithmeticSentence) :
    V↓[ℒₒᵣ] ⊧ (cutProvability U J)/[⌜σ⌝] ↔
      ∃ v, J.Evalb ![v] ∧ (provabilityMatrix U).val.Evalb ![v, ((⌜σ⌝ : ℕ) : V)] := by
  rw [← evalb_cutProvability]
  simp [models_iff, Semiformula.eval_substs, Arithmetic.gödelNumber'_eq_coe_encode,
    Sentence.quote_eq_encode_nat, numeral_eq_natCast, -Sentence.coe_quote]

/-- `U` proves that a witness in `J` for `φ₀(·, ⌜σ⌝)` is one for provability of `σ` along `J`. -/
lemma provable_forall_imp_cutProvability [𝗣𝗔⁻ ⪯ U] (J : ArithmeticSemisentence 1)
    (σ : ArithmeticSentence) :
    U ⊢ ∀¹ (J 🡒 Rew.subst ![#0, ↑(⌜σ⌝ : ℕ)] ▹ (provabilityMatrix U).val 🡒
      Rew.subst ![] ▹ ((cutProvability U J)/[⌜σ⌝] : ArithmeticSentence)) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ U := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply Arithmetic.complete.{0}
  intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* U)
  have (x : M) (h₁ : J.Evalb ![x])
      (h₂ : (provabilityMatrix U).val.Evalb ![x, ((⌜σ⌝ : ℕ) : M)]) :
      M↓[ℒₒᵣ] ⊧ (cutProvability U J)/[⌜σ⌝] := (models_cutProvability_iff J σ).mpr ⟨x, h₁, h₂⟩
  simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Arithmetic.gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat, numeral_eq_natCast,
    -Sentence.coe_quote] using this

variable (U) in
/-- For some `m`, in every model of `𝗜𝚺₀`, a witness for `φ₀(·, x)` in the `m`-th logarithm of a
closed cut `I`, for `x` in this logarithm as well, gives a proof of `x` from `U` in `I`. -/
lemma exists_proof_of_provabilityMatrix :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M) (v x : M),
      v ∈ (ClosedCut.log^[m] I).carrier → x ∈ (ClosedCut.log^[m] I).carrier →
      (provabilityMatrix U).val.Evalb ![v, x] →
      ∃ d ∈ I.carrier, (Bootstrapping.proof U).sigma.val.Evalb ![d, x] := by
  obtain ⟨ψ, hψ, hψ'⟩ := (Bootstrapping.proof U).sigma.sigma_prop.exists_strictSigma1_matrix
  set C : ℬ[<, ℒₒᵣ].Semisentence 3 :=
    ⟨“y v x. ∃ d < y, ∃ w < y, !ψ.val w d x”, by simp [ψ.bounded.rew]⟩
  have hC {M : Type} [ORingStructure M] (y v x : M) : C.val.Evalb ![y, v, x] ↔
      ∃ d < y, ∃ w < y, ψ.val.Evalb ![w, d, x] := by
    simp [C]
  obtain ⟨m, hm⟩ := exists_mem_closedCut_of_models_ElementaryArithmetic_union_BSigma1
    (provabilityMatrix U) C <| by
      intro V _ hV x hx
      have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := (Semantics.ModelsSet.union_iff.mp hV).2
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁)
      obtain ⟨v, x, rfl⟩ : ∃ v x', x = ![v, x'] := ⟨_, _, Matrix.fun_eq_vec_two x⟩
      obtain ⟨d, hd⟩ : ∃ d, (Bootstrapping.proof U).sigma.val.Evalb ![d, x] := by
        simpa [Bootstrapping.provable] using (provable_iff_exists_provabilityMatrix x).mpr ⟨v, hx⟩
      obtain ⟨w, hw⟩ := hψ' V _ hd
      use d + w + 1
      exact (hC _ _ _).mpr ⟨d, by simp [lt_succ_iff_le], w, by simp [lt_succ_iff_le], hw⟩
  use m
  intro M _ _ I v x hv hx h
  obtain ⟨y, hy, hyC⟩ := hm M I ![v, x] (by simp [Fin.forall_fin_two, hv, hx]) h
  obtain ⟨d, hd, w, -, hw⟩ := (hC _ _ _).mp hyC
  exact ⟨d, I.mem_of_lt hd hy, hψ M w _ hw⟩

section quote

open scoped EA
open EA EA.Bootstrapping EA.Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

lemma natCast_quote_subst_numeral (J : ArithmeticSemisentence 1) (n : ℕ) :
    ((⌜(Rew.subst ![(↑n : ArithmeticSemiterm Empty 0)] ▹ J : ArithmeticSentence)⌝ : ℕ) : V) =
      substs1 ℒₒᵣ (numeral (n : V)) ((⌜J⌝ : ℕ) : V) := by
  rw [natCast_quote_rew_subst, substs1, EA.matrixToVec_succ, EA.matrixToVec_nil]
  simp only [Matrix.vecHead, Matrix.cons_val_zero, natCast_quote_numeral]

private lemma natCast_quote_all_imp_succ (J : ArithmeticSemisentence 1) :
    ((⌜∀¹ (J 🡒 Rew.subst ![‘#0 + 1’] ▹ J)⌝ : ℕ) : V) =
      ^∀ imp ℒₒᵣ ((⌜J⌝ : ℕ) : V) (substs1 ℒₒᵣ (^#0 ^+ numeral 1) ((⌜J⌝ : ℕ) : V)) := by
  rw [natCast_quote_all, natCast_quote_imply, natCast_quote_rew_subst, substs1, EA.matrixToVec_succ,
    EA.matrixToVec_nil]
  simp only [Matrix.vecHead, Matrix.cons_val_zero, natCast_quote_bvar_add_one, numeral_one]
  simp

private lemma natCast_quote_all_imp_imp (J : ArithmeticSemisentence 1)
    (φ : ArithmeticSemisentence 2) (s : ℕ) (β : ArithmeticSentence) :
    ((⌜∀¹ (J 🡒 Rew.subst ![#0, ↑s] ▹ φ 🡒 Rew.subst ![] ▹ β)⌝ : ℕ) : V) =
      ^∀ imp ℒₒᵣ ((⌜J⌝ : ℕ) : V) (imp ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ (numeral (s : V) ∷ (0 : V)))
        ((⌜φ⌝ : ℕ) : V)) ((⌜β⌝ : ℕ) : V)) := by
  have hβ : subst ℒₒᵣ 0 ((⌜β⌝ : ℕ) : V) = ((⌜β⌝ : ℕ) : V) :=
    subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) β) (by simp) (by simp)
  rw [natCast_quote_all, natCast_quote_imply, natCast_quote_imply, natCast_quote_rew_subst φ,
    natCast_quote_rew_subst β]
  simp only [EA.matrixToVec_succ, EA.matrixToVec_nil, Matrix.vecHead, Matrix.vecTail,
    Matrix.cons_val_zero, Function.comp_apply, Matrix.cons_val_succ, natCast_quote_numeral,
    natCast_quote_bvar, hβ]
  simp [qVec]

end quote

section

private lemma ea_provable_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V) :
    EA.Bootstrapping.Provable U x ↔ (Bootstrapping.provable U).val.Evalb ![x] := by
  simp

/-- Modus ponens along cuts: for some `m`, in every model of `𝗜𝚺₀`, witnesses in the `m`-th
logarithm of a closed cut `I` for `φ₀(·, ⌜σ 🡒 τ⌝)` and `φ₀(·, ⌜σ⌝)` give a witness in `I` for
`φ₀(·, ⌜τ⌝)`. -/
lemma exists_provabilityMatrix_modusPonens :
    ∃ m : ℕ, ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M)
      (σ τ : ArithmeticSentence) (v₁ v₂ : M), v₁ ∈ (ClosedCut.log^[m] I).carrier →
      v₂ ∈ (ClosedCut.log^[m] I).carrier →
      (provabilityMatrix U).val.Evalb ![v₁, ((⌜σ 🡒 τ⌝ : ℕ) : M)] →
      (provabilityMatrix U).val.Evalb ![v₂, ((⌜σ⌝ : ℕ) : M)] →
      ∃ y ∈ I.carrier, (provabilityMatrix U).val.Evalb ![y, ((⌜τ⌝ : ℕ) : M)] := by
  set G := sigmaOneMatrix impFormulaGraph
  set φ₀ := provabilityMatrix U
  -- The variables are `c, a, b, w, v₁, v₂`.
  set H : ℬ[<, ℒₒᵣ].Semisentence 6 :=
    ⟨(Rew.subst (fun i ↦ #(![3, 0, 1, 2] i)) ▹ G.val) ⋏
      (Rew.subst (fun i ↦ #(![4, 0] i)) ▹ φ₀.val) ⋏ (Rew.subst (fun i ↦ #(![5, 1] i)) ▹ φ₀.val),
      by simp [G.bounded.rew, φ₀.bounded.rew]⟩
  set C : ℬ[<, ℒₒᵣ].Semisentence 7 := φ₀.rew (Rew.subst fun i ↦ #(![0, 3] i))
  obtain ⟨m, hm⟩ := exists_mem_closedCut_of_models_ElementaryArithmetic_union_BSigma1 H C <| by
    intro V _ hV x hx
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := (Semantics.ModelsSet.union_iff.mp hV).1
    simp only [H, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      evalb_subst_bvars] at hx
    obtain ⟨hG, h₁, h₂⟩ := hx
    obtain ⟨hc, ha, hb⟩ := (evalb_impFormulaGraph (x 0) (x 1) (x 2)).mp <|
      (evalb_iff_exists_sigmaOneMatrix _ _).mpr ⟨x 3, by
        convert hG using 2
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => match i with | 0 => rfl | 1 => rfl | 2 => rfl⟩
    obtain ⟨d₁, hd₁⟩ := (ea_provable_iff (U := U) (x 0)).mpr <|
      (provable_iff_exists_provabilityMatrix _).mpr ⟨x 4, by simpa [Matrix.fun_eq_vec_two] using h₁⟩
    obtain ⟨d₂, hd₂⟩ := (ea_provable_iff (U := U) (x 1)).mpr <|
      (provable_iff_exists_provabilityMatrix _).mpr ⟨x 5, by simpa [Matrix.fun_eq_vec_two] using h₂⟩
    rw [hc] at hd₁
    obtain ⟨y, hy⟩ := (provable_iff_exists_provabilityMatrix _).mp <| (ea_provable_iff (x 2)).mp
      ⟨_, EA.Bootstrapping.derivationOf_modusPonensCode ha hb hd₁ hd₂⟩
    use y
    simpa [C, evalb_subst_bvars, Matrix.fun_eq_vec_two] using hy
  use m
  intro M _ _ I σ τ v₁ v₂ hv₁ hv₂ h₁ h₂
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨w, hw⟩ := (evalb_iff_exists_sigmaOneMatrix (V := ℕ) impFormulaGraph
    ![(⌜σ 🡒 τ⌝ : ℕ), (⌜σ⌝ : ℕ), (⌜τ⌝ : ℕ)]).mp <| (evalb_impFormulaGraph _ _ _).mpr
      ⟨by simpa using EA.Bootstrapping.natCast_quote_imply (V := ℕ) σ τ,
        by simpa using EA.Bootstrapping.isSemiformula_natCast_quote (V := ℕ) σ,
        by simpa using EA.Bootstrapping.isSemiformula_natCast_quote (V := ℕ) τ⟩
  have hwM := evalb_natCast_of_evalb (M := M) _ hw
  set x : Fin 6 → M := ![((⌜σ 🡒 τ⌝ : ℕ) : M), ((⌜σ⌝ : ℕ) : M), ((⌜τ⌝ : ℕ) : M), (w : M), v₁, v₂]
  obtain ⟨y, hyI, hy⟩ := hm M I x (by
    intro i
    match i with
    | 0 | 1 | 2 | 3 => exact ClosedCut.natCast_mem _ _
    | 4 => exact hv₁
    | 5 => exact hv₂) <| by
    simp only [H, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      evalb_subst_bvars]
    refine ⟨?_, by simpa [x, Matrix.fun_eq_vec_two] using h₁,
      by simpa [x, Matrix.fun_eq_vec_two] using h₂⟩
    convert hwM using 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl | 2 => rfl
  use y, hyI
  simpa [C, evalb_subst_bvars, Matrix.fun_eq_vec_two, x] using hy

variable (U) in
/-- The premise of provability along a cut: `j` is a formula with one free variable whose
instances at `0` and `1`, closure under successor, and implication
`∀ y, j(y) → φ₀(y, s) → b` are provable in `U`, for the code `b` of a sentence. -/
private noncomputable def cutPremise : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “j s b. !(Bootstrapping.isSemiformula ℒₒᵣ).sigma 1 j ∧
    !(Bootstrapping.isSemiformula ℒₒᵣ).sigma 0 b ∧
    (∃ z, !Bootstrapping.Arithmetic.numeralGraph z 0 ∧
      ∃ a, !(Bootstrapping.substs1Graph ℒₒᵣ) a z j ∧ !(Bootstrapping.provable U) a) ∧
    (∃ o, !Bootstrapping.Arithmetic.numeralGraph o 1 ∧
      ∃ a, !(Bootstrapping.substs1Graph ℒₒᵣ) a o j ∧ !(Bootstrapping.provable U) a) ∧
    (∃ o, !Bootstrapping.Arithmetic.numeralGraph o 1 ∧ ∃ x, !qqBvarDef x 0 ∧
      ∃ p, !Bootstrapping.Arithmetic.qqAddGraph p x o ∧
      ∃ t, !(Bootstrapping.substs1Graph ℒₒᵣ) t p j ∧
      ∃ i, !(Bootstrapping.impGraph ℒₒᵣ) i j t ∧ ∃ a, !qqAllDef a i ∧
      !(Bootstrapping.provable U) a) ∧
    (∃ n, !Bootstrapping.Arithmetic.numeralGraph n s ∧ ∃ v, !adjoinDef v n 0 ∧
      ∃ q, !(Bootstrapping.qVecGraph ℒₒᵣ) q v ∧
      ∃ t, !(Bootstrapping.substsGraph ℒₒᵣ) t q ↑(⌜(provabilityMatrix U).val⌝ : ℕ) ∧
      ∃ i₁, !(Bootstrapping.impGraph ℒₒᵣ) i₁ t b ∧
      ∃ i₂, !(Bootstrapping.impGraph ℒₒᵣ) i₂ j i₁ ∧ ∃ a, !qqAllDef a i₂ ∧
      !(Bootstrapping.provable U) a)”

open scoped EA in
open EA.Bootstrapping EA.Bootstrapping.Arithmetic in
private lemma evalb_cutPremise {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (j s b : V) :
    (cutPremise U).val.Evalb ![j, s, b] ↔ IsSemiformula ℒₒᵣ 1 j ∧ IsFormula ℒₒᵣ b ∧
      Provable U (substs1 ℒₒᵣ (numeral 0) j) ∧ Provable U (substs1 ℒₒᵣ (numeral 1) j) ∧
      Provable U (^∀ imp ℒₒᵣ j (substs1 ℒₒᵣ (^#0 ^+ numeral 1) j)) ∧
      Provable U (^∀ imp ℒₒᵣ j (imp ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ (numeral s ∷ (0 : V)))
        ((⌜(provabilityMatrix U).val⌝ : ℕ) : V)) b)) := by
  simp [cutPremise, numeral_eq_natCast, Sentence.quote_eq_encode_nat, -Sentence.coe_quote]

/-- Formalized provability along cuts: for some `m`, if `U` proves that `J` defines a cut
containing `0` and `1` and that `φ₀(y, ⌜σ⌝)` implies `β` for `y` in it, then in every model of
`𝗜𝚺₀`, a witness in the `m`-th logarithm of a closed cut `I` for `φ₀(·, ⌜σ⌝)` gives a witness in
`I` for `φ₀(·, ⌜β⌝)`. -/
lemma exists_provabilityMatrix_of_provable_cut [𝗣𝗔⁻ ⪯ U] :
    ∃ m : ℕ, ∀ (J : ArithmeticSemisentence 1) (σ β : ArithmeticSentence),
      U ⊢ Rew.subst ![(↑(0 : ℕ) : ArithmeticSemiterm Empty 0)] ▹ J →
      U ⊢ Rew.subst ![(↑(1 : ℕ) : ArithmeticSemiterm Empty 0)] ▹ J →
      U ⊢ ∀¹ (J 🡒 Rew.subst ![‘#0 + 1’] ▹ J) →
      U ⊢ ∀¹ (J 🡒 Rew.subst ![#0, ↑(⌜σ⌝ : ℕ)] ▹ (provabilityMatrix U).val 🡒 Rew.subst ![] ▹ β) →
      ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M) (v : M),
      v ∈ (ClosedCut.log^[m] I).carrier →
      (provabilityMatrix U).val.Evalb ![v, ((⌜σ⌝ : ℕ) : M)] →
      ∃ y ∈ I.carrier, (provabilityMatrix U).val.Evalb ![y, ((⌜β⌝ : ℕ) : M)] := by
  set G := sigmaOneMatrix (cutPremise U)
  set φ₀ := provabilityMatrix U
  -- The variables are `j, s, b, w, v`.
  set H : ℬ[<, ℒₒᵣ].Semisentence 5 :=
    ⟨(Rew.subst (fun i ↦ #(![3, 0, 1, 2] i)) ▹ G.val) ⋏
      (Rew.subst (fun i ↦ #(![4, 1] i)) ▹ φ₀.val), by simp [G.bounded.rew, φ₀.bounded.rew]⟩
  set C : ℬ[<, ℒₒᵣ].Semisentence 6 := φ₀.rew (Rew.subst fun i ↦ #(![0, 3] i))
  obtain ⟨m, hm⟩ := exists_mem_closedCut_of_models_ElementaryArithmetic_union_BSigma1 H C <| by
    intro V _ hV x hx
    have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := (Semantics.ModelsSet.union_iff.mp hV).1
    simp only [H, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      evalb_subst_bvars] at hx
    obtain ⟨hG, hv⟩ := hx
    obtain ⟨hj, hb, h₀, h₁, hs, hθβ⟩ := (evalb_cutPremise (U := U) (x 0) (x 1) (x 2)).mp <|
      (evalb_iff_exists_sigmaOneMatrix _ _).mpr ⟨x 3, by
        convert hG using 2
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => match i with | 0 => rfl | 1 => rfl | 2 => rfl⟩
    have hβ := EA.Bootstrapping.provable_of_cut (T := U) φ₀ ![x 1] (x := x 4) hj hb
      (by simpa using h₀) (by simpa using h₁) (by simpa using hs)
      (by simpa [Matrix.vecHead, Matrix.vecTail, EA.matrixToVec_nil] using hθβ) <| by
        convert hv using 2
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => match i with | 0 => rfl
    obtain ⟨y, hy⟩ := (provable_iff_exists_provabilityMatrix _).mp ((ea_provable_iff (x 2)).mp hβ)
    use y
    simpa [C, evalb_subst_bvars, Matrix.fun_eq_vec_two] using hy
  use m
  intro J σ β hJ₀ hJ₁ hJs he M _ _ I v hv hσ
  -- The premise holds in `ℕ` at the codes, so its matrix has a standard witness `w`.
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗘𝗔 ∪ 𝗕𝚺₁ := Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, inferInstance⟩
  have es := natCast_quote_all_imp_succ (V := ℕ) J
  have ee := natCast_quote_all_imp_imp (V := ℕ) J φ₀.val (⌜σ⌝ : ℕ) β
  obtain ⟨w, hw⟩ := (evalb_iff_exists_sigmaOneMatrix (V := ℕ) (cutPremise U)
    ![(⌜J⌝ : ℕ), (⌜σ⌝ : ℕ), (⌜β⌝ : ℕ)]).mp <| (evalb_cutPremise _ _ _).mpr
      ⟨by simpa using EA.Bootstrapping.isSemiformula_natCast_quote (V := ℕ) J,
        by simpa using EA.Bootstrapping.isSemiformula_natCast_quote (V := ℕ) β,
        by
          have := EA.Bootstrapping.provable_natCast_quote_of_provable (V := ℕ) hJ₀
          rw [natCast_quote_subst_numeral] at this
          simpa using this,
        by
          have := EA.Bootstrapping.provable_natCast_quote_of_provable (V := ℕ) hJ₁
          rw [natCast_quote_subst_numeral] at this
          simpa using this,
        by
          have := EA.Bootstrapping.provable_natCast_quote_of_provable (V := ℕ) hJs
          rw [es] at this
          simpa using this,
        by
          have := EA.Bootstrapping.provable_natCast_quote_of_provable (V := ℕ) he
          rw [ee] at this
          simpa using this⟩
  have hwM := evalb_natCast_of_evalb (M := M) _ hw
  set x : Fin 5 → M := ![((⌜J⌝ : ℕ) : M), ((⌜σ⌝ : ℕ) : M), ((⌜β⌝ : ℕ) : M), (w : M), v]
  obtain ⟨y, hyI, hy⟩ := hm M I x (by
    intro i
    match i with
    | 0 | 1 | 2 | 3 => exact ClosedCut.natCast_mem _ _
    | 4 => exact hv) <| by
    simp only [H, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      evalb_subst_bvars]
    refine ⟨?_, by simpa [x, Matrix.fun_eq_vec_two] using hσ⟩
    convert hwM using 2
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => match i with | 0 => rfl | 1 => rfl | 2 => rfl
  use y, hyI
  simpa [C, evalb_subst_bvars, Matrix.fun_eq_vec_two, x] using hy

end

end FFL.FirstOrder.Arithmetic
