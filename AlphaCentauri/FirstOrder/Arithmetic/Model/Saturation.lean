module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! # Saturation of nonstandard models of Peano arithmetic

Coded sets, coded types and `𝚺ᴬ_[n]`-recursive saturation of nonstandard models of `𝗣𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping
open FFL.FirstOrder.Bounding (HierarchySymbol)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard M]
  {k m n : ℕ}

namespace Arithmetic

variable {S : Set ℕ}

/-- The standard numbers satisfying a definable predicate form a coded set. -/
lemma setOf_mem_standardSystem {P : M → Prop} (hP : 𝚺ᴬ_[m + 1]-Predicate P) :
    {n : ℕ | P n} ∈ standardSystem M := by
  have : Fact (1 ≤ m + 1) := ⟨by omega⟩
  obtain ⟨d, hd⟩ := Classical.arbitrary (NonstandardElement M)
  obtain ⟨c, _, hc⟩ := finset_comprehension hP d
  use c
  ext n
  exact hc n (hd n)

/-- [Kay91, Lemma 11.1] -/
lemma mem_standardSystem_of_computablePred (hS : ComputablePred (· ∈ S)) :
    S ∈ standardSystem M := by
  have h (n : ℕ) : M ⊧/![(n : M)] (codeOfComputablePred (· ∈ S)) ↔ n ∈ S := by
    constructor
    · contrapose
      intro hn
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, numeral_eq_natCast]
        using models_of_provable (M := M) inferInstance
          (codeOfComputablePred_provable_neg (T := 𝗣𝗔⁻) hS hn)
    · intro hn
      simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton, numeral_eq_natCast]
        using models_of_provable (M := M) inferInstance
          (codeOfComputablePred_provable (T := 𝗣𝗔⁻) hS hn)
  have h₁ : {n : ℕ | M ⊧/![(n : M)] (codeOfComputablePred (· ∈ S))} ∈ standardSystem M :=
    setOf_mem_standardSystem (m := 0) <|
      Bounding.definablePred_of_hierarchy (codeOfComputablePred_sigma1 (· ∈ S)) Empty.elim
  simpa [h] using h₁

/-- If for every finite subset of a coded set `S` some element is related to all its members by a
definable relation, then some element is related to all members of `S`. -/
lemma exists_forall_of_mem_standardSystem {R : M → M → Prop} (hR : 𝚺ᴬ_[m + 1]-Relation R)
    (hS : S ∈ standardSystem M) (h : ∀ s : Finset ℕ, ↑s ⊆ S → ∃ x : M, ∀ e ∈ s, R x e) :
    ∃ x : M, ∀ e ∈ S, R x e := by
  classical
  obtain ⟨c, rfl⟩ := hS
  let E := natCastProperEndExtension M
  obtain ⟨d, hd, x, hx⟩ := overspill_definablePred E 𝚺 (m + 1)
    (P := fun d ↦ ∃ x, ∀ e < d, e ∈ c → R x e) (by definability) <| by
      intro d
      obtain ⟨x, hx⟩ := h {e ∈ Finset.range d | (e : M) ∈ c} (by intro e; simp)
      use x
      intro e he hec
      obtain ⟨e, rfl⟩ := E.mem_range_of_lt he
      apply hx
      simpa using ⟨E.emb_lt_emb.mp he, hec⟩
  use x
  intro e he
  exact hx e (isNonstandardElement_iff_not_mem_range.mpr hd e) he

/-- `exists_forall_of_mem_standardSystem` for the codes of a family of semisentences. -/
lemma exists_forall_of_setOf_mem_standardSystem {α : Type*} {q : α → ArithmeticSemisentence k}
    {Q : α → Prop} (hQ : {e : ℕ | ∃ φ, Q φ ∧ ⌜q φ⌝ = e} ∈ standardSystem M) {R : M → M → Prop}
    (hR : 𝚺ᴬ_[m + 1]-Relation R)
    (h : ∀ s : Finset α, (∀ φ ∈ s, Q φ) → ∃ x, ∀ φ ∈ s, R x ⌜q φ⌝) :
    ∃ x, ∀ φ, Q φ → R x ⌜q φ⌝ := by
  classical
  obtain ⟨x, hx⟩ := exists_forall_of_mem_standardSystem hR hQ <| by
    intro s hs
    choose f hf hfe using fun e : s ↦ hs e.property
    obtain ⟨x, hx⟩ := h (Finset.univ.image f) (by grind)
    use x
    intro e he
    have h₁ := hx _ (Finset.mem_image_of_mem f (Finset.mem_univ ⟨e, he⟩))
    rwa [← Sentence.coe_quote_eq_quote, hfe] at h₁
  use x
  intro φ hφ
  rw [← Sentence.coe_quote_eq_quote]
  apply hx
  use φ

/-- The codes of the prenex `𝚺ᴬ_[n]` formulas, or prenex `𝚷ᴬ_[n]` formulas, whose code satisfies a
definable predicate form a coded set. -/
lemma setOf_prenexHierarchy_mem_standardSystem (Γ : Polarity) (n l : ℕ) {P : M → Prop}
    (hP : 𝚺ᴬ_[m + 1]-Predicate P) : {e : ℕ | ∃ φ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty l,
      P ⌜φ.val⌝ ∧ ⌜φ.val⌝ = e} ∈ standardSystem M := by
  have hΓ : 𝚺ᴬ_[m + 1]-Predicate (IsPrenexHierarchy Γ n : M → Prop) :=
    (IsPrenexHierarchy.definable Γ n).of_deltaOne
  apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := m)
    (P := fun e ↦ (ℒₒᵣ).IsSemisentence (l : M) e ∧ IsPrenexHierarchy Γ n e ∧ P e) (by definability)
  ext e
  constructor
  · rintro ⟨φ, h, rfl⟩
    simp [Sentence.coe_quote_eq_quote, h,
      (isPrenexHierarchy_quote_iff φ.val).mpr φ.val_prenexHierarchy]
  · rintro ⟨he, hφ, h⟩
    obtain ⟨φ, rfl⟩ := he.sound_natCast
    rw [Sentence.coe_quote_eq_quote] at hφ h
    obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff φ).mp hφ
    use φ

/-- The prenex `𝚺ᴬ_[n]` type, or prenex `𝚷ᴬ_[n]` type, of a tuple is a coded set.
- [Kay91, Lemma 12.1] -/
theorem mem_standardSystem_hierarchyType (Γ : Polarity) (n : ℕ) {l : ℕ} (a : Fin l → M) :
    {e : ℕ | ∃ φ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty l, M ⊧/a φ.val ∧ ⌜φ.val⌝ = e} ∈ standardSystem M := by
  apply Set.mem_of_eq_of_mem _ <| setOf_prenexHierarchy_mem_standardSystem Γ n l (m := n + 1)
    (P := PrenexFormulaSatisfied Γ n (matrixToVec a)) (by definability)
  ext e
  apply exists_congr
  intro φ
  rw [PrenexFormulaSatisfied.quote_iff φ]

end Arithmetic

/-- A type of prenex `𝚺ᴬ_[n]` formulas, or of prenex `𝚷ᴬ_[n]` formulas, over a nonstandard model
of `𝗣𝗔` is realized when its set of codes is in the standard system.
- [Kay91, Lemma 12.2] -/
theorem «Type».realized_of_mem_standardSystem (Γ : Polarity) (n : ℕ)
    {p : FirstOrder.Type ℒₒᵣ (Fin m) k} {b : Fin m → M}
    (hp : ∀ φ ∈ p, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n φ)
    (hs : Encodable.encode '' p ∈ standardSystem M) (hf : p.FinitelySatisfied M b) :
    p.Realized M b := by
  classical
  obtain ⟨c, hc⟩ := hs
  let U (σ : ArithmeticSemisentence (k + m)) : ArithmeticSemiformula (Fin m) k :=
    Rew.unbindParams ℒₒᵣ k m ▹ σ
  let w : M := matrixToVec fun i ↦
    ⌜(Fin.append (fun i ↦ #i) (fun j : Fin m ↦ &j) i : SyntacticSemiterm ℒₒᵣ k)⌝
  have hw (σ : ArithmeticSemisentence (k + m)) : subst ℒₒᵣ w ⌜σ⌝ ∈ c ↔ U σ ∈ p := by
    rw [← encode_unbindParams, ← mem_codedSet, hc]
    simp [U]
  have hS : {e : ℕ | ∃ σ, U σ ∈ p ∧ ⌜σ⌝ = e} ∈ standardSystem M := by
    apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := 0)
      (P := fun e ↦ (ℒₒᵣ).IsSemisentence ((k + m : ℕ) : M) e ∧ subst ℒₒᵣ w e ∈ c) (by definability)
    ext e
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      rw [Set.mem_ofPred, Sentence.coe_quote_eq_quote]
      exact ⟨.quote σ, (hw σ).mpr hσ⟩
    · rintro ⟨he, hσ⟩
      obtain ⟨σ, rfl⟩ := he.sound_natCast
      rw [Sentence.coe_quote_eq_quote] at hσ
      use σ
      and_intros
      · exact (hw σ).mp hσ
      · rfl
  let env (x : M) : M := matrixToVec (Fin.append (fun i : Fin k ↦ x.[((i : ℕ) : M)]) b)
  have henv : 𝚺ᴬ_[n + 2].DefinableFunction₁ env := by
    apply matrixToVec_definable
    intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      definability
    | right j => simp
  have hR (x : M) {σ : ArithmeticSemisentence (k + m)} (hσ : U σ ∈ p) :
      PrenexFormulaSatisfied Γ n (env x) ⌜σ⌝ ↔ (U σ).Eval (fun i ↦ x.[((i : ℕ) : M)]) b := by
    obtain ⟨σ, rfl⟩ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n σ := by
      simpa [U] using (hp _ hσ).rew (Rew.bindParams ℒₒᵣ k m)
    rw [PrenexFormulaSatisfied.quote_iff σ, ← Semiformula.eval_bindParams,
      Rew.bindParams_app_unbindParams_app]
  obtain ⟨x, hx⟩ := exists_forall_of_setOf_mem_standardSystem hS
    (R := fun x e ↦ PrenexFormulaSatisfied Γ n (env x) e)
    (HierarchySymbol.DefinableRel.comp inferInstance (henv.comp (by simp)) (by simp)) <| by
      intro s hs
      obtain ⟨a, ha⟩ := hf (s.image U) <| by simpa [Set.subset_def] using hs
      use matrixToVec a
      intro σ hσ
      rw [hR _ (hs σ hσ)]
      simpa using ha _ (Finset.mem_coe.mpr <| Finset.mem_image_of_mem U hσ)
  use fun i ↦ x.[((i : ℕ) : M)]
  intro φ hφ
  have h : U (Rew.bindParams ℒₒᵣ k m ▹ φ) = φ := by simp [U]
  have h₁ := (hR x (h.symm ▸ hφ)).mp (hx _ (h.symm ▸ hφ))
  rwa [h] at h₁

/-- A nonstandard model of `𝗣𝗔` is `𝚺ᴬ_[n]`-recursively saturated.
- [Kay91, Theorem 11.5] -/
theorem sigmaRecursivelySaturated_of_nonstandard (n : ℕ) :
    SigmaRecursivelySaturated M ℬ[<, ℒₒᵣ] n := by
  intro k m p b hp hr hf
  apply Type.realized_of_mem_standardSystem 𝚺 n hp _ hf
  exact mem_standardSystem_of_computablePred hr

end FFL.FirstOrder
