module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableElements
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General
import OpenProblem
/-! # Models of `𝗕𝚺 n`

Models of `𝗕𝚺 n` obtained from cuts and end extensions.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula

/-! ## Elementary cuts -/

section

variable {M : Type*} [ORingStructure M]

namespace ClosedCut

variable {j : ℕ} [M↓[ℒₒᵣ] ⊧* 𝗜𝚺j] (I : ClosedCut M)

private lemma exists_bound_of_isElementary (hI : ∃ c, c ∉ I.carrier)
    (hj : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j)
      I.endExtension.emb) (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 j ℕ 3) (e : ℕ → I.carrier) (a : I.carrier)
    (h : ∀ x < a, ∃ y z, ψ.val.Eval ![z, x, y] e) :
    ∃ b, ∀ x < a, ∃ y < b, ∃ z, ψ.val.Eval ![z, x, y] e := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺j)
  obtain ⟨c₀, hc₀⟩ := hI
  let ι : I.carrier ⊂ₑ M := { I.endExtension with
    not_surjective h := hc₀ <| by obtain ⟨x, rfl⟩ := h c₀; exact x.property }
  have hψ' (x y z : I.carrier) :
      ψ.val.Eval ![z.val, x.val, y.val] (I.endExtension.emb ∘ e) ↔ ψ.val.Eval ![z, x, y] e := by
    simpa [Matrix.comp_vecCons''] using hj ⟨j, le_rfl, 𝚷, ψ.val_prenexHierarchy⟩ ![z, x, y] e
  have hlt {y c : M} (hy : y ∈ I.carrier) (hc : c ∉ I.carrier) : y < c := by
    by_contra! h₁
    exact hc <| h₁.lt_or_eq.elim (I.mem_of_lt · hy) (· ▸ hy)
  let Θ : ArithmeticSemiformula ℕ 1 :=
    ((((Rew.rewriteMap Nat.succ ▹ ψ.val) ⇜ ![#0, #2, #1]).bexsLT #2).bexsLT #1).ballLT &0
  let g : ℕ → M := a.val :>ₙ (Subtype.val ∘ e)
  have hΘ (c : M) : Θ.Eval ![c] g ↔
      ∀ x < a.val, ∃ y < c, ∃ z < c, ψ.val.Eval ![z, x, y] fun i ↦ (e i).val := by
    simp [Θ, g, eval_rewriteMap, Matrix.comp_vecCons'']
  have h₁ {c : M} (hc : c ∉ I.carrier) : Θ.Eval ![c] g := by
    apply (hΘ c).mpr
    intro x hx
    obtain ⟨y, z, h₂⟩ := h ⟨x, I.mem_of_lt hx a.property⟩ hx
    use y
    and_intros
    · exact hlt y.property hc
    · use z
      and_intros
      · exact hlt z.property hc
      · exact (hψ' _ y z).mpr h₂
  obtain ⟨b, hb, h₂⟩ : ∃ b ∈ I.carrier, Θ.Eval ![b] g := by
    by_contra! h₂
    obtain ⟨c, hc, h₃⟩ := overspill ι 𝚺 j (.mkSigma (∼Θ) (by simp [Θ])) g <| by
      intro b
      simpa [ι] using h₂ b.val b.property
    have hc' : c ∉ I.carrier := by
      intro h
      exact hc ⟨⟨c, h⟩, rfl⟩
    obtain ⟨d, rfl⟩ := eq_succ_of_pos (hlt I.zero_mem hc')
    have h₄ : ¬Θ.Eval ![d] g := by simpa using h₃ d (lt_add_one d)
    exact h₄ <| h₁ <| by intro h; exact hc' (I.succ_mem h)
  use ⟨b, hb⟩
  intro x hx
  obtain ⟨y, hy, z, hz, h₃⟩ := (hΘ b).mp h₂ x.val hx
  use ⟨y, I.mem_of_lt hy hb⟩
  and_intros
  · exact hy
  · use ⟨z, I.mem_of_lt hz hb⟩
    exact (hψ' x ⟨y, _⟩ ⟨z, _⟩).mp h₃

/-- A proper cut of a model of `𝗜𝚺 j` which is closed under the operations and
`𝚺ᴬ_[j]`-elementary satisfies `𝗕𝚺 (j + 1)`.
- [HP98, Lemma IV.1.22] -/
theorem models_BSigma_succ (hI : ∃ c, c ∉ I.carrier)
    (hj : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j) I.endExtension.emb) :
    I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 1) := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_InductionOnPrenexHierarchy_of_le (Nat.zero_le j)
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact I.endExtension.models_ISigma0
  · apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    suffices ∀ (e : ℕ → I.carrier) (a : I.carrier), (∀ x < a, ∃ y, φ.Eval ![x, y] e) →
        ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x, y] e by
      simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
        Semiformula.eval_bexsLT, Semiformula.eval_substs] using this
    obtain ⟨φ, rfl⟩ := hφ
    simpa using I.exists_bound_of_isElementary hI hj φ.sigmaInv

end ClosedCut

end

/-! ## The cut below definable elements -/

section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {j : ℕ} {M : Type} [ORingStructure M]

/-- The elements of `M` below a `𝚺ᴬ_[j + 1]`-definable element.
- [HP98, Definition IV.1.32] -/
def definableCut (j : ℕ) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : ClosedCut M where
  carrier := {a | ∃ c ∈ sigmaDefinableElements (j + 1) M, a < c}
  succ_mem := by
    rintro a ⟨c, hc, hac⟩
    use c + 1
    and_intros
    · exact ((⟨c, hc⟩ : sigmaDefinableElements (j + 1) M) + 1).property
    · simpa using hac
  mem_of_lt := by
    rintro a b hab ⟨c, hc, hbc⟩
    use c
    and_intros
    · exact hc
    · exact hab.trans hbc
  zero_mem := ⟨1, (1 : sigmaDefinableElements (j + 1) M).property, zero_lt_one⟩
  one_mem := ⟨1 + 1, (1 + 1 : sigmaDefinableElements (j + 1) M).property, lt_add_one 1⟩
  add_mem := by
    rintro a b ⟨c, hc, hac⟩ ⟨d, hd, hbd⟩
    use c + d
    and_intros
    · exact ((⟨c, hc⟩ : sigmaDefinableElements (j + 1) M) + ⟨d, hd⟩).property
    · exact _root_.add_lt_add hac hbd
  mul_mem := by
    rintro a b ⟨c, hc, hac⟩ ⟨d, hd, hbd⟩
    use c * d
    and_intros
    · exact ((⟨c, hc⟩ : sigmaDefinableElements (j + 1) M) * ⟨d, hd⟩).property
    · exact mul_lt_mul'' hac hbd _root_.zero_le _root_.zero_le

namespace definableCut

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp]
lemma mem_iff {a : M} :
    a ∈ (definableCut j M).carrier ↔ ∃ c ∈ sigmaDefinableElements (j + 1) M, a < c := Iff.rfl

open Bootstrapping in
/-- A prenex `𝚷ᴬ_[m]` formula, `m < j`, with parameters from the cut and a witness in `M` has a
witness in the cut. -/
private lemma exists_witness {m : ℕ} (hm : m < j) {n : ℕ}
    (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 m ℕ (n + 1)) (e : Fin n → (definableCut j M).carrier)
    (f : ℕ → (definableCut j M).carrier)
    (h : ∃ x : M, φ.val.Eval (x :> Subtype.val ∘ e) (Subtype.val ∘ f)) :
    ∃ x ∈ (definableCut j M).carrier, φ.val.Eval (x :> Subtype.val ∘ e) (Subtype.val ∘ f) := by
  let ψ := φ.rew (φ.val.paramSubst fun i ↦ #(Fin.castLE (by omega) i))
  let w : Fin (φ.val.fvSup + n) → (definableCut j M).carrier :=
    fun i ↦ if h : (i : ℕ) < n then e ⟨i, h⟩ else f (i - n)
  let q : ℕ := ⌜ψ.matrix.val⌝
  have hP (x : M) : PrenexSatisfied 𝚷 m (x ∷ matrixToVec (Subtype.val ∘ w)) (q : M) ↔
      φ.val.Eval (x :> Subtype.val ∘ e) (Subtype.val ∘ f) := by
    rw [Sentence.coe_quote_eq_quote, show x ∷ matrixToVec (Subtype.val ∘ w) =
      matrixToVec (x :> Subtype.val ∘ w) by simp, prenexSatisfied_quote_iff,
      Bounding.Prenex.val_rew]
    apply eval_toSemisentence (φ := φ.val) _
      (by intro i; cases i using Fin.cases <;> simp [w])
    intro i
    change (x :> Subtype.val ∘ w) (Fin.succ ⟨i + n, by omega⟩) = (f i).val
    simp [w]
  have hcode {N : ℕ} (v : Fin N → (definableCut j M).carrier) :
      matrixToVec (Subtype.val ∘ v) ∈ (definableCut j M).carrier := by
    induction N with
    | zero => exact (definableCut j M).zero_mem
    | succ N ih =>
      rw [matrixToVec_succ, adjoin_def]
      apply Cut.succ_mem
      have h₁ := (Matrix.vecHead v).property
      have h₂ := ih (Matrix.vecTail v)
      unfold pair
      split_ifs <;> apply_rules [ClosedCut.add_mem, ClosedCut.mul_mem]
  obtain ⟨c, hc, hyc⟩ := hcode w
  obtain ⟨θ, hθP⟩ : ∃ θ : 𝚷ᴬ_[m + 1].Semisentence 2,
      ∀ e p : M, M ⊧/![e, p] θ.val ↔ PrenexSatisfied 𝚷 m e p := by
    cases m with
    | zero =>
      use boundedSatisfied.pi
      simp
    | succ m =>
      use .mkPi (prenexSatisfied 𝚷 m).val ((prenexSatisfied 𝚷 m).pi_prop.mono (by omega))
      intro e p
      simp [(PrenexSatisfied.pi_defined m).df]
  let σ := (prenexSatisfied 𝚺 m).val
  let ρ : ArithmeticSemiformula ℕ 2 := “y x. !σ y ↑q → ∀ p, !adjoinDef p x y → !θ.val p ↑q”
  let C : ArithmeticSemiformula ℕ 2 :=
    “d c. ∀ y < c, !σ y ↑q → ∃ x < d, ∀ p, !adjoinDef p x y → !θ.val p ↑q”
  have hρ (y x : M) : ρ.Eval ![y, x] (fun _ ↦ 0) ↔
      (PrenexSatisfied 𝚺 (m + 1) y q → PrenexSatisfied 𝚷 m (x ∷ y) q) := by
    simp [ρ, σ, hθP, (PrenexSatisfied.sigma_defined m).df, numeral_eq_natCast]
  have hC (d : M) : C.Eval ![d, c] (fun _ ↦ 0) ↔
      ∀ y < c, PrenexSatisfied 𝚺 (m + 1) y q → ∃ x < d, PrenexSatisfied 𝚷 m (x ∷ y) q := by
    simp [C, σ, hθP, (PrenexSatisfied.sigma_defined m).df, numeral_eq_natCast]
  have hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ := (prenexSatisfied 𝚺 m).sigma_prop
  have hρ' : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + 1) ρ := by simp [ρ, hσ]
  obtain ⟨d₀, hd₀⟩ := IBroadSigma.collection (n := m + 1)
    (Bounding.definableRel_of_hierarchy (hρ'.accum 𝚺) fun _ ↦ 0) c <| by
      intro y _
      by_cases hy : PrenexSatisfied 𝚺 (m + 1) y q
      · obtain ⟨x, hx⟩ := hy
        use x
        exact (hρ y x).mpr fun _ ↦ hx
      · use 0
        simp [hρ, hy]
  obtain ⟨d, hd, hCd, -⟩ := exists_least_mem_sigmaDefinableElements
    (.mkPi C ((by simp [C, hσ] : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + 1) C).mono hm)) (e := ![c])
    (f := fun _ ↦ 0) (Fin.forall_fin_one.mpr hc)
    (fun _ ↦ (0 : sigmaDefinableElements (j + 1) M).property) <| by
      use d₀
      apply (hC d₀).mpr
      intro y hy hS
      obtain ⟨x, hx, hR⟩ := hd₀ y hy
      use x
      and_intros
      · exact hx
      · exact (hρ y x).mp hR hS
  obtain ⟨x, hx, hPx⟩ := (hC d).mp hCd _ hyc <| by
    obtain ⟨x, hx⟩ := h
    use x
    exact (hP x).mpr hx
  use x
  and_intros
  · use d
  · exact (hP x).mp hPx

/-- [HP98, Lemma IV.1.42] -/
theorem sigmaElementary : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE j)
    (definableCut j M).endExtension.emb := by
  apply IsElementary.prenexHierarchyLE_of_tarskiVaught
  · intro n φ hφ e f
    exact (Bounding.bounded_absolute (definableCut j M).endExtension.emb hφ e f).symm
  · intro m hm n φ e f h
    obtain ⟨x, hx, hφx⟩ := exists_witness hm φ e f h
    use ⟨x, hx⟩
    exact hφx

/-- [HP98, Theorem IV.1.33(1)(ii)] -/
theorem models_ElementaryArithmetic : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 := by
  have : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := (definableCut j M).endExtension.models_ISigma0
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.singleton_iff.mpr
    apply models_expAxiom_iff.mpr
    rintro ⟨x, c, hc, hxc⟩
    use ⟨Exp.exp x, Exp.exp c, sigmaDefinableElements.exp_mem hc,
      Exponential.monotone (exponential_exp x) (exponential_exp c) hxc⟩
    apply (IsElementary.exponential_iff (ι := (definableCut j M).endExtension.emb)
      (fun hφ ↦ sigmaElementary ⟨0, Nat.zero_le _, 𝚷,
        Bounding.PrenexHierarchy.zero_iff_bounded.mpr hφ⟩) _ _).mp
    exact exponential_exp x

/-- If a bounded formula has a witness in `M` for every tuple, then the tuples below a
`𝚺ᴬ_[j + 1]`-definable element have witnesses below a `𝚺ᴬ_[j + 1]`-definable element. -/
private lemma exists_bound_of_forall_exists {k : ℕ} (ψ : ℬ[<, ℒₒᵣ].Semiformula ℕ (k + 1))
    {f : ℕ → M} (hf : ∀ i, f i ∈ sigmaDefinableElements (j + 1) M)
    (h : ∀ w : Fin k → M, ∃ z, ψ.val.Eval (z :> w) f) {c : M}
    (hc : c ∈ sigmaDefinableElements (j + 1) M) :
    ∃ t ∈ sigmaDefinableElements (j + 1) M,
      ∀ w : Fin k → M, (∀ i, w i < c) → ∃ z < t, ψ.val.Eval (z :> w) f := by
  induction k generalizing f with
  | zero =>
    obtain ⟨z, hz, hψz, -⟩ := exists_least_mem_sigmaDefinableElements
      (.mkPi ψ.val (.bounded 𝚷 j _ ψ.bounded)) (e := ![]) (fun i ↦ i.elim0) hf (h ![])
    use z + 1
    and_intros
    · exact ((⟨z, hz⟩ : sigmaDefinableElements (j + 1) M) + 1).property
    · intro w _
      use z
      and_intros
      · exact lt_add_one z
      · simpa [Matrix.empty_eq] using hψz
  | succ k ih =>
    let ψ' : ℬ[<, ℒₒᵣ].Semiformula ℕ (k + 1) :=
      ⟨(((Rew.rewriteMap Nat.succ ▹ ψ.val) ⇜ (#0 :> #1 :> fun i ↦ #i.succ.succ.succ)).bexsLT
        #1).ballLT &0, by simp [ψ.bounded]⟩
    have hψ' (u : M) (w : Fin k → M) :
        ψ'.val.Eval (u :> w) (c :>ₙ f) ↔ ∀ x < c, ∃ z < u, ψ.val.Eval (z :> x :> w) f := by
      have hv (z x : M) : Semiterm.val (z :> x :> u :> w) (c :>ₙ f) ∘
          (#0 :> #1 :> fun i ↦ #i.succ.succ.succ : Fin (k + 2) → ArithmeticSemiterm ℕ (k + 3)) =
            z :> x :> w := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases <;> simp
      simp [ψ', Semiformula.eval_rewriteMap, Semiformula.eval_substs, hv]
    obtain ⟨t, ht, htw⟩ := ih ψ' (f := c :>ₙ f)
      (by intro i; cases i <;> simp [hc, hf]) <| by
        intro w
        obtain ⟨u, hu⟩ := IBroadSigma.collection (n := 0)
          (R := fun x z ↦ ψ.val.Eval (z :> x :> w) f)
          (((Bounding.definable_of_hierarchy (.bounded 𝚺 1 _ ψ.bounded) f).retractiont
            (#1 :> #0 :> fun i ↦ &(w i))).of_iff fun v ↦ by
              congr! 2
              ext i
              cases i using Fin.cases with
              | zero => simp
              | succ i => cases i using Fin.cases <;> simp) c (fun x _ ↦ h (x :> w))
        use u
        exact (hψ' u w).mpr hu
    use t
    and_intros
    · exact ht
    · intro w hw
      obtain ⟨u, hut, hu⟩ := htw (Matrix.vecTail w) (fun i ↦ hw i.succ)
      obtain ⟨z, hzu, hz⟩ := (hψ' u _).mp hu (w 0) (hw 0)
      use z
      and_intros
      · exact hzu.trans hut
      · rw [← Matrix.cons_head_tail w]
        exact hz

variable (a : NonstandardElement M) (ha : (a : M) ∈ sigmaDefinableElements (j + 1) M)
include a

/-- The cut below the definable elements satisfies `𝗕𝚺 (j + 1)` once `M` is
nonstandard.
- [HP98, Lemma IV.1.44(1)] -/
theorem models_BSigma : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 (j + 1) := by
  obtain ⟨b, hb⟩ := exists_bound_sigmaDefinableElements (j := j) a
  have hI : ∃ c, c ∉ (definableCut j M).carrier := by
    use b
    rintro ⟨c, hc, hbc⟩
    exact lt_asymm hbc (hb c hc)
  exact (definableCut j M).models_BSigma_succ hI sigmaElementary

/-- An implication from a `𝚺ᴬ₁` formula to a prenex `𝚷ᴬ₂` formula that holds in `M` for all
parameters holds in the cut below the definable elements once `M` is nonstandard.
- [HP98, Lemma IV.1.43] -/
lemma models_imply_of_models {n : ℕ} (σ : 𝚺ᴬ₁.Semisentence n) (π : ℬ[<, ℒₒᵣ].Prenex 𝚷 2 Empty n)
    (h : ∀ v : Fin n → M, M ⊧/v σ.val → M ⊧/v π.val) (v : Fin n → (definableCut j M).carrier)
    (hv : (definableCut j M).carrier ⊧/v σ.val) : (definableCut j M).carrier ⊧/v π.val := by
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ :=
    haveI : 𝗕𝚺₁ ⪯ 𝗣𝗔 := BSigma_weakerThan_Peano
    models_of_subtheory (U := 𝗣𝗔) inferInstance
  have := models_BSigma (j := j) a
  have : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ :=
    models_CollectionOnPrenexHierarchy_of_le (Nat.le_add_left 1 j)
  obtain ⟨σ', hσ'⟩ := Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) σ.sigma_prop
  let φ := σ'.sigmaInv.val
  let ψ := π.piInv.sigmaInv.val
  let χ : ℬ[<, ℒₒᵣ].Semisentence (n + 3) :=
    ⟨(Rew.subst (fun i ↦ #i.succ.succ) ▹ φ) 🡒
      (Rew.subst (#0 :> #1 :> fun i ↦ #i.succ.succ.succ) ▹ ψ), by
        simp [φ, ψ,
          Bounding.PrenexHierarchy.zero_iff_bounded.mp σ'.sigmaInv.val_prenexHierarchy,
          Bounding.PrenexHierarchy.zero_iff_bounded.mp π.piInv.sigmaInv.val_prenexHierarchy]⟩
  have hχ (V : Type) [ORingStructure V] (z x d : V) (u : Fin n → V) :
      V ⊧/(z :> x :> d :> u) χ.val ↔ (V ⊧/(d :> u) φ → V ⊧/(z :> x :> u) ψ) := by
    have hu : Semiterm.val (z :> x :> d :> u) Empty.elim ∘
        (#0 :> #1 :> fun i ↦ #i.succ.succ.succ : Fin (n + 2) → ArithmeticSemiterm Empty (n + 3)) =
          z :> x :> u := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => cases i using Fin.cases <;> simp
    simp [χ, Semiformula.eval_rew, hu, Function.comp_def]
  have hM (w : Fin (n + 2) → M) : ∃ z, M ⊧/(z :> w) χ.val := by
    rw [← Matrix.cons_head_tail w, ← Matrix.cons_head_tail (Matrix.vecTail w)]
    by_cases hφ : M ⊧/(Matrix.vecHead (Matrix.vecTail w) :> Matrix.vecTail (Matrix.vecTail w)) φ
    · obtain ⟨z, hz⟩ := (π.piInv.models_sigmaInv _).mp <| (π.models_piInv _).mp
        (h _ ((hσ' M _ Empty.elim).mpr ((σ'.models_sigmaInv _).mpr ⟨_, hφ⟩))) (Matrix.vecHead w)
      use z
      exact (hχ M _ _ _ _).mpr fun _ ↦ hz
    · use 0
      exact (hχ M _ _ _ _).mpr fun h ↦ absurd h hφ
  have hbound {m : ℕ} (w : Fin m → (definableCut j M).carrier) :
      ∃ c ∈ sigmaDefinableElements (j + 1) M, ∀ i, (w i).val < c := by
    induction m with
    | zero =>
      use 0
      and_intros
      · exact (0 : sigmaDefinableElements (j + 1) M).property
      · intro i
        exact i.elim0
    | succ m ih =>
      obtain ⟨c, hc, hwc⟩ := ih (Matrix.vecTail w)
      obtain ⟨d, hd, hwd⟩ := (w 0).property
      use c + d
      and_intros
      · exact ((⟨c, hc⟩ : sigmaDefinableElements (j + 1) M) + ⟨d, hd⟩).property
      · intro i
        cases i using Fin.cases with
        | zero => exact lt_of_lt_of_le hwd (by simp)
        | succ i => exact lt_of_lt_of_le (hwc i) (by simp)
  obtain ⟨d, hd⟩ := (σ'.models_sigmaInv v).mp ((hσ' _ v Empty.elim).mp hv)
  apply (π.models_piInv v).mpr
  intro x
  apply (π.piInv.models_sigmaInv _).mpr
  obtain ⟨c, hc, hwc⟩ := hbound (x :> d :> v)
  obtain ⟨t, ht, htw⟩ := exists_bound_of_forall_exists (χ.rew Rew.emb) (f := fun _ ↦ 0)
    (fun _ ↦ (0 : sigmaDefinableElements (j + 1) M).property)
    (by intro w; simpa [Semiformula.eval_emb] using hM w) hc
  obtain ⟨z, hzt, hz⟩ := htw (Subtype.val ∘ (x :> d :> v)) hwc
  use ⟨z, t, ht, hzt⟩
  apply (hχ _ _ _ _ _).mp _ hd
  apply (Bounding.bounded_absolute (definableCut j M).endExtension.emb χ.bounded _ Empty.elim).mpr
  rw [Subsingleton.elim (_ ∘ Empty.elim) Empty.elim, Matrix.comp_vecCons'']
  simp only [Bounding.Semiformula.val_rew, Semiformula.eval_emb] at hz
  exact hz

include ha in
/-- The cut below the definable elements refutes `𝗜𝚺 (j + 1)` once one of them is
nonstandard.
- [HP98, Lemma IV.1.44(3)] -/
theorem not_models_ISigma : ¬(definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺 (j + 1) := by
  intro hI
  have hK {x : M} (hx : x ∈ sigmaDefinableElements (j + 1) M)
      (hxI : x ∈ (definableCut j M).carrier) :
      ⟨x, hxI⟩ ∈ sigmaDefinableElements (j + 1) (definableCut j M).carrier := by
    obtain ⟨φ, hφx⟩ := mem_sigmaDefinableElements_iff.mp hx
    obtain ⟨φ', hφ'⟩ := Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) φ.sigma_prop
    have := models_BSigma (j := j) a
    have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺 j :=
      haveI : 𝗕𝚺 j ⪯ 𝗣𝗔 := BSigma_weakerThan_Peano
      models_of_subtheory (U := 𝗣𝗔) inferInstance
    have : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺 j :=
      models_CollectionOnPrenexHierarchy_of_le (Nat.le_succ j)
    have transfer (v : Fin 2 → (definableCut j M).carrier) :
        M ⊧/(Subtype.val ∘ v) φ'.sigmaInv.val ↔ _ ⊧/v φ'.sigmaInv.val :=
      IsElementary.models_iff_of_hierarchy (Γ := 𝚷) sigmaElementary
        (.mkPi φ'.sigmaInv.val φ'.sigmaInv.val_hierarchy) v
    apply mem_sigmaDefinableElements_iff.mpr
    use .mkSigma φ'.val φ'.val_hierarchy
    intro z
    have h₁ (y : M) : M ⊧/![y] φ.val ↔ ∃ w, M ⊧/![w, y] φ'.sigmaInv.val :=
      (hφ' M ![y] Empty.elim).trans <| φ'.models_sigmaInv ![y]
    rw [Bounding.HierarchySymbol.Semiformula.val_mkSigma, Bounding.Prenex.models_sigmaInv]
    constructor
    · rintro ⟨w, hw⟩
      apply Subtype.ext
      apply (hφx z.val).mp
      apply (h₁ z.val).mpr
      use w.val
      simpa [Matrix.comp_vecCons''] using (transfer ![w, z]).mpr hw
    · rintro rfl
      obtain ⟨w, hw, hχ, -⟩ := exists_least_mem_sigmaDefinableElements
        (.mkPi (φ'.sigmaInv.rew Rew.emb).val Bounding.Prenex.val_hierarchy) (e := ![x])
        (f := fun _ ↦ 0) (Fin.forall_fin_one.mpr hx)
        (fun _ ↦ (0 : sigmaDefinableElements (j + 1) M).property) <| by
          simpa [eval_emb] using (h₁ x).mp ((hφx x).mpr rfl)
      use ⟨w, w + 1, ((⟨w, hw⟩ : sigmaDefinableElements (j + 1) M) + 1).property, lt_add_one w⟩
      apply (transfer _).mp
      simpa [Matrix.comp_vecCons'', eval_emb] using hχ
  have : (definableCut j M).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    models_InductionOnPrenexHierarchy_of_le (Nat.le_add_left 1 j)
  have hcast (c : ℕ) : ((c : (definableCut j M).carrier) : M) = c := by
    induction c with
    | zero => rfl
    | succ c ih => simp [Nat.cast_succ, ← ih]; rfl
  have hI' {c : M} (hc : c ∈ sigmaDefinableElements (j + 1) M) : c ∈ (definableCut j M).carrier :=
    ⟨c + 1, ((⟨c, hc⟩ : sigmaDefinableElements (j + 1) M) + 1).property, lt_add_one c⟩
  obtain ⟨b, hb⟩ := exists_bound_sigmaDefinableElements (V := (definableCut j M).carrier) (j := j)
    ⟨⟨a, hI' ha⟩, fun m ↦ by
      change ((m : (definableCut j M).carrier) : M) < a
      rw [hcast]
      exact a.natCast_lt m⟩
  obtain ⟨c, hc, hbc⟩ := b.property
  exact lt_asymm hbc (hb ⟨c, hI' hc⟩ (hK hc (hI' hc)) : c < b.val)

end definableCut

end

/-! ## End extensions of models of `𝗕𝚺₁` -/

/-- Does every countable model of `𝗕𝚺₁` have a proper end extension to a model of
`𝗜𝚺₀`?
- [Kay91, Chapter 16, p. 269]
- [WP89] -/
open_problem exists_proper_endExtension_ISigma0_of_BSigma1 :=
  ∀ (M : Type) [Countable M] [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗕𝚺₁],
    ∃ (N : Type) (_ : ORingStructure N) (_ : M ⊂ₑ N), N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀

end FFL.FirstOrder.Arithmetic
