module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableElements

/-! # Totality of iterated exponentiation over `𝗘𝗔` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- `iteratedExponentialClosureDef n x w` says that `⟪n, x⟫ ∈ w` and that `⟪i, 2 ^ z⟫ ∈ w` whenever
`⟪i + 1, z⟫ ∈ w`. -/
def iteratedExponentialClosureDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “n x w. !memRel w n x ∧
    ∀ i < w, ∀ z < w, !memRel w (i + 1) z → ∃ y < w, !expDef y z ∧ !memRel w i y”

/-- `iteratedExponentialTotal n` says that every `x` has a `w` with
`iteratedExponentialClosureDef n x w`, that is, the `n`-th iterate of `x ↦ 2 ^ x` is defined
everywhere. -/
def iteratedExponentialTotal : ArithmeticSemisentence 1 :=
  “n. ∀ x, ∃ w, !iteratedExponentialClosureDef.val n x w”

/-- Every iterate of `x ↦ 2 ^ x` is defined everywhere.
- [Bek05, §3.1] -/
def superexpTotal : ArithmeticSentence := ∀¹ iteratedExponentialTotal

lemma iteratedExponentialTotal_prenexHierarchy :
    ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2 iteratedExponentialTotal :=
  Bounding.PrenexHierarchy.pi_succ_iff.mpr ⟨_, Bounding.PrenexHierarchy.sigma_succ_iff.mpr
    ⟨_, Bounding.PrenexHierarchy.zero_iff.mpr (by simp), rfl⟩, rfl⟩

namespace EA

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- `⟪n, x⟫ ∈ w`, and `⟪i, 2 ^ z⟫ ∈ w` whenever `⟪i + 1, z⟫ ∈ w`. -/
def IteratedExponentialClosure (n x w : V) : Prop :=
  ⟪n, x⟫ ∈ w ∧ ∀ i < w, ∀ z < w, ⟪i + 1, z⟫ ∈ w → Exp.exp z < w ∧ ⟪i, Exp.exp z⟫ ∈ w

instance IteratedExponentialClosure.defined :
    𝚺ᴬ₀-Relation₃[V] IteratedExponentialClosure via iteratedExponentialClosureDef :=
  .mk fun v ↦ by simp [iteratedExponentialClosureDef, IteratedExponentialClosure]

lemma iteratedExponentialClosure_zero (x : V) : IteratedExponentialClosure 0 x {⟪0, x⟫} := by
  and_intros
  · simp
  · intro i _ z _ h
    simp [mem_singleton_iff] at h

lemma iteratedExponentialClosure_succ {n x w : V} (h : IteratedExponentialClosure n (Exp.exp x) w) :
    IteratedExponentialClosure (n + 1) x (insert ⟪n + 1, x⟫ w) := by
  have hw : w ≤ insert ⟪n + 1, x⟫ w := le_of_subset (subset_insert _ _)
  and_intros
  · simp
  · intro i _ z _ hz
    rcases mem_bitInsert_iff.mp hz with hz | hz
    · obtain ⟨rfl, rfl⟩ : i = n ∧ z = x := by simpa using hz
      exact ⟨lt_of_lt_of_le (lt_of_mem_rng h.1) hw, subset_insert _ _ h.1⟩
    · obtain ⟨h₁, h₂⟩ :=
        h.2 i (lt_of_le_of_lt le_self_add (lt_of_mem_dom hz)) z (lt_of_mem_rng hz) hz
      exact ⟨lt_of_lt_of_le h₁ hw, subset_insert _ _ h₂⟩

lemma provable_iteratedExponentialTotal_zero :
    𝗘𝗔 ⊢ ∀¹* (Rew.subst (‘0’ :> fun i ↦ #i) ▹ iteratedExponentialTotal) := by
  apply Arithmetic.complete.{0}
  intro V _ _
  have h (p : Fin 0 → V) : (fun i ↦ Semiterm.val p Empty.elim
      ((‘0’ :> fun i ↦ #i : Fin 1 → ArithmeticSemiterm Empty 0) i)) = 0 :> p :=
    funext <| Fin.cases (by simp) (by simp)
  apply models_iff.mpr
  apply Semiformula.eval_allClosure.mpr
  intro p
  simp only [Semiformula.eval_rew, Function.comp_def, Rew.subst_bvar, h,
    show ∀ g : Empty → V, g = Empty.elim from fun _ ↦ funext (·.elim)]
  suffices ∀ x : V, ∃ w, IteratedExponentialClosure 0 x w by simpa [iteratedExponentialTotal]
  intro x
  use {⟪0, x⟫}
  exact iteratedExponentialClosure_zero x

lemma provable_iteratedExponentialTotal_succ :
    𝗘𝗔 ⊢ ∀¹* (iteratedExponentialTotal 🡒
      Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ) ▹ iteratedExponentialTotal) := by
  apply Arithmetic.complete.{0}
  intro V _ _
  have h (n : V) (p : Fin 0 → V) : (fun i ↦ Semiterm.val (n :> p) Empty.elim
      ((‘#0 + 1’ :> fun i ↦ #i.succ : Fin 1 → ArithmeticSemiterm Empty 1) i)) = (n + 1) :> p :=
    funext <| Fin.cases (by simp) (by simp)
  apply models_iff.mpr
  apply Semiformula.eval_allClosure.mpr
  intro e
  obtain ⟨n, p, rfl⟩ : ∃ n p, e = n :> p := ⟨_, _, (Matrix.cons_head_tail e).symm⟩
  simp only [LogicalConnective.HomClass.map_imply, Semiformula.eval_rew, Function.comp_def,
    Rew.subst_bvar, h, show ∀ g : Empty → V, g = Empty.elim from fun _ ↦ funext (·.elim),
    LogicalConnective.Prop.arrow_eq]
  suffices (∀ x : V, ∃ w, IteratedExponentialClosure n x w) →
      ∀ x : V, ∃ w, IteratedExponentialClosure (n + 1) x w by
    simpa [iteratedExponentialTotal] using this
  intro H x
  obtain ⟨w, hw⟩ := H (Exp.exp x)
  use insert ⟪n + 1, x⟫ w
  exact iteratedExponentialClosure_succ hw

/-! ## A model of `𝗘𝗔` refuting `superexpTotal` -/

section exponentialCut

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗘𝗔] {a : M}

lemma iterate_exp_monotone (a : M) {k l : ℕ} (h : k ≤ l) : Exp.exp^[k] a ≤ Exp.exp^[l] a := by
  induction h with
  | refl => rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_exp _).le

variable (a) in
/-- The elements of `M` below an iterate of `x ↦ 2 ^ x` at `a`. -/
def exponentialCut (ha : 1 < a) : ClosedCut M where
  carrier := {x | ∃ k : ℕ, x < Exp.exp^[k] a}
  succ_mem := by
    rintro x ⟨k, hk⟩
    use k + 1
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt (succ_le_iff_lt.mpr hk) (lt_exp _)
  mem_of_lt := by
    rintro x y hxy ⟨k, hk⟩
    exact ⟨k, hxy.trans hk⟩
  zero_mem := ⟨0, lt_trans zero_lt_one ha⟩
  one_mem := ⟨0, ha⟩
  add_mem := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    use max k l + 1
    have hx := lt_of_lt_of_le hk (iterate_exp_monotone a (le_max_left k l))
    have hy := lt_of_lt_of_le hl (iterate_exp_monotone a (le_max_right k l))
    rw [Function.iterate_succ_apply']
    calc x + y < Exp.exp^[max k l] a + Exp.exp^[max k l] a := _root_.add_lt_add hx hy
      _ ≤ _ := by simpa [two_mul] using two_mul_le_exp (Exp.exp^[max k l] a)
  mul_mem := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    use max k l + 2
    set b := Exp.exp^[max k l] a
    have hx : x < b := lt_of_lt_of_le hk (iterate_exp_monotone a (le_max_left k l))
    have hy : y < b := lt_of_lt_of_le hl (iterate_exp_monotone a (le_max_right k l))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc x * y < b * b := mul_lt_mul'' hx hy zero_le zero_le
      _ ≤ Exp.exp b * Exp.exp b := mul_le_mul' (lt_exp b).le (lt_exp b).le
      _ = Exp.exp (2 * b) := by rw [two_mul, exp_add]
      _ ≤ Exp.exp (Exp.exp b) := exp_monotone_le.mpr (two_mul_le_exp b)

variable {ha : 1 < a}

lemma exp_mem_exponentialCut {x : M} (hx : x ∈ (exponentialCut a ha).carrier) :
    Exp.exp x ∈ (exponentialCut a ha).carrier := by
  obtain ⟨k, hk⟩ := hx
  use k + 1
  rw [Function.iterate_succ_apply']
  exact exp_monotone.mpr hk

theorem exponentialCut.models_ElementaryArithmetic :
    (exponentialCut a ha).carrier↓[ℒₒᵣ] ⊧* 𝗘𝗔 := by
  have : (exponentialCut a ha).carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
    (exponentialCut a ha).endExtension.models_ISigma0
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.singleton_iff.mpr
    apply models_expAxiom_iff.mpr
    rintro ⟨x, hx⟩
    use ⟨Exp.exp x, exp_mem_exponentialCut hx⟩
    apply (IsElementary.exponential_iff (ι := (exponentialCut a ha).endExtension.emb)
      (fun hφ e f ↦ (Bounding.bounded_absolute _ hφ e f).symm) _ _).mp
    exact exponential_exp x

lemma exponentialCut.not_models_superexpTotal (ha : IsNonstandardElement a) :
    ¬(exponentialCut a (by simpa using ha 1)).carrier↓[ℒₒᵣ] ⊧ superexpTotal := by
  intro h
  set I := exponentialCut a (by simpa using ha 1)
  have haI : a ∈ I.carrier := ⟨1, by simp⟩
  have h₁ : ∀ x y : I.carrier, ∃ w : I.carrier,
      Semiformula.Evalb ![x, y, w] iteratedExponentialClosureDef.val := by
    simpa [superexpTotal, iteratedExponentialTotal, models_iff] using h
  obtain ⟨⟨w, hwI⟩, hw⟩ := h₁ ⟨a, haI⟩ ⟨a, haI⟩
  have hwM : IteratedExponentialClosure a a w := by
    have := (Bounding.bounded_absolute I.endExtension.emb
      (Bounding.Hierarchy.zero_iff_bounded.mp iteratedExponentialClosureDef.sigma_prop) _ _).mp hw
    simpa [Matrix.comp_vecCons'', show ⇑I.endExtension.emb ∘ Empty.elim = Empty.elim from
      funext (·.elim)] using this
  have key (k : ℕ) : ∃ i, i + k = a ∧ ⟪i, Exp.exp^[k] a⟫ ∈ w := by
    induction k with
    | zero =>
      use a
      simpa using hwM.1
    | succ k ih =>
      obtain ⟨i, hi, hmem⟩ := ih
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
        apply eq_succ_of_pos
        apply pos_iff_ne_zero.mpr
        rintro rfl
        have := ha k
        simp [← hi] at this
      use j
      and_intros
      · rw [← hi]
        push_cast
        grind
      · rw [Function.iterate_succ_apply']
        exact (hwM.2 j (lt_of_le_of_lt le_self_add (lt_of_mem_dom hmem)) _
          (lt_of_mem_rng hmem) hmem).2
  obtain ⟨k, hk⟩ := hwI
  obtain ⟨i, -, hmem⟩ := key k
  exact lt_asymm hk (lt_of_mem_rng hmem)

end exponentialCut

end EA

/-- `𝗘𝗔` does not prove that every iterate of `x ↦ 2 ^ x` is defined everywhere.
- [HP98, Corollary V.1.6] -/
theorem not_provable_superexpTotal_ElementaryArithmetic : 𝗘𝗔 ⊬ superexpTotal := by
  obtain ⟨M, _, _, a, -⟩ := exists_model_nonstandard_sigmaDefinableElement
  intro h
  exact EA.exponentialCut.not_models_superexpTotal a.2 <|
    models_of_provable EA.exponentialCut.models_ElementaryArithmetic h

end FFL.FirstOrder.Arithmetic
