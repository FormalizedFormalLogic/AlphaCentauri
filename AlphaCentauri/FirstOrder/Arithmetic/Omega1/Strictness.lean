module

public meta import AlphaCentauri.Zoo.Attribute
public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bit
public import AlphaCentauri.FirstOrder.Arithmetic.Model.BSigma
public import AlphaCentauri.FirstOrder.Arithmetic.Pigeonhole.Relativized
public import AlphaCentauri.FirstOrder.Tarski.EndExtension
public import Foundation.FirstOrder.Arithmetic.TA.Nonstandard

/-! # Strictness around `𝗜𝚺₀ ∪ 𝝮₁` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

namespace EA

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗘𝗔]

section exponentialBoundCut

variable {h : ℕ → M}

namespace exponentialBoundCut

lemma exp_mul_self_le (hh : ∀ n, 2 * h n ≤ h (n + 1)) (n : ℕ) :
    Exp.exp (h n) * Exp.exp (h n) ≤ Exp.exp (h (n + 1)) := by
  rw [← exp_add, ← two_mul]
  exact exp_monotone_le.mpr (hh n)

variable (pos : 0 < h 0) (hh : ∀ n, 2 * h n ≤ h (n + 1))

include pos hh in
lemma two_le_exp (n : ℕ) : 2 ≤ Exp.exp (h n) := by
  have : 0 < h n := by
    induction n with
    | zero => exact pos
    | succ n ih =>
      exact lt_of_lt_of_le (lt_of_lt_of_le ih (le_mul_of_one_le_left zero_le one_le_two)) (hh n)
  rw [← exp_one]
  exact exp_monotone_le.mpr (pos_iff_one_le.mp this)

include pos hh in
lemma exp_monotone_of_le {n m : ℕ} (hnm : n ≤ m) : Exp.exp (h n) ≤ Exp.exp (h m) := by
  induction hnm with
  | refl => rfl
  | step _ ih =>
    apply ih.trans
    apply le_trans _ (exp_mul_self_le hh _)
    exact le_mul_of_one_le_left zero_le (one_le_two.trans (two_le_exp pos hh _))

end exponentialBoundCut

open exponentialBoundCut

variable (h) in
variable (pos : 0 < h 0) (hh : ∀ n, 2 * h n ≤ h (n + 1)) in
/-- The elements of `M` below `Exp.exp (h n)` for some `n`. -/
def exponentialBoundCut : ClosedCut M where
  carrier := {x | ∃ n : ℕ, x < Exp.exp (h n)}
  succ_mem := by
    rintro x ⟨n, hn⟩
    use n + 1
    calc x + 1 ≤ Exp.exp (h n) := succ_le_iff_lt.mpr hn
      _ < Exp.exp (h n) * Exp.exp (h n) :=
        lt_mul_of_one_lt_left (exp_pos _) (lt_of_lt_of_le one_lt_two (two_le_exp pos hh n))
      _ ≤ _ := exp_mul_self_le hh n
  mem_of_lt := by
    rintro x y hxy ⟨n, hn⟩
    exact ⟨n, hxy.trans hn⟩
  zero_mem := ⟨0, exp_pos _⟩
  one_mem := ⟨0, lt_of_lt_of_le one_lt_two (two_le_exp pos hh 0)⟩
  add_mem := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    use max k l + 1
    set b := Exp.exp (h (max k l))
    have hx : x < b := lt_of_lt_of_le hk (exp_monotone_of_le pos hh (le_max_left k l))
    have hy : y < b := lt_of_lt_of_le hl (exp_monotone_of_le pos hh (le_max_right k l))
    calc x + y < b + b := _root_.add_lt_add hx hy
      _ = 2 * b := (two_mul b).symm
      _ ≤ b * b := mul_le_mul_of_nonneg_right (two_le_exp pos hh _) zero_le
      _ ≤ _ := exp_mul_self_le hh _
  mul_mem := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    use max k l + 1
    set b := Exp.exp (h (max k l))
    have hx : x < b := lt_of_lt_of_le hk (exp_monotone_of_le pos hh (le_max_left k l))
    have hy : y < b := lt_of_lt_of_le hl (exp_monotone_of_le pos hh (le_max_right k l))
    calc x * y < b * b := mul_lt_mul'' hx hy zero_le zero_le
      _ ≤ _ := exp_mul_self_le hh _

end exponentialBoundCut

section

variable {g : M}

lemma mul_two_pow_lt_mul_self (hg : IsNonstandardElement g) (n : ℕ) : g * 2 ^ n < g * g := by
  have h₀ : 0 < g := by simpa using hg 0
  have h₁ : (2 : M) ^ n < g := by simpa using hg (2 ^ n)
  exact mul_lt_mul_of_pos_left h₁ h₀

lemma two_mul_mul_two_pow (n : ℕ) : 2 * (g * 2 ^ n) = g * 2 ^ (n + 1) := by
  rw [pow_succ, mul_left_comm, mul_comm (2 ^ n) 2]

variable (g) in
/-- The elements of `M` below `Exp.exp (g * 2 ^ n)` for some `n`. -/
def powerCut (hg : 0 < g) : ClosedCut M :=
  exponentialBoundCut (fun n ↦ g * 2 ^ n) (by simpa using hg) (fun n ↦ (two_mul_mul_two_pow n).le)

variable (g) in
/-- The elements of `M` below `Exp.exp (Exp.exp (g * 2 ^ n))` for some `n`. -/
noncomputable def doubleExponentialCut (hg : 0 < g) : ClosedCut M :=
  exponentialBoundCut (fun n ↦ Exp.exp (g * 2 ^ n)) (exp_pos _) <| by
    intro n
    rw [← exp_succ, ← two_mul_mul_two_pow, two_mul]
    apply exp_monotone_le.mpr
    apply add_le_add_right
    exact pos_iff_one_le.mp (mul_pos hg (pow_pos two_pos n))

end

section

variable {g : M} {hg₀ : 0 < g}

lemma powerCut.lt_of_mem (hg : IsNonstandardElement g) {x : M} (hx : x ∈ (powerCut g hg₀).carrier) :
    x < Exp.exp (g * g) := by
  obtain ⟨n, hn⟩ := hx
  exact hn.trans (exp_monotone.mpr (mul_two_pow_lt_mul_self hg n))

lemma powerCut.not_models_omega1 (hg : IsNonstandardElement g) :
    ¬(powerCut g hg₀).carrier↓[ℒₒᵣ] ⊧ Omega1.omega1 := by
  set I := powerCut g hg₀
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := I.endExtension.models_ISigma0
  have hexp := I.exponential_val_iff
  have hxI : Exp.exp g ∈ I.carrier := by
    use 1
    apply exp_monotone.mpr
    simpa using lt_mul_of_one_lt_right hg₀ one_lt_two
  have hgI : g ∈ I.carrier := I.mem_of_lt (lt_exp g) hxI
  intro h
  obtain ⟨y, hy⟩ := models_Omega1_iff.mp h ⟨Exp.exp g, hxI⟩
  rw [((hexp ⟨g, hgI⟩ ⟨_, hxI⟩).mp (exponential_exp g)).length_eq, sq] at hy
  replace hy : Exponential ((g + 1) * (g + 1)) y.val := (hexp _ y).mpr hy
  apply lt_asymm (powerCut.lt_of_mem hg y.property)
  rw [← exp_of_exponential hy]
  apply exp_monotone.mpr
  exact mul_self_lt_mul_self (le_of_lt hg₀) (lt_add_one g)

lemma doubleExponentialCut.lt_of_mem (hg : IsNonstandardElement g) {x : M}
    (hx : x ∈ (doubleExponentialCut g hg₀).carrier) : x < Exp.exp (Exp.exp (g * g)) := by
  obtain ⟨n, hn⟩ := hx
  exact hn.trans (exp_monotone.mpr (exp_monotone.mpr (mul_two_pow_lt_mul_self hg n)))

lemma doubleExponentialCut.models_omega1 :
    (doubleExponentialCut g hg₀).carrier↓[ℒₒᵣ] ⊧ Omega1.omega1 := by
  set I := doubleExponentialCut g hg₀
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := I.endExtension.models_ISigma0
  have hexp := I.exponential_val_iff
  apply models_Omega1_iff.mpr
  intro x
  obtain ⟨n, hn⟩ := x.property
  set b := Exp.exp (g * 2 ^ n)
  have hb : b ∈ I.carrier := ⟨n, lt_exp b⟩
  have hb' : Exp.exp b ∈ I.carrier := by
    use n + 1
    apply exp_monotone.mpr
    apply exp_monotone.mpr
    rw [← two_mul_mul_two_pow]
    exact lt_two_mul_self (mul_pos hg₀ (pow_pos two_pos n))
  have hlen :=
    ((hexp ⟨b, hb⟩ ⟨_, hb'⟩).mp (exponential_exp b)).lt_iff_len_le.mp hn
  have hlen' : (‖x‖).val ≤ b := by
    rcases le_def.mp hlen with h | h
    · exact (congrArg Subtype.val h).le
    · exact le_of_lt h
  have hy : Exp.exp ((‖x‖).val * (‖x‖).val) ∈ I.carrier := by
    use n + 2
    apply lt_of_le_of_lt (exp_monotone_le.mpr (mul_le_mul' hlen' hlen'))
    rw [← exp_add, ← two_mul, two_mul_mul_two_pow]
    apply exp_monotone.mpr
    apply exp_monotone.mpr
    rw [← two_mul_mul_two_pow (n + 1)]
    exact lt_two_mul_self (mul_pos hg₀ (pow_pos two_pos _))
  use ⟨_, hy⟩
  rw [sq]
  exact (hexp (‖x‖ * ‖x‖) ⟨_, hy⟩).mp (exponential_exp _)

lemma doubleExponentialCut.not_models_expAxiom (hg : IsNonstandardElement g) :
    ¬(doubleExponentialCut g hg₀).carrier↓[ℒₒᵣ] ⊧ expAxiom := by
  set I := doubleExponentialCut g hg₀
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := I.endExtension.models_ISigma0
  have hexp := I.exponential_val_iff
  have hx : Exp.exp (g * g) ∈ I.carrier := by
    use 1
    apply exp_monotone.mpr
    calc g * g < Exp.exp g * Exp.exp g := mul_lt_mul'' (lt_exp g) (lt_exp g) zero_le zero_le
      _ = Exp.exp (g * 2 ^ 1) := by rw [← exp_add, pow_one, mul_two]
  intro h
  obtain ⟨y, hy⟩ := models_expAxiom_iff.mp h ⟨_, hx⟩
  replace hy := exp_of_exponential <| (hexp _ y).mpr hy
  apply lt_irrefl y.val
  nth_rw 2 [← hy]
  exact doubleExponentialCut.lt_of_mem hg y.property

end

end EA

section

open Nonstandard

private instance : ℕ⋆↓[ℒₒᵣ] ⊧* 𝗘𝗔 :=
  models_of_ss (U := 𝗧𝗔) inferInstance (Tarski.Structure.subset_of_models.mpr inferInstance)

private lemma star_pos : 0 < star := by simpa using star_unbounded 0

/-- A proper closed cut of `ℕ⋆` satisfies `𝗕𝚺₁` and every `𝚷ᴬ₁` sentence true in `ℕ`. -/
private lemma models_BSigma1_union (I : ClosedCut ℕ⋆) (hI : ∃ c, c ∉ I.carrier)
    {U : Set 𝚷ᴬ₁.Sentence} (hU : ∀ π ∈ U, ℕ↓[ℒₒᵣ] ⊧ π.val) :
    I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ ∪ Bounding.HierarchySymbol.Semiformula.val '' U := by
  have : ℕ↓[ℒₒᵣ] ⊧* Bounding.HierarchySymbol.Semiformula.val '' U := by
    constructor
    rintro _ ⟨π, hπ, rfl⟩
    exact hU π hπ
  have : ℕ⋆↓[ℒₒᵣ] ⊧* Bounding.HierarchySymbol.Semiformula.val '' U :=
    models_of_ss (U := 𝗧𝗔) inferInstance (Tarski.Structure.subset_of_models.mpr inferInstance)
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · apply I.models_BSigma_succ (j := 0) hI
    exact IsElementary.prenexHierarchyLE_of_tarskiVaught I.endExtension.emb 0
      (fun hφ e f ↦ (Bounding.bounded_absolute I.endExtension.emb hφ e f).symm) (by simp)
  · apply I.endExtension.models_of_Pi1
    rintro _ ⟨π, -, rfl⟩
    exact π.pi_prop

/-- `𝗕𝚺₁` together with `𝚷ᴬ₁` sentences true in `ℕ` does not prove `Omega1.omega1`.
- [HP98, Theorem IV.1.59, Theorem V.1.4] -/
theorem not_provable_omega1_BSigma1_union (U : Set 𝚷ᴬ₁.Sentence)
    (hU : ∀ π ∈ U, ℕ↓[ℒₒᵣ] ⊧ π.val) :
    𝗕𝚺₁ ∪ Bounding.HierarchySymbol.Semiformula.val '' U ⊬ Omega1.omega1 := by
  set I := EA.powerCut Nonstandard.star star_pos
  have hI : ∃ c, c ∉ I.carrier := ⟨_, fun h ↦ lt_irrefl _ (EA.powerCut.lt_of_mem star_unbounded h)⟩
  intro h
  exact EA.powerCut.not_models_omega1 star_unbounded
    (models_of_provable (models_BSigma1_union I hI hU) h)

/-- `𝗕𝚺₁ ∪ 𝝮₁` together with `𝚷ᴬ₁` sentences true in `ℕ` does not prove `expAxiom`.
- [HP98, Theorem IV.1.59, Corollary V.1.6] -/
theorem not_provable_expAxiom_BSigma1_union_Omega1_union (U : Set 𝚷ᴬ₁.Sentence)
    (hU : ∀ π ∈ U, ℕ↓[ℒₒᵣ] ⊧ π.val) :
    𝗕𝚺₁ ∪ 𝝮₁ ∪ Bounding.HierarchySymbol.Semiformula.val '' U ⊬ expAxiom := by
  set I := EA.doubleExponentialCut Nonstandard.star star_pos
  have hI : ∃ c, c ∉ I.carrier :=
    ⟨_, fun h ↦ lt_irrefl _ (EA.doubleExponentialCut.lt_of_mem star_unbounded h)⟩
  have hM := models_BSigma1_union I hI hU
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ ∪ 𝝮₁ ∪ Bounding.HierarchySymbol.Semiformula.val '' U :=
    Semantics.ModelsSet.union_iff.mpr ⟨Semantics.ModelsSet.union_iff.mpr
      ⟨models_of_ss hM Set.subset_union_left,
        ⟨by rintro _ ⟨⟩; exact EA.doubleExponentialCut.models_omega1⟩⟩,
      models_of_ss hM Set.subset_union_right⟩
  intro h
  exact EA.doubleExponentialCut.not_models_expAxiom star_unbounded (models_of_provable this h)

end

/-- `𝗪𝗣𝗛𝗣 𝚺 0` is strictly weaker than `𝗜𝚺₀ ∪ 𝝮₁`.
- [HP98, Theorem V.1.4] -/
@[zoo]
theorem WeakPigeonholeOnPrenexHierarchy_strictlyWeakerThan_ISigma0_union_Omega1 :
    𝗪𝗣𝗛𝗣 𝚺 0 ⪱ 𝗜𝚺₀ ∪ 𝝮₁ := by
  constructor
  · exact WeakerThan.trans (inferInstance : 𝗪𝗣𝗛𝗣 𝚺 0 ⪯ 𝗜𝚺₀) inferInstance
  · intro h
    set U : Set 𝚷ᴬ₁.Sentence :=
      {π | π.val ∈ WeakPigeonholeScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0)}
    have : ℕ↓[ℒₒᵣ] ⊧* WeakPigeonholeScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0) :=
      models_of_ss (models_WeakPigeonholeOnPrenexHierarchy 𝚺 0) Set.subset_union_right
    apply not_provable_omega1_BSigma1_union U fun π hπ ↦ this.models _ hπ
    apply (WeakerThan.ofSubset _).pbl <| h.pbl <| by_axm <| Set.mem_union_right _ .omega
    rintro σ (hσ | hσ)
    · exact Set.mem_union_left _ (Set.mem_union_left _ hσ)
    · obtain ⟨φ, hφ, rfl⟩ := hσ
      have hφ' := Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ
      apply Set.mem_union_right
      use .mkPi (.univCl (weakPigeonholeAxiom φ)) <| by
        simpa [weakPigeonholeAxiom, definesInjection] using ⟨.bounded _ _ _ hφ', .bounded _ _ _ hφ'⟩
      exact ⟨⟨φ, hφ, rfl⟩, rfl⟩

/-- `𝗜𝚺₀ ∪ 𝝮₁` is strictly weaker than `𝗘𝗔`.
- [HP98, Corollary V.1.6] -/
@[zoo]
theorem ISigma0_union_Omega1_strictlyWeakerThan_ElementaryArithmetic : 𝗜𝚺₀ ∪ 𝝮₁ ⪱ 𝗘𝗔 := by
  constructor
  · infer_instance
  · intro h
    apply not_provable_expAxiom_BSigma1_union_Omega1_union ∅ (by simp)
    apply (WeakerThan.ofSubset _).pbl <| h.pbl <| by_axm expAxiom_mem_ElementaryArithmetic
    rintro σ (hσ | hσ)
    · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hσ))
    · exact Set.mem_union_left _ (Set.mem_union_right _ hσ)

end FFL.FirstOrder.Arithmetic
