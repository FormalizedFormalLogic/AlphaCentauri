module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Feferman provability

The provability predicate of an axiom set represented by an arbitrary arithmetical formula.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section Derivable

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁] {φ s : V}

lemma Derivable.of_empty (h : Derivable (∅ : Theory L) s) : Derivable T s := by
  apply h.of_ss
  intro p hp
  replace hp : V ⊧/![p] (⊥ : 𝚫ᴬ₁.Semisentence 1).val := hp
  simp at hp

/-- If every formula of a derivable sequent other than `φ` is the negation of a formula derivable
together with side formulas satisfying `P`, then `φ` is derivable together with side formulas
satisfying `P`. -/
lemma Derivable.exists_of_forall_neg {m : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺 (m + 1)] {P : V → Prop}
    (hP : 𝚺ᴬ_[m + 1]-Predicate P) (hs : Derivable T s)
    (H : ∀ x ∈ s, x = φ ∨ ∃ a, x = neg L a ∧ ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = a ∨ P y) :
    ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = φ ∨ P y := by
  have hD : 𝚺ᴬ_[m + 1]-Predicate (Derivable T : V → Prop) := by
    apply Bounding.HierarchySymbol.Definable.exs
    exact DerivationOf.definable' (Γ := 𝚺) (m := m)
  have hQ {D : V → Prop} (hD : 𝚺ᴬ_[m + 1]-Predicate D) : 𝚺ᴬ_[m + 1]-Predicate fun k : V ↦
      ∃ t : V, D t ∧ ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k ≤ y) ∨ P y := by
    clear hs H
    definability
  have h₁ (k : V) : ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k ≤ y) ∨ P y := by
    induction k using InductionOnHierarchy.succ_induction 𝚺 (m + 1)
    case hP => exact hQ hD
    case x_2 => infer_instance
    case zero =>
      use s, hs
      intro y hy
      simp [hy]
    case succ k ih =>
      obtain ⟨t, hd, ht⟩ := ih
      by_cases hk : ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k + 1 ≤ y) ∨ P y
      · exact ⟨t, hd, hk⟩
      have h₂ : k ∈ t ∧ k ∈ s ∧ k ≠ φ := by
        push Not at hk
        obtain ⟨y, hyt, hyφ, hys, hyP⟩ := hk
        obtain ⟨hy, hky⟩ := ((ht y hyt).resolve_left hyφ).resolve_right hyP
        obtain rfl : k = y := le_antisymm hky (le_iff_lt_succ.mpr (hys hy))
        exact ⟨hyt, hy, hyφ⟩
      obtain ⟨a, rfl, u, hu, ha⟩ := (H k h₂.2.1).resolve_left h₂.2.2
      have htf : IsFormulaSet L t := hd.isFormulaSet
      have hfa : IsFormula L a := by simpa using htf _ h₂.1
      have hf : IsFormulaSet L (bitRemove (neg L a) t ∪ bitRemove a u) := by
        intro y hy
        rcases mem_cup_iff.mp hy with hy | hy
        · exact htf y (by simp_all)
        · exact hu.isFormulaSet y (by simp_all)
      have hd' : Derivable T (bitRemove (neg L a) t ∪ bitRemove a u) := by
        apply Derivable.cut a
        · apply hu.wk (by simp [hf, hfa])
          intro y hy
          by_cases hya : y = a <;> simp [hya, hy]
        · apply Derivable.wk (by simp [hf, hfa]) _ hd
          intro y hy
          by_cases hya : y = neg L a <;> simp [hya, hy]
      refine ⟨_, hd', ?_⟩
      intro y hy
      rcases mem_cup_iff.mp hy with hy | hy
      · obtain ⟨hne, hy⟩ := mem_bitRemove_iff.mp hy
        rcases ht y hy with h | ⟨hys, hky⟩ | h
        · exact Or.inl h
        · disj 2
          exact ⟨hys, succ_le_iff_lt.mpr (lt_of_le_of_ne hky hne.symm)⟩
        · disj 3
          exact h
      · obtain ⟨hne, hy⟩ := mem_bitRemove_iff.mp hy
        disj 3
        exact (ha y hy).resolve_left hne
  obtain ⟨t, hd, ht⟩ := h₁ s
  use t, hd
  intro y hy
  rcases ht y hy with h | ⟨hys, hsy⟩ | h
  · exact Or.inl h
  · exact absurd (lt_of_mem hys) hsy.not_gt
  · exact Or.inr h

/-- If every formula of a derivable sequent other than `φ` is the negation of a provable formula,
then `φ` is provable. -/
lemma Derivable.toProvable_of_forall_neg (hφ : IsFormula L φ) (hs : Derivable T s)
    (H : ∀ x ∈ s, x = φ ∨ ∃ a, x = neg L a ∧ Provable T a) : Provable T φ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 (0 + 1) := inferInstanceAs (V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  obtain ⟨t, ht, h⟩ := hs.exists_of_forall_neg (m := 0) (P := fun _ ↦ False) (by definability) <| by
    intro x hx
    refine (H x hx).imp_right ?_
    rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, _, hp.toDerivable, by simp⟩
  apply Derivable.toProvable
  apply ht.wk (by simp [hφ])
  intro x hx
  simpa using h x hx

end Derivable

/-- `φ` is derivable in pure logic from finitely many sentences satisfying `σ`. -/
def FefermanProvable (σ : ArithmeticSemisentence 1) (φ : V) : Prop :=
  ∃ s : V, Derivable (∅ : ArithmeticTheory) s ∧
    ∀ x ∈ s, x = φ ∨ ∃ a, (ℒₒᵣ).IsSentence a ∧ V ⊧/![a] σ ∧ x = neg ℒₒᵣ a

@[inherit_doc]
scoped notation "𝗣𝗿[" σ "]" => FefermanProvable σ

/-- The formula defining `𝗣𝗿[σ]`. -/
noncomputable def fefermanProvable (σ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “φ. ∃ s, !(derivable (∅ : ArithmeticTheory)) s ∧
    ∀ x ∈' s, x = φ ∨ ∃ a, !(isSentence ℒₒᵣ).sigma a ∧ !σ a ∧ !(negGraph ℒₒᵣ) x a”

/-- The sentence saying that `φ` is provable from the sentences satisfying `σ`. -/
noncomputable abbrev fefermanProvabilityPred (σ : ArithmeticSemisentence 1)
    (φ : ArithmeticSentence) : ArithmeticSentence := (fefermanProvable σ)/[⌜φ⌝]

/-- The consistency statement of the set of sentences satisfying `σ`. -/
noncomputable def fefermanCon (σ : ArithmeticSemisentence 1) : ArithmeticSentence :=
  ∼fefermanProvabilityPred σ ⊥

@[inherit_doc]
scoped notation "𝗖𝗼𝗻[" σ "]" => fefermanCon σ

variable {σ σ' : ArithmeticSemisentence 1}

@[simp]
lemma models_fefermanProvable_iff {φ : V} : V ⊧/![φ] (fefermanProvable σ) ↔ 𝗣𝗿[σ] φ := by
  simp [fefermanProvable, FefermanProvable]

@[simp]
lemma models_fefermanCon_iff :
    V↓[ℒₒᵣ] ⊧ 𝗖𝗼𝗻[σ] ↔ ¬𝗣𝗿[σ] (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [fefermanCon, models_iff]

lemma hierarchy_fefermanProvable {m : ℕ} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) (fefermanProvable σ) := by
  have h₁ (n : ℕ) (θ : 𝚺ᴬ₁.Semisentence n) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) θ.val :=
    θ.sigma_prop.mono (by simp)
  simp [fefermanProvable, hσ, h₁]

lemma hierarchy_fefermanCon {m : ℕ} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + 1) 𝗖𝗼𝗻[σ] := by
  simp [fefermanCon, hierarchy_fefermanProvable hσ]

namespace FefermanProvable

variable {φ : V}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma definable_of_hierarchy {m : ℕ} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ) :
    𝚺ᴬ_[m + 1]-Predicate fun a : V ↦ V ⊧/![a] σ :=
  Bounding.HierarchySymbol.Defined.to_definable
    (φ := (Bounding.HierarchySymbol.Semiformula.mkSigma σ hσ : 𝚺ᴬ_[m + 1].Semisentence 1)) <|
      .mk fun v ↦ by simp [← Matrix.fun_eq_vec_one]

lemma definable {m : ℕ} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ) :
    𝚺ᴬ_[m + 1]-Predicate (𝗣𝗿[σ] : V → Prop) :=
  (definable_of_hierarchy (hierarchy_fefermanProvable hσ)).of_iff (by simp)

lemma mono (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] σ → V ⊧/![a] σ') :
    𝗣𝗿[σ] φ → 𝗣𝗿[σ'] φ := by
  rintro ⟨s, hs, H⟩
  use s, hs
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hσ, hxa⟩
  exact ⟨a, ha, h a ha hσ, hxa⟩

lemma of_axiom (hφ : (ℒₒᵣ).IsSentence φ) (h : V ⊧/![φ] σ) : 𝗣𝗿[σ] φ := by
  refine ⟨{φ, neg ℒₒᵣ φ}, Derivable.em (by simp [hφ.isSemiformula]) φ (by simp) (by simp), ?_⟩
  intro x hx
  refine (show x = φ ∨ x = neg ℒₒᵣ φ by simpa using hx).imp_right ?_
  intro hx
  exact ⟨φ, hφ, h, hx⟩

/-- In `𝗜𝚺 (m + 1)`, sentences provable from a `𝚺ᴬ_[m + 1]` axiom set are redundant as axioms. -/
lemma of_forall_provable_of_hierarchy {m : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺 (m + 1)]
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) σ)
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] σ' → 𝗣𝗿[σ] a) :
    𝗣𝗿[σ'] φ → 𝗣𝗿[σ] φ := by
  rintro ⟨s, hs, H⟩
  have hP {Q : V → Prop} (hQ : 𝚺ᴬ_[m + 1]-Predicate Q) :
      𝚺ᴬ_[m + 1]-Predicate fun x ↦ ∃ a, (ℒₒᵣ).IsSentence a ∧ Q a ∧ x = neg ℒₒᵣ a := by
    definability
  apply hs.exists_of_forall_neg (hP (definable_of_hierarchy hσ))
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hσ', hxa⟩
  exact ⟨a, hxa, h a ha hσ'⟩

lemma of_forall_provable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] σ' → 𝗣𝗿[σ] a) :
    𝗣𝗿[σ'] φ → 𝗣𝗿[σ] φ := by
  obtain ⟨m, hm⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] σ
  exact of_forall_provable_of_hierarchy ((hm 𝚺).mono m.le_succ) h

/-- - [Nie05, Lemma 1(a)] -/
lemma and_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hφ : (ℒₒᵣ).IsSentence φ) :
    𝗣𝗿[fefermanProvable σ ⋏ fefermanProvable σ'] φ ↔ 𝗣𝗿[σ] φ ∧ 𝗣𝗿[σ'] φ := by
  constructor
  · intro h
    constructor <;> apply of_forall_provable _ h <;> simp +contextual
  · intro h
    exact of_axiom hφ (by simpa using h)

section Theory

variable {T : ArithmeticTheory} [T.Δ₁]

lemma provable (hφ : IsFormula ℒₒᵣ φ)
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] σ → Provable T a) :
    𝗣𝗿[σ] φ → Provable T φ := by
  rintro ⟨s, hs, H⟩
  apply hs.of_empty.toProvable_of_forall_neg hφ
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hσ, hxa⟩
  exact ⟨a, hxa, h a ha hσ⟩

lemma of_provable (hT : ∀ p ∈ T.Δ₁Class (V := V), (ℒₒᵣ).IsSentence p) (h : Provable T φ) :
    𝗣𝗿[T.Δ₁ch.val] φ := by
  obtain ⟨d, hd, hd'⟩ := h
  obtain ⟨c, hcd, hc⟩ := finset_comprehension₁ (Γ := 𝚺) (P := (· ∈ T.Δ₁Class)) (by definability)
    (d + 1)
  obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := neg ℒₒᵣ) (by definability) c
  replace ht (x : V) : x ∈ t ↔ ∃ p ≤ d, p ∈ T.Δ₁Class ∧ x = neg ℒₒᵣ p := by
    rw [ht]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpd : p < d + 1 := lt_exp_iff.mp hcd p hp
      exact ⟨p, le_iff_lt_succ.mpr hpd, (hc p hpd).mp hp, rfl⟩
    · rintro ⟨p, hpd, hp, rfl⟩
      exact ⟨p, (hc p (le_iff_lt_succ.mp hpd)).mpr hp, rfl⟩
  have h₁ (x : V) (hx : x ∈ t) : (ℒₒᵣ).IsSentence x := by
    obtain ⟨p, -, hp, rfl⟩ := (ht x).mp hx
    simpa using hT p hp
  have h₂ : setShift ℒₒᵣ t = t := by
    apply mem_ext
    intro x
    rw [mem_setShift_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [(h₁ y hy).shift_eq]
    · intro hx
      exact ⟨x, hx, (h₁ x hx).shift_eq.symm⟩
  refine ⟨_, Derivation.derivable_union_of_replacement (fun x hx ↦ (h₁ x hx).isSemiformula) h₂ ?_ hd',
    ?_⟩
  · intro p hp hpT
    use p, (ht _).mpr ⟨p, hp, hpT, rfl⟩
    exact Derivable.em (by simp [(hT p hpT).isSemiformula]) p (by simp) (by simp)
  · intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact Or.inl (by simpa [hd] using hx)
    · obtain ⟨p, -, hp, rfl⟩ := (ht x).mp hx
      exact Or.inr ⟨p, hT p hp, hp, rfl⟩

lemma iff_provable (hT : ∀ p ∈ T.Δ₁Class (V := V), (ℒₒᵣ).IsSentence p) (hφ : IsFormula ℒₒᵣ φ) :
    𝗣𝗿[T.Δ₁ch.val] φ ↔ Provable T φ :=
  ⟨provable hφ fun _ ha hT ↦ (Derivable.by_axm (by simp [ha.isSemiformula]) _ (by simp) hT).toProvable,
    of_provable hT⟩

end Theory

lemma standard_iff {φ : ArithmeticSentence} :
    𝗣𝗿[σ] (⌜φ⌝ : ℕ) ↔ {τ : ArithmeticSentence | ℕ ⊧/![⌜τ⌝] σ} ⊢ φ := by
  constructor
  · rintro ⟨s, hs, H⟩
    have hU : {τ : ArithmeticSentence | ℕ ⊧/![⌜τ⌝] σ ∧ neg ℒₒᵣ (⌜τ⌝ : ℕ) ∈ s}.Finite := by
      apply Set.Finite.of_injOn (f := fun τ ↦ neg ℒₒᵣ (⌜τ⌝ : ℕ)) _ _ (Set.finite_Iio s)
      · rintro τ ⟨-, hτ⟩
        exact lt_of_mem hτ
      · intro τ _ τ' _ h
        simpa [neg_inj_iff] using h
    let _ := Theory.Δ₁.ofFinite _ hU
    apply (WeakerThan.ofSubset (fun τ hτ ↦ hτ.1) :
      {τ : ArithmeticSentence | ℕ ⊧/![⌜τ⌝] σ ∧ neg ℒₒᵣ (⌜τ⌝ : ℕ) ∈ s} ⪯ _).pbl
    apply Provable.sound
    apply hs.of_empty.toProvable_of_forall_neg (by simp)
    intro x hx
    refine (H x hx).imp_right ?_
    rintro ⟨a, ha, hσ, rfl⟩
    obtain ⟨τ, rfl⟩ := ha.sound
    exact ⟨_, rfl, internalize_provability <| by_axm (And.intro hσ hx)⟩
  · intro h
    obtain ⟨U, hU, hfin, hφ⟩ := Compact.finite_provable h
    let _ := Theory.Δ₁.ofFinite U hfin
    have hT (p : ℕ) (hp : p ∈ Theory.Δ₁Class U) : ∃ τ ∈ U, p = ⌜τ⌝ := by
      simpa using (Derivation.mem_deltaClass_ofList_iff hfin.toFinset.toList p).mp hp
    apply mono _ <| of_provable _ (internalize_provability hφ)
    · intro a _ ha
      obtain ⟨τ, hτ, rfl⟩ := hT a ha
      exact hU hτ
    · intro a ha
      obtain ⟨τ, -, rfl⟩ := hT a ha
      exact .quote τ

end FefermanProvable

/-- Over `𝗜𝚺₁`, provability from the canonical representation of `T` is the standard provability
predicate of `T`. -/
theorem provable_fefermanProvabilityPred_iff_standardProvability (T : ArithmeticTheory) [T.Δ₁]
    [Theory.Δ₁.Sentential T] (φ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPred T.Δ₁ch.val φ 🡘 T.standardProvability φ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def] using
      FefermanProvable.iff_provable (Theory.Δ₁.Sentential.forall_isSentence (V := V) T) (by simp)

lemma provable_fefermanCon_iff_consistent (T : ArithmeticTheory) [T.Δ₁]
    [Theory.Δ₁.Sentential T] : 𝗜𝚺₁ ⊢ 𝗖𝗼𝗻[T.Δ₁ch.val] 🡘 T.consistent.val := by
  have h := provable_fefermanProvabilityPred_iff_standardProvability T ⊥
  change 𝗜𝚺₁ ⊢ ∼_ 🡘 ∼_
  cl_prover [h]

/-- - [Nie05, Lemma 1(b)] -/
theorem provable_fefermanCon_and_iff (σ σ' : ArithmeticSemisentence 1) :
    𝗣𝗔 ⊢ 𝗖𝗼𝗻[σ] ⋎ 𝗖𝗼𝗻[σ'] 🡘 𝗖𝗼𝗻[fefermanProvable σ ⋏ fefermanProvable σ'] :=
  complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    simp [FefermanProvable.and_iff, imp_iff_not_or]

end FFL.FirstOrder.Arithmetic.Bootstrapping
