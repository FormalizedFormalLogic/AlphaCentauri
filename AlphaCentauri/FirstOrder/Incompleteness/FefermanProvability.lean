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

/-- `φ` is derivable in pure logic from finitely many sentences satisfying `τ`. -/
def FefermanProvable (τ : ArithmeticSemisentence 1) (φ : V) : Prop :=
  ∃ s : V, Derivable (∅ : ArithmeticTheory) s ∧
    ∀ x ∈ s, x = φ ∨ ∃ a, (ℒₒᵣ).IsSentence a ∧ V ⊧/![a] τ ∧ x = neg ℒₒᵣ a

/-- The formula defining `FefermanProvable τ`. -/
noncomputable def fefermanProvable (τ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “φ. ∃ s, !(derivable (∅ : ArithmeticTheory)) s ∧
    ∀ x ∈' s, x = φ ∨ ∃ a, !(isSentence ℒₒᵣ).sigma a ∧ !τ a ∧ !(negGraph ℒₒᵣ) x a”

/-- The sentence saying that `φ` is provable from the sentences satisfying `τ`. -/
noncomputable abbrev fefermanProvabilityPred (τ : ArithmeticSemisentence 1)
    (φ : ArithmeticSentence) : ArithmeticSentence := (fefermanProvable τ)/[⌜φ⌝]

/-- The consistency statement of the set of sentences satisfying `τ`. -/
noncomputable def fefermanCon (τ : ArithmeticSemisentence 1) : ArithmeticSentence :=
  ∼fefermanProvabilityPred τ ⊥

variable {τ τ' : ArithmeticSemisentence 1}

@[simp]
lemma models_fefermanProvable_iff {φ : V} :
    V ⊧/![φ] (fefermanProvable τ) ↔ FefermanProvable τ φ := by
  simp [fefermanProvable, FefermanProvable]

@[simp]
lemma models_fefermanCon_iff :
    V↓[ℒₒᵣ] ⊧ fefermanCon τ ↔ ¬FefermanProvable τ (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [fefermanCon]

lemma hierarchy_fefermanProvable {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) (fefermanProvable τ) := by
  have h₁ (n : ℕ) (θ : 𝚺ᴬ₁.Semisentence n) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) θ.val :=
    θ.sigma_prop.mono (by simp)
  simp [fefermanProvable, hτ, h₁]

lemma hierarchy_fefermanCon {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (m + 1) (fefermanCon τ) := by
  simp [fefermanCon, hierarchy_fefermanProvable hτ]

namespace FefermanProvable

variable {φ : V}

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma definable_of_hierarchy {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    𝚺ᴬ_[m + 1]-Predicate fun a : V ↦ V ⊧/![a] τ :=
  Bounding.HierarchySymbol.Defined.to_definable
    (φ := (Bounding.HierarchySymbol.Semiformula.mkSigma τ hτ : 𝚺ᴬ_[m + 1].Semisentence 1)) <|
      .mk fun v ↦ by simp [← Matrix.fun_eq_vec_one]

lemma definable {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    𝚺ᴬ_[m + 1]-Predicate (FefermanProvable τ : V → Prop) :=
  (definable_of_hierarchy (hierarchy_fefermanProvable hτ)).of_iff (by simp)

lemma mono (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] τ → V ⊧/![a] τ') :
    FefermanProvable τ φ → FefermanProvable τ' φ := by
  rintro ⟨s, hs, H⟩
  use s, hs
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hτ, hxa⟩
  exact ⟨a, ha, h a ha hτ, hxa⟩

lemma of_axiom (hφ : (ℒₒᵣ).IsSentence φ) (h : V ⊧/![φ] τ) : FefermanProvable τ φ := by
  refine ⟨{φ, neg ℒₒᵣ φ}, Derivable.em (by simp [hφ.isSemiformula]) φ (by simp) (by simp), ?_⟩
  intro x hx
  refine (show x = φ ∨ x = neg ℒₒᵣ φ by simpa using hx).imp_right ?_
  intro hx
  exact ⟨φ, hφ, h, hx⟩

/-- In `𝗜𝚺 (m + 1)`, sentences provable from a `𝚺ᴬ_[m + 1]` axiom set are redundant as axioms. -/
lemma of_forall_provable_of_hierarchy {m : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)]
    (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ)
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] τ' → FefermanProvable τ a) :
    FefermanProvable τ' φ → FefermanProvable τ φ := by
  rintro ⟨s, hs, H⟩
  have hP {Q : V → Prop} (hQ : 𝚺ᴬ_[m + 1]-Predicate Q) :
      𝚺ᴬ_[m + 1]-Predicate fun x ↦ ∃ a, (ℒₒᵣ).IsSentence a ∧ Q a ∧ x = neg ℒₒᵣ a := by
    definability
  apply hs.exists_of_forall_neg (hP (definable_of_hierarchy hτ))
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hτ', hxa⟩
  exact ⟨a, hxa, h a ha hτ'⟩

lemma of_forall_provable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] τ' → FefermanProvable τ a) :
    FefermanProvable τ' φ → FefermanProvable τ φ := by
  obtain ⟨m, hm⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] τ
  exact of_forall_provable_of_hierarchy ((hm 𝚺).mono m.le_succ) h

/-- - [Nie05, Lemma 1(a)] -/
lemma and_iff [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hφ : (ℒₒᵣ).IsSentence φ) :
    FefermanProvable (fefermanProvable τ ⋏ fefermanProvable τ') φ ↔
      FefermanProvable τ φ ∧ FefermanProvable τ' φ := by
  constructor
  · intro h
    constructor <;> apply of_forall_provable _ h <;> simp +contextual
  · intro h
    exact of_axiom hφ (by simpa using h)

section Theory

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

lemma provable (hφ : IsFormula ℒₒᵣ φ)
    (h : ∀ a : V, (ℒₒᵣ).IsSentence a → V ⊧/![a] τ → Provable T a) :
    FefermanProvable τ φ → Provable T φ := by
  rintro ⟨s, hs, H⟩
  apply hs.of_empty.toProvable_of_forall_neg hφ
  intro x hx
  refine (H x hx).imp_right ?_
  rintro ⟨a, ha, hτ, hxa⟩
  exact ⟨a, hxa, h a ha hτ⟩

lemma of_provable (h : Provable T φ) :
    FefermanProvable (Theory.Presentation.prenex T).val φ := by
  obtain ⟨d, hd, hd'⟩ := h
  obtain ⟨c, hcd, hc⟩ := finset_comprehension₁ (Γ := 𝚺)
    (P := fun p ↦ p ∈ T.axiomClass ∧ (ℒₒᵣ).IsSentence p) (by definability) (d + 1)
  obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := neg ℒₒᵣ) (by definability) c
  replace ht (x : V) : x ∈ t ↔ ∃ p ≤ d, (p ∈ T.axiomClass ∧ (ℒₒᵣ).IsSentence p) ∧
      x = neg ℒₒᵣ p := by
    rw [ht]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpd : p < d + 1 := lt_exp_iff.mp hcd p hp
      exact ⟨p, le_iff_lt_succ.mpr hpd, (hc p hpd).mp hp, rfl⟩
    · rintro ⟨p, hpd, hp, rfl⟩
      exact ⟨p, (hc p (le_iff_lt_succ.mp hpd)).mpr hp, rfl⟩
  have h₁ (x : V) (hx : x ∈ t) : (ℒₒᵣ).IsSentence x := by
    obtain ⟨p, -, ⟨-, hp⟩, rfl⟩ := (ht x).mp hx
    simpa using hp
  refine ⟨_, Derivation.derivable_union_of_replacement (fun x hx ↦ (h₁ x hx).isSemiformula)
    (setShift_eq_self fun x hx ↦ (h₁ x hx).shift_eq) ?_ hd', ?_⟩
  · intro p hp hps hpT
    use p, (ht _).mpr ⟨p, hp, ⟨hpT, hps⟩, rfl⟩
    exact Derivable.em (by simp [hps.isSemiformula]) p (by simp) (by simp)
  · intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact Or.inl (by simpa [hd] using hx)
    · obtain ⟨p, -, ⟨hpT, hp⟩, rfl⟩ := (ht x).mp hx
      exact Or.inr ⟨p, hp, hpT, rfl⟩

lemma iff_provable (hφ : IsFormula ℒₒᵣ φ) :
    FefermanProvable (Theory.Presentation.prenex T).val φ ↔ Provable T φ := by
  constructor
  · apply provable hφ
    intro a ha haT
    exact (Derivable.by_axm (by simp [ha.isSemiformula]) a (by simp) ha
      (show a ∈ T.axiomClass from haT)).toProvable
  · exact of_provable

end Theory

lemma standard_iff {φ : ArithmeticSentence} :
    FefermanProvable τ (⌜φ⌝ : ℕ) ↔ {σ : ArithmeticSentence | ℕ ⊧/![⌜σ⌝] τ} ⊢ φ := by
  constructor
  · rintro ⟨s, hs, H⟩
    have hU : {σ : ArithmeticSentence | ℕ ⊧/![⌜σ⌝] τ ∧ neg ℒₒᵣ (⌜σ⌝ : ℕ) ∈ s}.Finite := by
      apply Set.Finite.of_injOn (f := fun σ ↦ neg ℒₒᵣ (⌜σ⌝ : ℕ)) _ _ (Set.finite_Iio s)
      · rintro σ ⟨-, hσ⟩
        exact lt_of_mem hσ
      · intro σ _ σ' _ h
        simpa [neg_inj_iff] using h
    let _ := Theory.Presentation.ofFinite _ hU
    apply (WeakerThan.ofSubset (fun σ hσ ↦ hσ.1) :
      {σ : ArithmeticSentence | ℕ ⊧/![⌜σ⌝] τ ∧ neg ℒₒᵣ (⌜σ⌝ : ℕ) ∈ s} ⪯ _).pbl
    apply Provable.sound
    apply hs.of_empty.toProvable_of_forall_neg (by simp)
    intro x hx
    refine (H x hx).imp_right ?_
    rintro ⟨a, ha, hτ, rfl⟩
    obtain ⟨σ, rfl⟩ := ha.sound
    exact ⟨_, rfl, internalize_provability <| by_axm (And.intro hτ hx)⟩
  · intro h
    obtain ⟨U, hU, hfin, hφ⟩ := Compact.finite_provable h
    let _ := Theory.Presentation.ofFinite U hfin
    have hT (p : ℕ) (hp : p ∈ Theory.axiomClass U) : ∃ σ ∈ U, p = ⌜σ⌝ := by
      simpa using (mem_axiomClass_ofFinite_iff hfin p).mp hp
    apply mono _ <| of_provable (internalize_provability hφ)
    intro a _ ha
    obtain ⟨σ, hσ, rfl⟩ := hT a ha
    exact hU hσ

end FefermanProvable

/-- Over `𝗜𝚺₁`, provability from the canonical representation of `T` is the standard provability
predicate of `T`. -/
theorem provable_fefermanProvabilityPred_iff_standardProvability (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] (φ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPred (Theory.Presentation.prenex T).val φ 🡘
      T.standardProvability φ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def, -Bounding.Prenex.val_sigmaInv] using
      FefermanProvable.iff_provable (V := V) (T := T) (φ := ⌜φ⌝) (by simp)

lemma provable_fefermanCon_iff_consistent (T : ArithmeticTheory) [T.Presentation 𝚺 1] :
    𝗜𝚺₁ ⊢ fefermanCon (Theory.Presentation.prenex T).val 🡘 T.consistent.val := by
  have h := provable_fefermanProvabilityPred_iff_standardProvability T ⊥
  change 𝗜𝚺₁ ⊢ ∼_ 🡘 ∼_
  cl_prover [h]

/-- - [Nie05, Lemma 1(b)] -/
theorem provable_fefermanCon_and_iff (τ τ' : ArithmeticSemisentence 1) :
    𝗣𝗔 ⊢ fefermanCon τ ⋎ fefermanCon τ' 🡘 fefermanCon (fefermanProvable τ ⋏ fefermanProvable τ') :=
  complete 𝗣𝗔 _ fun (V : Type) _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    simp [FefermanProvable.and_iff, imp_iff_not_or, -models_iff]

end FFL.FirstOrder.Arithmetic.Bootstrapping
