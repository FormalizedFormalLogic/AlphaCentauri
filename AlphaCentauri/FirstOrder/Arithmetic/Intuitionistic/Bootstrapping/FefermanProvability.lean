module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Slash
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Coding
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Basic

/-!
# Feferman provability for intuitionistic arithmetic

The provability predicate over `LJ` of a set of intuitionistic sentences represented by an arbitrary
arithmetical formula, and the provability predicate over `𝗛𝗔` given by a presentation of a theory.

- [Vis82]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable (L : Language) [L.Encodable] [L.LORDefinable] in
/-- `p` is derivable in `LJ` from finitely many sentences of the language `L` satisfying `τ`. -/
def FefermanProvableInᵢ (τ : ArithmeticSemisentence 1) (p : V) : Prop :=
  ∃ s : V, (∀ a ∈ s, IsSentenceᵢ L a ∧ V ⊧/![a] τ) ∧ Derivableᵢ L s p

/-- `p` is derivable in `LJ` from finitely many sentences satisfying `τ`. -/
def FefermanProvableᵢ (τ : ArithmeticSemisentence 1) (p : V) : Prop :=
  ∃ s : V, (∀ a ∈ s, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ) ∧ Derivableᵢ ℒₒᵣ s p

noncomputable def fefermanProvableᵢ (τ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “p. ∃ s, (∀ a ∈' s, !(isSentenceᵢ ℒₒᵣ).sigma a ∧ !τ a) ∧ !(derivableᵢ ℒₒᵣ) s p”

noncomputable abbrev fefermanProvabilityPredᵢ (τ : ArithmeticSemisentence 1)
    (σ : Sentenceᵢ ℒₒᵣ) : ArithmeticSentence := (fefermanProvableᵢ τ)/[⌜σ⌝]

variable {τ τ' : ArithmeticSemisentence 1}

@[simp, grind =]
lemma models_fefermanProvableᵢ_iff {p : V} :
    V ⊧/![p] (fefermanProvableᵢ τ) ↔ FefermanProvableᵢ τ p := by
  simp [fefermanProvableᵢ, FefermanProvableᵢ]

lemma hierarchy_fefermanProvableᵢ {m : ℕ} (hτ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) τ) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) (fefermanProvableᵢ τ) := by
  have h₁ (n : ℕ) (θ : 𝚺ᴬ₁.Semisentence n) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 1) θ.val :=
    θ.sigma_prop.mono (by simp)
  simp [fefermanProvableᵢ, hτ, h₁]

@[simp, grind =]
lemma fefermanProvableInᵢ_oRing {p : V} :
    FefermanProvableInᵢ ℒₒᵣ τ p ↔ FefermanProvableᵢ τ p := Iff.rfl

lemma FefermanProvableInᵢ.of_provable {L : Language} [L.Encodable] [L.LORDefinable]
    {T : Theoryᵢ L} {σ : Sentenceᵢ L}
    (hT : ∀ π ∈ T, V ⊧/![(⌜π⌝ : V)] τ) (h : T ⊢ σ) : FefermanProvableInᵢ L τ (⌜σ⌝ : V) := by
  obtain ⟨⟨Γ, hΓ, d⟩⟩ := h
  have code : ∃ s : V, ∀ x, x ∈ s ↔ ∃ π ∈ Γ, x = ⌜π⌝ := by
    clear hΓ d
    induction Γ using Multiset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | cons π Γ ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨insert ⌜π⌝ s, by simp [hs]⟩
  obtain ⟨s, hs⟩ := code
  have h : ∀ a ∈ s, IsSentenceᵢ L a ∧ V ⊧/![a] τ := by
    intro a ha
    obtain ⟨π, hπ, rfl⟩ := (hs a).mp ha
    exact ⟨.quote π, hT π (hΓ π hπ)⟩
  use s, h
  apply Derivableᵢ.of_derivation d fun a ha ↦ (h a ha).1.isFormulaᵢ
  intro φ hφ
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hφ
  exact (hs _).mpr ⟨π, hπ, rfl⟩

namespace FefermanProvableᵢ

variable {p q : V}

@[grind →]
lemma isFormulaᵢ (h : FefermanProvableᵢ τ p) : IsFormulaᵢ ℒₒᵣ p := by
  obtain ⟨s, -, h⟩ := h
  exact h.isFormulaᵢ

@[grind .]
lemma of_axiom (hp : IsSentenceᵢ ℒₒᵣ p) (h : V ⊧/![p] τ) : FefermanProvableᵢ τ p := by
  use {p}
  and_intros
  · intro a ha
    obtain rfl : a = p := by simpa using ha
    exact ⟨hp, h⟩
  · exact .initial (IsFormulaSetᵢ.singleton.mpr hp.isFormulaᵢ) (by simp)

lemma mono (h : ∀ a : V, IsSentenceᵢ ℒₒᵣ a → V ⊧/![a] τ → V ⊧/![a] τ') :
    FefermanProvableᵢ τ p → FefermanProvableᵢ τ' p := by
  rintro ⟨s, hs, d⟩
  exact ⟨s, fun a ha ↦ ⟨(hs a ha).1, h a (hs a ha).1 (hs a ha).2⟩, d⟩

@[grind →]
lemma mp (h₁ : FefermanProvableᵢ τ (p ^🡒 q)) (h₂ : FefermanProvableᵢ τ p) :
    FefermanProvableᵢ τ q := by
  obtain ⟨s₁, hs₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, d₂⟩ := h₂
  have hs : ∀ a ∈ s₁ ∪ s₂, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ := by
    intro a ha
    exact (mem_cup_iff.mp ha).elim (hs₁ a) (hs₂ a)
  have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦ (hs a ha).1.isFormulaᵢ
  use s₁ ∪ s₂, hs
  apply Derivableᵢ.mp (p := p)
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂

lemma and (h₁ : FefermanProvableᵢ τ p) (h₂ : FefermanProvableᵢ τ q) :
    FefermanProvableᵢ τ (p ^⋏ q) := by
  obtain ⟨s₁, hs₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, d₂⟩ := h₂
  have hs : ∀ a ∈ s₁ ∪ s₂, IsSentenceᵢ ℒₒᵣ a ∧ V ⊧/![a] τ := by
    intro a ha
    exact (mem_cup_iff.mp ha).elim (hs₁ a) (hs₂ a)
  have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦ (hs a ha).1.isFormulaᵢ
  use s₁ ∪ s₂, hs
  apply Derivableᵢ.andRight
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
  · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂

@[grind →]
lemma of_and_left (h : FefermanProvableᵢ τ (p ^⋏ q)) : FefermanProvableᵢ τ p := by
  obtain ⟨s, hs, d⟩ := h
  have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using d.isFormulaᵢ
  use s, hs
  apply d.cut
  apply Derivableᵢ.andLeft (p := p) (q := q) (by simp)
  exact .initial (by simp [hpq, d.isFormulaSetᵢ]) (by simp)

@[grind →]
lemma of_and_right (h : FefermanProvableᵢ τ (p ^⋏ q)) : FefermanProvableᵢ τ q := by
  obtain ⟨s, hs, d⟩ := h
  have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using d.isFormulaᵢ
  use s, hs
  apply d.cut
  apply Derivableᵢ.andLeft (p := p) (q := q) (by simp)
  exact .initial (by simp [hpq, d.isFormulaSetᵢ]) (by simp)

lemma specialize {t : V} (h : FefermanProvableᵢ τ (^∀ p)) (ht : IsTerm ℒₒᵣ t) :
    FefermanProvableᵢ τ (substs1ᵢ ℒₒᵣ t p) := by
  obtain ⟨s, hs, d⟩ := h
  have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using d.isFormulaᵢ
  have hf : IsFormulaSetᵢ ℒₒᵣ (insert (substs1ᵢ ℒₒᵣ t p) (insert (^∀ p) s)) := by
    simp [IsSemiformulaᵢ.substs1 ht hp, hp, d.isFormulaSetᵢ]
  use s, hs
  apply d.cut
  exact .allLeft (p := p) (by simp) ht (.initial hf (by simp))

lemma exs {t : V} (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (ht : IsTerm ℒₒᵣ t)
    (h : FefermanProvableᵢ τ (substs1ᵢ ℒₒᵣ t p)) : FefermanProvableᵢ τ (^∃ p) := by
  obtain ⟨s, hs, d⟩ := h
  exact ⟨s, hs, d.exsRight hp ht⟩

/-- A formula derivable from provable formulas is provable. -/
lemma of_derivableᵢ {τ : 𝚺ᴬ₁.Semisentence 1} {s : V} (hs : ∀ x ∈ s, FefermanProvableᵢ τ.val x)
    (h : Derivableᵢ ℒₒᵣ s p) : FefermanProvableᵢ τ.val p := by
  have hτ : 𝚺ᴬ₁-Predicate[V] fun x ↦ V ⊧/![x] τ.val :=
    (show 𝚺ᴬ₁-Predicate[V] (fun x ↦ V ⊧/![x] τ.val) via τ from
      .mk fun v ↦ by conv_lhs => rw [Matrix.fun_eq_vec_one v]).to_definable
  exact h.cut_all (.and (by definability) hτ) hs

lemma of_provable {T : ArithmeticTheoryᵢ} {σ : Sentenceᵢ ℒₒᵣ}
    (hT : ∀ π ∈ T, V ⊧/![(⌜π⌝ : V)] τ) (h : T ⊢ σ) : FefermanProvableᵢ τ (⌜σ⌝ : V) :=
  FefermanProvableInᵢ.of_provable hT h

end FefermanProvableᵢ

@[grind =]
theorem FefermanProvableᵢ.standard_iff {σ : Sentenceᵢ ℒₒᵣ} :
    FefermanProvableᵢ τ (⌜σ⌝ : ℕ) ↔
      ({π : Sentenceᵢ ℒₒᵣ | ℕ ⊧/![⌜π⌝] τ} : ArithmeticTheoryᵢ) ⊢ σ := by
  constructor
  · rintro ⟨s, hs, d⟩
    apply Theoryᵢ.provable_iff_derivable.mpr
    apply (Derivableᵢ.sound (φ := (σ : Propositionᵢ ℒₒᵣ)) d).mono
    intro ψ hψ
    obtain ⟨hψ', hτ⟩ := hs _ hψ
    obtain ⟨π, hπ⟩ := hψ'.sound
    obtain rfl : Rewriting.emb π = ψ := (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp hπ
    exact ⟨π, hτ, rfl⟩
  · exact of_provable fun _ h ↦ h

/-! ## Presented theories -/

section

open FFL.Entailment HeytingArithmetic ProvabilityAbstraction Theoryᵢ

variable {T : ArithmeticTheoryᵢ} {Γ : Polarity} {k : ℕ} {σ π : Sentenceᵢ ℒₒᵣ}

@[grind =]
lemma fefermanProvableᵢ_formula_iff [T.Presentation Γ k] :
    FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : ℕ) ↔ T ⊢ σ := by
  have h : ({π | ℕ ⊧/![⌜π⌝] (Presentation.formula T).val} : ArithmeticTheoryᵢ) = T :=
    Set.ext Presentation.mem_iff
  rw [FefermanProvableᵢ.standard_iff, h]

/-- The provability predicate given by the presentation `τ` of `T`. -/
noncomputable def fefermanProvability (τ : T.Presentation Γ k) : Provabilityᵢ 𝗛𝗔 T where
  prov := (fefermanProvableᵢ (Presentation.formula T).val)ⁱ

@[grind =]
lemma fefermanProvability_apply (τ : T.Presentation Γ k) :
    fefermanProvability τ σ = (fefermanProvabilityPredᵢ (Presentation.formula T).val σ)ⁱ :=
  (Semiformula.toIntuitionistic_rew _ _).symm

lemma FefermanProvableInᵢ.of_presentation {L : Language} [L.Encodable] [L.LORDefinable]
    {T : Theoryᵢ L} [T.Presentation 𝚺 1] {σ : Sentenceᵢ L} (h : T ⊢ σ) :
    FefermanProvableInᵢ L (Presentation.formula T).val (⌜σ⌝ : V) := by
  apply FefermanProvableInᵢ.of_provable _ h
  intro π hπ
  have h := nat_extention_sigmaOne V (σ := (Presentation.formula T).val/[⌜π⌝])
    ((Presentation.formula T).sigma_prop.rew _) <| by
    simpa using (Presentation.mem_iff π).mpr hπ
  simpa using h

lemma FefermanProvableᵢ.of_presentation [T.Presentation 𝚺 1] (h : T ⊢ σ) :
    FefermanProvableᵢ (Presentation.formula T).val (⌜σ⌝ : V) :=
  FefermanProvableInᵢ.of_presentation h

variable (T σ) in
@[simp, grind .]
lemma hierarchy_fefermanProvabilityPredᵢ [T.Presentation 𝚺 1] :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (fefermanProvabilityPredᵢ (Presentation.formula T).val σ) := by
  simp [hierarchy_fefermanProvableᵢ (Presentation.formula T).sigma_prop]

variable {U : ArithmeticTheoryᵢ}

instance (τ : T.Presentation 𝚺 1) [U.HierarchyClassicalSoundOn 𝚺 1] :
    (fefermanProvability τ).Reflection U where
  refl {σ} h := by
    rw [fefermanProvability_apply] at h
    apply fefermanProvableᵢ_formula_iff.mp
    simpa using
      ArithmeticTheoryᵢ.ClassicalSoundOn.sound h (hierarchy_fefermanProvabilityPredᵢ T σ)

instance (τ : T.Presentation 𝚺 1) [U.HierarchyClassicalDNERuleOn 𝚺 1] :
    (fefermanProvability τ).DNERule U where
  dne {σ} h := by
    rw [fefermanProvability_apply] at h ⊢
    exact ArithmeticTheoryᵢ.ClassicalDNERuleOn.dne h (hierarchy_fefermanProvabilityPredᵢ T σ)

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
