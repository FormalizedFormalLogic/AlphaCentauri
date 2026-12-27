module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FefermanProvability
public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Kripke.Truth

/-!
# The derivability condition D2 of Feferman provability

The condition holds for the presentations in every class of formulas.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

lemma provable_fefermanProvabilityPredᵢ_imp (τ : ArithmeticSemisentence 1)
    (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗜𝚺₁ ⊢ fefermanProvabilityPredᵢ τ (σ 🡒 π) 🡒 fefermanProvabilityPredᵢ τ σ 🡒
      fefermanProvabilityPredᵢ τ π :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun h₁ h₂ ↦ FefermanProvableᵢ.mp (V := V) (τ := τ) h₁ h₂

open FFL.Entailment HeytingArithmetic Kripke.Structure ProvabilityAbstraction Theoryᵢ

open scoped FFL.FirstOrder.KripkeStructure

variable {K : Kripke.Structure ℒₒᵣ} {x : K.World} {n : ℕ} {bv : Fin n → K.Carrier}

variable {τ : ArithmeticSemisentence 1} {σ π : Sentenceᵢ ℒₒᵣ}

/-- `x ∈ s`, together with the bound of the quantifier `∀ x ∈' s`. -/
private def bmem : ArithmeticSemisentence 2 := “x s. x < s ∧ x ∈ s”

private lemma forces_ballIn {i : Fin n} {φ : ArithmeticSemisentence (n + 1)} :
    x ⊩[bv|Empty.elim] (ballIn #i φ)ⁱ ↔ ∀ y, x ≼ y → ∀ a ∈ K.Domain y,
      y ⊩[![a, bv i]|Empty.elim] (∼bmem)ⁱ ∨ y ⊩[a :> bv|Empty.elim] φⁱ := by
  have e : (ballIn #i φ : ArithmeticSemisentence n) =
      ∀¹ ((∼“x s. x < s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎
        ((∼“x s. x ∈ s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎ φ)) := by
    have h : φ ⇜ (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) = φ := by
      have : Rew.subst (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) =
          Rew.id := by
        ext i <;> simp
      simp [Rewriting.subst, this]
    simp [ballIn, Semiformula.ballLT, h]
    rfl
  have hs (χ : ArithmeticSemisentence 2) (y : K.World) (a : K.Carrier) :
      y ⊩[a :> bv|Empty.elim] (χ ⇜ ![#0, #i.succ])ⁱ ↔ y ⊩[![a, bv i]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  have hb : (∼bmem)ⁱ = (∼“x s. x < s” : ArithmeticSemisentence 2)ⁱ ⋎
      (∼“x s. x ∈ s” : ArithmeticSemisentence 2)ⁱ := by simp [bmem]
  simp only [e, hb, Semiformula.toIntuitionistic_all, Semiformula.toIntuitionistic_or,
    Forces.all, Forces.or, hs, or_assoc]

private lemma forces_fefermanProvableᵢ {τ : ArithmeticSemisentence 1} {p : K.Carrier} :
    x ⊩[![p]|Empty.elim] (fefermanProvableᵢ τ)ⁱ ↔ ∃ s ∈ K.Domain x,
      (∀ y, x ≼ y → ∀ a ∈ K.Domain y, y ⊩[![a, s]|Empty.elim] (∼bmem)ⁱ ∨
        y ⊩[![a]|Empty.elim] (isSentenceᵢ ℒₒᵣ).sigma.valⁱ ∧ y ⊩[![a]|Empty.elim] τⁱ) ∧
      x ⊩[![s, p]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h₁ (χ : ArithmeticSemisentence 1) (y : K.World) (a s : K.Carrier) :
      y ⊩[![a, s, p]|Empty.elim] (χ ⇜ ![#0])ⁱ ↔ y ⊩[![a]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst (by simp)).trans
    simp [Matrix.constant_eq_singleton]
  have h₂ (χ : ArithmeticSemisentence 2) (s : K.Carrier) :
      x ⊩[![s, p]|Empty.elim] (χ ⇜ ![#0, #1])ⁱ ↔ x ⊩[![s, p]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  simp only [fefermanProvableᵢ, Semiformula.toIntuitionistic_exs,
    Semiformula.toIntuitionistic_and, Forces.ex, Forces.and,
    forces_ballIn, h₁, h₂]
  simp

private lemma forces_subst_quote {φ : Semisentenceᵢ ℒₒᵣ 1} {t : ClosedSemiterm ℒₒᵣ 0}
    {y : K.World} (hy : x ≼ y) : y ⊩ φ/[t] ↔
      y ⊩[![K.val x ![] Empty.elim t]|Empty.elim] φ := by
  have h (y : K.World) : K.Stable y ![] Empty.elim t :=
    stable_of_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) t
  rw [Forces.subst₁ (h y), h x y hy]

/-- The variable `#i` codes a set of formulas from which `σ` is derivable. -/
private noncomputable def derFrom (σ : Sentenceᵢ ℒₒᵣ) (i : Fin n) : ArithmeticSemisentence n :=
  (derivableᵢ ℒₒᵣ).val ⇜ ![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)]

private lemma forces_derFrom {i : Fin n} {y : K.World} (hy : x ≼ y) :
    y ⊩[bv|Empty.elim] (derFrom σ i)ⁱ ↔
      y ⊩[![bv i, K.val x ![] Empty.elim ⌜σ⌝]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h (y : K.World) : K.val y bv Empty.elim (Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)) =
      K.val y ![] Empty.elim ⌜σ⌝ := by
    apply (Semiterm.val_rew (s := K.str y) _ _).trans
    congr 1
    exact Subsingleton.elim _ _
  have hs (y : K.World) : K.Stable y ![] Empty.elim (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0) :=
    stable_of_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _
  have ht : ∀ j, K.Stable y bv Empty.elim
      ((![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)] : Fin 2 → ClosedSemiterm ℒₒᵣ n) j) := by
    intro j z hz
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (h z).trans <| (hs y z hz).trans (h y).symm
  apply (Forces.toIntuitionistic_subst ht).trans
  apply iff_of_eq
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (h y).trans (hs x y hy)

private lemma not_forces_neg_bmem {a s : K.Carrier} (ha : a ∈ K.Domain x) (hs : s ∈ K.Domain x)
    (h : x ⊩[![a, s]|Empty.elim] bmemⁱ) : x ⊮[![a, s]|Empty.elim] (∼bmem)ⁱ := by
  have h₁ : (fun i ↦ ((![⟨a, ha⟩, ⟨s, hs⟩] : Fin 2 → K.Domain x) i : K.Carrier)) = ![a, s] := by
    funext i
    cases i using Fin.cases <;> simp
  have h₂ : (fun i ↦ ((i.elim : K.Domain x) : K.Carrier)) = Empty.elim := Subsingleton.elim _ _
  have := Forces.not_toIntuitionistic_neg (φ := bmem)
    (bv := ![⟨a, ha⟩, ⟨s, hs⟩]) (fv := fun i ↦ i.elim) (x := x)
  rw [h₁, h₂] at this
  exact this h

lemma provable_fefermanProvableᵢ_imp :
    𝗛𝗔 ⊢ (fefermanProvableᵢ τ)ⁱ/[⌜σ 🡒 π⌝] 🡒 (fefermanProvableᵢ τ)ⁱ/[⌜σ⌝] 🡒
      (fefermanProvableᵢ τ)ⁱ/[⌜π⌝] := by
  let ψ : ArithmeticSemisentence 2 :=
    ∃¹ (ballIn #0 (bmem ⇜ ![#0, #2] ⋎ bmem ⇜ ![#0, #3]) ⋏ derFrom π 0)
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ := by simp [ψ, bmem, derFrom]
  have h : 𝗛𝗔 ⊢ ∀¹* ((derFrom (σ 🡒 π) 0 ⋏ derFrom σ 1 : ArithmeticSemisentence 2)ⁱ 🡒 ψⁱ) := by
    apply provable_imp_of_peano hψ
    apply complete 𝗣𝗔 _
    intro (V : Type) _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗜𝚺₁ 𝗣𝗔 inferInstance
    have key (s₂ s₁ : V) (d₁ : Derivableᵢ ℒₒᵣ s₁ ((⌜σ⌝ : V) ^🡒 ⌜π⌝))
        (d₂ : Derivableᵢ ℒₒᵣ s₂ (⌜σ⌝ : V)) :
        ∃ u, (∀ x ∈ u, x < s₁ ∧ x ∈ s₁ ∨ x < s₂ ∧ x ∈ s₂) ∧ Derivableᵢ ℒₒᵣ u (⌜π⌝ : V) := by
      use s₁ ∪ s₂
      and_intros
      · intro x hx
        exact (mem_cup_iff.mp hx).imp (fun h ↦ ⟨lt_of_mem h, h⟩) fun h ↦ ⟨lt_of_mem h, h⟩
      · have hf : IsFormulaSetᵢ ℒₒᵣ (s₁ ∪ s₂) := fun a ha ↦
          (mem_cup_iff.mp ha).elim (d₁.isFormulaSetᵢ a) (d₂.isFormulaSetᵢ a)
        apply Derivableᵢ.mp (p := ⌜σ⌝)
        · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inl ha) d₁
        · exact .weakening hf (fun a ha ↦ mem_cup_iff.mpr <| .inr ha) d₂
    simpa [models_iff, ψ, bmem, derFrom, allClosure_succ] using key
  apply Theoryᵢ.complete
  intro K hK x y hy h₁ z hz h₂
  rw [forces_subst_quote hy, forces_fefermanProvableᵢ] at h₁
  rw [forces_subst_quote (K.rel_trans hy hz), forces_fefermanProvableᵢ] at h₂ ⊢
  obtain ⟨s₁, hs₁, h₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, h₂, d₂⟩ := h₂
  have hs₁' := K.domain_monotone hz hs₁
  have hq : K.val x ![] Empty.elim (⌜σ 🡒 π⌝ : ClosedSemiterm ℒₒᵣ 0) ∈ K.Domain y :=
    K.domain_monotone hy <| val_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _
  have d₁' := d₁.monotone (Fin.cases hs₁ <| Fin.cases hq fun i ↦ i.elim0) (fun i ↦ i.elim) hz
  obtain ⟨s, hs, hb, d⟩ := (K.sound_theory h hK z).of_allClosure (bv := ![s₁, s₂])
    (Fin.cases hs₁' <| Fin.cases hs₂ fun i ↦ i.elim0) z (K.rel_refl z)
    ⟨(forces_derFrom (K.rel_trans hy hz)).mpr d₁', (forces_derFrom (K.rel_trans hy hz)).mpr d₂⟩
  use s, hs
  apply And.intro _ ((forces_derFrom (K.rel_trans hy hz)).mp d)
  intro w hw a ha
  have hb' (i : Fin 4) : w ⊩[![a, s, s₁, s₂]|Empty.elim] (bmem ⇜ ![#0, #i])ⁱ ↔
      w ⊩[![a, ![a, s, s₁, s₂] i]|Empty.elim] bmemⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  rcases forces_ballIn.mp hb w hw a ha with h₃ | h₃ | h₃
  · exact .inl h₃
  · exact .inr <| (h₁ w (K.rel_trans hz hw) a ha).resolve_left <|
      not_forces_neg_bmem ha (K.domain_monotone hw hs₁') ((hb' 2).mp h₃)
  · exact .inr <| (h₂ w hw a ha).resolve_left <|
      not_forces_neg_bmem ha (K.domain_monotone hw hs₂) ((hb' 3).mp h₃)

instance {T : ArithmeticTheoryᵢ} {Γ : Polarity} {k : ℕ} (τ : T.Presentation Γ k) :
    (fefermanProvability τ).HBL2 :=
  ⟨provable_fefermanProvableᵢ_imp⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping
