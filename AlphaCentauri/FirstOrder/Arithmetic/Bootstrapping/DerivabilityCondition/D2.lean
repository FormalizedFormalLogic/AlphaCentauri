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

variable {K : Kripke.Structure ℒₒᵣ} {w : K} {n : ℕ} {bv : Fin n → K.Carrier}

variable {τ : ArithmeticSemisentence 1} {σ π : Sentenceᵢ ℒₒᵣ}

/-- `x ∈ s`, together with the bound of the quantifier `∀ x ∈' s`. -/
private def bmem : ArithmeticSemisentence 2 := “x s. x < s ∧ x ∈ s”

private lemma forces_ballIn {i : Fin n} {φ : ArithmeticSemisentence (n + 1)} :
    w ⊩[bv|Empty.elim] (ballIn #i φ)ⁱ ↔ ∀ v ≤ w, ∀ x ∈ K.Domain v,
      v ⊩[![x, bv i]|Empty.elim] (∼bmem)ⁱ ∨ v ⊩[x :> bv|Empty.elim] φⁱ := by
  have e : (ballIn #i φ : ArithmeticSemisentence n) =
      ∀¹ ((∼“x s. x < s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎
        ((∼“x s. x ∈ s” : ArithmeticSemisentence 2) ⇜ ![#0, #i.succ] ⋎ φ)) := by
    have h : φ ⇜ (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) = φ := by
      have : Rew.subst (FirstOrder.Semiterm.bvar : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (n + 1)) =
          Rew.id := by
        ext x <;> simp
      simp [Rewriting.subst, this]
    simp [ballIn, Semiformula.ballLT, h]
    rfl
  have hs (χ : ArithmeticSemisentence 2) (v : K) (x : K.Carrier) :
      v ⊩[x :> bv|Empty.elim] (χ ⇜ ![#0, #i.succ])ⁱ ↔ v ⊩[![x, bv i]|Empty.elim] χⁱ := by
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
    w ⊩[![p]|Empty.elim] (fefermanProvableᵢ τ)ⁱ ↔ ∃ s ∈ K.Domain w,
      (∀ v ≤ w, ∀ x ∈ K.Domain v, v ⊩[![x, s]|Empty.elim] (∼bmem)ⁱ ∨
        v ⊩[![x]|Empty.elim] (isSentenceᵢ ℒₒᵣ).sigma.valⁱ ∧ v ⊩[![x]|Empty.elim] τⁱ) ∧
      w ⊩[![s, p]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h₁ (χ : ArithmeticSemisentence 1) (v : K) (x s : K.Carrier) :
      v ⊩[![x, s, p]|Empty.elim] (χ ⇜ ![#0])ⁱ ↔ v ⊩[![x]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst (by simp)).trans
    simp [Matrix.constant_eq_singleton]
  have h₂ (χ : ArithmeticSemisentence 2) (s : K.Carrier) :
      w ⊩[![s, p]|Empty.elim] (χ ⇜ ![#0, #1])ⁱ ↔ w ⊩[![s, p]|Empty.elim] χⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  simp only [fefermanProvableᵢ, Semiformula.toIntuitionistic_exs,
    Semiformula.toIntuitionistic_and, Forces.ex, Forces.and,
    forces_ballIn, h₁, h₂]
  simp

private lemma forces_subst_quote {φ : Semisentenceᵢ ℒₒᵣ 1} {t : ClosedSemiterm ℒₒᵣ 0} {v : K}
    (hv : v ≤ w) : v ⊩[![]|Empty.elim] φ/[t] ↔
      v ⊩[![K.val w ![] Empty.elim t]|Empty.elim] φ := by
  have h (v : K) : K.Stable v ![] Empty.elim t :=
    stable_of_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) t
  rw [Forces.subst₁ (h v), h w v hv]

/-- The variable `#i` codes a set of formulas from which `σ` is derivable. -/
private noncomputable def derFrom (σ : Sentenceᵢ ℒₒᵣ) (i : Fin n) : ArithmeticSemisentence n :=
  (derivableᵢ ℒₒᵣ).val ⇜ ![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)]

private lemma forces_derFrom {i : Fin n} {v : K} (hv : v ≤ w) :
    v ⊩[bv|Empty.elim] (derFrom σ i)ⁱ ↔
      v ⊩[![bv i, K.val w ![] Empty.elim ⌜σ⌝]|Empty.elim] (derivableᵢ ℒₒᵣ).valⁱ := by
  have h (v : K) : K.val v bv Empty.elim (Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)) =
      K.val v ![] Empty.elim ⌜σ⌝ := by
    apply (Semiterm.val_rew (s := K.str v) _ _).trans
    congr 1
    exact Subsingleton.elim _ _
  have hs (v : K) : K.Stable v ![] Empty.elim (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0) :=
    stable_of_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) _
  have ht : ∀ j, K.Stable v bv Empty.elim
      ((![#i, Rew.subst ![] (⌜σ⌝ : ClosedSemiterm ℒₒᵣ 0)] : Fin 2 → ClosedSemiterm ℒₒᵣ n) j) := by
    intro j u hu
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact (h u).trans <| (hs v u hu).trans (h v).symm
  apply (Forces.toIntuitionistic_subst ht).trans
  apply iff_of_eq
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (h v).trans (hs w v hv)

private lemma not_forces_neg_bmem {x s : K.Carrier} (hx : x ∈ K.Domain w) (hs : s ∈ K.Domain w)
    (h : w ⊩[![x, s]|Empty.elim] bmemⁱ) : w ⊮[![x, s]|Empty.elim] (∼bmem)ⁱ := by
  have h₁ : (fun i ↦ ((![⟨x, hx⟩, ⟨s, hs⟩] : Fin 2 → K.Domain w) i : K.Carrier)) = ![x, s] := by
    funext i
    cases i using Fin.cases <;> simp
  have h₂ : (fun x ↦ ((x.elim : K.Domain w) : K.Carrier)) = Empty.elim := Subsingleton.elim _ _
  have := Forces.not_toIntuitionistic_neg (φ := bmem)
    (bv := ![⟨x, hx⟩, ⟨s, hs⟩]) (fv := fun x ↦ x.elim) (w := w)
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
  intro K hK w v hv h₁ u hu h₂
  rw [forces_subst_quote hv, forces_fefermanProvableᵢ] at h₁
  rw [forces_subst_quote (hu.trans hv), forces_fefermanProvableᵢ] at h₂ ⊢
  obtain ⟨s₁, hs₁, h₁, d₁⟩ := h₁
  obtain ⟨s₂, hs₂, h₂, d₂⟩ := h₂
  have hs₁' := K.domain_antimonotone hu hs₁
  have hq : K.val w ![] Empty.elim (⌜σ 🡒 π⌝ : ClosedSemiterm ℒₒᵣ 0) ∈ K.Domain v :=
    K.domain_antimonotone hv <| val_mem (fun i ↦ i.elim0) (fun x ↦ x.elim) _
  have d₁' := d₁.monotone (Fin.cases hs₁ <| Fin.cases hq fun i ↦ i.elim0) (fun x ↦ x.elim) hu
  obtain ⟨s, hs, hb, d⟩ := (K.sound_theory h hK u).of_allClosure (bv := ![s₁, s₂])
    (Fin.cases hs₁' <| Fin.cases hs₂ fun i ↦ i.elim0) u le_rfl
    ⟨(forces_derFrom (hu.trans hv)).mpr d₁', (forces_derFrom (hu.trans hv)).mpr d₂⟩
  use s, hs
  apply And.intro _ ((forces_derFrom (hu.trans hv)).mp d)
  intro y hy x hx
  have hb' (i : Fin 4) : y ⊩[![x, s, s₁, s₂]|Empty.elim] (bmem ⇜ ![#0, #i])ⁱ ↔
      y ⊩[![x, ![x, s, s₁, s₂] i]|Empty.elim] bmemⁱ := by
    apply (Forces.toIntuitionistic_subst fun j ↦ by cases j using Fin.cases <;> simp).trans
    apply iff_of_eq
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  rcases forces_ballIn.mp hb y hy x hx with h₃ | h₃ | h₃
  · exact .inl h₃
  · exact .inr <| (h₁ y (hy.trans hu) x hx).resolve_left <|
      not_forces_neg_bmem hx (K.domain_antimonotone hy hs₁') ((hb' 2).mp h₃)
  · exact .inr <| (h₂ y hy x hx).resolve_left <|
      not_forces_neg_bmem hx (K.domain_antimonotone hy hs₂) ((hb' 3).mp h₃)

instance {T : ArithmeticTheoryᵢ} {Γ : Polarity} {k : ℕ} (τ : T.Presentation Γ k) :
    (fefermanProvability τ).HBL2 :=
  ⟨provable_fefermanProvableᵢ_imp⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping
