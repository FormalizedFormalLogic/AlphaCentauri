module

public import Foundation.FirstOrder.Arithmetic.Definability.Hierarchy

/-!
# Bounded formulas and the hierarchy of formulas

The class `𝚺ᴬ₀` of bounded formulas and the hierarchy of formulas.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

notation "𝚺ᴬ₂" => (𝚺ᴬ_[2])
notation "𝚷ᴬ₂" => (𝚷ᴬ_[2])
notation "𝚫ᴬ₂" => (𝚫ᴬ_[2])
notation "𝚺ᴬ₃" => (𝚺ᴬ_[3])
notation "𝚷ᴬ₃" => (𝚷ᴬ_[3])
notation "𝚫ᴬ₃" => (𝚫ᴬ_[3])

end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder

open Arithmetic

universe u

variable {L : Language} [L.LT] {ℬ : Bounding L} {ξ : Type*} {n s : ℕ} {Γ : Polarity}
  {φ ψ : Semiformula L ξ n}

/-! ## Boolean combinations -/

section

omit [L.LT]

/-- The Boolean combinations of the formulas satisfying `Γ`.
- [Bek99, §2] -/
inductive BooleanCombination (Γ : Semiformula L ξ n → Prop) : Semiformula L ξ n → Prop
  | pos {φ : Semiformula L ξ n} : Γ φ → BooleanCombination Γ φ
  | neg {φ : Semiformula L ξ n} : Γ φ → BooleanCombination Γ (∼φ)
  | and {φ ψ : Semiformula L ξ n} :
      BooleanCombination Γ φ → BooleanCombination Γ ψ → BooleanCombination Γ (φ ⋏ ψ)
  | or {φ ψ : Semiformula L ξ n} :
      BooleanCombination Γ φ → BooleanCombination Γ ψ → BooleanCombination Γ (φ ⋎ ψ)

namespace BooleanCombination

variable {Γ Γ' : Semiformula L ξ n → Prop}

@[simp, grind =]
lemma neg_iff : BooleanCombination Γ (∼φ) ↔ BooleanCombination Γ φ := by
  have H : ∀ {φ : Semiformula L ξ n}, BooleanCombination Γ φ → BooleanCombination Γ (∼φ) := by
    intro φ h
    induction h with
    | pos hφ => exact neg hφ
    | neg hφ => simpa using pos hφ
    | and _ _ ih₁ ih₂ => simpa using ih₁.or ih₂
    | or _ _ ih₁ ih₂ => simpa using ih₁.and ih₂
  constructor
  · intro h
    simpa using H h
  · exact H

lemma mono (h : ∀ {φ}, Γ' φ → BooleanCombination Γ φ) :
    BooleanCombination Γ' φ → BooleanCombination Γ φ := by
  intro hφ
  induction hφ with
  | pos hφ' => exact h hφ'
  | neg hφ' => simpa using h hφ'
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂

end BooleanCombination

/-! ## Prenex normal form -/

namespace Bounding

variable (ℬ) in
/-- `φ` is equivalent, in every nonempty structure, to a `ℬ`-prenex formula of either polarity and
of every large enough level. -/
private def HasPrenexNormalForm (φ : Semiformula L ξ n) : Prop :=
  ∃ s, ∀ Γ s', s ≤ s' → ∃ ψ : ℬ.Prenex Γ s' ξ n,
    ∀ (M : Type u) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
      Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ.val

namespace HasPrenexNormalForm

private lemma of_iff (h : HasPrenexNormalForm.{u} ℬ ψ)
    (H : ∀ (M : Type u) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
      Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) : HasPrenexNormalForm.{u} ℬ φ := by
  obtain ⟨s, hs⟩ := h
  use s
  intro Γ s' hs'
  apply (hs Γ s' hs').imp
  intro _ hχ M _ _ e f
  exact (H M e f).trans (hχ M e f)

private lemma of_prenex (φ : ℬ.Prenex Γ s ξ n) : HasPrenexNormalForm.{u} ℬ φ.val := by
  use s + 1
  intro Γ' _ hs
  obtain ⟨_, ⟨ψ, rfl⟩, H⟩ := φ.val_prenexHierarchy.exists_eval_iff_of_lt Γ' hs
  use ψ, H

private lemma of_closure (h : ℬ.Closure φ) : HasPrenexNormalForm.{u} ℬ φ :=
  of_prenex (Γ := 𝚺) (s := 0) ⟨⟨φ, h⟩⟩

private lemma neg (h : HasPrenexNormalForm.{u} ℬ φ) : HasPrenexNormalForm.{u} ℬ (∼φ) := by
  obtain ⟨s, hs⟩ := h
  use s
  intro Γ s' hs'
  obtain ⟨ψ, H⟩ := hs Γ.alt s' hs'
  rw [← Γ.alt_alt]
  use ∼ψ
  intro M _ _ e f
  simp [H M e f]

private lemma all {φ : Semiformula L ξ (n + 1)} (h : HasPrenexNormalForm.{u} ℬ φ) :
    HasPrenexNormalForm.{u} ℬ (∀¹ φ) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨ψ, H⟩ := hs 𝚺 s le_rfl
  exact (of_prenex ψ.pi).of_iff fun M _ _ e f ↦ by simp [H M, -Prenex.val_piInv]

private lemma exs {φ : Semiformula L ξ (n + 1)} (h : HasPrenexNormalForm.{u} ℬ φ) :
    HasPrenexNormalForm.{u} ℬ (∃¹ φ) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨ψ, H⟩ := hs 𝚷 s le_rfl
  exact (of_prenex ψ.sigma).of_iff fun M _ _ e f ↦ by simp [H M, -Prenex.val_sigmaInv]

private lemma and_of_prenex : {Γ₁ Γ₂ : Polarity} → {s₁ s₂ n : ℕ} → (ψ₁ : ℬ.Prenex Γ₁ s₁ ξ n) →
    (ψ₂ : ℬ.Prenex Γ₂ s₂ ξ n) → HasPrenexNormalForm.{u} ℬ (ψ₁.val ⋏ ψ₂.val)
  | _, _, 0, 0, _, ψ₁, ψ₂ => of_closure <| ψ₁.matrix.bounded.and ψ₂.matrix.bounded
  | 𝚺, _, _ + 1, _, _, ψ₁, ψ₂ =>
    (and_of_prenex ψ₁.sigmaInv (ψ₂.rew Rew.bShift)).exs.of_iff fun M _ _ e f ↦ by
      simp [Prenex.models_sigmaInv, -Prenex.val_sigmaInv, -Prenex.val_piInv]
  | 𝚷, _, _ + 1, _, _, ψ₁, ψ₂ =>
    (and_of_prenex ψ₁.piInv (ψ₂.rew Rew.bShift)).all.of_iff fun M _ _ e f ↦ by
      simp [Prenex.models_piInv, forall_and_right, -Prenex.val_sigmaInv, -Prenex.val_piInv]
  | _, 𝚺, 0, _ + 1, _, ψ₁, ψ₂ =>
    (and_of_prenex (ψ₁.rew Rew.bShift) ψ₂.sigmaInv).exs.of_iff fun M _ _ e f ↦ by simp
  | _, 𝚷, 0, _ + 1, _, ψ₁, ψ₂ =>
    (and_of_prenex (ψ₁.rew Rew.bShift) ψ₂.piInv).all.of_iff fun M _ _ e f ↦ by
      simp [forall_and_left]
termination_by _ _ s₁ s₂ => s₁ + s₂

private lemma and {φ₁ φ₂ : Semiformula L ξ n} (h₁ : HasPrenexNormalForm.{u} ℬ φ₁)
    (h₂ : HasPrenexNormalForm.{u} ℬ φ₂) : HasPrenexNormalForm.{u} ℬ (φ₁ ⋏ φ₂) := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  obtain ⟨ψ₁, H₁⟩ := hs₁ 𝚺 s₁ le_rfl
  obtain ⟨ψ₂, H₂⟩ := hs₂ 𝚺 s₂ le_rfl
  exact (and_of_prenex ψ₁ ψ₂).of_iff fun M _ _ e f ↦ by simp [H₁ M, H₂ M]

end HasPrenexNormalForm

private lemma hasPrenexNormalForm (φ : Semiformula L ξ n) : HasPrenexNormalForm.{u} ℬ φ := by
  induction φ using Semiformula.rec' with
  | hverum => exact .of_closure (.verum _)
  | hfalsum => exact .of_closure (.falsum _)
  | hrel r v => exact .of_closure (.rel r v)
  | hnrel r v => exact .of_closure (.nrel r v)
  | hand _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | hor _ _ ih₁ ih₂ => simpa using (ih₁.neg.and ih₂.neg).neg
  | hall _ ih => exact ih.all
  | hexs _ ih => exact ih.exs

variable (ℬ) in
/-- Every formula is equivalent, in every nonempty structure, to a `ℬ`-prenex formula of either
polarity and of every large enough level.
- [HP98, p. 8] -/
theorem exists_prenexHierarchy_eval_iff (φ : Semiformula L ξ n) :
    ∃ s, ∀ Γ s', s ≤ s' → ∃ ψ : ℬ.Prenex Γ s' ξ n,
      ∀ (M : Type u) [Tarski.Structure L M] [Nonempty M] (e : Fin n → M) (f : ξ → M),
        Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ.val :=
  hasPrenexNormalForm φ

variable (ℬ) in
/-- Every formula is `𝚺 s` and `𝚷 s` for some `s`. -/
lemma Hierarchy.exists_level (φ : Semiformula L ξ n) : ∃ s, ∀ Γ, ℬ.Hierarchy Γ s φ := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel | hnrel =>
    use 0
    simp
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ =>
    obtain ⟨s, hφ⟩ := ihφ
    obtain ⟨t, hψ⟩ := ihψ
    use max s t
    intro Γ
    simp [(hφ Γ).mono (le_max_left s t), (hψ Γ).mono (le_max_right s t)]
  | hall φ ih =>
    obtain ⟨s, h⟩ := ih
    use s + 2, (h 𝚺).pi.accum
  | hexs φ ih =>
    obtain ⟨s, h⟩ := ih
    use s + 2, (h 𝚷).sigma.accum

end Bounding

end

/-! ## `𝚺ᴬ₀` formulas -/

namespace Bounding.Closure

attribute [grind .] verum falsum rel nrel

/-- A bounded formula sits at every zero level of the arithmetical hierarchy. -/
@[grind ←]
lemma hierarchy (h : ℬ[<, L].Closure φ) : ℬ[<, L].Hierarchy Γ 0 φ :=
  .bounded _ _ _ h

@[simp]
lemma imp_iff : ℬ[<, L].Closure (φ 🡒 ψ) ↔ ℬ[<, L].Closure φ ∧ ℬ[<, L].Closure ψ := by
  simp [Semiformula.imp_eq]

lemma of_open (h : φ.Open) : ℬ[<, L].Closure φ :=
  Bounding.Hierarchy.zero_iff_bounded.mp (Bounding.Hierarchy.of_open (Γ := 𝚺) (s := 0) h)

/-- Recursion on `ℬ[<, L]`-bounded formulas, with the literals collected into a single case for open
formulas. -/
@[elab_as_elim]
lemma induction_open {motive : (n : ℕ) → (φ : Semiformula L ξ n) → ℬ[<, L].Closure φ → Prop}
    (isOpen : ∀ n φ (hφ : φ.Open), motive n φ (of_open hφ))
    (and : ∀ n φ ψ (hφ : ℬ[<, L].Closure φ) (hψ : ℬ[<, L].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋏ ψ) (hφ.and hψ))
    (or : ∀ n φ ψ (hφ : ℬ[<, L].Closure φ) (hψ : ℬ[<, L].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋎ ψ) (hφ.or hψ))
    (ball : ∀ n t φ (hφ : ℬ[<, L].Closure φ), motive (n + 1) φ hφ →
      motive n (∀¹[“#0 < !!(Rew.bShift t)”] φ)
        (.ball (by rfl) (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    (bex : ∀ n t φ (hφ : ℬ[<, L].Closure φ), motive (n + 1) φ hφ →
      motive n (∃¹[“#0 < !!(Rew.bShift t)”] φ)
        (.bexs (by rfl) (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    {n : ℕ} {φ : Semiformula L ξ n} (h : ℬ[<, L].Closure φ) : motive n φ h := by
  induction h with
  | verum | falsum | rel | nrel => exact isOpen _ _ (by simp)
  | and hp hq ihp ihq => exact and _ _ _ hp hq ihp ihq
  | or hp hq ihp ihq => exact or _ _ _ hp hq ihp ihq
  | ball hR pt hp ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp pt
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact ball _ t _ hp ih
  | bexs hR pt hp ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp pt
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact bex _ t _ hp ih

variable {φ : Semiformula L ξ (n + 1)}

lemma arithmetic_ball {t : Semiterm L ξ (n + 1)} (ht : t.Positive) (h : ℬ[<, L].Closure φ) :
    ℬ[<, L].Closure (∀¹[“x. x < !!t”] φ) :=
  ball (R := Semiformula.Operator.LT.lt) (by rfl) ht h

lemma arithmetic_bexs {t : Semiterm L ξ (n + 1)} (ht : t.Positive) (h : ℬ[<, L].Closure φ) :
    ℬ[<, L].Closure (∃¹[“x. x < !!t”] φ) :=
  bexs (R := Semiformula.Operator.LT.lt) (by rfl) ht h

@[simp]
lemma ballLT_iff {t : Semiterm L ξ n} : ℬ[<, L].Closure (φ.ballLT t) ↔ ℬ[<, L].Closure φ := by
  simp [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]

@[simp]
lemma bexsLT_iff {t : Semiterm L ξ n} : ℬ[<, L].Closure (φ.bexsLT t) ↔ ℬ[<, L].Closure φ := by
  simp [← Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)]

@[grind →]
lemma of_exs (h : ℬ[<, L].Closure (∃¹ φ)) : ℬ[<, L].Closure φ := by
  cases h with
  | bexs hR _ hφ =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact .and (.rel _ _) hφ

@[grind →]
lemma of_all (h : ℬ[<, L].Closure (∀¹ φ)) : ℬ[<, L].Closure φ := by
  cases h with
  | ball hR _ hφ =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    exact Closure.imp_iff.mpr ⟨.rel _ _, hφ⟩

@[grind →]
lemma exists_of_all (h : ℬ[<, L].Closure (∀¹ φ)) :
    ∃ (t : Semiterm L ξ n) (ψ : Semiformula L ξ (n + 1)),
      φ = “#0 < !!(Rew.bShift t)” 🡒 ψ ∧ ℬ[<, L].Closure ψ := by
  cases h with
  | ball hR pt hψ =>
    rename_i ψ _
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp pt
    use t, ψ, rfl, hψ

/-- Stopgap form of `Bounding.Closure.arithmetic_induction` usable with `induction`, until it is
restated in Foundation. -/
@[elab_as_elim]
lemma arithmetic_induction'
    {motive : (n : ℕ) → (φ : ArithmeticSemiformula ξ n) → ℬ[<, ℒₒᵣ].Closure φ → Prop}
    (verum : ∀ n, motive n ⊤ (.verum n))
    (falsum : ∀ n, motive n ⊥ (.falsum n))
    (eq : ∀ n t₁ t₂, motive n (.rel Language.Eq.eq ![t₁, t₂]) (.rel _ _))
    (neq : ∀ n t₁ t₂, motive n (.nrel Language.Eq.eq ![t₁, t₂]) (.nrel _ _))
    (lt : ∀ n t₁ t₂, motive n (.rel Language.LT.lt ![t₁, t₂]) (.rel _ _))
    (nlt : ∀ n t₁ t₂, motive n (.nrel Language.LT.lt ![t₁, t₂]) (.nrel _ _))
    (and : ∀ n φ ψ (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hψ : ℬ[<, ℒₒᵣ].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋏ ψ) (hφ.and hψ))
    (or : ∀ n φ ψ (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hψ : ℬ[<, ℒₒᵣ].Closure ψ),
      motive n φ hφ → motive n ψ hψ → motive n (φ ⋎ ψ) (hφ.or hψ))
    (ball : ∀ n t φ (hφ : ℬ[<, ℒₒᵣ].Closure φ), motive (n + 1) φ hφ →
      motive n (∀¹[“#0 < !!(Rew.bShift t)”] φ)
        (.ball (by rfl) (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    (bex : ∀ n t φ (hφ : ℬ[<, ℒₒᵣ].Closure φ), motive (n + 1) φ hφ →
      motive n (∃¹[“#0 < !!(Rew.bShift t)”] φ)
        (.bexs (by rfl) (Rew.positive_iff.mpr ⟨t, rfl⟩) hφ))
    {n : ℕ} {φ : ArithmeticSemiformula ξ n} (h : ℬ[<, ℒₒᵣ].Closure φ) : motive n φ h :=
  arithmetic_induction (P := fun n φ ↦ ∀ h, motive n φ h)
    (fun n _ ↦ verum n) (fun n _ ↦ falsum n) (fun n t₁ t₂ _ ↦ eq n t₁ t₂)
    (fun n t₁ t₂ _ ↦ neq n t₁ t₂) (fun n t₁ t₂ _ ↦ lt n t₁ t₂) (fun n t₁ t₂ _ ↦ nlt n t₁ t₂)
    (fun n φ ψ hφ hψ ihφ ihψ _ ↦ and n φ ψ hφ hψ (ihφ hφ) (ihψ hψ))
    (fun n φ ψ hφ hψ ihφ ihψ _ ↦ or n φ ψ hφ hψ (ihφ hφ) (ihψ hψ))
    (fun n t φ hφ ih _ ↦ ball n t φ hφ (ih hφ)) (fun n t φ hφ ih _ ↦ bex n t φ hφ (ih hφ))
    n φ h h

end Bounding.Closure

/-! ## The arithmetical hierarchy of a universal closure -/

namespace Bounding.Hierarchy

@[simp]
lemma toEmpty_iff [DecidableEq ξ] (h : φ.freeVariables = ∅) :
    ℬ[<, L].Hierarchy Γ s (φ.toEmpty h) ↔ ℬ[<, L].Hierarchy Γ s φ := by
  have : ℬ[<, L].Hierarchy Γ s (Rew.emb ▹ (φ.toEmpty h) : Semiformula L ξ n) ↔
      ℬ[<, L].Hierarchy Γ s (φ.toEmpty h) := rew_iff
  rwa [show (Rew.emb ▹ (φ.toEmpty h) : Semiformula L ξ n) = φ from Semiformula.emb_toEmpty φ h,
    iff_comm] at this

@[simp]
lemma allClosure_iff : ℬ[<, L].Hierarchy 𝚷 (s + 1) (∀¹* φ) ↔ ℬ[<, L].Hierarchy 𝚷 (s + 1) φ := by
  induction n with
  | zero => simp
  | succ n ih => rw [allClosure_succ]; simp [ih]

@[simp]
lemma univCl_iff {φ : Proposition L} :
    ℬ[<, L].Hierarchy 𝚷 (s + 1) (Semiformula.univCl φ) ↔ ℬ[<, L].Hierarchy 𝚷 (s + 1) φ := by
  simp [Semiformula.univCl, Semiformula.univCl']

lemma of_mem_eqAxiom {σ : ArithmeticSentence} (hσ : σ ∈ 𝗘𝗤 ℒₒᵣ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 σ := by
  cases hσ with
  | funcExt f => simp [Theory.Eq.funcExt]
  | relExt r => simp [Theory.Eq.relExt]
  | _ => simp

lemma of_mem_peanoMinus {σ : ArithmeticSentence} (hσ : σ ∈ 𝗣𝗔⁻) : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 σ := by
  cases hσ with
  | equal φ hφ => exact of_mem_eqAxiom hφ
  | addEqOfLt =>
    unfold PeanoMinus.Axiom.addEqOfLt
    exact .all (.all (by rw [Semiformula.imp_eq]; exact .or (by simp) (.dummy_pi (by simp))))
  | _ => simp

end Bounding.Hierarchy

namespace Bounding

/-- A block of `Γ`-quantifiers in front of a `ℬ`-bounded formula; a bounded formula is the block
of length zero.

- [HP98, Definition I.2.1] -/
inductive PrenexBlock (ℬ : Bounding L) : Polarity → {n : ℕ} → Semiformula L ξ n → Prop
  | bounded {Γ : Polarity} {n : ℕ} {φ : Semiformula L ξ n} : ℬ.Closure φ → PrenexBlock ℬ Γ φ
  | exs {n : ℕ} {φ : Semiformula L ξ (n + 1)} : PrenexBlock ℬ 𝚺 φ → PrenexBlock ℬ 𝚺 (∃¹ φ)
  | all {n : ℕ} {φ : Semiformula L ξ (n + 1)} : PrenexBlock ℬ 𝚷 φ → PrenexBlock ℬ 𝚷 (∀¹ φ)

namespace PrenexBlock

variable {n₁ n₂ : ℕ} {ξ₁ ξ₂ : Type*}

attribute [grind .] bounded exs all

lemma neg : ∀ {Γ n} {φ : Semiformula L ξ n}, ℬ[<, L].PrenexBlock Γ φ →
    ℬ[<, L].PrenexBlock Γ.alt (∼φ)
  | _, _, _, bounded h => bounded h.neg
  | _, _, _, exs h => by simpa using (neg h).all
  | _, _, _, all h => by simpa using (neg h).exs

@[simp, grind =]
lemma neg_iff : ℬ[<, L].PrenexBlock Γ.alt (∼φ) ↔ ℬ[<, L].PrenexBlock Γ φ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ by simpa using h.neg⟩

lemma rew {φ : Semiformula L ξ₁ n₁} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    (h : ℬ[<, L].PrenexBlock Γ φ) : ℬ[<, L].PrenexBlock Γ (ω ▹ φ) := by
  induction h generalizing n₂ with
  | bounded h => exact bounded (h.rew ω)
  | exs h ih => simpa using (ih ω.q).exs
  | all h ih => simpa using (ih ω.q).all

lemma of_rew {ψ : Semiformula L ξ₂ n₂} (h : ℬ[<, L].PrenexBlock Γ ψ)
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} (e : ω ▹ φ = ψ) :
    ℬ[<, L].PrenexBlock Γ φ := by
  induction h generalizing n₁ with
  | bounded h => exact bounded (by rw [← e] at h; simpa using h)
  | exs h ih =>
    obtain ⟨φ', hφ', rfl⟩ := (Semiformula.eq_exs_iff _).mp e
    exact exs (ih hφ')
  | all h ih =>
    obtain ⟨φ', hφ', rfl⟩ := (Semiformula.eq_all_iff _).mp e
    exact all (ih hφ')

@[simp, grind =]
lemma rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} :
    ℬ[<, L].PrenexBlock Γ (ω ▹ φ) ↔ ℬ[<, L].PrenexBlock Γ φ :=
  ⟨fun h ↦ h.of_rew rfl, rew ω⟩

lemma of_deltaZero (h : ℬ[<, L].Hierarchy 𝚺 0 φ) :
    ℬ[<, L].PrenexBlock Γ φ := bounded (Hierarchy.zero_iff_bounded.mp h)

lemma allClosure : ∀ {n} {φ : Semiformula L ξ n},
    ℬ[<, L].PrenexBlock 𝚷 φ → ℬ[<, L].PrenexBlock 𝚷 (∀¹* φ)
  | 0, _, h => h
  | _ + 1, _, h => by rw [allClosure_succ]; exact allClosure h.all

@[grind →]
lemma of_exs {φ : Semiformula L ξ (n + 1)} (h : ℬ[<, L].PrenexBlock 𝚺 (∃¹ φ)) :
    ℬ[<, L].PrenexBlock 𝚺 φ := by
  cases h with
  | bounded h => exact .bounded h.of_exs
  | exs h => exact h

/-- A formula that is both a block of existential and a block of universal quantifiers is
bounded. -/
@[grind →]
lemma bounded_of_sigma_of_pi (hσ : ℬ[<, L].PrenexBlock 𝚺 φ) (hπ : ℬ[<, L].PrenexBlock 𝚷 φ) :
    ℬ[<, L].Closure φ := by
  cases hσ with
  | bounded h => exact h
  | exs _ => cases hπ with | bounded h => exact h

/-- A block that does not start with a quantifier is bounded. -/
lemma bounded_of_ne (h : ℬ[<, L].PrenexBlock Γ φ) (hne : ∀ ψ, φ ≠ ∃¹ ψ)
    (hna : ∀ ψ, φ ≠ ∀¹ ψ) : ℬ[<, L].Closure φ := by
  cases h with
  | bounded h => exact h
  | exs => exact absurd rfl (hne _)
  | all => exact absurd rfl (hna _)

end PrenexBlock

lemma PrenexHierarchy.prenexBlock (h : ℬ[<, L].PrenexHierarchy Γ 1 φ) :
    ℬ[<, L].PrenexBlock Γ φ := by
  rcases Γ
  · obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.sigma_succ_iff.mp h
    exact .exs (.bounded (PrenexHierarchy.zero_iff_bounded.mp hψ))
  · obtain ⟨ψ, hψ, rfl⟩ := PrenexHierarchy.pi_succ_iff.mp h
    exact .all (.bounded (PrenexHierarchy.zero_iff_bounded.mp hψ))

/-- `φ` is a prenex `𝚺 m` or `𝚷 m` formula for some `m ≤ s`. -/
abbrev PrenexHierarchyLE (ℬ : Bounding L) (s : ℕ) (φ : Semiformula L ξ n) : Prop :=
  ∃ m ≤ s, ∃ Γ, ℬ.PrenexHierarchy Γ m φ

end Bounding

namespace Arithmetic.PeanoMinus

open Bounding

lemma prenexBlock : ∀ φ ∈ 𝗣𝗔⁻, ℬ[<, ℒₒᵣ].PrenexBlock 𝚷 φ := by
  rintro φ ⟨⟩
  case equal h =>
    rcases h
    case refl => exact .all (.of_deltaZero (by simp))
    case symm => exact .all (.all (.of_deltaZero (by simp)))
    case trans => exact .all (.all (.all (.of_deltaZero (by simp))))
    case funcExt => exact .allClosure (.of_deltaZero (by simp))
    case relExt => exact .allClosure (.of_deltaZero (by simp))
  case addZero => exact .all (.of_deltaZero (by simp))
  case addAssoc => exact .all (.all (.all (.of_deltaZero (by simp))))
  case addComm => exact .all (.all (.of_deltaZero (by simp)))
  case addEqOfLt => exact .all (.all (.of_deltaZero (by simp)))
  case zeroLe => exact .all (.of_deltaZero (by simp))
  case zeroLtOne => exact .of_deltaZero (by simp)
  case oneLeOfZeroLt => exact .all (.of_deltaZero (by simp))
  case addLtAdd => exact .all (.all (.all (.of_deltaZero (by simp))))
  case mulZero => exact .all (.of_deltaZero (by simp))
  case mulOne => exact .all (.of_deltaZero (by simp))
  case mulAssoc => exact .all (.all (.all (.of_deltaZero (by simp))))
  case mulComm => exact .all (.all (.of_deltaZero (by simp)))
  case mulLtMul => exact .all (.all (.all (.of_deltaZero (by simp))))
  case distr => exact .all (.all (.all (.of_deltaZero (by simp))))
  case ltIrrefl => exact .all (.of_deltaZero (by simp))
  case ltTrans => exact .all (.all (.all (.of_deltaZero (by simp))))
  case ltTri => exact .all (.all (.of_deltaZero (by simp)))

end Arithmetic.PeanoMinus

namespace Bounding.HierarchySymbol.Semiformula

omit [L.LT]

@[simp]
lemma hierarchy_succ {C : HierarchySymbol ℬ} (φ : C.Semiformula ξ n)
    (h : C.rank ≤ s + 1) : ℬ.Hierarchy Γ (s + 2) φ.val := hierarchy_of_lt φ (by omega)

end Bounding.HierarchySymbol.Semiformula

namespace Arithmetic

open FFL.FirstOrder (BooleanCombination)
open scoped FFL.FirstOrder.Bounding

namespace BooleanCombination

/-- Every Boolean combination of prenex formulas of level `s` lies at level `s + 1` of either
polarity.
- [Bek99, §2] -/
lemma hierarchy_succ (h : BooleanCombination (ℬ[<, L].PrenexHierarchy Γ s) φ)
    (Γ' : Polarity) : ℬ[<, L].Hierarchy Γ' (s + 1) φ := by
  induction h with
  | pos hφ => exact hφ.hierarchy.strict_mono Γ' (by omega)
  | neg hφ => exact hφ.neg.hierarchy.strict_mono Γ' (by omega)
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂

lemma prenexHierarchy_alt (h : BooleanCombination (ℬ[<, L].PrenexHierarchy Γ s) φ) :
    BooleanCombination (ℬ[<, L].PrenexHierarchy Γ.alt s) φ := by
  induction h with
  | pos hφ => simpa using (BooleanCombination.neg hφ.neg)
  | neg hφ => exact .pos hφ.neg
  | and _ _ ih₁ ih₂ => exact ih₁.and ih₂
  | or _ _ ih₁ ih₂ => exact ih₁.or ih₂

/-- A Boolean combination of prenex formulas of
level `s` and polarity `Γ` is one of polarity `Γ.alt`, and conversely.
- [Bek99, §2] -/
lemma prenexHierarchy_alt_iff : BooleanCombination (ℬ[<, L].PrenexHierarchy Γ s) φ ↔
      BooleanCombination (ℬ[<, L].PrenexHierarchy Γ.alt s) φ :=
  ⟨prenexHierarchy_alt, fun h ↦ by simpa using prenexHierarchy_alt h⟩

end BooleanCombination

end Arithmetic

end FFL.FirstOrder
