module

public import AlphaCentauri.InterpretabilityLogic.Logic.ILM.Basic
public import AlphaCentauri.InterpretabilityLogic.ProvabilityModel.Basic

/-!
# Provability models of `𝐈𝐋𝐌`

- [MBS25]
-/

@[expose] public section

namespace FFL.InterpretabilityLogic.ProvabilityModel

open Entailment Formula ProvabilityLogic.Kripke.Model FFL.ProvabilityModel

variable {κ α : Type*} [Nonempty κ] {P : ProvabilityModel κ α} {x : P.World} {A B C : Formula α}

/-! ### Soundness -/

lemma provable_of_modalized [P.IsFull {A | A.Modalized}] (hA : A.Modalized) (h : P ⊧ A)
    (hx : IsAccessible x) : P.theory x ⊢ A :=
  IsFull.provable_of_models (Φ := {A | A.Modalized}) hA h hx

lemma provable_axiomK [P.IsFull {A | A.Modalized}] [P.IsClassical] (hx : IsAccessible x) :
    P.theory x ⊢ □(A 🡒 B) 🡒 □A 🡒 □B :=
  provable_of_modalized (.imp .box <| .imp .box .box) (fun _ ↦ forces_axiomK) hx

lemma provable_axiom4 [P.IsFull {A | A.Modalized}] [P.ClosedUnderNec] (hx : IsAccessible x) :
    P.theory x ⊢ □A 🡒 □□A :=
  provable_of_modalized (.imp .box .box) (fun _ ↦ forces_axiomFour) hx

lemma provable_box_mono [P.IsFull {A | A.Modalized}] [P.IsClassical] [P.ClosedUnderNec]
    (hx : IsAccessible x) (h : P.theory x ⊢ A 🡒 B) : P.theory x ⊢ □A 🡒 □B :=
  have := IsClassical.cl hx
  provable_axiomK hx ⨀ ClosedUnderNec.nec hx h

lemma models_axiomJ4 [P.IsClassical] [P.ClosedUnderNec] : P ⊧ Axioms.J4 A B := by
  intro x hAB hA hB
  apply hA
  intro y Rxy
  have hy : IsAccessible y := ⟨x, Rxy⟩
  have := IsClassical.cl hy
  have h₁ : P.theory y ⊢ ∼B := hB y Rxy
  have h₂ : P.theory y ⊢ A 🡒 ∼□(∼⊥) := hAB y Rxy ⊥ <| by cl_prover [h₁]
  have h₃ : P.theory y ⊢ □(∼⊥) := ClosedUnderNec.nec hy <| by cl_prover
  change P.theory y ⊢ ∼A
  cl_prover [h₂, h₃]

section

variable [P.IsFull {A | A.Modalized}] [P.IsClassical] [P.ClosedUnderNec]

lemma models_axiomJ5 : P ⊧ Axioms.J5 A := by
  intro x y Rxy E hE
  have hy : IsAccessible y := ⟨x, Rxy⟩
  have := IsClassical.cl hy
  have h₁ : P.theory y ⊢ A 🡒 ∼□(∼E) := hE
  have h₂ : P.theory y ⊢ □□(∼E) 🡒 □(∼A) :=
    provable_box_mono hy <| by cl_prover [h₁]
  have h₃ : P.theory y ⊢ □(∼E) 🡒 □□(∼E) := provable_axiom4 hy
  change P.theory y ⊢ ∼□(∼A) 🡒 ∼□(∼E)
  cl_prover [h₂, h₃]

lemma models_axiomM : P ⊧ Axioms.M A B C := by
  intro x hAB y Rxy E hE
  have hy : IsAccessible y := ⟨x, Rxy⟩
  have := IsClassical.cl hy
  have h₁ : P.theory y ⊢ B ⋏ □C 🡒 ∼□(∼E) := hE
  have h₂ : P.theory y ⊢ □(∼(E ⋎ ∼C)) 🡒 □(∼E) :=
    provable_box_mono hy <| by cl_prover
  have h₃ : P.theory y ⊢ □(∼(E ⋎ ∼C)) 🡒 □C := provable_box_mono hy <| by cl_prover
  have h₄ : P.theory y ⊢ □(∼E) 🡒 □(C 🡒 ∼(E ⋎ ∼C)) :=
    provable_box_mono hy <| by cl_prover
  have h₅ : P.theory y ⊢ □(C 🡒 ∼(E ⋎ ∼C)) 🡒 □C 🡒 □(∼(E ⋎ ∼C)) :=
    provable_axiomK hy
  have h₆ : P.theory y ⊢ A 🡒 ∼□(∼(E ⋎ ∼C)) := hAB y Rxy _ <| by
    change P.theory y ⊢ B 🡒 ∼□(∼(E ⋎ ∼C))
    cl_prover [h₁, h₂, h₃]
  change P.theory y ⊢ A ⋏ □C 🡒 ∼□(∼E)
  cl_prover [h₄, h₅, h₆]

end

section

variable [P.IsFull {A | A.Modalized}] [P.IsClassical]

instance [P.ClosedUnderLöb] : P.ClosedUnderNec :=
  .of_closedUnderLöb (Φ := {A | A.Modalized}) fun _ _ ↦ .imp .box .box

instance [P.ClosedUnderNec] [IsConverseWellFounded _ P.Rel'] : P.ClosedUnderLöb :=
  .of_closedUnderNec (Φ := {A | A.Modalized}) fun _ _ ↦ .imp .box .box

/-- - [MBS25] -/
theorem stronglySound_ILM [P.ClosedUnderLöb] : P.StronglySound 𝐈𝐋𝐌 := by
  have of_modalized {A : Formula α} (hA : A.Modalized) (h : P ⊧ A) :
      P ⊧ A ∧ ∀ x : P.World, IsAccessible x → P.theory x ⊢ A :=
    ⟨h, fun _ ↦ provable_of_modalized hA h⟩
  intro A hA
  induction hA with
  | axm hA =>
    obtain ⟨A, B, C, rfl⟩ := hA
    exact of_modalized (.imp .rhd .rhd) <| models_axiomM
  | mdp _ _ ih₁ ih₂ =>
    and_intros
    · exact fun x ↦ ih₁.1 x (ih₂.1 x)
    · intro x hx
      have := IsClassical.cl hx
      exact ih₁.2 x hx ⨀ ih₂.2 x hx
  | nec _ ih => exact of_modalized .box fun x y Rxy ↦ ih.2 y ⟨x, Rxy⟩
  | axiomK => exact of_modalized (.imp .box <| .imp .box .box) fun _ ↦ forces_axiomK
  | axiomL => exact of_modalized (.imp .box .box) fun _ ↦ forces_axiomL
  | axiomJ1 =>
    apply of_modalized (.imp .box .rhd)
    intro x hAB y Rxy E hE
    have := IsClassical.cl (P := P) ⟨x, Rxy⟩
    exact C_trans (hAB y Rxy) hE
  | axiomJ2 =>
    apply of_modalized (.imp (.and .rhd .rhd) .rhd)
    intro x h y Rxy E hE
    obtain ⟨hAB, hBC⟩ := (forces_and (P := P)).mp h
    exact hAB y Rxy E <| hBC y Rxy E hE
  | axiomJ3 =>
    apply of_modalized (.imp (.and .rhd .rhd) .rhd)
    intro x h y Rxy E hE
    have := IsClassical.cl (P := P) ⟨x, Rxy⟩
    obtain ⟨hAC, hBC⟩ := (forces_and (P := P)).mp h
    exact left_A_intro (hAC y Rxy E hE) (hBC y Rxy E hE)
  | axiomJ4 =>
    exact of_modalized (.imp .rhd <| .imp (.neg .box) <| .neg .box) <| models_axiomJ4
  | axiomJ5 => exact of_modalized .rhd <| models_axiomJ5
  | _ =>
    and_intros
    · intro x
      grind
    · intro x hx
      have := IsClassical.cl hx
      cl_prover

end

end FFL.InterpretabilityLogic.ProvabilityModel

end
