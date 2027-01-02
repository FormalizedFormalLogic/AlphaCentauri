module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula.PrimrecCoding
public import AlphaCentauri.IntuitionisticProvabilityLogic.Logic
public import AlphaCentauri.ToMathlib.Computability.RE

/-!
# Recursive enumerability of intuitionistic modal logics

The theorems of a normal intuitionistic modal logic with recursively enumerable axioms are
recursively enumerable.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Logic.normalOf

open Entailment Formula

variable {α : Type*} [Denumerable α] {𝔸 : Set (Formula α)}

/-- A normal intuitionistic modal logic with recursively enumerable axioms is recursively
enumerable. -/
theorem rePred_provable (h𝔸 : REPred (· ∈ 𝔸)) : REPred (normalOf 𝔸 ⊢ ·) := by
  let r₁ (l : List (Formula α)) (A B : Formula α) : Prop :=
    l = [B 🡒 A, B] ∨ l = [B] ∧ A = □B
  let r₂ (A B C D : Formula α) : Prop :=
    A ∈ [⊤, Axioms.ImplyK B C, Axioms.ImplyS B C D, Axioms.AndElim₁ B C, Axioms.AndElim₂ B C,
      Axioms.AndInst B C, Axioms.OrInst₁ B C, Axioms.OrInst₂ B C, Axioms.OrElim B C D,
      Axioms.EFQ B, □(B 🡒 C) 🡒 □B 🡒 □C]
  let r (l : List (Formula α)) (A : Formula α) : Prop :=
    l = [] ∧ A ∈ 𝔸 ∨ ∃ t : Formula α × Formula α × Formula α,
      r₁ l A t.1 ∨ l = [] ∧ r₂ A t.1 t.2.1 t.2.2
  have h₁ : PrimrecPred fun x : (List (Formula α) × Formula α) × Formula α × Formula α × Formula α ↦
      r₁ x.1.1 x.1.2 x.2.1 := by primrec
  have h₂ : PrimrecPred fun x : Formula α × Formula α × Formula α × Formula α ↦
      r₂ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have h₃ : Primrec fun x : Formula α × Formula α × Formula α × Formula α ↦
        ([⊤, Axioms.ImplyK x.2.1 x.2.2.1, Axioms.ImplyS x.2.1 x.2.2.1 x.2.2.2,
          Axioms.AndElim₁ x.2.1 x.2.2.1, Axioms.AndElim₂ x.2.1 x.2.2.1,
          Axioms.AndInst x.2.1 x.2.2.1, Axioms.OrInst₁ x.2.1 x.2.2.1, Axioms.OrInst₂ x.2.1 x.2.2.1,
          Axioms.OrElim x.2.1 x.2.2.1 x.2.2.2, Axioms.EFQ x.2.1,
          □(x.2.1 🡒 x.2.2.1) 🡒 □x.2.1 🡒 □x.2.2.1] : List (Formula α)) := by primrec
    exact PrimrecRel.list_mem.comp .fst h₃
  have hr : REPred fun x : List (Formula α) × Formula α ↦ r x.1 x.2 := by
    have h₃ : PrimrecPred fun x : List (Formula α) × Formula α ↦ x.1 = [] := by primrec
    exact (h₃.computablePred.to_re.and <| h𝔸.comp Computable.snd).or <|
      ComputablePred.rePred_exists (p := fun (x : List (Formula α) × Formula α)
        (t : Formula α × Formula α × Formula α) ↦
          r₁ x.1 x.2 t.1 ∨ x.1 = [] ∧ r₂ x.2 t.1 t.2.1 t.2.2)
        (h₁.or <| (h₃.comp .fst).and <| h₂.comp <|
          (Primrec.snd.comp .fst).pair .snd).computablePred
  apply REPred.of_rules hr
  · rintro l A (⟨rfl, hA⟩ | ⟨⟨B, C, D⟩, (rfl | ⟨rfl, rfl⟩) | ⟨rfl, h⟩⟩) hl
    · exact axm hA
    · exact mdp (hl _ <| by simp) (hl B <| by simp)
    · exact nec <| hl B <| by simp
    · simp only [r₂, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro q hq A h
    have h₃ {A : Formula α} (t : Formula α × Formula α × Formula α) (h : r₂ A t.1 t.2.1 t.2.2) :
        q A := hq [] _ (.inr ⟨t, .inr ⟨rfl, h⟩⟩) <| by simp
    induction h with
    | axm hA => exact hq [] _ (.inl ⟨rfl, hA⟩) <| by simp
    | @mdp A B _ _ ih₁ ih₂ => exact hq _ _ (.inr ⟨(A, ⊤, ⊤), .inl <| .inl rfl⟩) <| by simp_all
    | @nec A _ ih => exact hq _ _ (.inr ⟨(A, ⊤, ⊤), .inl <| .inr ⟨rfl, rfl⟩⟩) <| by simp_all
    | verum => exact h₃ (⊤, ⊤, ⊤) <| by simp [r₂]
    | @implyK A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @implyS A B C => exact h₃ (A, B, C) <| by simp [r₂]
    | @andElimL A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @andElimR A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @andIntro A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @orIntroL A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @orIntroR A B => exact h₃ (A, B, ⊤) <| by simp [r₂]
    | @orElim A B C => exact h₃ (A, B, C) <| by simp [r₂]
    | @efq A => exact h₃ (A, ⊤, ⊤) <| by simp [r₂]
    | @axiomK A B => exact h₃ (A, B, ⊤) <| by simp [r₂]

end FFL.IntuitionisticProvabilityLogic.Logic.normalOf

end
