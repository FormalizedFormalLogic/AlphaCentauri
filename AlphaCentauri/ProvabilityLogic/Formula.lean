module

public import Foundation.ProvabilityLogic.Formula
public import Foundation.Syntax.Predicate.Quantifier

/-!
# Modal formulas
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Formula

variable {α : Type*} {A B : Formula α} {Γ : Polarity}

namespace Modalized

lemma falsum : (⊥ : Formula α).Modalized := fun _ ↦ trivial

lemma box : (□A).Modalized := fun _ ↦ trivial

lemma imp_iff : (A 🡒 B).Modalized ↔ A.Modalized ∧ B.Modalized := forall_and

lemma imp (hA : A.Modalized) (hB : B.Modalized) : (A 🡒 B).Modalized := imp_iff.mpr ⟨hA, hB⟩

lemma conj₂ : {Δ : List (Formula α)} → (∀ A ∈ Δ, A.Modalized) → (⋀Δ).Modalized
  | [], _ => .imp .falsum .falsum
  | [A], h => h A <| by simp
  | A :: B :: Δ, h =>
    have ih := conj₂ (Δ := B :: Δ) fun C hC ↦ h C <| by simp [hC]
    .imp (.imp (h A <| by simp) <| .imp ih .falsum) .falsum

end Modalized

/-- Every occurrence of an atom outside the boxes is positive for `𝚺`, and negative for `𝚷`. -/
def Polarized : Polarity → Formula α → Prop
  | Γ, #_    => Γ = 𝚺
  | _, ⊥     => True
  | Γ, A 🡒 B => Polarized Γ.alt A ∧ Polarized Γ B
  | _, □_    => True

namespace Polarized

@[simp]
lemma atom_iff {a : α} : (#a).Polarized Γ ↔ Γ = 𝚺 := Iff.rfl

@[simp]
lemma falsum : (⊥ : Formula α).Polarized Γ := trivial

@[simp]
lemma box : (□A).Polarized Γ := trivial

@[simp]
lemma imp_iff : (A 🡒 B).Polarized Γ ↔ A.Polarized Γ.alt ∧ B.Polarized Γ := Iff.rfl

@[simp]
lemma neg_iff : (∼A).Polarized Γ ↔ A.Polarized Γ.alt := and_iff_left trivial

@[simp]
lemma verum : (⊤ : Formula α).Polarized Γ := ⟨trivial, trivial⟩

@[simp]
lemma or_iff : (A ⋎ B).Polarized Γ ↔ A.Polarized Γ ∧ B.Polarized Γ := by
  change (∼A 🡒 B).Polarized Γ ↔ _
  simp

@[simp]
lemma and_iff : (A ⋏ B).Polarized Γ ↔ A.Polarized Γ ∧ B.Polarized Γ := by
  change (∼(A 🡒 ∼B)).Polarized Γ ↔ _
  simp

lemma disj₂_iff : ∀ {l : List (Formula α)}, (⋁l).Polarized Γ ↔ ∀ A ∈ l, A.Polarized Γ
  | [] => by simp
  | [A] => by simp
  | A :: B :: l => by simp [disj₂_iff (l := B :: l)]

@[simp]
lemma disj_iff {Δ : FormulaFinset α} : Δ.disj.Polarized Γ ↔ ∀ A ∈ Δ, A.Polarized Γ := by
  simp [Finset.disj, disj₂_iff]

end Polarized

/-- The formulas polarized for both `𝚺` and `𝚷` are those without atoms outside the boxes. -/
lemma forall_polarized_iff : (∀ Γ, A.Polarized Γ) ↔ A.Modalized := by
  induction A with
  | atom a => exact iff_of_false (fun h ↦ nomatch h 𝚷) fun h ↦ h a rfl
  | imp A B ihA ihB =>
    rw [Modalized.imp_iff, ← ihA, ← ihB]
    exact ⟨fun h ↦ ⟨fun Γ ↦ by simpa using (h Γ.alt).1, fun Γ ↦ (h Γ).2⟩,
      fun h Γ ↦ ⟨h.1 _, h.2 _⟩⟩
  | _ => exact iff_of_true (fun _ ↦ trivial) fun _ ↦ trivial

end FFL.ProvabilityLogic.Formula
