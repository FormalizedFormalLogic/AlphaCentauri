module

public import AlphaCentauri.Logic.Valuation
public import AlphaCentauri.ProvabilityLogic.Formula

/-!
# Modalized pre-interpolants

The weakest formula without atoms outside the boxes that implies a given formula in classical logic.

- [MBS25]
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Formula

variable {α : Type*} {A B : Formula α}

/-- The atoms that occur outside the boxes. -/
def unboxedAtoms : Formula α → List α
  | #a    => [a]
  | ⊥     => []
  | A 🡒 B => A.unboxedAtoms ++ B.unboxedAtoms
  | □_    => []

variable [DecidableEq α] {l : List α}

/-- `A` with the atoms outside the boxes replaced by `⊤` if they belong to `l`, and by `⊥`
otherwise. -/
def assignUnboxed (l : List α) : Formula α → Formula α
  | #a    => if a ∈ l then ⊤ else ⊥
  | ⊥     => ⊥
  | A 🡒 B => A.assignUnboxed l 🡒 B.assignUnboxed l
  | □A    => □A

/-- The conjunction of `A.assignUnboxed l` over the sets `l` of atoms outside the boxes.

- [MBS25]
-/
def preInterpolant (A : Formula α) : Formula α :=
  ⋀(A.unboxedAtoms.sublists.map A.assignUnboxed)

lemma modalized_assignUnboxed : (A.assignUnboxed l).Modalized := by
  induction A with
  | atom a =>
    unfold assignUnboxed
    split_ifs
    exacts [.imp .falsum .falsum, .falsum]
  | falsum => exact .falsum
  | imp A B ihA ihB => exact .imp ihA ihB
  | box A => exact .box

lemma assignUnboxed_eq_of_modalized (hA : A.Modalized) : A.assignUnboxed l = A := by
  induction A with
  | atom a => exact absurd rfl <| hA a
  | imp A B ihA ihB =>
    obtain ⟨hA, hB⟩ := Modalized.imp_iff.mp hA
    exact congrArg₂ _ (ihA hA) (ihB hB)
  | _ => rfl

lemma assignUnboxed_mem_tautologies (hA : A ∈ tautologies (Formula α)) :
    A.assignUnboxed l ∈ tautologies (Formula α) :=
  fun v hv ↦ hA (fun B ↦ v (B.assignUnboxed l)) ⟨hv.bot, hv.imp_iff⟩

lemma assignUnboxed_iff {v : Formula α → Prop} (hv : IsClassicalValuation v)
    (hl : ∀ a ∈ A.unboxedAtoms, a ∈ l ↔ v #a) : v (A.assignUnboxed l) ↔ v A := by
  induction A with
  | atom a =>
    have h := hl a <| by simp [unboxedAtoms]
    by_cases ha : a ∈ l
    · simpa [assignUnboxed, ha, hv.top] using h.mp ha
    · simpa [assignUnboxed, ha, hv.bot] using mt h.mpr ha
  | imp A B ihA ihB =>
    simp only [unboxedAtoms, List.mem_append] at hl
    exact hv.imp_iff.trans <| (imp_congr (ihA fun a ha ↦ hl a <| .inl ha)
      (ihB fun a ha ↦ hl a <| .inr ha)).trans hv.imp_iff.symm
  | _ => rfl

/-- - [MBS25] -/
theorem isPreInterpolant_preInterpolant :
    IsPreInterpolant {A : Formula α | A.Modalized} preInterpolant where
  mem A := .conj₂ <| List.forall_mem_map.mpr fun _ _ ↦ modalized_assignUnboxed
  imp_mem A v hv := by
    classical
    apply hv.imp_iff.mpr
    intro h
    apply (assignUnboxed_iff hv (l := A.unboxedAtoms.filter (v #·)) <| by simp +contextual).mp
    exact hv.conj₂_iff.mp h _ <| List.mem_map_of_mem <|
      List.mem_sublists.mpr List.filter_sublist
  imp_of_imp {A B} hB h v hv := by
    apply hv.imp_iff.mpr
    intro hvB
    apply hv.conj₂_iff.mpr
    intro C hC
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hC
    have h₁ := hv.imp_iff.mp <| assignUnboxed_mem_tautologies (l := l) h v hv
    exact h₁ <| (assignUnboxed_eq_of_modalized hB).symm ▸ hvB

end FFL.ProvabilityLogic.Formula

end
