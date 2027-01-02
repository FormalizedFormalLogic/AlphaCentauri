module

public import AlphaCentauri.ProvabilityLogic.Formula.PrimrecCoding
public import AlphaCentauri.ToMathlib.Computability.RE
public import Foundation.ProvabilityLogic.Kripke.Bisimulation

/-!
# Decidability from finite Kripke models

A recursively enumerable modal logic is decidable if the formulas it does not prove are those that
fail in a finite model satisfying a primitive recursive condition.

- [CZ97]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

namespace Kripke

/-! ### Codes of finite models -/

/-- Finite data `(n, R, V)` for a Kripke model with the worlds `x ≤ n`: the lists of the pairs
`x ≺ y`, and of the worlds with the atoms that hold there. -/
abbrev ModelCode (α : Type*) := ℕ × List (ℕ × ℕ) × List (ℕ × α)

namespace ModelCode

variable {α : Type*}

/-- The model with the data `c`. -/
def model (c : ModelCode α) : Model (Fin (c.1 + 1)) α where
  Rel' x y := (x.val, y.val) ∈ c.2.1
  Val' x a := (x.val, a) ∈ c.2.2

variable [DecidableEq α]

/-- The worlds of `c` at which a formula is forced. -/
def forcing (c : ModelCode α) : Formula α → List ℕ
  | #a    => (List.range (c.1 + 1)).filter fun x ↦ (x, a) ∈ c.2.2
  | ⊥     => []
  | A 🡒 B => (List.range (c.1 + 1)).filter fun x ↦ x ∉ c.forcing A ∨ x ∈ c.forcing B
  | □A    => (List.range (c.1 + 1)).filter fun x ↦
      ∀ y < c.1 + 1, (x, y) ∈ c.2.1 → y ∈ c.forcing A

lemma mem_forcing_iff {c : ModelCode α} {A : Formula α} (x : c.model.World) :
    x.val ∈ c.forcing A ↔ x ⊩ A := by
  have hx : x.val ≤ c.1 := Nat.le_of_lt_succ x.isLt
  induction A generalizing x with
  | atom a =>
    change _ ∈ List.filter _ _ ↔ (x.val, a) ∈ c.2.2
    simp [hx]
  | falsum => exact iff_of_false List.not_mem_nil not_forces_bot
  | imp A B ihA ihB =>
    change _ ∈ List.filter _ _ ↔ _
    simp_all [forces_imp]
  | box A ih =>
    change _ ∈ List.filter _ _ ↔ _
    have h (y : c.model.World) : ((x.val, y.val) ∈ c.2.1 → y.val ∈ c.forcing A) ↔
        (x ≺ y → y ⊩ A) := imp_congr_right fun _ ↦ ih y <| Nat.le_of_lt_succ y.isLt
    simpa [forces_box, Fin.forall_iff, hx] using forall_congr' h

lemma models_iff_forcing {c : ModelCode α} {A : Formula α} :
    c.model ⊧ A ↔ ∀ x < c.1 + 1, x ∈ c.forcing A := by
  simp [Model.models_iff, ← mem_forcing_iff, Fin.forall_iff]

omit [DecidableEq α] in
/-- A finite model has a code, up to isomorphism and the atoms not in a given formula. -/
lemma exists_relIso {κ : Type*} [Nonempty κ] (M : Model κ α) [Finite M.World] (A : Formula α) :
    ∃ c : ModelCode α, Nonempty (M.Rel ≃r c.model.Rel) ∧ (c.model ⊧ A ↔ M ⊧ A) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero <| by
    rintro rfl
    exact (e <| Classical.arbitrary κ).elim0
  let R := ((Set.toFinite {p : M.World × M.World | p.1 ≺ p.2}).image
    fun p ↦ ((e p.1).val, (e p.2).val)).toFinset.toList
  let V := ((Set.toFinite {p : M.World × A.atoms | M p.1 p.2}).image
    fun p ↦ ((e p.1).val, p.2.val)).toFinset.toList
  let c : ModelCode α := (n, R, V)
  have hR' (x y : M.World) : c.model.Rel (e x) (e y) ↔ x ≺ y := by
    change (_, _) ∈ R ↔ _
    simp [R, Fin.val_inj]
  have hV' (x : M.World) (a) (ha : a ∈ A.atoms) : c.model.Val (e x) a ↔ M x a := by
    change (_, _) ∈ V ↔ _
    simp [V, Fin.val_inj, ha]
  let Z : M ⇄[A.atoms] c.model := {
    toRel x y := e x = y
    atomic := by
      rintro x _ a ha rfl
      exact (hV' x a ha).symm
    forth := by
      rintro x y _ rfl h
      exact ⟨_, rfl, (hR' x y).mpr h⟩
    back := by
      rintro x _ y rfl h
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨y, rfl, (hR' x y).mp h⟩ }
  have h (x : M.World) := Z.forces_iff (x₁ := x) rfl subset_rfl
  use c, ⟨e, hR' _ _⟩
  simp only [Model.models_iff, h]
  exact e.surjective.forall

/-! ### Primitive recursiveness -/

section

variable {α : Type*} [Denumerable α]

lemma primrecPred_refl : PrimrecPred fun c : ModelCode α ↦ Std.Refl c.model.Rel := by
  have h : PrimrecPred fun c : ModelCode α ↦ ∀ x < c.1 + 1, (x, x) ∈ c.2.1 := by primrec
  apply h.of_eq
  intro c
  constructor
  · intro h
    exact ⟨fun x ↦ h x x.isLt⟩
  · intro h x hx
    exact h.refl ⟨x, hx⟩

lemma primrecPred_irrefl : PrimrecPred fun c : ModelCode α ↦ Std.Irrefl c.model.Rel := by
  have h : PrimrecPred fun c : ModelCode α ↦ ∀ x < c.1 + 1, (x, x) ∉ c.2.1 := by primrec
  apply h.of_eq
  intro c
  constructor
  · intro h
    exact ⟨fun x ↦ h x x.isLt⟩
  · intro h x hx
    exact h.irrefl ⟨x, hx⟩

lemma primrecPred_isTrans : PrimrecPred fun c : ModelCode α ↦ IsTrans _ c.model.Rel := by
  have h : PrimrecPred fun c : ModelCode α ↦ ∀ x < c.1 + 1, ∀ y < c.1 + 1, ∀ z < c.1 + 1,
      (x, y) ∈ c.2.1 → (y, z) ∈ c.2.1 → (x, z) ∈ c.2.1 := by primrec
  apply h.of_eq
  intro c
  constructor
  · intro h
    exact ⟨fun x y z ↦ h x x.isLt y y.isLt z z.isLt⟩
  · intro h x hx y hy z hz
    exact h.trans ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

lemma primrec₂_forcing [DecidableEq α] : Primrec₂ (forcing (α := α)) := by
  have hn {β : Type _} [Primcodable β] : Primrec fun x : ModelCode α × β ↦ x.1.1 + 1 := by primrec
  apply primrec₂_of_rec
    (g₁ := fun c x ↦ (List.range (c.1 + 1)).filter fun y ↦ y ∉ x.2.1 ∨ y ∈ x.2.2)
    (g₂ := fun c x ↦ (List.range (c.1 + 1)).filter fun z ↦
      ∀ y < c.1 + 1, (z, y) ∈ c.2.1 → y ∈ x.2)
  · exact Primrec.list_filter_range hn (by primrec)
  · exact .const []
  · exact Primrec.list_filter_range hn (by primrec)
  · exact Primrec.list_filter_range hn (by primrec)
  all_goals intros; rfl

lemma primrecRel_models : PrimrecRel fun (c : ModelCode α) (A : Formula α) ↦ c.model ⊧ A := by
  classical
  have h : PrimrecRel fun (p : ModelCode α × Formula α) x ↦ x ∈ p.1.forcing p.2 :=
    PrimrecPred.list_mem .snd <|
      primrec₂_forcing.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)
  exact (PrimrecPred.forall_lt' (Primrec.succ.comp <| Primrec.fst.comp .fst) h).of_eq
    fun _ ↦ models_iff_forcing.symm

end

end ModelCode

end Kripke

/-- A recursively enumerable logic is decidable if it is sound and complete for the finite models
with a primitive recursive property.

- [CZ97] -/
theorem Logic.computablePred_provable {α : Type*} [Denumerable α] {L : Logic α}
    (hL : REPred (L ⊢ ·)) {P : ModelCode α → Prop} (hP : PrimrecPred P)
    (h : ∀ A, L ⊢ A ↔ ∀ c, P c → c.model ⊧ A) : ComputablePred (L ⊢ ·) := by
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  use hL
  have h₁ : PrimrecRel fun (A : Formula α) (c : ModelCode α) ↦ P c ∧ ¬c.model ⊧ A :=
    (hP.comp .snd).and (ModelCode.primrecRel_models.comp .snd .fst).not
  apply (ComputablePred.rePred_exists h₁.computablePred
    (p := fun (A : Formula α) c ↦ P c ∧ ¬c.model ⊧ A)).of_eq
  intro A
  simp only [h, not_forall, exists_prop]

end FFL.ProvabilityLogic

end
