module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Enumerability
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Completeness
public import Foundation.Logic.Decidability

/-!
# Decidability of `𝐢𝐆𝐋𝐂`

The theorems of `𝐢𝐆𝐋𝐂` are recursively enumerable, and so are the formulas that fail in a finite
perfect Kripke model, which are the other ones.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

namespace Kripke

/-! ### Codes of finite models -/

/-- Finite data `(n, (R, S), V)` for a Kripke model with the worlds `x < n`: the lists of the pairs
`x ≼ y`, of the pairs `x ⊏ y`, and of the worlds with the atoms that hold there. -/
abbrev ModelCode (α : Type*) := ℕ × (List (ℕ × ℕ) × List (ℕ × ℕ)) × List (ℕ × α)

namespace ModelCode

variable {α : Type*}

/-- The data `c` is that of a perfect model. -/
def IsPerfect (c : ModelCode α) : Prop :=
  (∀ x < c.1, ∀ y < c.1, ∀ z < c.1, (x, x) ∈ c.2.1.1 ∧ (x, x) ∉ c.2.1.2 ∧
    ((x, y) ∈ c.2.1.2 → (x, y) ∈ c.2.1.1) ∧
    ((x, y) ∈ c.2.1.1 → (y, z) ∈ c.2.1.1 → (x, z) ∈ c.2.1.1) ∧
    ((x, y) ∈ c.2.1.1 → (y, z) ∈ c.2.1.2 → (x, z) ∈ c.2.1.2) ∧
    ((x, y) ∈ c.2.1.2 → (y, z) ∈ c.2.1.1 → (x, z) ∈ c.2.1.2)) ∧
  ∀ p ∈ c.2.2, ∀ y < c.1, (p.1, y) ∈ c.2.1.1 → (y, p.2) ∈ c.2.2

/-- The model with the data `c`. -/
def model (c : ModelCode α) (hc : c.IsPerfect) : Model (Fin c.1) α where
  IRel' x y := (x.val, y.val) ∈ c.2.1.1
  MRel' x y := (x.val, y.val) ∈ c.2.1.2
  Val' x a := (x.val, a) ∈ c.2.2
  iRel_refl x := (hc.1 x x.isLt x x.isLt x x.isLt).1
  iRel_trans {x y z} := (hc.1 x x.isLt y y.isLt z z.isLt).2.2.2.1
  val_persistent {_ y _} h h' := hc.2 _ h' y y.isLt h
  mRel_of_iRel_mRel {x y z} := (hc.1 x x.isLt y y.isLt z z.isLt).2.2.2.2.1

instance (c : ModelCode α) (hc : c.IsPerfect) : (c.model hc).IsPerfect := by
  have h₁ {x y : (c.model hc).World} : x ⊏ y → x ≼ y := (hc.1 x x.isLt y y.isLt y y.isLt).2.2.1
  have : IsTrans _ (c.model hc).MRel :=
    ⟨fun _ _ _ Rxy Ryz ↦ (c.model hc).mRel_of_iRel_mRel (h₁ Rxy) Ryz⟩
  have : Std.Irrefl (c.model hc).MRel := ⟨fun x ↦ (hc.1 x x.isLt x x.isLt x x.isLt).2.1⟩
  exact {
    mRel_of_mRel_iRel := fun {x y z} ↦ (hc.1 x x.isLt y y.isLt z z.isLt).2.2.2.2.2
    cwf := Finite.converseWellFounded_of_trans_of_irrefl
    iRel_of_mRel := h₁ }

variable [DecidableEq α]

/-- The worlds of `c` at which a formula is forced. -/
def forcing (c : ModelCode α) : Formula α → List ℕ
  | #a       => (List.range c.1).filter fun x ↦ (x, a) ∈ c.2.2
  | ⊥        => []
  | .and A B => (List.range c.1).filter fun x ↦ x ∈ c.forcing A ∧ x ∈ c.forcing B
  | .or A B  => (List.range c.1).filter fun x ↦ x ∈ c.forcing A ∨ x ∈ c.forcing B
  | .imp A B => (List.range c.1).filter fun x ↦
      ∀ y < c.1, (x, y) ∈ c.2.1.1 → y ∉ c.forcing A ∨ y ∈ c.forcing B
  | .box A   => (List.range c.1).filter fun x ↦ ∀ y < c.1, (x, y) ∈ c.2.1.2 → y ∈ c.forcing A

lemma mem_forcing_iff {c : ModelCode α} {K : Model (Fin c.1) α} {A : Formula α}
    (hI : ∀ x y : K.World, (x.val, y.val) ∈ c.2.1.1 ↔ x ≼ y)
    (hM : ∀ x y : K.World, (x.val, y.val) ∈ c.2.1.2 ↔ x ⊏ y)
    (hV : ∀ x : K.World, ∀ a ∈ A.atoms, (x.val, a) ∈ c.2.2 ↔ K x a) (x : K.World) :
    x.val ∈ c.forcing A ↔ x ⊩ A := by
  have hx := x.isLt
  induction A generalizing x with
  | atom a => simpa [forcing] using hV x a
  | falsum => exact iff_of_false List.not_mem_nil not_forces_bot
  | and A B ihA ihB =>
    change _ ∈ List.filter _ _ ↔ _
    simp_all [forces_and]
  | or A B ihA ihB =>
    change _ ∈ List.filter _ _ ↔ _
    simp_all [forces_or]
  | imp A B ihA ihB =>
    change _ ∈ List.filter _ _ ↔ _
    have h : ∀ y : K.World, _ := fun y ↦ imp_congr (hI x y) <|
      imp_congr (ihA (fun x a ha ↦ hV x a <| by simp [ha]) y y.isLt)
        (ihB (fun x a ha ↦ hV x a <| by simp [ha]) y y.isLt)
    simpa [forces_imp, Fin.forall_iff, hx, imp_iff_not_or] using forall_congr' h
  | box A ih =>
    change _ ∈ List.filter _ _ ↔ _
    have h : ∀ y : K.World, _ := fun y ↦ imp_congr (hM x y) (ih hV y y.isLt)
    simpa [forces_box, Fin.forall_iff, hx] using forall_congr' h

section

variable {α : Type*} [Denumerable α]

@[primrec]
private lemma primrecPred_mem {β γ : Type*} [Primcodable β] [Primcodable γ] {f : γ → β}
    {l : γ → List β} (hf : Primrec f) (hl : Primrec l) : PrimrecPred fun x ↦ f x ∈ l x :=
  PrimrecRel.list_mem.comp hf hl

lemma primrecPred_isPerfect : PrimrecPred (IsPerfect (α := α)) := by
  apply PrimrecPred.and
  · primrec
  · have h : PrimrecRel fun (p : ℕ × α) (c : ModelCode α) ↦
        ∀ y < c.1, (p.1, y) ∈ c.2.1.1 → (y, p.2) ∈ c.2.2 := by primrec
    exact h.forall_mem_list.comp (Primrec.snd.comp .snd) .id

private lemma primrec_filter_range {γ : Type*} [Primcodable γ] {n : γ → ℕ} {p : γ → ℕ → Prop}
    [DecidableRel p] (hn : Primrec n) (hp : PrimrecRel p) :
    Primrec fun x ↦ (List.range (n x)).filter fun y ↦ p x y :=
  (PrimrecRel.listFilter hp.swap).comp (Primrec.list_range.comp hn) .id

private lemma primrecRel_forall_lt {γ : Type*} [Primcodable γ] {n : γ → ℕ} {R : γ → List (ℕ × ℕ)}
    {p : γ → ℕ → Prop} (hn : Primrec n) (hR : Primrec R) (hp : PrimrecRel p) :
    PrimrecRel fun x y ↦ ∀ z < n x, (y, z) ∈ R x → p x z := by
  have h : Primrec fun x : (γ × ℕ) × ℕ ↦ x.1.1 := Primrec.fst.comp .fst
  exact PrimrecPred.forall_lt' (R := fun (x : γ × ℕ) z ↦ (x.2, z) ∈ R x.1 → p x.1 z)
    (hn.comp .fst) <| (primrecPred_mem (.pair (Primrec.snd.comp .fst) .snd) (hR.comp h)).imp <|
      hp.comp h .snd

lemma primrec₂_forcing [DecidableEq α] : Primrec₂ (forcing (α := α)) := by
  have hn {β : Type _} [Primcodable β] : Primrec fun x : ModelCode α × β ↦ x.1.1 :=
    Primrec.fst.comp .fst
  apply primrec₂_of_rec
    (g₁ := fun c x ↦ (List.range c.1).filter fun y ↦ y ∈ x.2.1 ∧ y ∈ x.2.2)
    (g₂ := fun c x ↦ (List.range c.1).filter fun y ↦ y ∈ x.2.1 ∨ y ∈ x.2.2)
    (g₃ := fun c x ↦ (List.range c.1).filter fun z ↦
      ∀ y < c.1, (z, y) ∈ c.2.1.1 → y ∉ x.2.1 ∨ y ∈ x.2.2)
    (g₄ := fun c x ↦ (List.range c.1).filter fun z ↦ ∀ y < c.1, (z, y) ∈ c.2.1.2 → y ∈ x.2)
  · exact primrec_filter_range hn (by primrec)
  · exact .const []
  · exact primrec_filter_range hn (by primrec)
  · exact primrec_filter_range hn (by primrec)
  · exact primrec_filter_range hn <| primrecRel_forall_lt hn
      (Primrec.fst.comp <| Primrec.fst.comp <| Primrec.snd.comp .fst) (by primrec)
  · exact primrec_filter_range hn <| primrecRel_forall_lt hn
      (Primrec.snd.comp <| Primrec.fst.comp <| Primrec.snd.comp .fst) (by primrec)
  all_goals intros; rfl

end

end ModelCode

end Kripke

namespace Logic.iGLC

variable {α : Type*}

private lemma exists_list_mem_iff {ι : Type*} [Finite ι] (f : ι → α) :
    ∃ l : List α, ∀ a, a ∈ l ↔ ∃ i, f i = a :=
  ⟨(Set.finite_range f).toFinset.toList, by simp⟩

lemma unprovable_iff_exists_modelCode [DecidableEq α] {A : Formula α} :
    𝐢𝐆𝐋𝐂 ⊬ A ↔ ∃ c : ModelCode α, c.IsPerfect ∧ ∃ x < c.1, x ∉ c.forcing A := by
  constructor
  · intro h
    obtain ⟨n, K, _, -, _, h⟩ := exists_fin_root_not_forces h
    obtain ⟨R, hR⟩ := exists_list_mem_iff
      fun p : {p : K.World × K.World // p.1 ≼ p.2} ↦ (p.val.1.val, p.val.2.val)
    obtain ⟨S, hS⟩ := exists_list_mem_iff
      fun p : {p : K.World × K.World // p.1 ⊏ p.2} ↦ (p.val.1.val, p.val.2.val)
    obtain ⟨V, hV⟩ := exists_list_mem_iff
      fun p : {p : K.World × A.atoms // K p.1 p.2} ↦ (p.val.1.val, p.val.2.val)
    have hR' (x y : K.World) : (x.val, y.val) ∈ R ↔ x ≼ y := by
      simp [hR, Fin.val_inj]
    have hS' (x y : K.World) : (x.val, y.val) ∈ S ↔ x ⊏ y := by
      simp [hS, Fin.val_inj]
    have hV' (x : K.World) (a : α) : (x.val, a) ∈ V ↔ a ∈ A.atoms ∧ K x a := by
      simp [hV, Fin.val_inj, and_comm]
    use (n, (R, S), V)
    and_intros
    · intro x hx y hy z hz
      lift x to Fin n using hx
      lift y to Fin n using hy
      lift z to Fin n using hz
      simp only [hR', hS']
      exact ⟨K.iRel_refl x, (ConverseWellFounded.irrefl (r := K.MRel)).irrefl x,
        IsPerfect.iRel_of_mRel, K.iRel_trans, K.mRel_of_iRel_mRel, IsBrilliant.mRel_of_mRel_iRel⟩
    · rintro ⟨x, a⟩ hp y hy h
      have hx : x < n := by
        obtain ⟨p, hp⟩ := (hV _).mp hp
        grind
      have h₁ := (hV' ⟨x, hx⟩ a).mp hp
      exact (hV' ⟨y, hy⟩ a).mpr ⟨h₁.1, K.val_persistent ((hR' ⟨x, hx⟩ ⟨y, hy⟩).mp h) h₁.2⟩
    · use K.root.val, K.root.isLt
      exact (ModelCode.mem_forcing_iff (c := (n, (R, S), V)) hR' hS'
        (fun x a ha ↦ by simp [hV', ha]) K.root).not.mpr h
  · rintro ⟨c, hc, x, hx, h⟩ hA
    exact h <| (ModelCode.mem_forcing_iff (K := c.model hc) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
      (fun _ _ _ ↦ Iff.rfl) ⟨x, hx⟩).mpr <| sound (c.model hc) hA _

variable [Denumerable α]

lemma rePred_provable : REPred ((𝐢𝐆𝐋𝐂 : Logic α) ⊢ ·) := by
  have h : PrimrecRel fun A B : Formula α ↦
      A = □B 🡒 □□B ∨ A = □(□B 🡒 B) 🡒 □B ∨ A = B 🡒 □B := by primrec
  apply normalOf.rePred_provable
  apply (ComputablePred.rePred_exists (p := fun A B : Formula α ↦
    A = □B 🡒 □□B ∨ A = □(□B 🡒 B) 🡒 □B ∨ A = B 🡒 □B) h.computablePred).of_eq
  simp [eq_comm, or_assoc, exists_or]

/-- `𝐢𝐆𝐋𝐂` is decidable.

- [AM18] -/
theorem computablePred_provable : ComputablePred ((𝐢𝐆𝐋𝐂 : Logic α) ⊢ ·) := by
  classical
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  use rePred_provable
  have h : PrimrecRel fun (A : Formula α) (c : ModelCode α) ↦
      c.IsPerfect ∧ ∃ x < c.1, x ∉ c.forcing A := by
    have h₁ : PrimrecRel fun (p : Formula α × ModelCode α) x ↦ x ∉ p.2.forcing p.1 :=
      (ModelCode.primrecPred_mem .snd <| ModelCode.primrec₂_forcing.comp
        (Primrec.snd.comp .fst) (Primrec.fst.comp .fst)).not
    exact (ModelCode.primrecPred_isPerfect.comp .snd).and <|
      .exists_lt' (Primrec.fst.comp .snd) h₁
  exact (ComputablePred.rePred_exists h.computablePred).of_eq fun _ ↦
    unprovable_iff_exists_modelCode.symm

instance : Entailment.Decidable (𝐢𝐆𝐋𝐂 : Logic α) := ⟨computablePred_provable⟩

end Logic.iGLC

end FFL.IntuitionisticProvabilityLogic

end
