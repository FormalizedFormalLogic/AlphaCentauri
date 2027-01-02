module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.ModelClass
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.ProvabilityModel
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCa.Basic

/-!
# Provability models based on a Kripke model and a set of formulas

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke.Model Relation

namespace ProvabilityModel

variable {κ ν π : Type*}

/-! ### Axioms at a world -/

section

variable {P : ProvabilityModel κ (ν ⊕ π)} {x y : P.World} {A B : Formula (ν ⊕ π)}
  {Γ Δ : Set (Formula (ν ⊕ π))} {Φ : κ → Formula (ν ⊕ π)}

/-- The formulas in `Δ` that are strongly forced at `x`. -/
def localAxioms (P : ProvabilityModel κ (ν ⊕ π)) (Δ : Set (Formula (ν ⊕ π))) (x : P.World) :
    Set (Formula (ν ⊕ π)) :=
  {A ∈ Δ | x ⊩*[P] A}

@[simp, grind =]
lemma mem_localAxioms : A ∈ P.localAxioms Δ x ↔ A ∈ Δ ∧ x ⊩*[P] A := Iff.rfl

lemma localAxioms_subset (Rxy : ReflTransGen P.MRel' x y) :
    P.localAxioms Δ x ⊆ P.localAxioms Δ y :=
  fun _ hA ↦ ⟨hA.1, hA.2.of_reflTransGen Rxy⟩

/-- Let `L` be sound for `P`, and let `Δ` be `L`-axiomatizing and contain all boxed formulas. At
every world, accessible or not, the theorems of `L` follow in intuitionistic propositional logic
from the formulas in `Δ` that are strongly forced there.

- [Moj22]
-/
theorem localAxioms_provable_of_sound {L : Logic (ν ⊕ π)} [Sound L P] (hΔ : L.IsAxiomatizing Δ)
    (hb : ∀ A, □A ∈ Δ) (x : P.World) (h : L ⊢ A) : P.localAxioms Δ x *⊢[Logic.IPC] A := by
  have hL := hΔ
  obtain ⟨_, _, ⟨_, _, hN⟩, _⟩ := hL
  have h₁ {A} (hA : A ∈ Δ) (h : L ⊢ A) : P.localAxioms Δ x *⊢[Logic.IPC] A :=
    Context.by_axm ⟨hA, fun y _ ↦ Sound.sound (𝓜 := P) h y⟩
  have : Entailment.Int ({A | P.localAxioms Δ x *⊢[Logic.IPC] A} : Logic (ν ⊕ π)) :=
    Logic.int_of_forall_iff
      (𝓢 := (⟨P.localAxioms Δ x⟩ : Context (Formula (ν ⊕ π)) (Logic.IPC : Logic (ν ⊕ π))))
      fun _ ↦ Iff.rfl
  exact (hΔ.provable_of (T := L ∩ {A | P.localAxioms Δ x *⊢[Logic.IPC] A})
    (fun A hA h ↦ ⟨h, h₁ hA h⟩)
    (fun A hA ↦ ⟨hN A hA.1, h₁ (hb A) (hN A hA.1)⟩) h).2

/-- `Φ x` belongs to the sets of all worlds reachable by `⊏` from an accessible world `x`.

- [Moj22]
-/
def IsPersistent (P : ProvabilityModel κ (ν ⊕ π)) (Φ : κ → Formula (ν ⊕ π)) : Prop :=
  ∀ x : P.World, IsAccessible x → ∀ y : P.World, TransGen P.MRel' x y → P.theory y ⊢ Φ x

end

/-! ### Based models -/

variable {K : Kripke.Model κ (ν ⊕ π)} [IsConverseWellFounded κ K.MRel']
  {Γ Δ : Set (Formula (ν ⊕ π))} {Φ Ψ : κ → Formula (ν ⊕ π)} {x : κ} {A B : Formula (ν ⊕ π)}

/-- The provability model on `K` in which the set of every world `x` consists of the consequences,
in intuitionistic propositional logic, of `Φ x` and the formulas in `Δ` that are strongly forced at
`x`.

- [Moj22]
-/
def based (K : Kripke.Model κ (ν ⊕ π)) [IsConverseWellFounded κ K.MRel']
    (Δ : Set (Formula (ν ⊕ π))) (Φ : κ → Formula (ν ⊕ π)) : ProvabilityModel κ (ν ⊕ π) where
  toModel := K
  theory := (IsConverseWellFounded.cwf (rel := K.MRel')).transGen.fix fun x T ↦
    {A | insert (Φ x) (localAxioms ⟨K, fun y ↦ {B | ∃ h, B ∈ T y h}⟩ Δ x) *⊢[Logic.IPC] A}

namespace based

lemma provable_iff : (based K Δ Φ).theory x ⊢ A ↔
    insert (Φ x) ((based K Δ Φ).localAxioms Δ x) *⊢[Logic.IPC] A := by
  have h₁ : (based K Δ Φ).theory x = {A | insert (Φ x) (localAxioms ⟨K, fun y ↦
      {B | ∃ _ : TransGen (flip K.MRel') y x, B ∈ (based K Δ Φ).theory y}⟩ Δ x) *⊢[Logic.IPC] A} :=
    WellFounded.fix_eq (C := fun _ ↦ Logic (ν ⊕ π))
      (IsConverseWellFounded.cwf (rel := K.MRel')).transGen _ x
  have h₂ : localAxioms ⟨K, fun y ↦
      {B | ∃ _ : TransGen (flip K.MRel') y x, B ∈ (based K Δ Φ).theory y}⟩ Δ x =
      (based K Δ Φ).localAxioms Δ x := by
    ext B
    apply and_congr_right
    intro _
    apply stronglyForces_congr
    intro y Rxy
    ext C
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨transGen_swap.mpr Rxy, h⟩⟩
  rw [h₁, h₂]
  rfl

lemma eq_of_provable_iff {T : κ → Logic (ν ⊕ π)}
    (hT : ∀ x A, T x ⊢ A ↔ insert (Φ x) (localAxioms ⟨K, T⟩ Δ x) *⊢[Logic.IPC] A) :
    ⟨K, T⟩ = based K Δ Φ := by
  suffices h : ∀ x, T x = (based K Δ Φ).theory x from congrArg (mk K) (funext h)
  intro x
  induction x using (IsConverseWellFounded.cwf (rel := K.MRel')).transGen.induction with
  | _ x ih =>
    have h₁ : localAxioms ⟨K, T⟩ Δ x = (based K Δ Φ).localAxioms Δ x := by
      ext B
      exact and_congr_right fun _ ↦ stronglyForces_congr fun y Rxy ↦ ih y (transGen_swap.mpr Rxy)
    ext A
    exact (hT x A).trans <| h₁ ▸ provable_iff.symm

lemma provable_of_localAxioms (h : (based K Δ Φ).localAxioms Δ x *⊢[Logic.IPC] A) :
    (based K Δ Φ).theory x ⊢ A :=
  provable_iff.mpr <| Context.weakening (Set.subset_insert _ _) h

lemma provable_family : (based K Δ Φ).theory x ⊢ Φ x :=
  provable_iff.mpr <| Context.by_axm <| Set.mem_insert _ _

instance : Entailment.Int ((based K Δ Φ).theory x) :=
  Logic.int_of_forall_iff fun _ ↦ provable_iff

lemma isIntuitionistic : (based K Δ Φ).IsIntuitionistic := fun _ _ ↦ inferInstance

lemma provable_of_stronglyForces (hA : A ∈ Δ) (h : x ⊩*[based K Δ Φ] A) :
    (based K Δ Φ).theory x ⊢ A :=
  provable_of_localAxioms <| Context.by_axm ⟨hA, h⟩

lemma isStronglyFull : (based K Δ Φ).IsStronglyFull Δ :=
  fun _ hA _ _ h ↦ provable_of_stronglyForces hA h

/-- - [Moj22] -/
theorem isLocallySound_iff : (based K Δ Φ).IsLocallySound ↔
    ∀ x : (based K Δ Φ).World, IsAccessible x → x ⊩[based K Δ Φ] Φ x := by
  constructor
  · exact fun h x hx ↦ h x hx _ provable_family
  · intro h x hx A hA
    have := (based K Δ Φ).int_setOf_forces {x}
    have h₁ : ({A | ∀ y ∈ ({x} : Set κ), y ⊩[based K Δ Φ] A} : Logic (ν ⊕ π)) ⊢ A := by
      apply Context.provable_map (f := id) (fun _ _ h₁ h₂ ↦ h₁ ⨀ h₂)
        (fun _ h ↦ Logic.IPC.subset_of_int h) _ (provable_iff.mp hA)
      rintro B (rfl | hB) _ rfl
      · exact h _ hx
      · exact hB.2.forces
    exact h₁ x rfl

/-- - [Moj22] -/
theorem closedUnderNec (hb : ∀ A, □A ∈ Δ) (hΦ : (based K Δ Φ).IsPersistent Φ) :
    (based K Δ Φ).ClosedUnderNec := by
  intro x hx A hA
  apply provable_of_stronglyForces (hb A)
  intro y Rxy z Ryz
  have Rxz := TransGen.tail' Rxy Ryz
  apply Context.provable_map (f := id) (fun _ _ h₁ h₂ ↦ h₁ ⨀ h₂)
    (fun _ h ↦ Logic.IPC.subset_of_int h) _ (provable_iff.mp hA)
  rintro B (rfl | hB)
  · exact hΦ x hx z Rxz
  · exact provable_of_localAxioms <| Context.by_axm <| localAxioms_subset Rxz.to_reflTransGen hB

/-- Replacing the formulas `Φ x` by equivalent ones does not change the sets of the accessible
worlds.

- [Moj22]
-/
theorem theory_eq_of_iff
    (h : ∀ x : (based K Δ Φ).World, IsAccessible x →
      (based K Δ Φ).localAxioms Δ x *⊢[Logic.IPC] Φ x 🡘 Ψ x)
    (hx : IsAccessible (M := K) x) : (based K Δ Φ).theory x = (based K Δ Ψ).theory x := by
  induction x using (IsConverseWellFounded.cwf (rel := K.MRel')).transGen.induction with
  | _ x ih =>
    have h₁ : (based K Δ Φ).localAxioms Δ x = (based K Δ Ψ).localAxioms Δ x := by
      ext B
      apply and_congr_right
      intro _
      apply stronglyForces_congr (K := K)
      intro y Rxy
      obtain ⟨z, _, Rzy⟩ := TransGen.tail'_iff.mp Rxy
      exact ih y (transGen_swap.mpr Rxy) ⟨z, Rzy⟩
    have h₂ := h x hx
    ext A
    apply provable_iff.trans <| Iff.trans _ provable_iff.symm
    rw [← h₁]
    constructor
    · exact fun hA ↦ Context.deductInv <| C_trans (K_right h₂) (Context.deduct hA)
    · exact fun hA ↦ Context.deductInv <| C_trans (K_left h₂) (Context.deduct hA)

/-- - [Moj22] -/
theorem forces_iff_of_iff
    (h : ∀ x : (based K Δ Φ).World, IsAccessible x →
      (based K Δ Φ).localAxioms Δ x *⊢[Logic.IPC] Φ x 🡘 Ψ x) :
    x ⊩[based K Δ Φ] A ↔ x ⊩[based K Δ Ψ] A :=
  forces_congr (K := K) fun _ Rxy ↦ theory_eq_of_iff h ⟨x, Rxy⟩

end based

/-- `P` is `based K Δ Φ` for a persistent family `Φ` whose members are, at every world, equivalent
to formulas in `Γ`.

- [Moj22]
-/
def IsBased (P : ProvabilityModel κ (ν ⊕ π)) (Δ Γ : Set (Formula (ν ⊕ π))) : Prop :=
  ∃ (K : Kripke.Model κ (ν ⊕ π)) (_ : IsConverseWellFounded κ K.MRel')
    (Φ : κ → Formula (ν ⊕ π)), P = based K Δ Φ ∧ P.IsPersistent Φ ∧
      ∀ x : P.World, ∃ E ∈ Γ, P.localAxioms Δ x *⊢[Logic.IPC] Φ x 🡘 E

lemma isBased_verum (h : ⊤ ∈ Γ) : (based K Δ fun _ ↦ ⊤).IsBased Δ Γ :=
  ⟨K, inferInstance, _, rfl, fun _ _ _ _ ↦ Entailment.verum, fun _ ↦ ⟨⊤, h, E_id⟩⟩

/-! ### Soundness -/

/-- Strong soundness of `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for the atoms `a` in `S`.

- [Moj22]
-/
theorem IsBased.stronglySound_union_atoms {P : ProvabilityModel κ (ν ⊕ π)} {S : Set (ν ⊕ π)}
    (hP : P.IsBased Δ Γ)
    (hΔ : (Logic.normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})).IsAxiomatizing Δ)
    (hb : ∀ A, □A ∈ Δ) (hSΔ : ∀ a ∈ S, atom a ∈ Δ) (hS : P.toModel.AscendingOn S) :
    P.StronglySound (Logic.normalOf
      ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a ∈ S})) := by
  obtain ⟨K, _, Φ, rfl, hΦ, _⟩ := hP
  have : IsConverseWellFounded κ (based K Δ Φ).MRel' := ‹IsConverseWellFounded κ K.MRel'›
  exact Logic.iGL.stronglySound_union_atoms based.isIntuitionistic (based.closedUnderNec hb hΦ) hΔ
    based.isStronglyFull.isFull hSΔ fun a ha x y Rxy ↦ hS ha Rxy

/-- - [Moj22] -/
theorem IsBased.stronglySound_iGLCp {P : ProvabilityModel κ (ν ⊕ π)} (hP : P.IsBased Δ Γ)
    (hΔ : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)).IsAxiomatizing Δ) (hb : ∀ A, □A ∈ Δ)
    (hp : ∀ a, atom (.inr a) ∈ Δ) (hS : P.toModel.AscendingOn (Set.range Sum.inr)) :
    P.StronglySound 𝐢𝐆𝐋𝐂𝐩 := by
  have := hP.stronglySound_union_atoms (S := Set.range Sum.inr)
  simp only [Set.exists_range_iff, Set.forall_mem_range] at this
  exact this hΔ hb hp hS

/-- - [Moj22] -/
theorem IsBased.stronglySound_iGLCa {P : ProvabilityModel κ (ν ⊕ π)} (hP : P.IsBased Δ Γ)
    (hΔ : (𝐢𝐆𝐋𝐂𝐚 : Logic (ν ⊕ π)).IsAxiomatizing Δ) (hb : ∀ A, □A ∈ Δ)
    (ha : ∀ a, atom a ∈ Δ) (hS : P.toModel.AscendingOn Set.univ) :
    P.StronglySound 𝐢𝐆𝐋𝐂𝐚 := by
  have := hP.stronglySound_union_atoms (S := Set.univ)
  simp only [Set.mem_univ, true_and, forall_const] at this
  exact this hΔ hb ha hS

end ProvabilityModel

end FFL.IntuitionisticProvabilityLogic

end
