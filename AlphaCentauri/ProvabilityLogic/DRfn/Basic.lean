module

public import AlphaCentauri.ProvabilityLogic.D.Basic
public import AlphaCentauri.ProvabilityLogic.Kripke.Tail
public import AlphaCentauri.Syntax.Predicate.Quantifier

/-!
# `𝐃` with reflection for polarized formulas

Logics closed under modus ponens between `𝐃` and `𝐒`, axiomatized by `□A 🡒 A` for formulas `A` in
which the atoms outside the boxes occur with a fixed polarity, or by disjunctions of such instances.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Filter Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A B : Formula α} {Γ : Polarity}

/-! ### Instances of reflection for polarized formulas -/

namespace Formula

variable [DecidableEq α]

/-- The atoms of `A` for `𝚺`, and their negations for `𝚷`. -/
def polarizedAtoms : Polarity → Formula α → FormulaFinset α
  | 𝚺, A => A.atoms.image (#·)
  | 𝚷, A => A.atoms.image (∼#·)

@[simp]
lemma mem_polarizedAtoms_sigma : B ∈ A.polarizedAtoms 𝚺 ↔ ∃ a ∈ A.atoms, #a = B := Finset.mem_image

@[simp]
lemma mem_polarizedAtoms_pi : B ∈ A.polarizedAtoms 𝚷 ↔ ∃ a ∈ A.atoms, ∼#a = B := Finset.mem_image

lemma polarized_of_mem_polarizedAtoms (h : B ∈ A.polarizedAtoms Γ) : B.Polarized Γ := by
  cases Γ <;> aesop

/-- The instances of `□B 🡒 B` for the disjunctions `B` of boxed subformulas of `A` and of atoms of
`A`, which are negated for `𝚷`. -/
noncomputable def polarizedRfl (Γ : Polarity) (A : Formula α) : FormulaFinset α :=
  A.rflDisj (A.polarizedAtoms Γ)

end Formula

/-- If the root forces the instances `A.polarizedRfl Γ`, then it is reflexive for the boxed
subformulas of `A` once it carries some valuation below its own in the order of `Γ`. -/
lemma Kripke.RootedModel.exists_isReflexiveOf_of_forces_polarizedRfl [DecidableEq α] {κ : Type*}
    [Nonempty κ] {M : RootedModel κ α} [IsTrans _ M.Rel] [Std.Irrefl M.Rel]
    (h : M.root ⊩ (A.polarizedRfl Γ).conj) :
    ∃ v, PolarizedLE Γ v (M M.root) ∧ (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox := by
  obtain ⟨x, Rx, hb, ha⟩ := exists_rel_of_forces_rflDisj h
  use fun a ↦ if a ∈ A.atoms then M x a else M M.root a
  constructor
  · cases Γ with
    | sigma =>
      intro a h
      have h₁ (h : a ∈ A.atoms) := ha #a <| mem_polarizedAtoms_sigma.mpr ⟨a, h, rfl⟩
      grind
    | pi =>
      intro a h
      have h₁ (h : a ∈ A.atoms) := ha (∼#a) <| mem_polarizedAtoms_pi.mpr ⟨a, h, rfl⟩
      grind
  · exact isReflexiveOf_withRoot_of_rel Rx (by simp +contextual) hb

/-! ### The logics -/

namespace Logic

variable {L : Logic α} {κ : Type*} [Nonempty κ]

/-- `𝐃` with `□A 🡒 A` for the formulas `A` polarized for `Γ`, closed under modus ponens. -/
abbrev DRfn (Γ : Polarity) : Logic α := 𝐃.sumMdp {□A 🡒 A | (A : Formula α) (_ : A.Polarized Γ)}

@[inherit_doc]
notation "𝐃𝐑" => Logic.DRfn

@[inherit_doc Logic.DRfn]
notation "𝐃𝐑𝚺" => Logic.DRfn 𝚺

@[inherit_doc Logic.DRfn]
notation "𝐃𝐑𝚷" => Logic.DRfn 𝚷

/-- `𝐃` with `□A 🡒 A` for the formulas `A` polarized for `𝚺` or for `𝚷`, closed under modus
ponens. -/
abbrev DRfnSigmaPi : Logic α :=
  𝐃.sumMdp {□A 🡒 A | (Γ : Polarity) (A : Formula α) (_ : A.Polarized Γ)}

@[inherit_doc]
notation "𝐃𝐑𝚺𝚷" => Logic.DRfnSigmaPi

/-- `𝐃` with `(□A 🡒 A) ⋎ (□B 🡒 B)` for `A` polarized for `𝚺` and `B` polarized for `𝚷`, closed
under modus ponens. It is the intersection of `𝐃𝐑𝚺` and `𝐃𝐑𝚷`, while `□A 🡒 A` for the `A` polarized
for both is in `𝐃` already. -/
abbrev DRfnDelta : Logic α := 𝐃.sumMdp
  {(□A 🡒 A) ⋎ (□B 🡒 B) | (A : Formula α) (B : Formula α) (_ : A.Polarized 𝚺) (_ : B.Polarized 𝚷)}

@[inherit_doc]
notation "𝐃𝐑𝚫" => Logic.DRfnDelta

lemma D.axiomT_of_modalized (h : A.Modalized) : 𝐃 ⊢ □A 🡒 A := by
  classical
  replace h := forall_polarized_iff.mpr h
  apply D.iff_forces_root.mpr
  intro _ _ M _ v hv h₁
  have h₂ : (M.withRoot v).root ⊩ A := hv A (by simp [subfmls]) <| by simpa using h₁
  have h₃ : (M.withRoot (v ⊓ M M.root)).root ⊩ A :=
    forces_of_polarized (Γ := 𝚷) (by simp) (by simp) (h _) h₂
  exact forces_of_polarized (Γ := 𝚺) (by simp) (by simp) (h _) h₃

namespace DRfn

lemma axiomT (hA : A.Polarized Γ) : 𝐃𝐑 Γ ⊢ □A 🡒 A := sumMdp.mem₂ ⟨A, hA, rfl⟩

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑 Γ := ⟨fun _ ↦ sumMdp.mem₁⟩

lemma weakerThan_iff [ModusPonens L] : 𝐃𝐑 Γ ⪯ L ↔
    𝐃 ⪯ L ∧ ∀ A : Formula α, A.Polarized Γ → L ⊢ □A 🡒 A := by
  simp [DRfn, sumMdp.weakerThan_iff]

lemma sound_freeTail (h : 𝐃𝐑 Γ ⊢ A) (M : Model κ α) [M.IsGL] {V : ℕ∞ → α → Prop}
    (hV : ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h M V) _ h
  rintro _ ⟨A, hA, rfl⟩
  exact toFreeTail.forces_axiomT_of_polarized hV hA

variable [DecidableEq α]

lemma forces_root (h : 𝐃𝐑 Γ ⊢ A) (M : RootedModel κ α) [M.IsGL] {v : α → Prop}
    (hv : PolarizedLE Γ v (M M.root)) (hr : (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox) :
    M.root ⊩ A :=
  RootedModel.forces_root_of_forall_toFreeTail (fun _ : Unit ↦ hr) fun _ h₁ h₂ ↦
    sound_freeTail h _ <| (h₂ ()).mono fun _ h₃ ↦ h₁ ▸ h₃ ▸ hv

lemma provable_conj_polarizedRfl : 𝐃𝐑 Γ ⊢ (A.polarizedRfl Γ).conj :=
  FConj_iff_forall_provable.mpr <| forall_mem_rflDisj.mpr fun Δ hΔ ↦ axiomT <| by
    grind [Polarized.disj_iff, Polarized.box, polarized_of_mem_polarizedAtoms]

/-- `𝐃𝐑 Γ` in terms of finite rooted models whose root is reflexive for the boxed subformulas of the
formula once it carries some valuation below its own in the order of `Γ`, and of `𝐆𝐋`. -/
theorem provability_TFAE : [
    𝐃𝐑 Γ ⊢ A,
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : α → Prop),
      PolarizedLE Γ v (M M.root) → (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox →
        M.root ⊩ A,
    𝐆𝐋 ⊢ (A.polarizedRfl Γ).conj 🡒 A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ _ M _ _ ↦ forces_root h M
  tfae_have 2 → 3 := by
    intro h
    apply GL.iff_root_forces.mpr
    intro _ _ M _ h₁
    obtain ⟨v, hv, hr⟩ := RootedModel.exists_isReflexiveOf_of_forces_polarizedRfl h₁
    exact h M v hv hr
  tfae_have 3 → 1 := fun h ↦ sumMdp.mem₁ (D.of_GL h) ⨀ provable_conj_polarizedRfl
  tfae_finish

lemma iff_forces_root : 𝐃𝐑 Γ ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : α → Prop),
      PolarizedLE Γ v (M M.root) → (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox →
        M.root ⊩ A := provability_TFAE.out 1 2

lemma iff_provable_GL : 𝐃𝐑 Γ ⊢ A ↔ 𝐆𝐋 ⊢ (A.polarizedRfl Γ).conj 🡒 A := provability_TFAE.out 1 3

lemma exists_countermodel (h : 𝐃𝐑 Γ ⊬ A) : ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α)
    (_ : M.IsFiniteGL) (v : α → Prop), PolarizedLE Γ v (M M.root) ∧
      (M.withRoot v).root.IsReflexiveOf A.subfmls.prebox ∧ M.root ⊮ A := by
  simpa using iff_forces_root.not.mp h

end DRfn

namespace DRfnSigmaPi

lemma axiomT (hA : A.Polarized Γ) : 𝐃𝐑𝚺𝚷 ⊢ □A 🡒 A := sumMdp.mem₂ ⟨Γ, A, hA, rfl⟩

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑𝚺𝚷 := ⟨fun _ ↦ sumMdp.mem₁⟩

instance : (𝐃𝐑 Γ : Logic α) ⪯ 𝐃𝐑𝚺𝚷 := DRfn.weakerThan_iff.mpr ⟨inferInstance, fun _ ↦ axiomT⟩

lemma weakerThan_iff [ModusPonens L] : 𝐃𝐑𝚺𝚷 ⪯ L ↔ ∀ Γ, 𝐃𝐑 Γ ⪯ L := by
  simp [DRfnSigmaPi, sumMdp.weakerThan_iff, forall_and]

lemma sound_freeTail (h : 𝐃𝐑𝚺𝚷 ⊢ A) (M : Model κ α) [M.IsGL] {V : ℕ∞ → α → Prop}
    (hV : ∀ Γ, ∃ᶠ n : ℕ in atTop, PolarizedLE Γ (V n) (V ⊤)) :
    Sum.inr ⊤ ⊩[(M.toFreeTail V).toModel] A := by
  apply sumMdp.forces (fun _ h ↦ D.sound_freeTail h M V) _ h
  rintro _ ⟨Γ, A, hA, rfl⟩
  exact toFreeTail.forces_axiomT_of_polarized (hV Γ) hA

variable [DecidableEq α]

lemma forces_root (h : 𝐃𝐑𝚺𝚷 ⊢ A) (M : RootedModel κ α) [M.IsGL] {v : Polarity → α → Prop}
    (hv : ∀ Γ, PolarizedLE Γ (v Γ) (M M.root))
    (hr : ∀ Γ, (M.withRoot (v Γ)).root.IsReflexiveOf A.subfmls.prebox) : M.root ⊩ A :=
  RootedModel.forces_root_of_forall_toFreeTail hr fun _ h₁ h₂ ↦
    sound_freeTail h _ fun Γ ↦ (h₂ Γ).mono fun _ h₃ ↦ h₁ ▸ h₃ ▸ hv Γ

/-- `𝐃𝐑𝚺𝚷` in terms of finite rooted models whose root is reflexive for the boxed subformulas of the
formula once it carries some valuation below its own and once it carries some one above, and of
`𝐆𝐋`. -/
theorem provability_TFAE : [
    𝐃𝐑𝚺𝚷 ⊢ A,
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : Polarity → α → Prop),
      (∀ Γ, PolarizedLE Γ (v Γ) (M M.root)) →
        (∀ Γ, (M.withRoot (v Γ)).root.IsReflexiveOf A.subfmls.prebox) → M.root ⊩ A,
    𝐆𝐋 ⊢ (A.polarizedRfl 𝚺).conj 🡒 (A.polarizedRfl 𝚷).conj 🡒 A
  ].TFAE := by
  tfae_have 1 → 2 := fun h _ _ M _ _ ↦ forces_root h M
  tfae_have 2 → 3 := by
    intro h
    apply GL.iff_root_forces.mpr
    intro _ _ M _ h₁ h₂
    choose v hv hr using fun Γ : Polarity ↦
      RootedModel.exists_isReflexiveOf_of_forces_polarizedRfl (A := A) (Γ := Γ) (M := M) <| by
        cases Γ <;> assumption
    exact h M v hv hr
  tfae_have 3 → 1 := fun h ↦ sumMdp.mem₁ (D.of_GL h) ⨀
    WeakerThan.pbl DRfn.provable_conj_polarizedRfl ⨀ WeakerThan.pbl DRfn.provable_conj_polarizedRfl
  tfae_finish

lemma iff_forces_root : 𝐃𝐑𝚺𝚷 ⊢ A ↔
    ∀ {κ : Type u} [Nonempty κ] (M : RootedModel κ α) [M.IsFiniteGL] (v : Polarity → α → Prop),
      (∀ Γ, PolarizedLE Γ (v Γ) (M M.root)) →
        (∀ Γ, (M.withRoot (v Γ)).root.IsReflexiveOf A.subfmls.prebox) → M.root ⊩ A :=
  provability_TFAE.out 1 2

lemma iff_provable_GL :
    𝐃𝐑𝚺𝚷 ⊢ A ↔ 𝐆𝐋 ⊢ (A.polarizedRfl 𝚺).conj 🡒 (A.polarizedRfl 𝚷).conj 🡒 A :=
  provability_TFAE.out 1 3

lemma exists_countermodel (h : 𝐃𝐑𝚺𝚷 ⊬ A) : ∃ (κ : Type u) (_ : Nonempty κ) (M : RootedModel κ α)
    (_ : M.IsFiniteGL) (v : Polarity → α → Prop), (∀ Γ, PolarizedLE Γ (v Γ) (M M.root)) ∧
      (∀ Γ, (M.withRoot (v Γ)).root.IsReflexiveOf A.subfmls.prebox) ∧ M.root ⊮ A := by
  simpa using iff_forces_root.not.mp h

end DRfnSigmaPi

namespace DRfnDelta

lemma axiomT (hA : A.Polarized 𝚺) (hB : B.Polarized 𝚷) : 𝐃𝐑𝚫 ⊢ (□A 🡒 A) ⋎ (□B 🡒 B) :=
  sumMdp.mem₂ ⟨A, B, hA, hB, rfl⟩

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑𝚫 := ⟨fun _ ↦ sumMdp.mem₁⟩

lemma weakerThan_iff [ModusPonens L] : 𝐃𝐑𝚫 ⪯ L ↔ 𝐃 ⪯ L ∧
    ∀ A B : Formula α, A.Polarized 𝚺 → B.Polarized 𝚷 → L ⊢ (□A 🡒 A) ⋎ (□B 🡒 B) := by
  rw [DRfnDelta, sumMdp.weakerThan_iff]
  aesop

end DRfnDelta

end Logic

end FFL.ProvabilityLogic
