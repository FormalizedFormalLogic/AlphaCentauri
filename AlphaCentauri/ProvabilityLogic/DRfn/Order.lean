module

public import AlphaCentauri.ProvabilityLogic.DRfn.Basic

/-!
# The order of the logics between `𝐃` and `𝐒` with reflection for polarized formulas

If there is an atom, then `𝐃𝐑𝚫 ⪱ 𝐃𝐑 Γ ⪱ 𝐃𝐑𝚺𝚷`, where `𝐃𝐑𝚺` and `𝐃𝐑𝚷` are incomparable. If there are
at least two atoms, then `𝐃 ⪱ 𝐃𝐑𝚫` and `𝐃𝐑𝚺𝚷 ⪱ 𝐒`, and otherwise `𝐃𝐑𝚫` is `𝐃` and `𝐃𝐑𝚺𝚷` is `𝐒`.
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Logic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.RootedModel

variable {α : Type*} {A : Formula α} {Γ : Polarity}

/-! ### Inclusions -/

namespace DRfnDelta

theorem eq_inter : (𝐃𝐑𝚫 : Logic α) = 𝐃𝐑𝚺 ∩ 𝐃𝐑𝚷 := by
  rw [DRfn, DRfn, sumMdp.inter_eq, DRfnDelta]
  congr
  grind

lemma provable_iff : 𝐃𝐑𝚫 ⊢ A ↔ ∀ Γ, 𝐃𝐑 Γ ⊢ A := by
  rw [eq_inter]
  exact ⟨fun h ↦ (Polarity.rec h.1 h.2 ·), fun h ↦ ⟨h 𝚺, h 𝚷⟩⟩

instance : (𝐃𝐑𝚫 : Logic α) ⪯ 𝐃𝐑 Γ := ⟨fun _ h ↦ provable_iff.mp h Γ⟩

end DRfnDelta

namespace DRfnSigmaPi

instance : (𝐃𝐑𝚺𝚷 : Logic α) ⪯ 𝐒 := weakerThan_iff.mpr fun _ ↦
  DRfn.weakerThan_iff.mpr ⟨inferInstance, fun _ _ ↦ S.axiomT⟩

theorem eq_sumMdp : (𝐃𝐑𝚺𝚷 : Logic α) = 𝐃𝐑𝚺.sumMdp 𝐃𝐑𝚷 := by
  apply weakerThan_antisymm
  · apply weakerThan_iff.mpr
    rintro (_ | _)
    exacts [⟨fun _ ↦ sumMdp.mem₁⟩, ⟨fun _ ↦ sumMdp.mem₂⟩]
  · exact sumMdp.weakerThan_iff.mpr ⟨inferInstance, fun _ hA ↦ WeakerThan.pbl (𝓢 := 𝐃𝐑𝚷) hA⟩

end DRfnSigmaPi

/-! ### Strictness -/

namespace DRfn

lemma unprovable_axiomT_atom {a : α} : 𝐃𝐑𝚷 ⊬ □#a 🡒 #a := by
  classical
  intro h
  exact forces_root h (.point fun _ ↦ False) (v := fun _ ↦ True) (fun _ ↦ nofun)
    (isReflexiveOf_withRoot_point_iff.mpr <| by simp [subfmls, Val]) nofun

lemma unprovable_axiomT_neg_atom {a : α} : 𝐃𝐑𝚺 ⊬ □(∼#a) 🡒 ∼#a := by
  classical
  intro h
  exact forces_root h (.point fun _ ↦ True) (v := fun _ ↦ False) (fun _ ↦ nofun)
    (isReflexiveOf_withRoot_point_iff.mpr <| by simp [subfmls, forces_neg, Val]) nofun trivial

theorem weakerThan_DRfn_iff [Nonempty α] {Γ' : Polarity} :
    (𝐃𝐑 Γ : Logic α) ⪯ 𝐃𝐑 Γ' ↔ Γ = Γ' := by
  constructor
  · intro h
    let a : α := Classical.arbitrary α
    match Γ, Γ' with
    | 𝚺, 𝚺 | 𝚷, 𝚷 => rfl
    | 𝚺, 𝚷 => exact (unprovable_axiomT_atom <| h.pbl <| axiomT (A := #a) (by simp)).elim
    | 𝚷, 𝚺 => exact (unprovable_axiomT_neg_atom <| h.pbl <| axiomT (A := ∼#a) (by simp)).elim
  · rintro rfl
    exact .refl _

lemma not_weakerThan_alt [Nonempty α] : ¬(𝐃𝐑 Γ : Logic α) ⪯ 𝐃𝐑 Γ.alt := by
  rw [weakerThan_DRfn_iff]
  cases Γ <;> simp

end DRfn

instance [Nonempty α] : (𝐃 : Logic α) ⪱ 𝐃𝐑 Γ :=
  ⟨inferInstance, fun h ↦ DRfn.not_weakerThan_alt <| h.trans inferInstance⟩

instance [Nonempty α] : (𝐃𝐑 Γ : Logic α) ⪱ 𝐃𝐑𝚺𝚷 :=
  ⟨inferInstance, fun h ↦ DRfn.not_weakerThan_alt (Γ := Γ.alt) <| by
    simpa using (inferInstance : 𝐃𝐑 Γ.alt ⪯ 𝐃𝐑𝚺𝚷).trans h⟩

instance [Nonempty α] : (𝐃𝐑𝚫 : Logic α) ⪱ 𝐃𝐑 Γ :=
  ⟨inferInstance, fun h ↦ DRfn.not_weakerThan_alt <|
    h.trans (inferInstance : 𝐃𝐑𝚫 ⪯ 𝐃𝐑 Γ.alt)⟩

instance [Nonempty α] : (𝐃𝐑 Γ : Logic α) ⪱ 𝐒 :=
  swt_of_swt_of_wt (inferInstance : 𝐃𝐑 Γ ⪱ 𝐃𝐑𝚺𝚷) inferInstance

instance [Nontrivial α] : (𝐃 : Logic α) ⪱ 𝐃𝐑𝚫 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  apply StrictlyWeakerThan.of_unprovable_provable (φ := (□#a 🡒 #a) ⋎ (□(∼#b) 🡒 ∼#b)) _ <|
    DRfnDelta.axiomT (by simp) (by simp)
  intro h
  have h₁ := D.forces_root h (.point (· = b)) (v := (· = a)) <|
    isReflexiveOf_withRoot_point_iff.mpr <| by simp [subfmls, forces_neg, Val, hab.symm]
  grind

instance [Nontrivial α] : (𝐃𝐑𝚺𝚷 : Logic α) ⪱ 𝐒 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  apply StrictlyWeakerThan.of_unprovable_provable (φ := □(#a ⋎ ∼#b) 🡒 #a ⋎ ∼#b) _ S.axiomT
  intro h
  have h₁ := DRfnSigmaPi.forces_root h (.point (· = b)) (v := fun Γ _ ↦ Γ = 𝚷)
    (by rintro (_ | _) c <;> simp)
    fun Γ ↦ isReflexiveOf_withRoot_point_iff.mpr <| by
      simp [subfmls, forces_neg, forces_or, Val, em]
  grind

/-! ### At most one atom -/

theorem DRfnDelta.eq_D_iff : (𝐃𝐑𝚫 : Logic α) = 𝐃 ↔ Subsingleton α := by
  classical
  constructor
  · intro h
    by_contra! h₁
    exact (inferInstance : (𝐃 : Logic α) ⪱ 𝐃𝐑𝚫).notWT ⟨h.le⟩
  · intro
    apply weakerThan_antisymm _ inferInstance
    constructor
    intro A hA
    apply D.iff_forces_root.mpr
    intro _ _ M _ v hr
    obtain ⟨Γ, hΓ⟩ := PolarizedLE.exists_of_subsingleton (fun _ ↦ v) (M M.root)
    exact DRfn.forces_root (provable_iff.mp hA Γ.alt) M (by simpa) hr

theorem DRfnSigmaPi.eq_S_iff : (𝐃𝐑𝚺𝚷 : Logic α) = 𝐒 ↔ Subsingleton α := by
  classical
  constructor
  · intro h
    by_contra! h₁
    exact (inferInstance : (𝐃𝐑𝚺𝚷 : Logic α) ⪱ 𝐒).notWT ⟨h.ge⟩
  · intro
    apply weakerThan_antisymm inferInstance
    constructor
    intro A hA
    apply iff_forces_root.mpr
    intro _ _ M _ v hv hr
    obtain ⟨Γ, hΓ⟩ := PolarizedLE.exists_of_subsingleton v (M M.root)
    replace hr := hr Γ
    rw [(hv Γ).antisymm hΓ, withRoot_self] at hr
    exact S.iff_forces_root.mp hA M hr

/-! ### `𝐒` in terms of polarized formulas -/

namespace S

/-- `𝐒` is `𝐃` with `□(A ⋎ B) 🡒 A ⋎ B` for `A` polarized for `𝚺` and `B` polarized for `𝚷`, closed
under modus ponens. -/
theorem eq_sumMdp : (𝐒 : Logic α) = 𝐃.sumMdp {□(A ⋎ B) 🡒 A ⋎ B |
    (A : Formula α) (B : Formula α) (_ : A.Polarized 𝚺) (_ : B.Polarized 𝚷)} := by
  classical
  apply weakerThan_antisymm _ <| sumMdp.weakerThan_iff.mpr ⟨inferInstance, by grind [S.axiomT]⟩
  constructor
  intro A hA
  have h₁ : 𝐆𝐋 ⊢ (A.rflDisj (A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷)).conj 🡒 A := by
    apply GL.iff_root_forces.mpr
    intro _ _ M _ h
    obtain ⟨x, Rx, hb, hx⟩ := exists_rel_of_forces_rflDisj h
    simp only [polarizedAtoms, Finset.forall_mem_union, Finset.forall_mem_image] at hx
    have h₂ : ∀ a ∈ A.atoms, M M.root a ↔ M x a :=
      fun _ ha ↦ ⟨not_imp_not.mp <| hx.2 ha, hx.1 ha⟩
    have h₃ := isReflexiveOf_withRoot_of_rel Rx h₂ hb
    rw [withRoot_self] at h₃
    exact iff_forces_root.mp hA M h₃
  apply sumMdp.mem₁ (D.of_GL h₁) ⨀ FConj_iff_forall_provable.mpr (forall_mem_rflDisj.mpr _)
  intro Δ hΔ
  let Δ' (Γ : Polarity) : FormulaFinset α := Δ.filter (·.Polarized Γ)
  have h₂ : 𝐆𝐋 ⊢ (□((Δ' 𝚺).disj ⋎ (Δ' 𝚷).disj) 🡒 (Δ' 𝚺).disj ⋎ (Δ' 𝚷).disj) 🡒
      □Δ.disj 🡒 Δ.disj := by
    apply GL.iff_root_forces.mpr
    intro _ _ M _ h h'
    have h₃ : ∀ B ∈ Δ, B.Polarized 𝚺 ∨ B.Polarized 𝚷 := by
      grind [Polarized.box, polarized_of_mem_polarizedAtoms]
    have h₄ (x : M.World) : x ⊩ Δ.disj ↔ x ⊩ (Δ' 𝚺).disj ⋎ (Δ' 𝚷).disj := by grind
    exact (h₄ _).mpr <| h fun y R ↦ (h₄ y).mp <| h' y R
  exact sumMdp.mem₁ (D.of_GL h₂) ⨀
    sumMdp.mem₂ ⟨(Δ' 𝚺).disj, (Δ' 𝚷).disj, by simp [Δ'], by simp [Δ'], rfl⟩

lemma weakerThan_iff {L : Logic α} [ModusPonens L] : 𝐒 ⪯ L ↔ 𝐃 ⪯ L ∧
    ∀ A B : Formula α, A.Polarized 𝚺 → B.Polarized 𝚷 → L ⊢ □(A ⋎ B) 🡒 A ⋎ B := by
  rw [eq_sumMdp, sumMdp.weakerThan_iff]
  aesop

end S

end FFL.ProvabilityLogic.Logic
