module

public import AlphaCentauri.ProvabilityLogic.DRfn.Basic

/-!
# The order of the logics between `𝐃` and `𝐒`

The logics `𝐃𝐑 P` and `𝐃𝐑∨` are pairwise different, and `𝐒` is axiomatized over `𝐃` by reflection
for disjunctions of polarized formulas.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Filter Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {A : Formula α} {Γ : Polarity} {P P' : Set Polarity}

/-! ### Different polarities -/

namespace Logic.DRfn

lemma weakerThan_iff_subset [Nonempty α] : (𝐃𝐑 P : Logic α) ⪯ 𝐃𝐑 P' ↔ P ⊆ P' := by
  refine ⟨fun h Γ hΓ ↦ ?_, weakerThan_of_subset⟩
  let a : α := Classical.arbitrary α
  by_contra hΓ'
  rcases Γ with _ | _
  · have h₁ := sound_freeTail (h.pbl (axiomT (A := #a) hΓ rfl)) (pointModel fun _ ↦ True)
      (V := fun i _ ↦ i ≠ ⊤) <| by
        rintro (_ | _) h
        exacts [(hΓ' h).elim, .of_forall fun n b h ↦ by simp]
    refine h₁ ?_ rfl
    rintro (x | i) R
    exacts [trivial, ne_top_of_lt R]
  · have h₁ := sound_freeTail (h.pbl (axiomT (A := ∼#a) hΓ (by simp))) (pointModel fun _ ↦ False)
      (V := fun i _ ↦ i = ⊤) <| by
        rintro (_ | _) h
        exacts [.of_forall fun n b h ↦ by simp at h, (hΓ' h).elim]
    refine h₁ ?_ rfl
    rintro (x | i) R
    exacts [id, ne_top_of_lt R]

lemma strictlyWeakerThan_iff_ssubset [Nonempty α] : (𝐃𝐑 P : Logic α) ⪱ 𝐃𝐑 P' ↔ P ⊂ P' := by
  rw [Logic.strictlyWeakerThan_iff, ssubset_iff_subset_not_subset, ssubset_iff_subset_not_subset,
    ← Logic.weakerThan_iff, ← Logic.weakerThan_iff, weakerThan_iff_subset, weakerThan_iff_subset]

/-- The logics `𝐃𝐑 P` for the four sets `P` of polarities are different. -/
theorem injective [Nonempty α] : Function.Injective (Logic.DRfn (α := α)) := fun P P' h ↦
  subset_antisymm (weakerThan_iff_subset.mp (h ▸ inferInstance : (𝐃𝐑 P : Logic α) ⪯ 𝐃𝐑 P'))
    (weakerThan_iff_subset.mp (h ▸ inferInstance : (𝐃𝐑 P' : Logic α) ⪯ 𝐃𝐑 P))

theorem univ_strictlyWeakerThan_S [Nontrivial α] : (𝐃𝐑 .univ : Logic α) ⪱ 𝐒 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine .of_unprovable_provable (φ := □(#a ⋎ ∼#b) 🡒 #a ⋎ ∼#b) (fun h ↦ ?_) S.axiomT
  have h₁ := sound_freeTail h (pointModel fun _ ↦ True)
    (V := fun i c ↦ (i = ⊤ ∧ c ≠ a) ∨ (i ≠ ⊤ ∧ Odd i.toNat)) <| by
      rintro (_ | _) -
      · exact Nat.frequently_even.mono fun n hn c h ↦ by
          simp [Nat.not_odd_iff_even.mpr hn] at h
      · exact Nat.frequently_odd.mono fun n hn c h ↦ by simp [hn]
  refine (forces_or.mp (h₁ ?_)).elim (fun h ↦ ?_) (fun h ↦ h ?_)
  · rintro (x | i) R
    · exact forces_or.mpr (.inl trivial)
    · by_cases hi : Odd i.toNat
      · exact forces_or.mpr (.inl (.inr ⟨ne_top_of_lt R, hi⟩))
      · refine forces_or.mpr (.inr ?_)
        rintro (h | h)
        exacts [ne_top_of_lt R h.1, hi h.2]
  · rcases h with h | h
    exacts [h.2 rfl, h.1 rfl]
  · exact .inl ⟨rfl, hab.symm⟩

end Logic.DRfn

/-! ### Reflection for one of the polarities -/

namespace Logic.DRfnOr

lemma of_D (h : 𝐃 ⊢ A) : 𝐃𝐑∨ ⊢ A := sumMdp.mem₁ h

lemma axiomT {B : Formula α} (hA : A.Polarized 𝚺) (hB : B.Polarized 𝚷) :
    𝐃𝐑∨ ⊢ (□A 🡒 A) ⋎ (□B 🡒 B) := sumMdp.mem₂ ⟨A, B, hA, hB, rfl⟩

instance : Entailment.Cl (𝐃𝐑∨ : Logic α) := inferInstanceAs (Entailment.Cl (Logic.sumMdp _ _))

instance : (𝐃 : Logic α) ⪯ 𝐃𝐑∨ := ⟨fun _ ↦ of_D⟩

/-- A logic closed under modus ponens contains `𝐃𝐑∨` if it contains the axioms. -/
lemma weakerThan_of {L : Logic α} [ModusPonens L] (hD : 𝐃 ⪯ L)
    (h : ∀ A B : Formula α, A.Polarized 𝚺 → B.Polarized 𝚷 → L ⊢ (□A 🡒 A) ⋎ (□B 🡒 B)) :
    𝐃𝐑∨ ⪯ L := by
  refine ⟨fun A hA ↦ ?_⟩
  induction (hA : SumMdp _ _ A) with
  | mem₁ hA => exact hD.pbl hA
  | mem₂ hA =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hA
    exact h A B hA hB
  | mdp _ _ ih₁ ih₂ => exact (show L ⊢ _ 🡒 _ from ih₁) ⨀ (show L ⊢ _ from ih₂)

instance : (𝐃𝐑∨ : Logic α) ⪯ 𝐃𝐑 {Γ} := weakerThan_of inferInstance fun A B hA hB ↦ by
  rcases Γ with _ | _
  · exact or₁ ⨀ DRfn.axiomT rfl hA
  · exact or₂ ⨀ DRfn.axiomT rfl hB

theorem eq_inter : (𝐃𝐑∨ : Logic α) = 𝐃𝐑 {𝚺} ∩ 𝐃𝐑 {𝚷} := by
  classical
  apply subset_antisymm (Set.subset_inter (weakerThan_iff.mp inferInstance)
    (weakerThan_iff.mp inferInstance))
  rintro A ⟨h₁, h₂⟩
  replace h₁ := of_D (D.of_GL ((DRfn.provability_TFAE.out 1 4).mp h₁))
  replace h₂ := of_D (D.of_GL ((DRfn.provability_TFAE.out 1 4).mp h₂))
  have hD {Γ Γ' : Polarity} (h : Γ ≠ Γ') : 𝐃𝐑∨ ⊢ (A.polarizedRfl {Γ} Γ').conj := by
    refine FConj_iff_forall_provable.mpr fun B hB ↦ of_D ?_
    have := DRfn.provable_of_mem_polarizedRfl (P := ∅) (Γ := Γ') (B := B) (A := A) <| by
      simpa [polarizedRfl, h.symm] using hB
    simpa using this
  have h₃ : 𝐃𝐑∨ ⊢ ∼(A.polarizedRfl {𝚺} 𝚺).conj 🡒 (A.polarizedRfl {𝚷} 𝚷).conj := by
    refine right_Fconj_intro _ _ fun C hC ↦ ?_
    suffices 𝐃𝐑∨ ⊢ ∼C 🡒 (A.polarizedRfl {𝚺} 𝚺).conj by cl_prover [this]
    refine right_Fconj_intro _ _ fun B hB ↦ ?_
    obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨Δ', hΔ', rfl⟩ := Finset.mem_image.mp hC
    have h {Γ : Polarity} {Δ : FormulaFinset α}
        (hΔ : Δ ∈ (A.subfmls.prebox.box ∪ if Γ ∈ ({Γ} : Set Polarity) then A.polarizedAtoms Γ
          else ∅).powerset) : Δ.disj.Polarized Γ := Polarized.disj fun B hB ↦ by
      rcases Finset.mem_union.mp (Finset.mem_powerset.mp hΔ hB) with hB | hB
      · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hB
        simp
      · exact polarized_of_mem_polarizedAtoms (by simpa using hB)
    have := axiomT (h hΔ) (h hΔ')
    cl_prover [this]
  have h₄ := hD (Γ := 𝚺) (Γ' := 𝚷) (by rintro ⟨⟩)
  have h₅ := hD (Γ := 𝚷) (Γ' := 𝚺) (by rintro ⟨⟩)
  have : 𝐃𝐑∨ ⊢ A := by cl_prover [h₁, h₂, h₃, h₄, h₅]
  exact this

theorem strictlyWeakerThan_DRfn [Nonempty α] : (𝐃𝐑∨ : Logic α) ⪱ 𝐃𝐑 {Γ} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have := DRfn.weakerThan_iff_subset.mp (h.trans (inferInstance : (𝐃𝐑∨ : Logic α) ⪯ 𝐃𝐑 {Γ.alt}))
  rcases Γ with _ | _ <;> simp at this

theorem D_strictlyWeakerThan [Nontrivial α] : (𝐃 : Logic α) ⪱ 𝐃𝐑∨ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine .of_unprovable_provable (φ := (□#a 🡒 #a) ⋎ (□(∼#b) 🡒 ∼#b)) (fun h ↦ ?_)
    (axiomT (by simp) (by simp))
  have h₁ := D.sound_freeTail h (pointModel (· = a)) fun i c ↦ (i ≠ ⊤ ↔ c = a)
  rcases forces_or.mp h₁ with h | h
  · refine absurd ((h ?_ : _ ↔ _).mpr rfl) (by simp)
    rintro (x | i) R
    exacts [rfl, iff_of_true (ne_top_of_lt R) rfl]
  · refine h ?_ (iff_of_false (by simp) hab.symm)
    rintro (x | i) R
    exacts [hab.symm, fun h ↦ hab.symm ((h : _ ↔ _).mp (ne_top_of_lt R))]

end Logic.DRfnOr

/-! ### Reflection for disjunctions -/

/-- A classical logic closed under modus ponens contains `𝐒` if it contains `𝐃` and reflection for
the disjunctions of a formula polarized for `𝚺` and one polarized for `𝚷`. -/
theorem Logic.S_weakerThan_of {L : Logic α} [Entailment.Cl L] (hD : 𝐃 ⪯ L)
    (h : ∀ A B : Formula α, A.Polarized 𝚺 → B.Polarized 𝚷 → L ⊢ □(A ⋎ B) 🡒 A ⋎ B) : 𝐒 ⪯ L := by
  classical
  refine ⟨fun A hA ↦ ?_⟩
  have hGL {B : Formula α} (h : 𝐆𝐋 ⊢ B) : L ⊢ B := hD.pbl (D.of_GL h)
  set X := A.polarizedAtoms 𝚺 ∪ A.polarizedAtoms 𝚷
  have h₁ : 𝐆𝐋 ⊢ (A.rflDisj X).conj 🡒 A := by
    apply GL.iff_root_forces.mpr
    intro κ _ M _ h₁
    obtain ⟨x, Rx, hb, hx⟩ := RootedModel.exists_rel_of_forces_rflDisj h₁
    have h₂ {B : Formula α} (hB : B ∈ A.subfmls) : M.root ⊩ B ↔ x ⊩ B := by
      have := RootedModel.forces_root_withRoot_iff_of_forall_box (M := M) (N := M.toModel)
        (x := x) (v := M M.root) (A := A) (fun a ha ↦
          ⟨fun h ↦ hx (#a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)) h,
          fun h ↦ by_contra fun h' ↦
            hx (∼#a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)) h' h⟩) hb hB
      rwa [RootedModel.withRoot.eq_self] at this
    refine GL.iff_root_forces.mp (S.iff_provable_GL.mp hA) M <| forces_conj.mpr fun B hB ↦ ?_
    obtain ⟨B, hB', rfl⟩ := Finset.mem_image.mp hB
    exact fun h ↦ (h₂ <| subfmls_trans (FormulaFinset.mem_prebox.mp hB') mem_subfmls_box).mpr
      (h x Rx)
  refine hGL h₁ ⨀ FConj_iff_forall_provable.mpr fun B hB ↦ ?_
  obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp hB
  set Δ₁ := Δ.filter (·.Polarized 𝚺)
  set Δ₂ := Δ.filter (·.Polarized 𝚷)
  have h₂ : L ⊢ □(Δ₁.disj ⋎ Δ₂.disj) 🡒 Δ₁.disj ⋎ Δ₂.disj :=
    h _ _ (Polarized.disj fun B hB ↦ (Finset.mem_filter.mp hB).2)
      (Polarized.disj fun B hB ↦ (Finset.mem_filter.mp hB).2)
  have h₃ : 𝐆𝐋 ⊢ Δ.disj 🡒 Δ₁.disj ⋎ Δ₂.disj := left_Fdisj_intro _ fun B hB ↦ by
    have : B.Polarized 𝚺 ∨ B.Polarized 𝚷 := by
      rcases Finset.mem_union.mp (Finset.mem_powerset.mp hΔ hB) with hB | hB
      · obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hB
        simp
      · exact (Finset.mem_union.mp hB).imp polarized_of_mem_polarizedAtoms
          polarized_of_mem_polarizedAtoms
    rcases this with h | h
    · exact C_trans (right_Fdisj_intro _ (Finset.mem_filter.mpr ⟨hB, h⟩)) or₁
    · exact C_trans (right_Fdisj_intro _ (Finset.mem_filter.mpr ⟨hB, h⟩)) or₂
  have h₄ : 𝐆𝐋 ⊢ Δ₁.disj ⋎ Δ₂.disj 🡒 Δ.disj :=
    left_A_intro (CFDisjFDisj_of_subset (Finset.filter_subset _ _))
      (CFDisjFDisj_of_subset (Finset.filter_subset _ _))
  have h₅ := hGL h₄
  have h₆ := hGL (normalOf.box_mono h₃)
  cl_prover [h₂, h₅, h₆]

/-- `𝐒` is `𝐃` with reflection for the disjunctions of a formula polarized for `𝚺` and one
polarized for `𝚷`. -/
theorem Logic.S_eq_sumMdp : (𝐒 : Logic α) = Logic.sumMdp 𝐃
    {C | ∃ A B : Formula α, A.Polarized 𝚺 ∧ B.Polarized 𝚷 ∧ C = □(A ⋎ B) 🡒 A ⋎ B} := by
  apply Logic.weakerThan_antisymm
  · exact Logic.S_weakerThan_of ⟨fun _ ↦ sumMdp.mem₁⟩ fun A B hA hB ↦
      sumMdp.mem₂ ⟨A, B, hA, hB, rfl⟩
  · refine ⟨fun A hA ↦ ?_⟩
    induction (hA : SumMdp _ _ A) with
    | mem₁ hA => exact (inferInstance : (𝐃 : Logic α) ⪯ 𝐒).pbl hA
    | mem₂ hA =>
      obtain ⟨A, B, -, -, rfl⟩ := hA
      exact S.axiomT
    | mdp _ _ ih₁ ih₂ => exact (show 𝐒 ⊢ _ 🡒 _ from ih₁) ⨀ (show 𝐒 ⊢ _ from ih₂)

end FFL.ProvabilityLogic

end
