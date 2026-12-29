module

public import AlphaCentauri.ProvabilityLogic.DRfn.Order
public import AlphaCentauri.ProvabilityLogic.Classification.Sigma1.Realization

/-!
# Realizations in classes closed under conjunction and disjunction

Realizations which agree with a Solovay construction above the root, and at the root with given
sentences.
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic ProvabilityAbstraction Formula
open Kripke Kripke.Model Kripke.Model.World
open Bootstrapping.SolovaySentences

/-! ### Classes of sentences -/

/-- `C` contains the `𝚺ᴬ₁` and the `𝚷ᴬ₁` sentences, and is closed under conjunction and
disjunction. -/
class IsLatticeClass (C : ArithmeticSentence → Prop) : Prop where
  of_hierarchy_one : ∀ {Γ : Polarity} {σ}, ℬ[<, ℒₒᵣ].Hierarchy Γ 1 σ → C σ
  and : ∀ {σ π}, C σ → C π → C (σ ⋏ π)
  or : ∀ {σ π}, C σ → C π → C (σ ⋎ π)

/-- `C` for `𝚺`, and the class of the sentences with negation in `C` for `𝚷`. -/
def polarClass (C : ArithmeticSentence → Prop) : Polarity → ArithmeticSentence → Prop
  | 𝚺, σ => C σ
  | 𝚷, σ => C (∼σ)

@[simp] lemma polarClass_sigma {C : ArithmeticSentence → Prop} : polarClass C 𝚺 = C := rfl

@[simp] lemma polarClass_pi_iff {C : ArithmeticSentence → Prop} {σ : ArithmeticSentence} :
    polarClass C 𝚷 σ ↔ C (∼σ) := Iff.rfl

namespace IsLatticeClass

instance {Γ : Polarity} {n : ℕ} : IsLatticeClass (ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 2)) where
  of_hierarchy_one h := h.strict_mono _ (by omega)
  and h₁ h₂ := by simp [h₁, h₂]
  or h₁ h₂ := by simp [h₁, h₂]

instance : IsLatticeClass fun _ ↦ True where
  of_hierarchy_one _ := trivial
  and _ _ := trivial
  or _ _ := trivial

variable {C : ArithmeticSentence → Prop} [IsLatticeClass C]

lemma verum : C ⊤ := of_hierarchy_one (Γ := 𝚺) (by simp)

lemma falsum : C ⊥ := of_hierarchy_one (Γ := 𝚺) (by simp)

lemma fconj' {ι : Type*} {s : Finset ι} {σ : ι → ArithmeticSentence} (h : ∀ i ∈ s, C (σ i)) :
    C (⩕ i ∈ s, σ i) := by
  have : ∀ l : List ArithmeticSentence, (∀ σ ∈ l, C σ) → C (⋀l) := by
    intro l
    induction l using List.induction_with_singleton with
    | hnil => exact fun _ ↦ verum
    | hsingle => simp
    | hcons σ l hl ih =>
      intro h
      rw [List.conj₂_cons_nonempty hl]
      exact and (h _ (by simp)) (ih fun π hπ ↦ h _ (by simp [hπ]))
  exact this _ <| by simpa using h

lemma fdisj' {ι : Type*} {s : Finset ι} {σ : ι → ArithmeticSentence} (h : ∀ i ∈ s, C (σ i)) :
    C (⩖ i ∈ s, σ i) := by
  have : ∀ l : List ArithmeticSentence, (∀ σ ∈ l, C σ) → C (⋁l) := by
    intro l
    induction l using List.induction_with_singleton with
    | hnil => exact fun _ ↦ falsum
    | hsingle => simp
    | hcons σ l hl ih =>
      intro h
      rw [List.disj₂_cons_nonempty hl]
      exact or (h _ (by simp)) (ih fun π hπ ↦ h _ (by simp [hπ]))
  exact this _ <| by simpa using h

instance {Γ : Polarity} : IsLatticeClass (polarClass C Γ) := by
  rcases Γ with _ | _
  · assumption
  · exact ⟨fun h ↦ of_hierarchy_one (C := C) (Γ := Polarity.alt _) (by simpa using h),
      fun h₁ h₂ ↦ by simpa using or (C := C) h₁ h₂, fun h₁ h₂ ↦ by simpa using and (C := C) h₁ h₂⟩

end IsLatticeClass

/-! ### Realizations with given sentences at the root -/

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {C : ArithmeticSentence → Prop}
  [IsLatticeClass C] {κ α : Type*} [Nonempty κ] {M : RootedModel κ α} [Fintype M.World] [M.IsGL]

/-- Solovay sentences belong to every class containing the `𝚺ᴬ₁` and the `𝚷ᴬ₁` sentences and closed
under conjunction, up to equivalence in `𝗜𝚺₁`. -/
lemma exists_mem_provable_solovay_iff (x : M.World) : ∃ σ, C σ ∧ 𝗜𝚺₁ ⊢ T.solovay M x 🡘 σ := by
  classical
  exact ⟨_, IsLatticeClass.and (IsLatticeClass.of_hierarchy_one (θ_sigma1 T M x))
    (IsLatticeClass.fconj' fun _ _ ↦ IsLatticeClass.of_hierarchy_one (Γ := 𝚷) (by simp)),
    solovay_diag T M x⟩

/-- `f` interprets the atoms as `M` does at the points above the root, and as `θ` does at the
root. -/
structure Kripke.RootedModel.IsRealizedBy (M : RootedModel κ α) [Fintype M.World] [M.IsGL]
    (T : ArithmeticTheory) [T.Presentation 𝚺 1] (θ : α → ArithmeticSentence)
    (f : Realization α ℒₒᵣ) : Prop where
  pos : ∀ {x a}, x ≠ M.root → x ⊩ #a → 𝗜𝚺₁ ⊢ T.solovay M x 🡒 f.val a
  neg : ∀ {x a}, x ≠ M.root → x ⊮ #a → 𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼f.val a
  root : ∀ a, 𝗜𝚺₁ ⊢ T.solovay M M.root 🡒 (f.val a 🡘 θ a)

variable {θ : α → ArithmeticSentence}

lemma exists_realizationOn_isRealizedBy (hθ : ∀ a, C (θ a)) :
    ∃ f : RealizationOn α C, M.IsRealizedBy T θ f.toRealization := by
  classical
  choose S hS hS' using exists_mem_provable_solovay_iff (T := T) (M := M) (C := C)
  let σ (a : α) := ⩖ x ∈ {x : M.World | x ≠ M.root ∧ x ⊩ #a}, S x
  have hσ {x : M.World} {a : α} (h : x = M.root ∨ x ⊮ #a) : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼σ a :=
    CN_of_CN_right <| left_Fdisj'_intro _ _ fun y hy ↦ by
      have hxy : x ≠ y := by
        rintro rfl
        simp at hy
        tauto
      have h₁ := provable_solovay_imp_not_solovay T hxy
      have h₂ := hS' y
      cl_prover [h₁, h₂]
  refine ⟨⟨⟨fun a ↦ σ a ⋎ (S M.root ⋏ θ a)⟩, fun a ↦ IsLatticeClass.or
    (IsLatticeClass.fdisj' fun x _ ↦ hS x) (IsLatticeClass.and (hS _) (hθ a))⟩, ?_, ?_, ?_⟩
  · intro x a hx hxa
    have h₁ : 𝗜𝚺₁ ⊢ S x 🡒 σ a := right_Fdisj'_intro _ _ <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxa⟩
    have h₂ := hS' x
    dsimp only
    cl_prover [h₁, h₂]
  · intro x a hx hxa
    have h₁ := hσ (.inr hxa)
    have h₂ := provable_solovay_imp_not_solovay T hx
    have h₃ := hS' M.root
    dsimp only
    cl_prover [h₁, h₂, h₃]
  · intro a
    have h₁ := hσ (x := M.root) (a := a) (.inl rfl)
    have h₂ := hS' M.root
    dsimp only
    cl_prover [h₁, h₂]

namespace Kripke.RootedModel.IsRealizedBy

variable [𝗜𝚺₁ ⪯ T] {f : Realization α ℒₒᵣ} (hf : M.IsRealizedBy T θ f) {A B : Formula α}

include hf

lemma provable_of_ne_root {x : M.World} (hx : x ≠ M.root) :
    (x ⊩ A → 𝗜𝚺₁ ⊢ T.solovay M x 🡒 f T A) ∧ (x ⊮ A → 𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼f T A) := by
  classical
  induction A generalizing x with
  | atom a => exact ⟨hf.pos hx, hf.neg hx⟩
  | falsum => simp [standardInterpret, interpret]
  | imp A B ihA ihB => exact interpret_imp_of (ihA hx) (ihB hx)
  | box A ih =>
    have hy {y : M.World} (Rxy : x ≺ y) : y ≠ M.root := by
      rintro rfl
      exact not_rel_root Rxy
    constructor
    · intro h
      exact C_trans (provable_solovay_imp_box_disjunction T hx.symm) <|
        T.standardProvability.mono' <| left_Fdisj'_intro _ _ fun y Rxy ↦ by
          replace Rxy : x ≺ y := by simpa using Rxy
          exact (ih (hy Rxy)).1 (h y Rxy)
    · intro h
      obtain ⟨y, Rxy, hyA⟩ := not_forces_box.mp h
      exact C_trans (provable_solovay_imp_consistent T Rxy) <| contra <|
        T.standardProvability.mono' <| CN_of_CN_right <| (ih (hy Rxy)).2 hyA

variable [DecidableEq α] {w : Polarity → α → Prop} {η : ArithmeticSentence}
  {ζ : Polarity → ArithmeticSentence}

/-- If `ζ Γ` decides the sentences at the root as the valuation `w Γ` does, and `η` implies the
provability of `ζ 𝚺 ⋎ ζ 𝚷`, then the root sentence together with `η` interprets the subformulas
of `A` as the root of `M` does. -/
lemma provable_root (hr : ∀ Γ, M.Reflects (w Γ) A) (hη : 𝗜𝚺₁ ⊢ η 🡒 T.standardProvability η)
    (hζ : 𝗜𝚺₁ ⊢ η 🡒 T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷))
    (hw : ∀ Γ a, (w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 θ a) ∧ (¬w Γ a → 𝗜𝚺₁ ⊢ ζ Γ 🡒 ∼θ a))
    (hB : B ∈ A.subfmls) {v : α → Prop} {ξ : ArithmeticSentence}
    (hv : ∀ a, (v a → 𝗜𝚺₁ ⊢ ξ 🡒 θ a) ∧ (¬v a → 𝗜𝚺₁ ⊢ ξ 🡒 ∼θ a)) :
    ((M.withRoot v).root ⊩ B → 𝗜𝚺₁ ⊢ T.solovay M M.root ⋏ η ⋏ ξ 🡒 f T B) ∧
      ((M.withRoot v).root ⊮ B → 𝗜𝚺₁ ⊢ T.solovay M M.root ⋏ η ⋏ ξ 🡒 ∼f T B) := by
  classical
  induction B generalizing v ξ with
  | atom a =>
    have h₁ := hf.root a
    rw [withRoot.root_eq] at *
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h₂ := (hv a).1 (withRoot.forces_root_atom.mp h)
      dsimp only [standardInterpret, interpret]
      cl_prover [h₁, h₂]
    · have h₂ := (hv a).2 (withRoot.forces_root_atom.not.mp h)
      dsimp only [standardInterpret, interpret]
      cl_prover [h₁, h₂]
  | falsum => simp [standardInterpret, interpret]
  | imp B C ihB ihC =>
    exact interpret_imp_of (ihB (subfmls_trans hB (by grind)) hv)
      (ihC (subfmls_trans hB (by grind)) hv)
  | box B ih =>
    rw [withRoot.forces_root_box_iff]
    constructor
    · intro h
      have h₁ (x : M.World) : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 η 🡒 ζ 𝚺 ⋎ ζ 𝚷 🡒 f T B := by
        by_cases hx : x = M.root
        · have h₂ := (ih (subfmls_trans hB (by grind)) (hw 𝚺)).1 (hr 𝚺 B hB h)
          have h₃ := (ih (subfmls_trans hB (by grind)) (hw 𝚷)).1 (hr 𝚷 B hB h)
          subst hx
          cl_prover [h₂, h₃]
        · have h₂ := (hf.provable_of_ne_root hx).1 (h x (M.root_rel x hx))
          cl_prover [h₂]
      have h₂ : 𝗜𝚺₁ ⊢ η 🡒 ζ 𝚺 ⋎ ζ 𝚷 🡒 f T B :=
        left_Udisj_intro _ h₁ ⨀ provable_disjunction_solovay T M
      have h₃ : 𝗜𝚺₁ ⊢ T.standardProvability η 🡒 T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷 🡒 f T B) :=
        T.standardProvability.mono' h₂
      have h₄ : 𝗜𝚺₁ ⊢ T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷 🡒 f T B) 🡒
          T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷) 🡒 T.standardProvability (f T B) :=
        T.standardProvability.D2
      change 𝗜𝚺₁ ⊢ _ 🡒 T.standardProvability (f T B)
      generalize T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷 🡒 f T B) = φ₁, T.standardProvability η = φ₂,
        T.standardProvability (ζ 𝚺 ⋎ ζ 𝚷) = φ₃, T.standardProvability (f T B) = φ₄
        at hη hζ h₃ h₄ ⊢
      cl_prover [hη, hζ, h₃, h₄]
    · intro h
      obtain ⟨x, Rx, hx⟩ := not_forces_box.mp h
      have h₁ := provable_solovay_imp_consistent T Rx
      have h₂ := contra <| T.standardProvability.mono' <| CN_of_CN_right <|
        (hf.provable_of_ne_root (by rintro rfl; exact not_rel_root Rx)).2 hx
      change 𝗜𝚺₁ ⊢ _ 🡒 ∼T.standardProvability (f T B)
      simp only [Provability.dia] at h₁
      cl_prover [h₁, h₂]

end Kripke.RootedModel.IsRealizedBy

/-- If the provability of `⊥` is not iterated `M.height` times, then the root sentence holds. -/
lemma provable_solovay_root [𝗜𝚺₁ ⪯ T] :
    𝗜𝚺₁ ⊢ ∼T.standardProvability^[M.height] ⊥ 🡒 T.solovay M M.root := by
  classical
  have h (x : M.World) : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 ∼T.standardProvability^[M.height] ⊥ 🡒
      T.solovay M M.root := by
    by_cases hx : x = M.root
    · subst hx
      exact implyK
    · have : 𝗜𝚺₁ ⊢ T.solovay M x 🡒 T.standardProvability^[M.height] ⊥ := by
        simpa using mainlemma T (Ne.symm hx) (A := □^[M.height] ⊥) <|
          forces_boxItr_bot_iff.mpr <| RootedModel.rank_lt_height <| M.root_rel x hx
      cl_prover [this]
  exact left_Udisj_intro _ h ⨀ provable_disjunction_solovay T M

end FFL.ProvabilityLogic

end
