module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLCp.Basic

/-!
# Completeness axioms for all atoms

The logics `𝐢𝐊𝟒` and `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for all atoms `a`, their reduction to the
logics with these axioms for parameters only, Kripke soundness, and a theorem of the extension of
`𝐢𝐆𝐋` with an unprovable substitution instance.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, and `#a 🡒 □#a` for the
atoms `a`.

- [Moj22] -/
abbrev Logic.iK4Ca {α : Type*} : Logic α := normalOf ({□A 🡒 □□A | A} ∪ {atom a 🡒 □(atom a) | a})

notation "𝐢𝐊𝟒𝐂𝐚" => Logic.iK4Ca

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, `□(□A 🡒 A) 🡒 □A`, and
`#a 🡒 □#a` for the atoms `a`.

- [Moj22] -/
abbrev Logic.iGLCa {α : Type*} : Logic α :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom a 🡒 □(atom a) | a})

notation "𝐢𝐆𝐋𝐂𝐚" => Logic.iGLCa

namespace Logic

open normalOf

variable {α ν π : Type*}

/-- Only the axioms `#a 🡒 □#a` for the atoms `a` of `A` are needed to prove `A`, and those that are
provable without them can be left out of the conjunction. -/
lemma normalOf.provable_union_axiomCPa_iff [DecidableEq α] {ι : Type*} {𝔸 : Set (Formula α)}
    {A : Formula α} {Γ : Finset ι} {f : ι → α} (h4 : ∀ B, normalOf 𝔸 ⊢ □B 🡒 □□B)
    (h𝔸 : ∀ B ∈ 𝔸, ∀ s : Substitution α α, (∀ a, s a = atom a ∨ s a = ⊤) → normalOf 𝔸 ⊢ B⟦s⟧)
    (hΓ : ∀ a ∈ A.atoms, (∃ i ∈ Γ, f i = a) ∨ normalOf 𝔸 ⊢ atom a 🡒 □(atom a)) :
    normalOf (𝔸 ∪ {atom a 🡒 □(atom a) | a}) ⊢ A ↔
      normalOf 𝔸 ⊢ (⩕ i ∈ Γ, (atom (f i) 🡒 □(atom (f i))) ⋏ □(atom (f i) 🡒 □(atom (f i)))) 🡒 A := by
  constructor
  · intro h
    have h₁ : normalOf (𝔸 ∪ {atom (f i) 🡒 □(atom (f i)) | i ∈ Γ}) ⊢
        A⟦fun a ↦ if a ∈ A.atoms then atom a else ⊤⟧ := by
      apply normalOf.subst _ h
      rintro B (hB | ⟨a, rfl⟩)
      · exact of_subset Set.subset_union_left <| h𝔸 B hB _ (by grind)
      · by_cases ha : a ∈ A.atoms
        · rcases hΓ a ha with ⟨i, hi, rfl⟩ | h
          · simpa [ha] using axm (by grind)
          · simpa [ha] using of_subset Set.subset_union_left h
        · simp [ha]
    rw [(subst_congr (by grind)).trans subst_id] at h₁
    apply Context.provable_map (fun _ _ ↦ mdp₁) (fun _ ↦ C_of_conseq) _
      ((provable_union_iff h4).mp h₁)
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact left_Fconj'_intro _ hi
  · intro h
    apply of_subset Set.subset_union_left h ⨀ FConj'_iff_forall_provable.mpr _
    intro i _
    have h : normalOf (𝔸 ∪ {atom a 🡒 □(atom a) | a}) ⊢ atom (f i) 🡒 □(atom (f i)) := axm (by simp)
    exact K_intro h <| nec h

namespace iK4Ca

variable {A : Formula α} {a : α}

@[simp, grind .] lemma axiom4 : 𝐢𝐊𝟒𝐂𝐚 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomCPa : 𝐢𝐊𝟒𝐂𝐚 ⊢ atom a 🡒 □(atom a) := axm (by simp)

@[grind →]
lemma of_iK4Cp {A : Formula (ν ⊕ π)} (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) : 𝐢𝐊𝟒𝐂𝐚 ⊢ A := of_subset (by grind) h

/-- - [Moj22] -/
theorem provable_iff_iK4Cp [DecidableEq ν] [DecidableEq π] {A : Formula (ν ⊕ π)} :
    𝐢𝐊𝟒𝐂𝐚 ⊢ A ↔
      𝐢𝐊𝟒𝐂𝐩 ⊢ (⩕ p ∈ A.atoms.toLeft,
        (atom (.inl p) 🡒 □(atom (.inl p))) ⋏ □(atom (.inl p) 🡒 □(atom (.inl p)))) 🡒 A := by
  apply Iff.trans ⟨of_subset (by grind), of_subset (by grind)⟩ <|
    provable_union_axiomCPa_iff (fun _ ↦ iK4Cp.axiom4) _ _
  · rintro _ (⟨B, rfl⟩ | ⟨a, rfl⟩) s hs
    · simp
    · rcases hs (.inr a) with h | h <;> simp [h]
  · rintro (p | a) h <;> simp_all

end iK4Ca

namespace iGLCa

variable {A : Formula α} {a : α}

@[simp, grind .] lemma axiom4 : 𝐢𝐆𝐋𝐂𝐚 ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .] lemma axiomL : 𝐢𝐆𝐋𝐂𝐚 ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .] lemma axiomCPa : 𝐢𝐆𝐋𝐂𝐚 ⊢ atom a 🡒 □(atom a) := axm (by simp)

@[grind →]
lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐆𝐋𝐂𝐚 ⊢ A := of_subset Set.subset_union_left h

@[grind →]
lemma of_iK4Ca (h : 𝐢𝐊𝟒𝐂𝐚 ⊢ A) : 𝐢𝐆𝐋𝐂𝐚 ⊢ A := of_subset (by grind) h

@[grind →]
lemma of_iGLCp {A : Formula (ν ⊕ π)} (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) : 𝐢𝐆𝐋𝐂𝐚 ⊢ A := of_subset (by grind) h

/-- - [Moj22] -/
theorem provable_iff_iGL [DecidableEq α] :
    𝐢𝐆𝐋𝐂𝐚 ⊢ A ↔ 𝐢𝐆𝐋 ⊢ (⩕ a ∈ A.atoms, (atom a 🡒 □(atom a)) ⋏ □(atom a 🡒 □(atom a))) 🡒 A := by
  apply provable_union_axiomCPa_iff (f := id) (fun _ ↦ iGL.axiom4)
  · rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) s _ <;> simp
  · exact fun a ha ↦ .inl ⟨a, ha, rfl⟩

/-- - [Moj22] -/
theorem provable_iff_iGLCp [DecidableEq ν] [DecidableEq π] {A : Formula (ν ⊕ π)} :
    𝐢𝐆𝐋𝐂𝐚 ⊢ A ↔
      𝐢𝐆𝐋𝐂𝐩 ⊢ (⩕ p ∈ A.atoms.toLeft,
        (atom (.inl p) 🡒 □(atom (.inl p))) ⋏ □(atom (.inl p) 🡒 □(atom (.inl p)))) 🡒 A := by
  apply Iff.trans ⟨of_subset (by grind), of_subset (by grind)⟩ <|
    provable_union_axiomCPa_iff (fun _ ↦ iGLCp.axiom4) _ _
  · rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) s hs
    · simp
    · simp
    · rcases hs (.inr a) with h | h <;> simp [h]
  · rintro (p | a) h <;> simp_all

/-! ### Kripke soundness -/

section

open Kripke Kripke.Model Kripke.Model.World

theorem sound {κ : Type*} (K : Model κ α) [K.IsGL]
    (hK : ∀ {x y : K.World} {a : α}, x ⊏ y → K x a → K y a) (h : 𝐢𝐆𝐋𝐂𝐚 ⊢ A) : K ⊧ A := by
  apply normalOf.sound _ h
  rintro _ (hB | ⟨a, rfl⟩)
  · exact iGL.sound K <| axm hB
  · exact fun x y _ ha z Ryz ↦ hK Ryz ha

/-- Two worlds `0 ⊏ 1`; atoms hold at `1`. -/
private abbrev boxNegModel : Model (Fin 2) α where
  IRel' x y := x = y
  MRel' x y := x < y
  Val' x _ := x = 1
  iRel_refl _ := rfl
  iRel_trans := .trans
  val_persistent h ha := h ▸ ha
  mRel_of_iRel_mRel h h' := h ▸ h'

private instance : (boxNegModel (α := α)).IsFiniteGL where
  trans _ _ _ := lt_trans
  irrefl := lt_irrefl

lemma unprovable_neg_imp_box_neg : 𝐢𝐆𝐋𝐂𝐚 ⊬ ∼(atom a) 🡒 □(∼(atom a)) := by
  by_contra h
  have h₁ : (0 : Fin 2) ⊩[boxNegModel] ∼(atom a) := by
    rintro _ rfl
    exact Fin.zero_lt_one.ne
  exact sound boxNegModel (by grind) h 0 0 rfl h₁ 1 Fin.zero_lt_one 1 rfl rfl

/-- `𝐢𝐆𝐋𝐂𝐚` is not closed under substitutions for variables.

- [Moj22] -/
theorem exists_unprovable_substVar [Nonempty ν] :
    ∃ (A : Formula (ν ⊕ π)) (θ : VarSubstitution ν π), 𝐢𝐆𝐋𝐂𝐚 ⊢ A ∧ 𝐢𝐆𝐋𝐂𝐚 ⊬ A.substVar θ :=
  have p := Classical.arbitrary ν
  ⟨atom (.inl p) 🡒 □(atom (.inl p)), fun _ ↦ ∼(atom (.inl p)), axiomCPa,
    unprovable_neg_imp_box_neg⟩

end

end iGLCa

end Logic

end FFL.IntuitionisticProvabilityLogic

end
