module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Numerals
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.HA.FixedPoint
public import AlphaCentauri.FirstOrder.Incompleteness.ProvabilityAbstraction.Intuitionistic.Preservativity
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# `𝚺ᴬ₁`-preservativity of intuitionistic arithmetical theories

`𝚺ᴬ₁`-preservativity as a formula of arithmetic, its agreement with the relation between sentences
it stands for, and its basic principles.

- [Iem01A]
- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder

open FFL.Entailment ProvabilityAbstraction
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Arithmetic

open Bootstrapping

/-- In `𝗛𝗔`, every `𝚺ᴬ₁` sentence is equivalent to an instance of the truth predicate for `𝚺ᴬ₁`
sentences at a numeral. -/
lemma HeytingArithmetic.exists_provable_partialTrue_iff {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ (partialTrue 𝚺 0).valⁱ/[n] 🡘 ρⁱ := by
  obtain ⟨n, h⟩ : ∃ n : ℕ, 𝗣𝗔 ⊢ (partialTrue 𝚺 0).val/[n] 🡘 ρ := by
    use ⌜hρ.prenex.val⌝
    rw [Sentence.coe_quote]
    exact Peano.provable_partialTrue_iff_of_hierarchy hρ
  use n
  rw [Rewriting.subst, ← Semiformula.toIntuitionistic_rew]
  exact E_intro (provable_imp_of_peano (k := 0) hρ (K_left h))
    (provable_imp_of_peano (k := 0) ((partialTrue 𝚺 0).sigma_prop.rew _) (K_right h))

end Arithmetic

namespace Theoryᵢ

open Arithmetic Bootstrapping

/-- The `𝚺ᴬ₁`-preservativity of `T`: for every `x`, if `T` proves that the truth of the `𝚺ᴬ₁`
sentence with the code `x` implies `σ`, then it proves that it implies `τ`. Instead of all
`𝚺ᴬ₁` sentences, it considers the instances of `partialTrue 𝚺 0` at numerals, to which they are
equivalent in `𝗛𝗔`.

- [Iem01A]
- [Vis02]
-/
noncomputable def sigma1Preservativity (T : ArithmeticTheoryᵢ) [T.Presentation 𝚺 1] :
    Preservativityᵢ T.standardProvability where
  rhd σ τ := ∀¹ (T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ σ) 🡒
    T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ τ))

variable {T : ArithmeticTheoryᵢ} [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T] {σ τ : Sentenceᵢ ℒₒᵣ}

omit [T.Presentation 𝚺 1] [𝗛𝗔 ⪯ T] in
private lemma imp_bShift_subst {φ : Semisentenceᵢ ℒₒᵣ 1} (t : ClosedSemiterm ℒₒᵣ 0) :
    (φ 🡒 Rew.bShift ▹ σ)/[t] = φ/[t] 🡒 σ := by
  simp [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_bShift_eq_id]

private lemma models_all_imp_iff {φ ψ : Semisentenceᵢ ℒₒᵣ 1} :
    ℕ↓[ℒₒᵣ] ⊧ (∀¹ (T.standardProvabilityAt φ 🡒 T.standardProvabilityAt ψ))ᶜ ↔
      ∀ n : ℕ, T ⊢ φ/[n] → T ⊢ ψ/[n] := by
  have e (n : ℕ) : (fun _ : Fin 1 ↦ (n : ClosedSemiterm ℒₒᵣ 0)) = ![↑n] :=
    Matrix.constant_eq_singleton
  simp [models_iff, e]

/-- The formula `T.sigma1Preservativity σ τ` is true if and only if every `𝚺ᴬ₁` sentence which
implies `σ` in `T` implies `τ` in `T`. The class is that of `Hierarchy`, which contains the
sentences with bounded quantifiers.

- [Iem01A]
- [Vis02]
-/
@[grind =]
theorem models_sigma1Preservativity_iff :
    ℕ↓[ℒₒᵣ] ⊧ (T.sigma1Preservativity σ τ)ᶜ ↔
      ∀ ρ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ → T ⊢ ρⁱ 🡒 σ → T ⊢ ρⁱ 🡒 τ := by
  apply models_all_imp_iff.trans
  simp only [imp_bShift_subst]
  constructor
  · intro h ρ hρ hσ
    obtain ⟨n, hn⟩ := HeytingArithmetic.exists_provable_partialTrue_iff hρ
    replace hn : T ⊢ (partialTrue 𝚺 0).valⁱ/[n] 🡘 ρⁱ := WeakerThan.pbl hn
    exact C_trans (K_right hn) <| h n <| C_trans (K_left hn) hσ
  · intro h n
    replace h := h ((partialTrue 𝚺 0).val/[n]) ((partialTrue 𝚺 0).sigma_prop.rew _)
    rwa [Rewriting.subst, Semiformula.toIntuitionistic_rew] at h

/-- `𝗛𝗔` proves for every `𝚺ᴬ₁` sentence `ρ` that, if `σ` preserves `τ` and `T` proves
`ρⁱ 🡒 σ`, then `T` proves `ρⁱ 🡒 τ`. -/
@[grind .]
theorem provable_sigma1Preservativity_imp {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) :
    𝗛𝗔 ⊢ T.sigma1Preservativity σ τ 🡒 T.standardProvability (ρⁱ 🡒 σ) 🡒
      T.standardProvability (ρⁱ 🡒 τ) := by
  obtain ⟨n, hn⟩ := HeytingArithmetic.exists_provable_partialTrue_iff hρ
  generalize (n : ClosedSemiterm ℒₒᵣ 0) = t at hn
  replace hn : T ⊢ (partialTrue 𝚺 0).valⁱ/[t] 🡘 ρⁱ := WeakerThan.pbl hn
  have h₁ (π : Sentenceᵢ ℒₒᵣ) :
      𝗛𝗔 ⊢ T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ π) ⇜ ![t] 🡘
        T.standardProvability (ρⁱ 🡒 π) := by
    apply E_trans (T.provable_standardProvabilityAt_subst_closed _ _)
    rw [imp_bShift_subst]
    exact Provabilityᵢ.ext <| ECC_of_E_of_E hn E_id
  have h₂ := provable_all_imply (T := 𝗛𝗔)
    (T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ σ) 🡒
      T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ τ)) t
  rw [Rewriting.subst, LogicalConnective.HomClass.map_imply] at h₂
  exact C_trans h₂ <| K_left <| ECC_of_E_of_E (h₁ σ) (h₁ τ)

section

variable {L : Language} {U : Theoryᵢ L} {φ ψ χ θ : Semisentenceᵢ L 1}

private lemma provable_all_imp_trans : U ⊢ ∀¹ ((φ 🡒 ψ) ⋏ (ψ 🡒 χ) 🡒 φ 🡒 χ) := by
  apply provable_allClosure_iff (n := 1).mpr
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and]
  generalize Rew.subst _ ▹ Rewriting.emb φ = a, Rew.subst _ ▹ Rewriting.emb ψ = b,
    Rew.subst _ ▹ Rewriting.emb χ = c
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  have h : 0 + ⦃(a 🡒 b) ⋏ (b 🡒 c)⦄ + ⦃a⦄ ⊢ᴵ[U] some ((a 🡒 b) ⋏ (b 🡒 c)) := .of_mem (by simp)
  exact h.and_right.mp <| h.and_left.mp <| .assumption _ _

private lemma provable_all_imp_and (h : U ⊢ ∀¹ (ψ ⋏ χ 🡒 θ)) :
    U ⊢ ∀¹ ((φ 🡒 ψ) ⋏ (φ 🡒 χ) 🡒 φ 🡒 θ) := by
  replace h := provable_allClosure_iff (n := 1).mp h
  apply provable_allClosure_iff (n := 1).mpr
  simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and] at h ⊢
  generalize Rew.subst _ ▹ Rewriting.emb φ = a, Rew.subst _ ▹ Rewriting.emb ψ = b,
    Rew.subst _ ▹ Rewriting.emb χ = c, Rew.subst _ ▹ Rewriting.emb θ = d at h ⊢
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  have h' : 0 + ⦃(a 🡒 b) ⋏ (a 🡒 c)⦄ + ⦃a⦄ ⊢ᴵ[U] some ((a 🡒 b) ⋏ (a 🡒 c)) := .of_mem (by simp)
  exact (h.of_empty _).mp <|
    (h'.and_left.mp <| .assumption _ _).and_intro (h'.and_right.mp <| .assumption _ _)

private lemma provable_imp_all_imp (σ τ : Sentenceᵢ L) :
    U ⊢ (σ 🡒 τ) 🡒 ∀¹ ((φ 🡒 Rew.bShift ▹ σ) 🡒 φ 🡒 Rew.bShift ▹ τ) := by
  have e (π : Sentenceᵢ L) : Rewriting.free (Rewriting.emb (ξ := ℕ) (Rew.bShift ▹ π)) =
      (Rewriting.emb π : Propositionᵢ L) := by
    simp only [Rewriting.free, Rewriting.emb, ← TransitiveRewriting.comp_app]
    congr 2
    ext x
    · exact x.elim0
    · exact x.elim
  apply provable_imply_of_derivable
  rw [Rewriting.app_all]
  apply Derivable.all_intro
  suffices ∀ a b c : Propositionᵢ L, ⦃b 🡒 c⦄ ⊢ᴵ[U] some ((a 🡒 b) 🡒 a 🡒 c) by
    simpa [e] using this _ _ _
  intro a b c
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  exact (Derivable.of_mem (φ := b 🡒 c) (by simp)).mp <|
    (Derivable.of_mem (φ := a 🡒 b) (by simp)).mp <| .assumption _ _

private lemma provable_allClosure_and_imp_of_iff_and {n : ℕ} {ρ φ ψ χ θ : Semisentenceᵢ L n}
    (h : U ⊢ ∀¹* (ρ 🡒 (φ 🡘 ψ ⋏ χ))) : U ⊢ ∀¹* (ρ ⋏ (ψ 🡒 χ 🡒 θ) 🡒 φ 🡒 θ) := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_iff] at h ⊢
  generalize Rew.subst _ ▹ Rewriting.emb ρ = r, Rew.subst _ ▹ Rewriting.emb φ = a,
    Rew.subst _ ▹ Rewriting.emb ψ = b, Rew.subst _ ▹ Rewriting.emb χ = c,
    Rew.subst _ ▹ Rewriting.emb θ = d at h ⊢
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  have h₁ : 0 + ⦃r ⋏ (b 🡒 c 🡒 d)⦄ + ⦃a⦄ ⊢ᴵ[U] some (r ⋏ (b 🡒 c 🡒 d)) := .of_mem (by simp)
  have h₂ := ((h.of_empty _).mp h₁.and_left).and_left.mp (.assumption _ _)
  exact (h₁.and_right.mp h₂.and_left).mp h₂.and_right

private lemma provable_allClosure_and_imp_imp_of_iff_and {n : ℕ}
    {ρ φ ψ χ θ : Semisentenceᵢ L n} (h : U ⊢ ∀¹* (ρ 🡒 (φ 🡘 ψ ⋏ χ))) :
    U ⊢ ∀¹* (ρ ⋏ (φ 🡒 θ) 🡒 ψ 🡒 χ 🡒 θ) := by
  simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_iff] at h ⊢
  generalize Rew.subst _ ▹ Rewriting.emb ρ = r, Rew.subst _ ▹ Rewriting.emb φ = a,
    Rew.subst _ ▹ Rewriting.emb ψ = b, Rew.subst _ ▹ Rewriting.emb χ = c,
    Rew.subst _ ▹ Rewriting.emb θ = d at h ⊢
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  apply Derivable.imply_intro
  have h₁ : 0 + ⦃r ⋏ (a 🡒 d)⦄ + ⦃b⦄ + ⦃c⦄ ⊢ᴵ[U] some (r ⋏ (a 🡒 d)) := .of_mem (by simp)
  apply h₁.and_right.mp
  apply ((h.of_empty _).mp h₁.and_left).and_right.mp
  exact .and_intro (.of_mem (by simp)) (.of_mem (by simp))

private lemma provable_all_imp_all_of_provable_exs {ρ : Semisentenceᵢ L 2}
    {φ' ψ' : Semisentenceᵢ L 1} (hρ : U ⊢ ∀¹ ∃¹ ρ) (h₁ : U ⊢ ∀¹* (ρ ⋏ φ'/[#1] 🡒 φ/[#0]))
    (h₂ : U ⊢ ∀¹* (ρ ⋏ ψ/[#0] 🡒 ψ'/[#1])) : U ⊢ ∀¹ (φ 🡒 ψ) 🡒 ∀¹ (φ' 🡒 ψ') := by
  have e {n : ℕ} {ω₁ ω₂ : Rew L Empty n ℕ 0} (h : ∀ i, ω₁ #i = ω₂ #i) : ω₁ = ω₂ :=
    Rew.ext _ _ h fun x ↦ x.elim
  have e₀ : Rew.free (#1 : SyntacticSemiterm L 2) = &0 := Rew.free_bvar_last
  have e₁ : (Rew.subst ![&0, &1]).comp Rew.emb =
      Rew.free.comp (Rew.free.comp (Rew.emb (L := L))) :=
    e <| by simp [Fin.forall_fin_two, Rew.comp_app, e₀]
  have e₂ : (Rew.subst ![&0, &1]).comp (Rew.emb.comp (Rew.subst ![#1])) =
      Rew.shift.comp (Rew.free.comp (Rew.emb (L := L))) :=
    e <| by simp [Rew.comp_app]
  have e₃ : (Rew.subst ![&0, &1]).comp (Rew.emb.comp (Rew.subst ![#0])) =
      (Rew.subst ![&0]).comp (Rew.emb (L := L)) :=
    e <| by simp [Rew.comp_app]
  rw [← derivable_zero_iff, Rewriting.emb_allClosure] at h₁ h₂
  replace h₁ := h₁.subst_of_allClosure ![&0, &1]
  replace h₂ := h₂.subst_of_allClosure ![&0, &1]
  have h₃ := (Derivable.assumption (T := U) 0
    (∀¹ (Rew.emb ▹ φ 🡒 Rew.emb ▹ ψ : Semipropositionᵢ L 1))).all_elim &0
  rw [← derivable_zero_iff, Rewriting.app_all] at hρ
  replace hρ := hρ.all_free
  apply provable_imply_of_derivable
  simp only [Rewriting.app_all]
  apply Derivable.all_intro
  simp only [LogicalConnective.HomClass.map_imply]
  apply Derivable.imply_intro
  apply (hρ.of_empty _).cut
  simp only [Rewriting.free, Rewriting.app_exs]
  apply Derivable.exs_left
  simp only [Rewriting.subst, Rewriting.free, Rewriting.shift, Rewriting.emb, Rew.q_emb, Rew.q_free,
    Rew.q_shift, Rewriting.app_all, Rewriting.shifts_add, Rewriting.shifts_singleton,
    LJ.Head.shift_some, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
    ← TransitiveRewriting.comp_app, Rew.shift_comp_emb, e₁, e₂, e₃] at h₁ h₂ h₃ ⊢
  apply (h₂.of_empty _).mp
  apply Derivable.and_intro (.of_mem (by simp))
  apply (h₃.of_subset (by simp)).mp
  exact (h₁.of_empty _).mp <| .and_intro (.of_mem (by simp)) (.of_mem (by simp))

end

/-- The basic principles of `𝚺ᴬ₁`-preservativity.

- [Iem01A]
- [Vis02]
-/
instance : T.sigma1Preservativity.Basic where
  of_box_imp {σ τ} := by
    have h₁ := Provabilityᵢ.mono (𝔅 := T.standardProvability) <|
      provable_imp_all_imp (φ := (partialTrue 𝚺 0).valⁱ) σ τ
    have h₂ := K_right <| T.provable_standardProvabilityAt_zero <|
      ∀¹ (((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ σ) 🡒 (partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ τ)
    apply C_trans h₁ <| C_trans h₂ <|
      C_trans (T.provable_standardProvabilityAt_all (n := 0) _) _
    exact provable_all_imply_all <| T.provable_standardProvabilityAt_imp (n := 1) _ _
  cut := C_trans (provable_all_and_all_imply_all _ _) <|
    provable_all_imply_all provable_all_imp_trans
  conj {σ τ χ} := by
    apply C_trans (provable_all_and_all_imply_all _ _)
    apply provable_all_imply_all
    apply provable_all_imp_and
    apply T.provable_standardProvabilityAt_and_imp (n := 1)
    rw [LogicalConnective.HomClass.map_and]
    exact provable_all_imp_and <| provable_allClosure_iff (n := 1).mpr <| by
      simpa [Rewriting.subst] using .imply_intro (.assumption _ _)
  box_imp {σ τ} := by
    have h (π : Sentenceᵢ ℒₒᵣ) :
        𝗛𝗔 ⊢ T.standardProvability ((⊤ : ArithmeticSentence)ⁱ 🡒 π) 🡘 T.standardProvability π :=
      Provabilityᵢ.ext <| E_intro (mdp₁ C_id <| C_of_conseq verum) implyK
    exact C_trans (provable_sigma1Preservativity_imp (ρ := ⊤) (by simp)) <|
      K_left <| ECC_of_E_of_E (h σ) (h τ)

/-- `𝗛𝗔` proves that every sentence preserves its own provability.

- [Iem01A]
- [Vis02]
-/
instance : T.sigma1Preservativity.PreservesBox where
  preserves_box {σ} := by
    have h₁ : 𝗛𝗔 ⊢ ∀¹* ((partialTrue 𝚺 0).valⁱ ⋏
        T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ σ) 🡒
          T.standardProvabilityAt (Rew.bShift ▹ σ)) := by
      apply T.provable_sigma1_and_standardProvabilityAt_imp (partialTrue 𝚺 0).sigma_prop
      apply provable_allClosure_iff.mpr
      simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply,
        LogicalConnective.HomClass.map_and]
      apply Derivable.imply_intro
      have h := Derivable.assumption (T := T) 0
      exact (h _).and_right.mp (h _).and_left
    have h₂ : 𝗛𝗔 ⊢ ∀¹* (T.standardProvabilityAt ((partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ σ) 🡒
        (partialTrue 𝚺 0).valⁱ 🡒 Rew.bShift ▹ T.standardProvability σ) := by
      have h := provable_allClosure_imp_trans h₁ <| (provable_allClosure_and_iff (n := 1).mp <|
        T.provable_standardProvabilityAt_bShift σ).1
      simp only [provable_allClosure_iff, Rewriting.subst, LogicalConnective.HomClass.map_imply,
        LogicalConnective.HomClass.map_and] at h ⊢
      apply Derivable.imply_intro
      apply Derivable.imply_intro
      exact (h.of_empty _).mp <| .and_intro (.of_mem (by simp)) (.of_mem (by simp))
    exact T.provable_sigma1_imp_standardProvabilityAt
      (hierarchy_fefermanProvableAtᵢ (Presentation.formula T).sigma_prop _) (WeakerThan.pbl h₂)

/-- `𝗛𝗔` proves for every `𝚺ᴬ₁` sentence `ρ` that, if `σ` preserves `τ`, then `ρⁱ 🡒 σ` preserves
`ρⁱ 🡒 τ`.

- [Iem01A]
- [Vis02]
-/
@[grind .]
theorem provable_sigma1Preservativity_imp_imp {ρ : ArithmeticSentence}
    (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ) :
    𝗛𝗔 ⊢ T.sigma1Preservativity σ τ 🡒 T.sigma1Preservativity (ρⁱ 🡒 σ) (ρⁱ 🡒 τ) := by
  have hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ((partialTrue 𝚺 0).val ⋏ Rew.bShift ▹ ρ) := by
    simp [hρ, (partialTrue 𝚺 0).sigma_prop]
  have h₁ := HeytingArithmetic.provable_exs_prenexNumerals hφ
  have h₂ : T ⊢ _ :=
    WeakerThan.pbl <| HeytingArithmetic.provable_prenexNumerals_imp_partialTrue_iff hφ
  have h₃ := (prenexNumeralsDef hφ).sigma_prop
  generalize (prenexNumeralsDef hφ).val = φ at h₁ h₂ h₃
  have e₁ : (fun i : Fin 1 ↦ (#i.succ : ClosedSemiterm ℒₒᵣ 2)) = ![#1] := by
    ext i
    simp
  have e₂ (π : Sentenceᵢ ℒₒᵣ) :
      (Rew.bShift ▹ π : Semisentenceᵢ ℒₒᵣ 1)/[(#1 : ClosedSemiterm ℒₒᵣ 2)] =
        (Rew.bShift ▹ π : Semisentenceᵢ ℒₒᵣ 1)/[#0] := by
    simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
    exact congrArg (· ▹ π) <| Rew.ext _ _ (fun x ↦ x.elim0) fun x ↦ x.elim
  simp only [Rewriting.subst] at e₂
  simp only [Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_rew, e₁, e₂,
    Rewriting.subst, LogicalConnective.HomClass.map_and] at h₂
  apply provable_all_imp_all_of_provable_exs h₁
  all_goals
    apply T.provable_sigma1_and_standardProvabilityAt_subst_imp h₃
    simp only [Rewriting.subst, LogicalConnective.HomClass.map_imply, e₂]
  · exact provable_allClosure_and_imp_of_iff_and h₂
  · exact provable_allClosure_and_imp_imp_of_iff_and h₂

/-- Montagna's principle for `𝚺ᴬ₁`-preservativity.

- [Iem01A]
- [Vis02]
-/
instance : T.sigma1Preservativity.Montagna where
  montagna {σ τ χ} := by
    rw [fefermanProvability_apply]
    exact provable_sigma1Preservativity_imp_imp (hierarchy_fefermanProvabilityPredᵢ T χ)

example : 𝗛𝗔 ⊢ T.sigma1Preservativity (T.standardProvability σ 🡒 σ) σ := Preservativityᵢ.löb

example {χ : Sentenceᵢ ℒₒᵣ} : 𝗛𝗔 ⊢ T.sigma1Preservativity (T.standardProvability χ) τ 🡘
    T.standardProvability (T.standardProvability χ 🡒 τ) :=
  Preservativityᵢ.box_left_iff

end Theoryᵢ

end FFL.FirstOrder
