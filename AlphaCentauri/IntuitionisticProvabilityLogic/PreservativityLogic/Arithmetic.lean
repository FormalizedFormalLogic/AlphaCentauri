module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Arithmetic
public import AlphaCentauri.IntuitionisticProvabilityLogic.PreservativityLogic.Basic

/-!
# Arithmetical soundness of the preservativity logics

The interpretation of `▷` as a preservativity operator, and the soundness of `𝐢𝐏𝐇` and `𝐢𝐏𝐇𝛔` for
`𝚺ᴬ₁`-preservativity in `𝗛𝗔`.

- [Iem01A]
- [Vis02]
- [Moj22]
-/

@[expose] public section

namespace FFL.PreservativityLogic

open Entailment FirstOrder FirstOrder.ProvabilityAbstraction
open FirstOrder.Arithmetic.HeytingArithmetic FirstOrder.ProvabilityAbstraction.Preservativityᵢ
open IntuitionisticProvabilityLogic (Realization)
open IntuitionisticProvabilityLogic.Logic (provable_sigma1Preservativity_of_mem_visserAxioms)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {α ν π : Type*}

namespace Formula

variable {L : Language} [L.ReferenceableByᵢ L] {T₀ T : Theoryᵢ L} {𝔅 : Provabilityᵢ T₀ T}

/-- The interpretation of a formula under a realization, with `▷` read as `𝔓`. -/
@[simp, grind]
def interpret (f : Realization α L) (𝔓 : Preservativityᵢ 𝔅) : Formula α → Sentenceᵢ L
  | .atom a => f.val a
  | ⊥       => ⊥
  | A ⋏ B   => A.interpret f 𝔓 ⋏ B.interpret f 𝔓
  | A ⋎ B   => A.interpret f 𝔓 ⋎ B.interpret f 𝔓
  | A 🡒 B   => A.interpret f 𝔓 🡒 B.interpret f 𝔓
  | A ▷ B   => 𝔓 (A.interpret f 𝔓) (B.interpret f 𝔓)

variable {f : Realization α L} {𝔓 : Preservativityᵢ 𝔅} {A : Formula α}

@[simp, grind =]
lemma interpret_neg : (∼A).interpret f 𝔓 = ∼A.interpret f 𝔓 := rfl

@[simp, grind =]
lemma interpret_top : (⊤ : Formula α).interpret f 𝔓 = ⊤ := rfl

@[simp, grind =]
lemma interpret_box : (□A).interpret f 𝔓 = 𝔓 ⊤ (A.interpret f 𝔓) := rfl

/-- The two interpretations of a modal formula, with `□` read as `𝔅` and as preservation by `⊤`, are
equivalent.

- [Moj22] -/
@[simp, grind .]
theorem provable_interpret_toPreservativity_iff [T₀ ⪯ T] [𝔅.HBL1] [𝔅.HBL2] [𝔓.Basic]
    {A : IntuitionisticProvabilityLogic.Formula α} :
    T₀ ⊢ A.toPreservativity.interpret f 𝔓 🡘 A.interpret f 𝔅 := by
  induction A with
  | atom | falsum => exact E_id
  | and A B ihA ihB => exact EKK_of_E_of_E ihA ihB
  | or A B ihA ihB => exact EAA_of_E_of_E ihA ihB
  | imp A B ihA ihB => exact ECC_of_E_of_E ihA ihB
  | box A ih => exact E_trans top_left_iff <| 𝔅.ext <| WeakerThan.pbl ih

lemma isSigma1_interpret_box {f : Realization α ℒₒᵣ} :
    IsSigma1 ((□A).interpret f 𝗛𝗔.sigma1Preservativity) :=
  .of_provable_iff top_left_iff <| isSigma1_standardProvability _ _

end Formula

open Formula

namespace Logic

section

variable {f : Realization α ℒₒᵣ} {𝔸 Δ : Set (Formula α)} {A B : Formula α}

/-- If `f` sends the formulas in `𝔸` to theorems of `𝗛𝗔` and the formulas in `Δ` to `𝚺ᴬ₁` sentences,
then the preservativity logic for `𝔸` and `Δ` is sound for `𝚺ᴬ₁`-preservativity in `𝗛𝗔` under `f`.

- [Moj22] -/
theorem preservativityOf.arithmetical_soundness
    (h𝔸 : ∀ B ∈ 𝔸, 𝗛𝗔 ⊢ B.interpret f 𝗛𝗔.sigma1Preservativity)
    (hΔ : ∀ C ∈ Δ, IsSigma1 (C.interpret f 𝗛𝗔.sigma1Preservativity))
    (h : preservativityOf 𝔸 Δ ⊢ A) : 𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.sigma1Preservativity := by
  induction h with
  | axm hA => exact h𝔸 _ hA
  | mdp _ _ ih₁ ih₂ => exact ih₁ ⨀ ih₂
  | rhd_of_imp _ ih => exact of_provable_imp ih
  | verum => exact Entailment.verum
  | implyK => exact Entailment.implyK
  | implyS => exact Entailment.implyS
  | andElimL => exact and₁
  | andElimR => exact and₂
  | andIntro => exact and₃
  | orIntroL => exact or₁
  | orIntroR => exact or₂
  | orElim => exact or₃
  | efq => exact Entailment.efq
  | axiomK =>
    exact C_trans (K_left top_left_iff) <| C_trans Provabilityᵢ.D2 <|
      C_trans (CCC_of_C_right <| K_right top_left_iff) (CCC_of_C_left <| K_left top_left_iff)
  | visser h =>
    exact provable_sigma1Preservativity_of_mem_visserAxioms
      ⟨interpret f 𝗛𝗔.sigma1Preservativity, rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl⟩ hΔ h
  | montagna hC => exact (hΔ _ hC).provable_sigma1Preservativity_imp_imp
  | rhd_box => exact cut' preserves_box <| of_provable_imp <| K_right top_left_iff
  | rhd_disj => exact disj
  | rhd_conj => exact conj
  | rhd_cut => exact cut

private lemma provable_interpret_axiom4 :
    𝗛𝗔 ⊢ (□A 🡒 □□A).interpret f 𝗛𝗔.sigma1Preservativity := by
  have h := provable_interpret_toPreservativity_iff (𝔓 := 𝗛𝗔.sigma1Preservativity)
    (f := ⟨fun _ : Unit ↦ A.interpret f 𝗛𝗔.sigma1Preservativity⟩) (A := □.atom () 🡒 □□.atom ())
  exact K_right h ⨀ Provabilityᵢ.D3

private lemma provable_interpret_axiomL :
    𝗛𝗔 ⊢ (□(□A 🡒 A) 🡒 □A).interpret f 𝗛𝗔.sigma1Preservativity := by
  have h := provable_interpret_toPreservativity_iff (𝔓 := 𝗛𝗔.sigma1Preservativity)
    (f := ⟨fun _ : Unit ↦ A.interpret f 𝗛𝗔.sigma1Preservativity⟩)
    (A := □(□.atom () 🡒 .atom ()) 🡒 □.atom ())
  exact K_right h ⨀ Provabilityᵢ.formalized_löb_theorem

private lemma provable_interpret_imp_box
    (h : IsSigma1 (A.interpret f 𝗛𝗔.sigma1Preservativity)) :
    𝗛𝗔 ⊢ (A 🡒 □A).interpret f 𝗛𝗔.sigma1Preservativity :=
  C_trans h.provable_imp_standardProvability <| K_right top_left_iff

/-- Every theorem of `𝐢𝐏𝐇𝛔` is provable in `𝗛𝗔` under every realization that sends the atoms to
`𝚺ᴬ₁` sentences, with `▷` read as `𝚺ᴬ₁`-preservativity.

- [Moj22] -/
theorem iPHσ.arithmetical_soundness (hf : ∀ a, IsSigma1 (f.val a)) (h : 𝐢𝐏𝐇𝛔 ⊢ A) :
    𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.sigma1Preservativity := by
  apply preservativityOf.arithmetical_soundness _ _ h
  · rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩)
    · exact provable_interpret_axiom4
    · exact provable_interpret_axiomL
    · exact provable_interpret_imp_box <| hf a
  · rintro _ (rfl | ⟨a, rfl⟩ | ⟨C, rfl⟩)
    · exact isSigma1_bot
    · exact hf a
    · exact isSigma1_interpret_box

end

/-- Every theorem of `𝐢𝐏𝐇` is provable in `𝗛𝗔` under every realization that sends the parameters to
`𝚺ᴬ₁` sentences, with `▷` read as `𝚺ᴬ₁`-preservativity.

- [Moj22] -/
theorem iPH.arithmetical_soundness {f : Realization (ν ⊕ π) ℒₒᵣ} {A : Formula (ν ⊕ π)}
    (hf : ∀ a, IsSigma1 (f.val (.inr a))) (h : 𝐢𝐏𝐇 ⊢ A) :
    𝗛𝗔 ⊢ A.interpret f 𝗛𝗔.sigma1Preservativity := by
  apply preservativityOf.arithmetical_soundness _ _ h
  · rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩)
    · exact provable_interpret_axiom4
    · exact provable_interpret_axiomL
    · exact provable_interpret_imp_box <| hf a
  · rintro _ (rfl | ⟨a, rfl⟩ | ⟨C, rfl⟩)
    · exact isSigma1_bot
    · exact hf a
    · exact isSigma1_interpret_box

end Logic

end FFL.PreservativityLogic

end
