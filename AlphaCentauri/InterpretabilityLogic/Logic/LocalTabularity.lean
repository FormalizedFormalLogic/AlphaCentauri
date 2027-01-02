module

public import AlphaCentauri.InterpretabilityLogic.Logic.ILM.Basic
public import AlphaCentauri.Logic.BooleanCombination

/-!
# Local tabularity of interpretability logics with bounded height

- [MBS25]
-/

@[expose] public section

namespace FFL.InterpretabilityLogic

open Entailment Formula

variable {α : Type*}

namespace Formula

/-- `A` preceded by `n` boxes. -/
def boxItr (n : ℕ) (A : Formula α) : Formula α := (□·)^[n] A

@[inherit_doc]
scoped[FFL.InterpretabilityLogic] notation:76 "□^[" n "]" A:80 => Formula.boxItr n A

@[simp, grind =]
lemma boxItr_zero {A : Formula α} : □^[0]A = A := rfl

@[simp, grind =]
lemma boxItr_succ {n : ℕ} {A : Formula α} : □^[n + 1]A = □(□^[n]A) :=
  Function.iterate_succ_apply' _ _ _

lemma Modalized.boxItr_succ (n : ℕ) (A : Formula α) : (□^[n + 1]A).Modalized := by
  rw [Formula.boxItr_succ]
  exact box (A := □^[n]A)

end Formula

/-- Representatives of the formulas with atoms in `Q`, up to provable equivalence in the extensions
of `𝐂𝐋` by `□^[n]⊥`. -/
def boundedDepthFormulas (Q : List α) : ℕ → List (Formula α)
  | 0 => booleanCombinations (Q.map (#·))
  | n + 1 => booleanCombinations (Q.map (#·) ++ ((boundedDepthFormulas Q n).map (□·) ++
      ((boundedDepthFormulas Q n).product (boundedDepthFormulas Q n)).map fun A ↦ A.1 ▷ A.2))

variable {Q : List α} {n : ℕ} {A B : Formula α}

lemma mem_of_mem_boundedDepthFormulas [DecidableEq α] :
    ∀ A ∈ boundedDepthFormulas Q n, ∀ a, #a ∈ A.subformulas → a ∈ Q := by
  have h₁ {A B : Formula α} {a : α} :
      #a ∈ (A 🡒 B).subformulas ↔ #a ∈ A.subformulas ∨ #a ∈ B.subformulas := by
    apply (Finset.mem_insert.trans <| or_iff_right _).trans Finset.mem_union
    exact fun h ↦ nomatch h
  have h₂ {a : α} : #a ∉ (⊥ : Formula α).subformulas := by simp [subformulas]
  have h {Γ : List (Formula α)} (hΓ : ∀ A ∈ Γ, ∀ a, #a ∈ A.subformulas → a ∈ Q) :
      ∀ A ∈ booleanCombinations Γ, ∀ a, #a ∈ A.subformulas → a ∈ Q := by
    apply booleanCombinations.forall_mem
    · exact fun a h ↦ absurd h h₂
    · exact fun a h ↦ (h₁.mp h).elim (absurd · h₂) (absurd · h₂)
    · intro A hA B C hB hC a
      change #a ∈ (((A 🡒 B) 🡒 (((A 🡒 ⊥) 🡒 C) 🡒 ⊥)) 🡒 ⊥ : Formula α).subformulas → a ∈ Q
      have := hΓ A hA a
      simp only [h₁, h₂]
      grind
  induction n with
  | zero =>
    apply h
    simp [subformulas]
  | succ n ih =>
    apply h
    simp only [List.mem_append, List.mem_map, Prod.exists, List.pair_mem_product]
    rintro _ (⟨a, ha, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨A, B, ⟨hA, hB⟩, rfl⟩) b
    · simp +contextual [subformulas, ha]
    · simpa [subformulas] using ih A hA b
    · simpa [subformulas, or_imp] using ⟨ih A hA b, ih B hB b⟩

namespace Logic.ofCLAxioms

variable {𝔸 : FormulaSet α} {C A' B' : Formula α}

private lemma rhd_imp_rhd (h₁ : ofCLAxioms 𝔸 ⊢ C 🡒 (A 🡘 A')) (h₂ : ofCLAxioms 𝔸 ⊢ C 🡒 (B 🡘 B')) :
    ofCLAxioms 𝔸 ⊢ □C 🡒 A ▷ B 🡒 A' ▷ B' := by
  have e₁ : ofCLAxioms 𝔸 ⊢ □C 🡒 □(A' 🡒 A) := box_mono <| by cl_prover [h₁]
  have e₂ : ofCLAxioms 𝔸 ⊢ □C 🡒 □(B 🡒 B') := box_mono <| by cl_prover [h₂]
  have e₃ : ofCLAxioms 𝔸 ⊢ □(A' 🡒 A) 🡒 A' ▷ A := axiomJ1
  have e₄ : ofCLAxioms 𝔸 ⊢ □(B 🡒 B') 🡒 B ▷ B' := axiomJ1
  have e₅ : ofCLAxioms 𝔸 ⊢ A' ▷ A ⋏ A ▷ B 🡒 A' ▷ B := axiomJ2
  have e₆ : ofCLAxioms 𝔸 ⊢ A' ▷ B ⋏ B ▷ B' 🡒 A' ▷ B' := axiomJ2
  cl_prover [e₁, e₂, e₃, e₄, e₅, e₆]

lemma rhd_iff_rhd (h₁ : ofCLAxioms 𝔸 ⊢ C 🡒 (A 🡘 A')) (h₂ : ofCLAxioms 𝔸 ⊢ C 🡒 (B 🡘 B')) :
    ofCLAxioms 𝔸 ⊢ □C 🡒 (A ▷ B 🡘 A' ▷ B') := by
  have h₃ : ofCLAxioms 𝔸 ⊢ C 🡒 (A' 🡘 A) := by cl_prover [h₁]
  have h₄ : ofCLAxioms 𝔸 ⊢ C 🡒 (B' 🡘 B) := by cl_prover [h₂]
  have e₁ := rhd_imp_rhd h₁ h₂
  have e₂ := rhd_imp_rhd h₃ h₄
  cl_prover [e₁, e₂]

/-- Modulo `□^[n]⊥`, every formula with atoms in `Q` is equivalent to a member of the finite list
`boundedDepthFormulas Q n`, in every extension of `𝐂𝐋` by axioms. -/
theorem exists_mem_boundedDepthFormulas_iff [DecidableEq α]
    (hA : ∀ a, #a ∈ A.subformulas → a ∈ Q) :
    ∃ B ∈ boundedDepthFormulas Q n, ofCLAxioms 𝔸 ⊢ □^[n]⊥ 🡒 (A 🡘 B) := by
  induction A generalizing n with
  | atom a =>
    have h : a ∈ Q := hA a <| by simp
    obtain ⟨B, hB, h₁⟩ : ∃ B ∈ boundedDepthFormulas Q n, ofCLAxioms 𝔸 ⊢ #a 🡘 B := by
      cases n <;> exact booleanCombinations.exists_iff_of_mem _ <| by simp [h]
    exact ⟨B, hB, C_of_conseq h₁⟩
  | falsum =>
    obtain ⟨B, hB, h₁⟩ : ∃ B ∈ boundedDepthFormulas Q n, ofCLAxioms 𝔸 ⊢ ⊥ 🡘 B := by
      cases n <;> exact booleanCombinations.exists_iff_bot _ _
    exact ⟨B, hB, C_of_conseq h₁⟩
  | imp A B ihA ihB =>
    obtain ⟨A', hA', h₁⟩ := ihA (n := n) fun a ha ↦ hA a <| by simp [subformulas, ha]
    obtain ⟨B', hB', h₂⟩ := ihB (n := n) fun a ha ↦ hA a <| by simp [subformulas, ha]
    obtain ⟨C, hC, h₃⟩ : ∃ C ∈ boundedDepthFormulas Q n, ofCLAxioms 𝔸 ⊢ (A' 🡒 B') 🡘 C := by
      cases n <;> exact booleanCombinations.exists_iff_imp _ hA' hB'
    exact ⟨C, hC, by cl_prover 64 [h₁, h₂, h₃]⟩
  | box A ih =>
    cases n with
    | zero =>
      obtain ⟨B, hB, -⟩ := booleanCombinations.exists_iff_bot (ofCLAxioms 𝔸) (Q.map (#·))
      exact ⟨B, hB, efq⟩
    | succ n =>
      obtain ⟨B, hB, h₁⟩ := ih (n := n) fun a ha ↦ hA a <| by simp [subformulas, ha]
      obtain ⟨C, hC, h₂⟩ : ∃ C ∈ boundedDepthFormulas Q (n + 1), ofCLAxioms 𝔸 ⊢ □B 🡘 C :=
        booleanCombinations.exists_iff_of_mem _ <| by simp [hB]
      have h₃ := box_iff_box h₁
      rw [boxItr_succ]
      exact ⟨C, hC, by cl_prover [h₂, h₃]⟩
  | rhd A B ihA ihB =>
    cases n with
    | zero =>
      obtain ⟨B, hB, -⟩ := booleanCombinations.exists_iff_bot (ofCLAxioms 𝔸) (Q.map (#·))
      exact ⟨B, hB, efq⟩
    | succ n =>
      obtain ⟨A', hA', h₁⟩ := ihA (n := n) fun a ha ↦ hA a <| by simp [subformulas, ha]
      obtain ⟨B', hB', h₂⟩ := ihB (n := n) fun a ha ↦ hA a <| by simp [subformulas, ha]
      obtain ⟨C, hC, h₃⟩ : ∃ C ∈ boundedDepthFormulas Q (n + 1), ofCLAxioms 𝔸 ⊢ A' ▷ B' 🡘 C :=
        booleanCombinations.exists_iff_of_mem _ <| by simp [hA', hB']
      have h₄ := rhd_iff_rhd h₁ h₂
      rw [boxItr_succ]
      exact ⟨C, hC, by cl_prover [h₃, h₄]⟩

end Logic.ofCLAxioms

/-- - [MBS25] -/
lemma Logic.ofILAxioms.exists_mem_boundedDepthFormulas_iff [DecidableEq α] {𝔸 : FormulaSet α}
    (hA : ∀ a, #a ∈ A.subformulas → a ∈ Q) :
    ∃ B ∈ boundedDepthFormulas Q n, ofILAxioms 𝔸 ⊢ □^[n]⊥ 🡒 (A 🡘 B) := by
  rw [eq_ofCLAxioms]
  exact ofCLAxioms.exists_mem_boundedDepthFormulas_iff hA

open Veltman Veltman.Model Veltman.Model.World

lemma Veltman.Model.World.forces_boxItr_bot_iff {κ : Type*} [Nonempty κ] [Fintype κ] {M : Model κ α}
    [IsConverseWellFounded _ M.Rel] {n : ℕ} {x : M.World} :
    x ⊩[M] □^[n]⊥ ↔ cwfHeight M.Rel x < n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [boxItr_succ, forces_box, Nat.lt_succ_iff]
    simp only [ih]
    exact ⟨cwfHeight_le, fun h y Rxy ↦ (cwfHeight_gt_of Rxy).trans_le h⟩

/-- - [MBS25] -/
theorem Logic.ILM.iff_forall_boxItr_bot_imp {α : Type} {A : Formula α} :
    𝐈𝐋𝐌 ⊢ A ↔ ∀ n, 𝐈𝐋𝐌 ⊢ □^[n]⊥ 🡒 A := by
  constructor
  · exact fun h n ↦ C_of_conseq h
  · intro h
    apply iff_valid_finite.mpr
    intro κ _ _ M _ x
    have : Fintype κ := Fintype.ofFinite κ
    exact sound (M := M) (h _) x <| forces_boxItr_bot_iff.mpr <| Nat.lt_succ_self _

end FFL.InterpretabilityLogic

end
