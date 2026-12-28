module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic

/-!
# Interpretations by definable completions

- [Lin97]
- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace Completion

universe u

variable {L : Language} [L.Encodable] [L.LORDefinable] {U : Theory L} [U.Presentation 𝚺 1]

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (C : Completion U V) {S : Theory L}

/-- A completion contains what is provable from a theory it contains. -/
lemma quote_mem_of_provable (hS : ∀ σ ∈ S, (⌜σ⌝ : Formula V L).val ∈ C) {σ : Sentence L}
    (h : S ⊢ σ) : (⌜σ⌝ : Formula V L).val ∈ C := by
  obtain ⟨W, hW, hfin, hσ⟩ := Compact.finite_provable h
  let _ : L.DecidableEq := ⟨fun _ ↦ Classical.decEq _, fun _ ↦ Classical.decEq _⟩
  let l := hfin.toFinset.toList
  have hl : ({π | π ∈ l} : Theory L) = W := by ext π; simp [l]
  let _ := Theory.Presentation.ofList l
  have h₁ : Provable ({π | π ∈ l} : Theory L) (⌜σ⌝ : V) := internalize_provability (hl ▸ hσ)
  refine C.mem_of_derivable (Semiformula.isSemiformula_zero _) ?_
    (Derivation.provable_deduction l h₁).of_empty
  intro p hp
  obtain ⟨φ, hφ, rfl⟩ := LK2.Derivation.Sequent.mem_quote_iff'.mp hp
  obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hφ
  have h₂ := hS π <| hW <| hl ▸ List.mem_toFinset.mp hπ
  change (∼(⌜∼(↑π : Proposition L)⌝ : Formula V L)).val ∈ C
  rw [← LCWQIsoGödelQuote.neg]
  simpa [Sentence.typed_quote_def] using h₂

end

section translation

variable [L.Eq] (η : ArithmeticSemisentence 1)

/-- The representatives of the free variables in the completion defined by `η`. -/
noncomputable def domainOperator : Semiformula.Operator ℒₒᵣ 1 := ⟨
  “a. ∀ y < a, ∀ t, !qqFvarDef t y → ∀ s, !qqFvarDef s a → ∀ e, !mkVec₂Def e t s →
    ∀ c, !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e → ¬!η c”⟩

/-- `R(^&y₀, …)` is in the completion defined by `η`. -/
noncomputable def relOperator {k : ℕ} (R : L.Rel k) : Semiformula.Operator ℒₒᵣ k := ⟨
  “∃ w, !lenDef ↑k w ∧ (⋀ i, ∃ z, !nthDef z w ↑(i : Fin k).val ∧ !qqFvarDef z #i.succ.succ) ∧
    ∃ c, !qqRelDef c ↑k ↑(Encodable.encode R) w ∧ !η c”⟩

/-- `f(^&y₀, …) = ^&z` is in the completion defined by `η`. -/
noncomputable def funcOperator {k : ℕ} (f : L.Func k) : Semiformula.Operator ℒₒᵣ (k + 1) := ⟨
  “z. ∃ w, !lenDef ↑k w ∧
    (⋀ i, ∃ t, !nthDef t w ↑(i : Fin k).val ∧ !qqFvarDef t #i.succ.succ.succ) ∧
    ∃ t, !qqFuncDef t ↑k ↑(Encodable.encode f) w ∧ ∃ s, !qqFvarDef s z ∧ ∃ e, !mkVec₂Def e t s ∧
    ∃ c, !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e ∧ !η c”⟩

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {C : Completion U V} {η}
  (hη : ∀ x : V, V ⊧/![x] η ↔ x ∈ C)

include hη

lemma val_domainOperator (a : V) :
    (domainOperator (L := L) η).val ![a] ↔ C.IsRepresentative a := by
  simp [domainOperator, Semiformula.Operator.val, IsRepresentative, Equal, hη,
    Semiformula.equal, numeral_eq_natCast, quote_rel_def]

omit [L.Eq] in
lemma val_relOperator {k : ℕ} (R : L.Rel k) (v : Fin k → V) : (relOperator η R).val v ↔
    (Semiformula.rel R (fun i ↦ Semiterm.fvar (v i)) : Formula V L).val ∈ C := by
  simp [relOperator, Semiformula.Operator.val, hη]
  simp only [← and_assoc, ← eq_matrixToVec_iff, exists_eq_left]
  rfl

lemma val_funcOperator {k : ℕ} (f : L.Func k) (z : V) (v : Fin k → V) :
    (funcOperator η f).val (z :> v) ↔ (Semiformula.equal
      (Semiterm.func f (fun i ↦ Semiterm.fvar (v i))) (Semiterm.fvar z) : Formula V L).val ∈ C := by
  simp [funcOperator, Semiformula.Operator.val, hη]
  simp only [← and_assoc, ← eq_matrixToVec_iff, exists_eq_left]
  rfl

end

variable {η} {T : ArithmeticTheory} [𝗘𝗤 ℒₒᵣ ⪯ T] {S : Theory L} [𝗘𝗤 L ⪯ S]
  (H : ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [V↓[ℒₒᵣ] ⊧* T],
    ∃ C : Completion U V, (∀ x, V ⊧/![x] η ↔ x ∈ C) ∧ ∀ σ ∈ S, (⌜σ⌝ : Formula V L).val ∈ C)

lemma hasEqAxioms_of_forall_mem {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {C : Completion U V} (hS : ∀ σ ∈ S, (⌜σ⌝ : Formula V L).val ∈ C) : C.HasEqAxioms :=
  ⟨fun _ hσ ↦ C.quote_mem_of_provable hS <| WeakerThan.pbl (𝓢 := 𝗘𝗤 L) <| by_axm hσ⟩

include H in
/-- The translation of `L` into arithmetic by the completion that `η` defines in the models
of `T`. -/
noncomputable def translation [𝗣𝗔 ⪯ T] : DirectTranslation T L where
  domain := domainOperator (L := L) η
  rel := relOperator η
  func := funcOperator η
  domain_nonempty := by
    apply Arithmetic.complete.{u}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
    obtain ⟨C, hη, _⟩ := H V
    exact (DirectTranslation.models_domainNonempty_iff _).mpr
      ⟨0, (val_domainOperator hη 0).mpr fun _ h ↦ absurd h (by simp)⟩
  func_defined f := by
    apply Arithmetic.complete.{u}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
    obtain ⟨C, hη, hS⟩ := H V
    have := hasEqAxioms_of_forall_mem hS
    apply (DirectTranslation.models_funcDefined_iff _ _).mpr
    intro e _
    obtain ⟨y, hy, hf⟩ :=
      C.exists_isRepresentative_equal (Semiterm.func f fun i ↦ Semiterm.fvar (e i))
    simp only [val_domainOperator hη, val_funcOperator hη]
    use y, ⟨hy, hf⟩
    rintro z ⟨hz, hf'⟩
    exact hz.eq_of_equal hy <| C.mem_equal_trans (C.mem_equal_symm hf') hf
  preserve_eq := by
    apply Arithmetic.complete.{u}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
    obtain ⟨C, hη, hS⟩ := H V
    have := hasEqAxioms_of_forall_mem hS
    apply (DirectTranslation.models_preserveEq_iff _ _).mpr
    intro x y hx hy
    have e : (fun i ↦ Semiterm.fvar (![x, y] i) : SemitermVec V L 2 0) = ![.fvar x, .fvar y] :=
      funext fun | 0 => rfl | 1 => rfl
    rw [val_relOperator hη, e]
    exact Equal.iff_eq ((val_domainOperator hη x).mp hx) ((val_domainOperator hη y).mp hy)

include H in
/-- If `η` defines in every model of `T` a completion that contains `S`, then `T` interprets `S`.
- [Lin97]
- [HP98] -/
noncomputable def interpretation [𝗣𝗔 ⪯ T] : T ⊳! S where
  trln := translation H
  interpret_theory σ hσ := by
    apply Arithmetic.complete.{u}
    intro V _ _
    have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
    obtain ⟨C, hη, hS⟩ := H V
    have := hasEqAxioms_of_forall_mem hS
    rw [DirectTranslation.Model.translate_iff]
    apply FirstOrder.models_iff.mpr
    have h := eval_iff_mem (C := C) (N := (translation H).Model V)
      (ρ := DirectTranslation.Model.val)
      (fun f z ↦ (val_funcOperator hη f _ _).mp (DirectTranslation.Model.eval_func f z))
      (fun R z ↦ val_relOperator hη R _)
      (fun x ↦ by
        obtain ⟨r, hr, hrx⟩ := C.exists_isRepresentative x
        exact ⟨⟨r, (val_domainOperator hη r).mpr hr⟩, hrx⟩)
      σ (e := ![]) (u := ![]) fun i ↦ i.elim0
    apply h.mpr
    rw [Semiformula.subst_nil_eq_self]
    exact hS σ hσ

end translation

end Completion

end FFL.FirstOrder.Arithmetic.Bootstrapping
