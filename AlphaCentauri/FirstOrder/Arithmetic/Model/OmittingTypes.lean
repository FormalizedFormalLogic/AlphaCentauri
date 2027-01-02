module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableElements
public import AlphaCentauri.FirstOrder.Tarski.Type

/-!
# Omitting types

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula Tarski.Structure definableClosure
open _root_.FFL.Entailment

universe u

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {A : Set M} {k : ℕ}

/-- With constants naming all elements of `A`, every element definable over `A` is defined without
parameters. -/
private lemma exists_eval_iff {ι : Type*} {c : ι → definableClosure ℒₒᵣ A}
    (hc : A ⊆ Set.range (Subtype.val ∘ c)) (a : definableClosure ℒₒᵣ A) :
    ∃ θ : Semisentence (Language.add ℒₒᵣ (Language.constant ι)) 1,
      ∀ x, θ.Eval (s := structureOfTuple _ c) ![x] Empty.elim ↔ x = a := by
  choose g hg using fun x : A ↦ hc x.property
  obtain ⟨θ, -, hθ⟩ := a.property
  use liftParameters (Rew.rewriteMap g ▹ θ)
  intro x
  rw [eval_strucOfTuple_liftParameters, eval_rewriteMap]
  apply IsElementary.eval_iff_eq (isElementary A)
  rwa [show (emb A ∘ fun x ↦ c (g x)) = Subtype.val from funext hg]

/-- Among the complete types over the theory of `M` with constants for the elements of `A`, exactly
the principal ones are realized in `definableClosure ℒₒᵣ A`.
- [Kay91] -/
theorem definableClosure.realized_iff_isPrincipalOver {p : FirstOrder.Type ℒₒᵣ A k}
    (hp : «Type».IsCompleteOver (liftParameters '' p)
      (Semantics.theory (strucOfTuple M (Subtype.val : A → M)))) :
    p.Realized (definableClosure ℒₒᵣ A) (Set.inclusion (subset_definableClosure A)) ↔
      «Type».IsPrincipalOver (liftParameters '' p)
        (Semantics.theory (strucOfTuple M (Subtype.val : A → M))) := by
  let c := Set.inclusion (subset_definableClosure A)
  apply Iff.trans _ <| Type.realized_iff_isPrincipalOver
    (N := strucOfTuple (definableClosure ℒₒᵣ A) c)
    (exists_eval_iff fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
    (Semantics.modelsSet_iff.mpr fun σ ↦
      (IsElementary.strucOfTuple_models_iff (isElementary A) c σ).mp) hp
  simp [«Type».Realized, «Type».RealizedBy, c]

end

/-- The omitting types theorem for `𝗣𝗔`: every complete consistent theory which contains `𝗣𝗔`, in
the language of arithmetic with any set of new constants, has a model which realizes only the
principal ones among the complete types over the theory.
- [Kay91] -/
theorem exists_struc_realized_iff_isPrincipalOver {ι : Type u}
    {T : Theory (Language.add ℒₒᵣ (Language.constant ι))} [Consistent T] [Entailment.Complete T]
    (hPA : Theory.lMap (Language.Hom.add₁ ℒₒᵣ (Language.constant ι)) 𝗣𝗔 ⪯ T) :
    ∃ K : Tarski.Struc.{u} (Language.add ℒₒᵣ (Language.constant ι)),
      Tarski.Structure.Eq (Language.add ℒₒᵣ (Language.constant ι)) K ∧ K ⊧* T ∧
        ∀ {k : ℕ} {p : FirstOrder.Type (Language.add ℒₒᵣ (Language.constant ι)) Empty k},
          p.IsCompleteOver T → (p.Realized K Empty.elim ↔ p.IsPrincipalOver T) := by
  have hPA {N : Tarski.Struc.{u} (Language.add ℒₒᵣ (Language.constant ι))} (hN : N ⊧* T) :
      N.reduct ⊧* 𝗣𝗔 := Semantics.modelsSet_iff.mpr fun σ hσ ↦
    (N.models_lMap_iff σ).mp <|
      Theory.Proof.sound (hPA.pbl <| by_axm <| Set.mem_image_of_mem _ hσ) hN
  obtain ⟨M, _, _, _, b, hb⟩ : ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure ℒₒᵣ M)
      (_ : Tarski.Structure.Eq ℒₒᵣ M) (b : ι → M), strucOfTuple M b ⊧* T := by
    obtain ⟨N, hN⟩ := Theory.satisfiable_iff_consistent.{u, u}.mpr ‹Consistent T›
    let _ : Tarski.Structure ℒₒᵣ N := N.reduct.struc
    have : N.Dom↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := models_of_subtheory (hPA hN)
    use Eq.QuotEq ℒₒᵣ N, inferInstance, inferInstance, inferInstance, (⟦N.cstVal ·⟧)
    apply Semantics.modelsSet_iff.mpr
    intro σ hσ
    obtain ⟨φ, rfl⟩ := liftParameters_surjective σ
    apply (eval_strucOfTuple_liftParameters _ _ φ _).mpr
    have h₁ := Eq.QuotEq.eval_mk.mpr <|
      (N.eval_liftParameters_iff φ _).mp <| Semantics.modelsSet_iff.mp hN hσ
    rwa [Matrix.empty_eq fun i ↦ (⟦(![] : Fin 0 → N.Dom) i⟧ : Eq.QuotEq ℒₒᵣ N)] at h₁
  obtain ⟨_, rfl⟩ := exists_eq_standardModel M
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := hPA hb
  let c : ι → definableClosure ℒₒᵣ (Set.range b) :=
    fun i ↦ ⟨b i, subset_definableClosure _ ⟨i, rfl⟩⟩
  have hK : strucOfTuple _ c ⊧* T := Semantics.modelsSet_iff.mpr fun σ hσ ↦
    (IsElementary.strucOfTuple_models_iff (isElementary _) c σ).mp <|
      Semantics.modelsSet_iff.mp hb hσ
  exact ⟨strucOfTuple _ c, structureOfTuple_eq _ c, hK,
    Type.realized_iff_isPrincipalOver (exists_eval_iff subset_rfl) hK⟩

/-- Every complete consistent extension of `𝗣𝗔` has a model which realizes only the principal ones
among the complete types over it.
- [Kay91] -/
theorem exists_model_realized_iff_isPrincipalOver (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Consistent T]
    [Entailment.Complete T] : ∃ (K : Type) (_ : ORingStructure K), K↓[ℒₒᵣ] ⊧* T ∧
      ∀ {k : ℕ} {p : FirstOrder.Type ℒₒᵣ Empty k},
        p.IsCompleteOver T → (p.Realized K Empty.elim ↔ p.IsPrincipalOver T) := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
  obtain ⟨M, _, _, _, hM⟩ := satisfiable_iff_eq.mp <|
    Theory.satisfiable_iff_consistent.{0, 0}.mpr ‹Consistent T›
  obtain ⟨_, rfl⟩ := exists_eq_standardModel M
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory hM
  have hK := IsElementary.modelsTheory (T := T) (isElementary (∅ : Set M))
  refine ⟨definableElements ℒₒᵣ M, inferInstance, hK, Type.realized_iff_isPrincipalOver
    (N := (definableElements ℒₒᵣ M)↓[ℒₒᵣ]) ?_ hK⟩
  intro a
  obtain ⟨θ, hθ⟩ := mem_definableElements_iff.mp a.property
  use θ
  apply IsElementary.eval_iff_eq (isElementary (∅ : Set M))
  rwa [Empty.eq_elim (emb ∅ ∘ Empty.elim)]

end FFL.FirstOrder.Arithmetic
