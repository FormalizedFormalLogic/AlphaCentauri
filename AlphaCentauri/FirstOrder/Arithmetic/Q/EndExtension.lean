module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma0.Shortening
public import AlphaCentauri.FirstOrder.Arithmetic.Q.InterpretationOfPeanoMinus

/-!
# Models of `𝗤` as end extensions of models of `𝗣𝗔⁻`

Every model of `𝗤` is an end extension of a model of `𝗣𝗔⁻`, whose image is defined by one formula.
Hence `𝗤` interprets `𝗣𝗔⁻` in a way that preserves the true `𝚷ᴬ₁` sentences.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

open PeanoMinus DirectTranslation

universe u

/-- The multiplicative elements of a model of `𝗤` form a substructure that is a model of `𝗣𝗔⁻`. -/
lemma exists_embedding_range_eq_isMultiplicative (V : Type u) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗤] : ∃ (S : Type u) (_ : ORingStructure S) (ι : S ↪ₛ[ℒₒᵣ] V),
      Set.range ι = {x | IsMultiplicative x} ∧ S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  let S := {x : V // IsMultiplicative x}
  let _ : ORingStructure S := {
    zero := ⟨0, .zero⟩
    one := ⟨1, .one⟩
    add x y := ⟨x + y, x.property.add y.property⟩
    mul x y := ⟨x * y, x.property.mul y.property⟩
    lt x y := x.val < y.val }
  let ι : S ↪ₛ[ℒₒᵣ] V := {
    toFun := Subtype.val
    func' f v := by cases f <;> rfl
    rel' r _ := by cases r; exacts [congrArg Subtype.val, id]
    toFun_inj := Subtype.val_injective
    rel_inv' r _ := by cases r; exacts [Subtype.ext, id] }
  let I : S ≃ interpretationInQ.Model V := {
    toFun x := ⟨x, multiplicativeTranslation.dom_iff.mpr x.property⟩
    invFun x := ⟨x, multiplicativeTranslation.dom_iff.mp x.dom⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  use S, inferInstance, ι, Subtype.range_coe_subtype
  have h : S ≡ₑ[ℒₒᵣ] interpretationInQ.Model V := by
    apply Tarski.Structure.ElementaryEquiv.of_equiv I
    · intro k R v w hw
      obtain rfl : I ∘ v = w := funext hw
      cases R
      · exact I.injective.eq_iff.symm.trans (Model.eq_iff (I ∘ v)).symm
      · exact (v 0).property.leftLT_iff.symm.trans eval_leftLTDef.symm
    · intro k f v w hw
      obtain rfl : I ∘ v = w := funext hw
      ext
      exact (Tarski.Structure.EmbeddingClass.func ι f v).trans
        (Model.val_func_of_func_eq (π := multiplicativeTranslation) (fun _ ↦ rfl) f (I ∘ v)).symm
  exact h.modelsTheory.mpr <| interpretationInQ.model_models_theory inferInstance

/-- `x` is multiplicative, and so is every `y` with `z + y = x` for some `z`. -/
def isInitialMultiplicativeDef : ArithmeticSemisentence 1 :=
  “x. !isMultiplicativeDef x ∧ ∀ y z, z + y = x → !isMultiplicativeDef y”

/-- In every model of `𝗤`, the formula `cutClosureFormula isInitialMultiplicativeDef` defines the
image of an end extension of a model of `𝗣𝗔⁻`. -/
theorem exists_endExtension_of_RobinsonQ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗤] :
    ∃ (S : Type u) (_ : ORingStructure S) (e : S ⊆ₑ V),
      (∀ x, V ⊧/![x] (cutClosureFormula isInitialMultiplicativeDef) ↔ x ∈ Set.range e) ∧
        S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  obtain ⟨M, _, ι, hι, _⟩ := exists_embedding_range_eq_isMultiplicative V
  let A : Set V := {x | IsMultiplicative x ∧ ∀ y z, z + y = x → IsMultiplicative y}
  have hA : IsInductive (ι ⁻¹' A) := by
    constructor
    · suffices ∀ y z : V, z + y = 0 → IsMultiplicative y by
        simpa [A, IsMultiplicative.zero] using this
      intro y z h
      exact (eq_zero_of_eq_add_zero h).2 ▸ .zero
    · rintro x ⟨hx, hxA⟩
      suffices ∀ y z : V, z + y = ι x + 1 → IsMultiplicative y by
        simpa [A, hx.add .one] using this
      intro y z h
      rcases zero_or_succ y with rfl | ⟨y, rfl⟩
      · exact .zero
      · exact (hxA y z <| succ_inj <| Arithmetic.add_succ z y ▸ h).add .one
  have hlt : ∀ x ∈ ι ⁻¹' A, ∀ y < ι x, y ∈ Set.range ι := by
    intro x hx y hy
    obtain ⟨z, h⟩ := Arithmetic.lt_def.mp hy
    exact hι ▸ IsMultiplicative.of_add .one (hx.2 _ _ h)
  let I := closedCutOfInductive _ hA
  let e : I.carrier ⊆ₑ V := .ofInitial (I.endExtension.emb.trans ι) <| by
    intro x y hy
    obtain ⟨y, rfl⟩ := hlt x (closedCutOfInductive_subset hA x.property) y hy
    exact ⟨⟨y, I.mem_of_lt (by simpa using hy) x.property⟩, rfl⟩
  have h₁ : {x : V | V ⊧/![x] isInitialMultiplicativeDef} = ι '' (ι ⁻¹' A) := by
    rw [Set.image_preimage_eq_of_subset <| hι ▸ fun _ h ↦ h.1]
    ext x
    simp [isInitialMultiplicativeDef, A]
  have h₂ : {x : V | V ⊧/![x] (cutClosureFormula isInitialMultiplicativeDef)} = Set.range e := by
    rw [setOf_cutClosureFormula, h₁, cutClosure_image hlt]
    exact (I.range_endExtension_emb ▸ Set.range_comp ι I.endExtension.emb).symm
  exact ⟨I.carrier, inferInstance, e, Set.ext_iff.mp h₂, I.endExtension.models_peanoMinus⟩

variable {π : ArithmeticSentence}

instance : 𝗘𝗤 ℒₒᵣ ⪯ insert π 𝗤 :=
  (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗤).trans <| WeakerThan.ofSubset <| Set.subset_insert _ _

/-- `𝗤` together with a `𝚷ᴬ₁` sentence interprets `𝗣𝗔⁻` together with the same sentence. -/
noncomputable abbrev PeanoMinus.interpretationInQOfPi1 (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 π) :
    insert π 𝗤 ⊳! insert π 𝗣𝗔⁻ :=
  restrictInterpretation (cutClosureFormula isInitialMultiplicativeDef) <| by
    intro V _ hV
    obtain ⟨hV, _⟩ := Semantics.ModelsSet.insert_iff.mp hV
    obtain ⟨S, _, e, he, hS⟩ := exists_endExtension_of_RobinsonQ V
    have : V↓[ℒₒᵣ] ⊧* ({π} : ArithmeticTheory) := by simpa
    have h : S↓[ℒₒᵣ] ⊧* ({π} : ArithmeticTheory) := e.models_of_Pi1 (by simpa)
    exact ⟨S, inferInstance, e.emb, he, Semantics.ModelsSet.insert_iff.mpr ⟨by simpa using h, hS⟩⟩

end FFL.FirstOrder.Arithmetic
