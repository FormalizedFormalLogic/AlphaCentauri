import BoundedPrimes.Relativized.Language

/-! First-order semantics and completeness for the expanded theory. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

instance : 𝗘𝗤 lang ⪯ theory :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

theorem models_theory_iff (V : Type*) [ORingStructure V] [Oracle V] :
    V↓[lang] ⊧* theory ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ ∧ V↓[lang] ⊧* scheme := by
  have he : V↓[lang] ⊧* 𝗘𝗤 lang := inferInstance
  rw [theory, Semantics.ModelsSet.union_iff, Semantics.ModelsSet.union_iff,
    and_iff_right he]
  suffices V↓[lang] ⊧* Theory.lMap embed 𝗜𝚺₀ ↔ V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ by rw [this]
  rw [FirstOrder.models_theory_iff, FirstOrder.models_theory_iff]
  constructor
  · intro h φ hφ
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mp
      (h _ ⟨φ,hφ,rfl⟩)
  · rintro h _ ⟨φ,hφ,rfl⟩
    exact (Semiformula.models_lMap (Φ := embed) (s₂ := expansion)).mpr (h _ hφ)

/-- Recover the arithmetic operations and the oracle in an arbitrary
first-order structure with actual equality. -/
private theorem unpack (M : Type*) (s : Tarski.Structure lang M)
    [Tarski.Structure.Eq lang M] :
    ∃ (_ : ORingStructure M) (_ : Oracle M), s = expansion := by
  let ops : ORingStructure M := {
    zero := s.func .zero ![]
    one := s.func .one ![]
    add := fun x y => s.func .add ![x,y]
    mul := fun x y => s.func .mul ![x,y]
    lt := fun x y => s.rel (.old .lt) ![x,y] }
  let o : Oracle M := ⟨fun x y => s.rel .query ![x,y]⟩
  refine ⟨ops,o,?_⟩
  apply Tarski.Structure.ext
  · apply funext₃
    intro k f v
    cases f with
    | zero | one => rw [Matrix.empty_eq v]; rfl
    | add | mul => rw [Matrix.fun_eq_vec_two v]; rfl
  · apply funext₃
    intro k r v
    cases r with
    | query => rw [Matrix.fun_eq_vec_two v]; rfl
    | old r =>
      cases r with
      | lt => rw [Matrix.fun_eq_vec_two v]; rfl
      | eq =>
        rw [Matrix.fun_eq_vec_two v]
        exact propext (Tarski.Structure.Eq.eq (L := lang) (v 0) (v 1))

/-- The semantics quantifies over all interpretations of the extra binary
symbol satisfying expanded bounded induction. -/
theorem provable_iff (σ : Sentence lang) :
    theory ⊢ σ ↔ ∀ (V : Type) [ORingStructure V] [Oracle V]
      [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme], V↓[lang] ⊧ σ := by
  constructor
  · intro h V _ _ hV hR
    exact Theory.Proof.sound h ((models_theory_iff V).mpr ⟨hV,hR⟩)
  · intro h
    apply Theory.Proof.complete
    apply consequence_iff_eq.mpr
    intro M _ s eq hs
    obtain ⟨ops,o,he⟩ := unpack M s
    subst s
    obtain ⟨_,_⟩ := (models_theory_iff M).mp hs
    exact h M

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
