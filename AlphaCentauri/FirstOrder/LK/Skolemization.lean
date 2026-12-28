module

public import AlphaCentauri.FirstOrder.LK.Basic
public import AlphaCentauri.FirstOrder.Syntax.Classical.Prenex
public import Foundation.FirstOrder.LK.Completeness
public import Foundation.FirstOrder.Tarski.Skolemization

/-!
# Skolemization of theories

Skolem axioms are conservative, and so is the replacement of the axioms of a theory by their
Skolem normal forms.

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder

open Language Semiformula Tarski

universe u v

variable {L : Language.{u}} {K : Language.{v}} {T : Theory L} {σ : Sentence L} {k n m : ℕ}

/-! ## Skolem axioms -/

/-- The Skolem axiom `∀ x₁ … xₖ, (∃ y, φ(y, x₁, …, xₖ)) → φ(f(x₁, …, xₖ), x₁, …, xₖ)` for `φ` and
the new function symbol `f`. -/
def skolemAxiom (f : K.Func k) (φ : Semisentence L (k + 1)) : Sentence (L.add K) :=
  let ψ : Semisentence (L.add K) (k + 1) := φ.lMap (Hom.add₁ L K)
  ∀¹* ((∃¹ ψ) 🡒 ψ ⇜ (.func (Sum.inr f) (#·) :> (#·)))

/-- The Skolem axioms for the formulas that `D` assigns to the function symbols of `K`. -/
def skolemAxioms (D : ∀ k, K.Func k → Semisentence L (k + 1)) : Set (Sentence (L.add K)) :=
  Set.range fun f : (k : ℕ) × K.Func k ↦ skolemAxiom f.2 (D f.1 f.2)

section

variable {M : Type*} [Nonempty M]

lemma models_skolemAxiom_iff [Structure (L.add K) M] {f : K.Func k} {φ : Semisentence L (k + 1)} :
    M↓[L.add K] ⊧ skolemAxiom f φ ↔ ∀ (e : Fin k → M) (x : M),
      (φ.lMap (Hom.add₁ L K)).Evalb (x :> e) →
        (φ.lMap (Hom.add₁ L K)).Evalb (Structure.func (L := L.add K) (Sum.inr f) e :> e) := by
  have (e : Fin k → M) :
      Semiterm.valb e ∘ (Semiterm.func (L := L.add K) (Sum.inr f) (#·) :> (#·)) =
        Structure.func (L := L.add K) (Sum.inr f) e :> e :=
    Matrix.comp_vecCons'' _ _ _
  simp [skolemAxiom, models_iff, this]

variable [Structure L M]

private lemma models_lMap_add₁ [Structure K M] (h : M↓[L] ⊧* T) :
    M↓[L.add K] ⊧* T.lMap (Hom.add₁ L K) := by
  apply models_theory_iff.mpr
  rintro _ ⟨τ, hτ, rfl⟩
  exact models_lMap.mpr <| models_theory_iff.mp h τ hτ

/-- Every structure for `L` has an expansion that satisfies the Skolem axioms. -/
lemma exists_models_skolemAxioms (D : ∀ k, K.Func k → Semisentence L (k + 1)) :
    ∃ _ : Structure K M, M↓[L.add K] ⊧* skolemAxioms D := by
  let : Structure K M :=
    { func := fun k f ↦ (Structure.skolem L M).func (D k f)
      rel := fun _ _ _ ↦ True }
  use this
  apply models_theory_iff.mpr
  rintro _ ⟨f, rfl⟩
  apply models_skolemAxiom_iff.mpr
  intro e x h
  simp only [Structure.eval_lMap_add₁] at h ⊢
  exact Classical.epsilon_spec (p := fun z ↦ (D f.1 f.2).Evalb (z :> e)) ⟨x, h⟩

end

section

variable (D : ∀ k, K.Func k → Semisentence L (k + 1))

/-- Skolem axioms for new function symbols are conservative over a theory, which need not contain
the axioms of equality. -/
theorem provable_union_skolemAxioms_iff :
    T.lMap (Hom.add₁ L K) ∪ skolemAxioms D ⊢ σ.lMap (Hom.add₁ L K) ↔ T ⊢ σ := by
  constructor
  · intro h
    apply Theory.Proof.complete.{u, 0}
    apply consequence_iff.mpr
    intro M _ _ hM
    obtain ⟨_, _⟩ := exists_models_skolemAxioms (M := M) D
    have := models_lMap_add₁ (K := K) hM
    exact models_lMap.mp <| models_of_provable inferInstance h
  · intro h
    exact Entailment.Axiomatized.weakening Set.subset_union_left <| Theory.Proof.lMap _ h

/-- Skolem axioms for new function symbols are conservative over a theory with equality, with the
axioms of equality for the new symbols.

- [HP98] -/
theorem provable_union_skolemAxioms_union_eq_iff [L.Eq] [𝗘𝗤 L ⪯ T] :
    T.lMap (Hom.add₁ L K) ∪ skolemAxioms D ∪ 𝗘𝗤 (L.add K) ⊢ σ.lMap (Hom.add₁ L K) ↔ T ⊢ σ := by
  constructor
  · intro h
    apply Theory.Proof.complete_on_eq_models.{u, 0}
    intro M _ _ _ hM
    obtain ⟨_, _⟩ := exists_models_skolemAxioms (M := M) D
    have := models_lMap_add₁ (K := K) hM
    have : Structure.Eq (L.add K) M := ⟨fun x y ↦ Structure.Eq.eq (L := L) x y⟩
    exact models_lMap.mp <| models_of_provable inferInstance h
  · intro h
    exact Entailment.Axiomatized.weakening (fun _ hτ ↦ .inl <| .inl hτ) <| Theory.Proof.lMap _ h

end

/-- Adding a new function symbol `f` with the Skolem axiom for a formula `φ` is conservative. -/
theorem provable_insert_skolemAxiom_iff [L.Eq] [𝗘𝗤 L ⪯ T] (f : K.Func k)
    (φ : Semisentence L (k + 1)) :
    insert (skolemAxiom f φ) (T.lMap (Hom.add₁ L K) ∪ 𝗘𝗤 (L.add K)) ⊢ σ.lMap (Hom.add₁ L K) ↔
      T ⊢ σ := by
  classical
  constructor
  · intro h
    let D (p : (j : ℕ) × K.Func j) : Semisentence L (p.1 + 1) :=
      Function.update (β := fun p ↦ Semisentence L (p.1 + 1)) (fun _ ↦ ⊤) ⟨k, f⟩ φ p
    have hD : skolemAxiom f φ ∈ skolemAxioms fun j g ↦ D ⟨j, g⟩ := ⟨⟨k, f⟩, by simp [D]⟩
    apply (provable_union_skolemAxioms_union_eq_iff fun j g ↦ D ⟨j, g⟩).mp
    apply Entailment.Axiomatized.weakening _ h
    rintro τ (rfl | hτ | hτ)
    · exact .inl <| .inr hD
    · exact .inl <| .inl hτ
    · exact .inr hτ
  · intro h
    exact Entailment.Axiomatized.weakening (fun _ hτ ↦ .inr <| .inl hτ) <| Theory.Proof.lMap _ h

/-! ## Skolem normal form -/

namespace Semiformula

/-- The quantifier-free matrix of the Skolem normal form of a prenex formula, with its bound
variables replaced by `w`: a universal quantifier gives a new variable, and an existential one is
instantiated by its Skolem function at the terms for the preceding quantifiers. Quantifiers below a
connective are left as they are. -/
def skolemMatrix : {n m : ℕ} → Semisentence L n →
    (Fin n → ClosedSemiterm (L.add L.skolemFunction₁) m) →
    (m : ℕ) × Semisentence (L.add L.skolemFunction₁) m
  | _, _, ∀¹ φ, w => skolemMatrix φ (#0 :> Rew.bShift ∘ w)
  | _, _, ∃¹ φ, w => skolemMatrix φ (.func (Sum.inr φ.skolem₁) w :> w)
  | _, _, φ, w => ⟨_, φ.lMap (Hom.add₁ L L.skolemFunction₁) ⇜ w⟩

/-- The Skolem normal form of a sentence, computed from its prenex normal form. -/
def skolemize (σ : Sentence L) : Sentence (L.add L.skolemFunction₁) :=
  ∀¹* (σ.prenex.skolemMatrix (m := 0) ![]).2

lemma open_skolemMatrix {φ : Semisentence L n} (h : φ.IsPrenex)
    (w : Fin n → ClosedSemiterm (L.add L.skolemFunction₁) m) : (φ.skolemMatrix w).2.Open := by
  induction h generalizing m with
  | @of_open _ φ h => cases φ using cases' <;> simp_all [skolemMatrix]
  | all _ ih => exact ih _
  | exs _ ih => exact ih _

section

private lemma valb_comp_vecCons_bShift {M : Type*} [Structure L M]
    (w : Fin n → ClosedSemiterm L m) (x : M) (e : Fin m → M) :
    Semiterm.valb (x :> e) ∘ (#0 :> Rew.bShift ∘ w) = x :> Semiterm.valb e ∘ w := by
  funext i
  cases i using Fin.cases <;> simp

variable {M : Type*} [Structure (L.add L.skolemFunction₁) M]

lemma eval_of_eval_skolemMatrix (φ : Semisentence L n)
    (w : Fin n → ClosedSemiterm (L.add L.skolemFunction₁) m)
    (h : ∀ e : Fin _ → M, (φ.skolemMatrix w).2.Evalb e) (e : Fin m → M) :
    (φ.lMap (Hom.add₁ L L.skolemFunction₁)).Evalb (Semiterm.valb e ∘ w) := by
  induction φ using rec' generalizing m with
  | hall φ ih =>
    rw [lMap_all, eval_all]
    intro x
    exact valb_comp_vecCons_bShift w x e ▸ ih _ h (x :> e)
  | hexs φ ih =>
    rw [lMap_exs, eval_ex]
    exact ⟨_, Matrix.comp_vecCons'' _ _ _ ▸ ih _ h e⟩
  | _ => exact (eval_substs w _).mp (h e)

variable [Nonempty M]

lemma eval_skolemMatrix [M↓[L.add L.skolemFunction₁] ⊧* skolemAxioms fun _ φ ↦ φ]
    (φ : Semisentence L n) (w : Fin n → ClosedSemiterm (L.add L.skolemFunction₁) m) :
    (∀ e : Fin _ → M, (φ.skolemMatrix w).2.Evalb e) ↔
      ∀ e : Fin m → M, (φ.lMap (Hom.add₁ L L.skolemFunction₁)).Evalb (Semiterm.valb e ∘ w) := by
  use eval_of_eval_skolemMatrix φ w
  intro h
  induction φ using rec' generalizing m with
  | hall φ ih =>
    apply ih
    intro e
    rw [← Matrix.cons_head_tail e, valb_comp_vecCons_bShift]
    simpa using! h _ _
  | hexs φ ih =>
    apply ih
    intro e
    obtain ⟨x, hx⟩ := h e
    rw [Matrix.comp_vecCons'']
    have : M↓[L.add L.skolemFunction₁] ⊧ skolemAxiom (Semisentence.skolem₁ φ) φ :=
      models_of_mem_theory (T := skolemAxioms fun _ φ ↦ φ) ⟨⟨_, φ⟩, rfl⟩
    exact models_skolemAxiom_iff.mp this _ x hx
  | _ => exact fun e ↦ (eval_substs w _).mpr (h e)

lemma models_lMap_of_models_skolemize (h : M↓[L.add L.skolemFunction₁] ⊧ σ.skolemize) :
    M↓[L.add L.skolemFunction₁] ⊧ σ.lMap (Hom.add₁ L L.skolemFunction₁) := by
  have := eval_of_eval_skolemMatrix σ.prenex ![] (by simpa [skolemize, models_iff] using h) ![]
  simpa [models_iff, eval_lMap] using this

lemma models_skolemize_iff [M↓[L.add L.skolemFunction₁] ⊧* skolemAxioms fun _ φ ↦ φ] :
    M↓[L.add L.skolemFunction₁] ⊧ σ.skolemize ↔
      M↓[L.add L.skolemFunction₁] ⊧ σ.lMap (Hom.add₁ L L.skolemFunction₁) := by
  use models_lMap_of_models_skolemize
  intro h
  have := (eval_skolemMatrix (M := M) (m := 0) σ.prenex ![]).mpr <| by
    simpa [models_iff, eval_lMap] using h
  simpa [skolemize, models_iff] using this

end

end Semiformula

/-- The theory of the Skolem normal forms of the axioms of `T`. -/
def Theory.skolemize (T : Theory L) : Theory (L.add L.skolemFunction₁) :=
  Semiformula.skolemize '' T

namespace Theory

/-- The axioms of `T.skolemize` are universal closures of open formulas. -/
theorem exists_open_of_mem_skolemize {τ : Sentence (L.add L.skolemFunction₁)}
    (h : τ ∈ T.skolemize) :
    ∃ (m : ℕ) (φ : Semisentence (L.add L.skolemFunction₁) m), φ.Open ∧ τ = ∀¹* φ := by
  obtain ⟨σ, -, rfl⟩ := h
  exact ⟨_, _, open_skolemMatrix σ.isPrenex_prenex _, rfl⟩

/-- The axioms of equality are universal closures of open formulas. -/
lemma exists_open_of_mem_eq [L.Eq] (h : σ ∈ 𝗘𝗤 L) :
    ∃ (m : ℕ) (φ : Semisentence L m), φ.Open ∧ σ = ∀¹* φ := by
  rcases h with _ | _ | _ | f | r
  · exact ⟨1, _, by simp, rfl⟩
  · exact ⟨2, _, by simp, rfl⟩
  · exact ⟨3, _, by simp, rfl⟩
  · exact ⟨_, _, by simp, rfl⟩
  · exact ⟨_, _, by simp, rfl⟩

private lemma skolemAxioms_provable_skolemize :
    T.lMap (Hom.add₁ L L.skolemFunction₁) ∪ skolemAxioms (fun _ φ ↦ φ) ⊢* T.skolemize := by
  rintro _ ⟨σ, hσ, rfl⟩
  apply Proof.complete.{u, 0}
  apply consequence_iff'.mpr
  intro M _ _ hM
  have : M↓[L.add L.skolemFunction₁] ⊧* skolemAxioms fun _ φ ↦ φ :=
    models_of_ss hM Set.subset_union_right
  exact models_skolemize_iff.mpr <|
    models_theory_iff.mp hM _ <| Set.mem_union_left _ <| Set.mem_image_of_mem _ hσ

/-- `T.skolemize` is a conservative extension of `T`, which need not contain the axioms of equality.
-/
theorem provable_skolemize_iff :
    T.skolemize ⊢ σ.lMap (Hom.add₁ L L.skolemFunction₁) ↔ T ⊢ σ := by
  constructor
  · intro h
    exact (provable_union_skolemAxioms_iff _).mp <| Proof.cut skolemAxioms_provable_skolemize h
  · intro h
    apply Proof.cut _ <| Proof.lMap _ h
    rintro _ ⟨τ, hτ, rfl⟩
    apply Proof.complete.{u, 0}
    apply consequence_iff.mpr
    intro M _ _ hM
    exact models_lMap_of_models_skolemize <| models_theory_iff.mp hM _ <| Set.mem_image_of_mem _ hτ

/-- For a theory `T` with equality, `T.skolemize` with the axioms of equality is a conservative
extension of `T`.

- [HP98] -/
theorem provable_skolemize_union_eq_iff [L.Eq] [𝗘𝗤 L ⪯ T] :
    T.skolemize ∪ 𝗘𝗤 (L.add L.skolemFunction₁) ⊢ σ.lMap (Hom.add₁ L L.skolemFunction₁) ↔
      T ⊢ σ := by
  constructor
  · intro h
    apply (provable_union_skolemAxioms_union_eq_iff (K := L.skolemFunction₁) fun _ φ ↦ φ).mp
    apply Proof.cut _ h
    rintro τ (hτ | hτ)
    · exact Entailment.Axiomatized.weakening Set.subset_union_left <|
        skolemAxioms_provable_skolemize hτ
    · exact Entailment.by_axm <| Set.mem_union_right _ hτ
  · intro h
    exact Entailment.Axiomatized.weakening Set.subset_union_left <|
      provable_skolemize_iff.mpr h

end Theory

end FFL.FirstOrder
