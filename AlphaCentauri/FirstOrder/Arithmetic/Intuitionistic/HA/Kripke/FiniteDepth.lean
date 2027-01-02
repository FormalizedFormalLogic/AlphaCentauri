module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Friedman
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke
public import AlphaCentauri.FirstOrder.Kripke.Pruning

/-!
# Kripke models of `𝗛𝗔` of finite depth

Prunings of Kripke models of `𝗛𝗔` are models of `𝗛𝗔`. It follows that the classical structure on
the domain of a world is a model of `𝗣𝗔` if the lengths of the strictly increasing sequences of
worlds accessible from it are bounded.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

variable {K : Kripke.Structure ℒₒᵣ}

/-- The pruning of a Kripke model of `𝗛𝗔` is a model of `𝗛𝗔`.

- [vDMKV86]
- [Weh96] -/
theorem models_prune (hK : K ⊧* 𝗛𝗔) {ξ : Type*} {x : K.World} {F : Semiformulaᵢ ℒₒᵣ ξ 0}
    {fv : ξ → K.Carrier} (hfv : ∀ i, fv i ∈ K.Domain x) (h : x ⊮[![]|fv] F) :
    K.prune x F fv h ⊧* 𝗛𝗔 := by
  classical
  constructor
  intro σ hσ y
  have hfvy : ∀ i, fv i ∈ K.Domain y.val := fun i ↦ K.domain_monotone y.property.1 (hfv i)
  -- `F` is the instance at `g` of a formula `F'` whose free variables are numbers.
  let l := F.freeVariables.toList
  let g : ℕ → Semiterm ℒₒᵣ ξ 0 := fun k ↦ l[k]?.elim ‘0’ (&·)
  let F' : Propositionᵢ ℒₒᵣ := Rew.rewrite (fun i ↦ &(l.idxOf i)) ▹ F
  have hF : Rew.rewrite g ▹ F' = F := by
    rw [← TransitiveRewriting.comp_app]
    apply (Semiformulaᵢ.rew_eq_of_funEqOn (ω₂ := Rew.id) (fun i ↦ i.elim0) _).trans
      (ReflectiveRewriting.id_app F)
    intro i hi
    have hi' : i ∈ l := Multiset.mem_toList.mpr hi
    simp [Rew.comp_app, g, hi']
  have hσF : Rew.rewrite g ▹ (Rewriting.emb σ : Propositionᵢ ℒₒᵣ)^[F'] =
      (Rewriting.emb σ : Semiformulaᵢ ℒₒᵣ ξ 0)^[F] := by
    rw [Semiformulaᵢ.rew_friedmanTranslation, hF]
    congr 1
    simp only [Rewriting.emb, ← TransitiveRewriting.comp_app]
    congr 2
    ext i
    · exact i.elim0
    · exact i.elim
  have h₁ : 𝗛𝗔 ⊢ ((Rewriting.emb σ : Propositionᵢ ℒₒᵣ)^[F']).univCl := by
    apply Theoryᵢ.derivable_zero_iff.mp
    apply Theoryᵢ.univCl_iff.mpr
    simpa using derivable_friedmanTranslation (Theoryᵢ.Derivable.axm hσ) F'
  have h₂ : y.val ⊩[![]|fv] (Rewriting.emb σ : Semiformulaᵢ ℒₒᵣ ξ 0)^[F] := by
    rw [← hσF]
    apply (Forces.rew (fun i ↦ i.elim0) fun k ↦ stable_of_mem (fun i ↦ i.elim0) hfvy _).mpr
    rw [Matrix.empty_eq fun i ↦ K.val y.val ![] fv (Rew.rewrite g #i)]
    exact Forces.of_univCl (K.sound_theory h₁ hK) y.val fun k ↦ val_mem (fun i ↦ i.elim0) hfvy _
  apply (iff_of_eq _).mp <|
    (Forces.rew (fun i ↦ i.elim0) fun i ↦ i.elim).mp <| (forces_prune_iff_zero hfv).mpr h₂
  congr 1
  exact Subsingleton.elim _ _

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of `x` is a model of `𝗣𝗔` if
no strictly increasing sequence of worlds accessible from `x` has `n + 1` elements.

- [AH02]
- [Weh96] -/
theorem domainStructure_models_peano_of_finite_depth (hK : K ⊧* 𝗛𝗔) (x : K.World) (n : ℕ)
    (h : ∀ c : Fin (n + 1) → K.World, (∀ i, x ≼ c i) →
      ¬∀ i j, i < j → c i ≼ c j ∧ ¬c j ≼ c i) :
    (K.domainStructure x).toStruc ⊧* 𝗣𝗔 := by
  induction n generalizing K with
  | zero =>
    exfalso
    apply h (fun _ ↦ x) fun _ ↦ K.rel_refl x
    intro i j hij
    omega
  | succ n ih =>
    by_cases hx : K.IsWeaklyClassical x
    · exact domainStructure_models_peano_of_isWeaklyClassical hK hx
    obtain ⟨k, φ, bv, hφ⟩ : ∃ (k : ℕ) (φ : Semisentenceᵢ ℒₒᵣ k) (bv : Fin k → K.Domain x),
        x ⊮[fun i ↦ bv i|Empty.elim] (φ ⋎ ∼φ) := by
      simpa [IsWeaklyClassical] using hx
    let fv : Fin k → K.Carrier := fun i ↦ bv i
    have hfv : ∀ i, fv i ∈ K.Domain x := fun i ↦ (bv i).property
    let A : Semiformulaᵢ ℒₒᵣ (Fin k) 0 := Rew.bind (&·) Empty.elim ▹ φ
    have hA : x ⊮[![]|fv] (A ⋎ ∼A) := by
      rw [← LogicalConnective.HomClass.map_neg, ← LogicalConnective.HomClass.map_or,
        Forces.rew (fun i ↦ by simp) fun i ↦ i.elim]
      convert hφ
      rfl
    apply ih (models_prune hK hfv hA) ⟨x, K.rel_refl x, hA⟩
    intro c hc hc'
    obtain ⟨z, hz, hzA⟩ : ∃ z, (c (Fin.last n)).val ≼ z ∧ z ⊩[![]|fv] A := by
      by_contra! hA'
      exact (c (Fin.last n)).property.2 <| Or.inr hA'
    have h₁ : ∀ i, (c i).val ≼ z := by
      intro i
      rcases (Fin.le_last i).eq_or_lt with rfl | hi
      · exact hz
      · exact K.rel_trans (hc' i _ hi).1 hz
    have h₂ : ∀ i, ¬z ≼ (c i).val := by
      intro i hi
      have hfvz : ∀ j, fv j ∈ K.Domain z :=
        fun j ↦ K.domain_monotone (K.rel_trans (c i).property.1 (h₁ i)) (hfv j)
      exact (c i).property.2 <| Or.inl <| hzA.monotone (fun j ↦ j.elim0) hfvz hi
    apply h (Fin.snoc (fun i ↦ (c i).val) z)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using K.rel_trans (c (Fin.last n)).property.1 hz
      | cast i => simpa using (c i).property.1
    · have h₃ : ∀ i j, i < j → (c i).val ≼ (c j).val ∧ ¬(c j).val ≼ (c i).val := hc'
      intro i j hij
      cases j using Fin.lastCases <;> cases i using Fin.lastCases <;>
        simp_all [(Fin.le_last _).not_gt]

/-- In a Kripke model of `𝗛𝗔`, the classical structure on the domain of a world from which only
finitely many worlds are accessible is a model of `𝗣𝗔`.

- [vDMKV86] -/
theorem domainStructure_models_peano_of_finite (hK : K ⊧* 𝗛𝗔) (x : K.World)
    (h : {y | x ≼ y}.Finite) : (K.domainStructure x).toStruc ⊧* 𝗣𝗔 := by
  apply domainStructure_models_peano_of_finite_depth hK x h.toFinset.card
  intro c hc hc'
  obtain ⟨i, -, j, -, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := h.toFinset) (f := c) (by simp) (by simpa [Set.MapsTo] using hc)
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact (hc' i j hij).2 <| e ▸ K.rel_refl _
  · exact (hc' j i hij).2 <| e ▸ K.rel_refl _

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
