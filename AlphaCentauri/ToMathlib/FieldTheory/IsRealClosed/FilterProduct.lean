module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Filter.FilterProduct

/-!
# Ultrapowers of real closed fields

Ultrapowers of ordered real closed fields are real closed.
-/

public section

open Polynomial Filter

variable {α K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

instance (U : Ultrafilter α) : IsRealClosed (Germ (U : Filter α) K) := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    induction x using Germ.inductionOn with
    | _ f =>
      have (i : α) : ∃ y, 0 ≤ f i → f i = y * y := by
        by_cases h : 0 ≤ f i
        · obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp h
          exact ⟨y, fun _ ↦ hy⟩
        · exact ⟨0, fun h' ↦ (h h').elim⟩
      choose g hg using this
      use g
      exact Germ.coe_eq.mpr <| (Germ.coe_le.mp hx).mono hg
  · intro P hP
    obtain ⟨Q, rfl, hQ⟩ := exists_natDegree_eq_of_mem_lifts <|
      mem_lifts_of_surjective (f := (Germ.coeRingHom (U : Filter α) : (α → K) →+* _))
        Quot.mk_surjective P
    have hlead : ∀ᶠ i in (U : Filter α), Q.leadingCoeff i ≠ 0 := by
      apply Ultrafilter.eventually_not.mpr
      intro h
      have h0 : (Q.map (Germ.coeRingHom (U : Filter α))).leadingCoeff = 0 := by
        rw [leadingCoeff, ← hQ, coeff_map]
        exact Germ.coe_eq.mpr h
      rw [leadingCoeff_eq_zero.mp h0] at hP
      simp at hP
    have (i : α) : ∃ r : K, Odd (Q.map (Pi.evalRingHom (fun _ ↦ K) i)).natDegree →
        (Q.map (Pi.evalRingHom (fun _ ↦ K) i)).IsRoot r := by
      by_cases h : Odd (Q.map (Pi.evalRingHom (fun _ ↦ K) i)).natDegree
      · obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree h
        exact ⟨r, fun _ ↦ hr⟩
      · exact ⟨0, fun h' ↦ (h h').elim⟩
    choose r hr using this
    use (r : Germ (U : Filter α) K)
    change (Q.map (Germ.coeRingHom (U : Filter α))).eval (Germ.coeRingHom (U : Filter α) r) = 0
    rw [eval_map_apply]
    apply Germ.coe_eq.mpr
    apply hlead.mono
    intro i hi
    have hd : (Q.map (Pi.evalRingHom (fun _ ↦ K) i)).natDegree = Q.natDegree :=
      natDegree_map_of_leadingCoeff_ne_zero _ hi
    have := hr i (by rwa [hd, hQ])
    rwa [IsRoot, show r i = Pi.evalRingHom (fun _ ↦ K) i r from rfl, eval_map_apply] at this
