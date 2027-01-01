module

public import AlphaCentauri.FirstOrder.Kripke.Completeness
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Eq

@[expose] public section
/-!
# Equality in Kripke models

In a Kripke model of the equality axioms, forcing does not distinguish assignments whose values
are equal. Hence the equality axioms prove that every formula respects equality.
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} [L.Eq] {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {x : K.World}
  {bv bv' : Fin n → K.Carrier} {fv : ξ → K.Carrier} (hK : K ⊧* 𝗘𝗤ᵢ L)

private lemma addCases_addCast {α : Type*} {k : ℕ} (a b : Fin k → α) (i : Fin k) :
    Fin.addCases a b (i.addCast k) = a i := by
  rw [show i.addCast k = Fin.castAdd k i from rfl, Fin.addCases_left]

private lemma addCases_addNat {α : Type*} {k : ℕ} (a b : Fin k → α) (i : Fin k) :
    Fin.addCases a b (i.addNat k) = b i := by
  rw [show i.addNat k = Fin.natAdd k i from Fin.ext (by simp [add_comm]), Fin.addCases_right]

include hK

private lemma eq_refl {a : K.Carrier} (ha : a ∈ K.Domain x) :
    (K.str x).rel Language.Eq.eq ![a, a] := by
  have h : x ⊩ Theoryᵢ.Eq.refl L := hK.models_set IsEqAxiomᵢ.refl x
  simpa [Theoryᵢ.Eq.refl, val, Matrix.fun_eq_vec_two] using h x (K.rel_refl x) a ha

private lemma eq_symm {a b : K.Carrier} (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x)
    (h : (K.str x).rel Language.Eq.eq ![a, b]) : (K.str x).rel Language.Eq.eq ![b, a] := by
  have h₁ : x ⊩ Theoryᵢ.Eq.symm L := hK.models_set IsEqAxiomᵢ.symm x
  have h₂ := Forces.of_allClosure (φ := (ᵢ“#1 = #0 → #0 = #1” : Semisentenceᵢ L 2)) h₁
    (bv := ![b, a]) (by simp [Fin.forall_fin_two, ha, hb]) x (K.rel_refl x)
  simpa [val, Matrix.fun_eq_vec_two] using h₂ (by simpa [val, Matrix.fun_eq_vec_two] using h)

private lemma eq_val (hbv : ∀ i, bv i ∈ K.Domain x) (hbv' : ∀ i, bv' i ∈ K.Domain x)
    (hfv : ∀ i, fv i ∈ K.Domain x) (h : ∀ i, (K.str x).rel Language.Eq.eq ![bv i, bv' i])
    (t : Semiterm L ξ n) :
    (K.str x).rel Language.Eq.eq ![K.val x bv fv t, K.val x bv' fv t] := by
  induction t with
  | bvar i => exact h i
  | fvar i => exact eq_refl hK (hfv i)
  | @func k f v ih =>
    have h₁ : x ⊩ Theoryᵢ.Eq.funcExt f := hK.models_set (IsEqAxiomᵢ.funcExt f) x
    have h₂ := Forces.of_allClosure h₁
      (bv := Fin.addCases (fun i ↦ K.val x bv fv (v i)) fun i ↦ K.val x bv' fv (v i))
      (Fin.addCases (fun i ↦ by simpa [addCases_addCast] using val_mem hbv hfv (v i))
        fun i ↦ by simpa [addCases_addNat] using val_mem hbv' hfv (v i)) x (K.rel_refl x)
    simpa [val, Matrix.fun_eq_vec_two, Function.comp_def, addCases_addCast, addCases_addNat]
      using h₂ <| by
        simpa [val, Matrix.fun_eq_vec_two, addCases_addCast, addCases_addNat] using ih

/-- In a Kripke model of the equality axioms, two assignments to the bound variables whose values
are equal at a world force the same formulas there. -/
lemma Forces.congr_of_eq {φ : Semiformulaᵢ L ξ n} (hbv : ∀ i, bv i ∈ K.Domain x)
    (hbv' : ∀ i, bv' i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x)
    (h : ∀ i, (K.str x).rel Language.Eq.eq ![bv i, bv' i]) :
    x ⊩[bv|fv] φ ↔ x ⊩[bv'|fv] φ := by
  induction φ using Semiformulaᵢ.rec' generalizing x with
  | @hRel n k R v =>
    have key : ∀ {bv bv' : Fin n → K.Carrier}, (∀ i, bv i ∈ K.Domain x) →
        (∀ i, bv' i ∈ K.Domain x) → (∀ i, (K.str x).rel Language.Eq.eq ![bv i, bv' i]) →
        x ⊩[bv|fv] (.rel R v) → x ⊩[bv'|fv] (.rel R v) := by
      intro bv bv' hbv hbv' h hR
      have h₁ : x ⊩ Theoryᵢ.Eq.relExt R := hK.models_set (IsEqAxiomᵢ.relExt R) x
      have h₂ := Forces.of_allClosure h₁
        (bv := Fin.addCases (fun i ↦ K.val x bv fv (v i)) fun i ↦ K.val x bv' fv (v i))
        (Fin.addCases (fun i ↦ by simpa [addCases_addCast] using val_mem hbv hfv (v i))
          fun i ↦ by simpa [addCases_addNat] using val_mem hbv' hfv (v i)) x (K.rel_refl x)
      have h₃ := h₂ (by
        simpa [val, Matrix.fun_eq_vec_two, addCases_addCast, addCases_addNat] using
          fun i ↦ eq_val hK hbv hbv' hfv h (v i))
        x (K.rel_refl x) (by simpa [val, Function.comp_def, addCases_addCast] using hR)
      simpa [val, Function.comp_def, addCases_addNat] using h₃
    exact ⟨key hbv hbv' h, key hbv' hbv fun i ↦ eq_symm hK (hbv i) (hbv' i) (h i)⟩
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ hbv hbv' hfv h, ihψ hbv hbv' hfv h]
  | hOr φ ψ ihφ ihψ => simp [ihφ hbv hbv' hfv h, ihψ hbv hbv' hfv h]
  | hImp φ ψ ihφ ihψ =>
    simp only [Forces.imply]
    apply forall₂_congr
    intro y hy
    have hbv := fun i ↦ K.domain_monotone hy (hbv i)
    have hbv' := fun i ↦ K.domain_monotone hy (hbv' i)
    have hfv := fun i ↦ K.domain_monotone hy (hfv i)
    have h := fun i ↦ K.rel_monotone hy _ (h i)
    rw [ihφ hbv hbv' hfv h, ihψ hbv hbv' hfv h]
  | hAll φ ih =>
    simp only [Forces.all]
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a ha
    exact ih (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i))
      (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv' i))
      (fun i ↦ K.domain_monotone hy (hfv i))
      (Fin.cases (eq_refl hK ha) fun i ↦ K.rel_monotone hy _ (h i))
  | hExs φ ih =>
    simp only [Forces.ex]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    exact ih (Fin.cases ha hbv) (Fin.cases ha hbv') hfv (Fin.cases (eq_refl hK ha) h)

end FFL.FirstOrder.Kripke.Structure

namespace FFL.FirstOrder.Theoryᵢ

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} [L.Eq] [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)]
  {T : Theoryᵢ L}

/-- A theory containing the equality axioms proves that every formula respects equality, as its
axioms `Theoryᵢ.Eq.relExt` say of the relation symbols. -/
lemma provable_formulaExt (hT : 𝗘𝗤ᵢ L ⊆ T) {m : ℕ} (φ : Semisentenceᵢ L m) :
    T ⊢ ∀¹* ((Matrix.conj fun i : Fin m ↦ ᵢ“#(i.addCast m) = #(i.addNat m)”) 🡒
      (Rew.embSubsts (fun i ↦ #(i.addCast m)) ▹ φ) 🡒
        (Rew.embSubsts (fun i ↦ #(i.addNat m)) ▹ φ)) := by
  apply Theoryᵢ.complete
  intro K hK x
  have hEQ : K ⊧* 𝗘𝗤ᵢ L := hK.of_subset hT
  apply Forces.allClosure
  intro y _ bv hbv z hz h w hw hφ
  have hbv := fun i ↦ K.domain_monotone (K.rel_trans hz hw) (hbv i)
  have heq (i : Fin m) :
      (K.str w).rel Language.Eq.eq ![bv (i.addCast m), bv (i.addNat m)] := by
    have h := K.rel_monotone hw _ <| Forces.matrixConj.mp h i
    simpa [val, Matrix.fun_eq_vec_two] using h
  have key (v : Fin m → Fin (m + m)) :
      w ⊩[bv|Empty.elim] (Rew.embSubsts (fun i ↦ #(v i)) ▹ φ) ↔
        w ⊩[bv ∘ v|Empty.elim] φ := by
    apply (Forces.rew (fun i ↦ by simp) fun i ↦ i.elim).trans
    apply iff_of_eq
    congr 1
    funext i
    exact i.elim
  apply (key _).mpr
  exact (Forces.congr_of_eq hEQ (fun i ↦ hbv _) (fun i ↦ hbv _) (fun i ↦ i.elim) heq).mp <|
    (key _).mp hφ

end FFL.FirstOrder.Theoryᵢ
