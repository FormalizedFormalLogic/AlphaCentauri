module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Translation
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.LK.Interpretation.Basic
public import Foundation.FirstOrder.Incompleteness.Consistency
public import Foundation.Meta.ClProver

/-!
# Internal soundness of a translation
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

section DefinesElement

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

attribute [local simp] Semiformula.shift_substs Semiformula.substs_substs


open scoped FFL.FirstOrder.Arithmetic

variable {L : Language} [L.Encodable] [L.LORDefinable]

section relativizedImp

open _root_.FFL.Entailment

variable {T : Theory L} [T.Δ₁]

/-- `∀ w⃗ (⋀ᵢ (d(wᵢ) ∧ Aᵢ(wᵢ)) → C(w⃗))`, the shape of a translated atomic formula. -/
noncomputable def relativizedImp {k : ℕ} (d : Semiformula V L 1) (A : Fin k → Semiformula V L 1)
    (C : Semiformula V L (0 + k)) : Formula V L :=
  ∀¹^[k] (Matrix.conj (fun i : Fin k ↦
      d.subst ![Semiterm.bvar (i.addCast 0)] ⋏ (A i).subst ![Semiterm.bvar (i.addCast 0)]) 🡒 C)

lemma relativizedImp_imp_relativizedImp {k : ℕ} {H : Formula V L} (d : Semiformula V L 1)
    (A B : Fin k → Semiformula V L 1) (C : Semiformula V L (0 + k))
    (hH : ∀ i, T.internalize V ⊢ H 🡒 ∀¹ (d 🡒 B i 🡒 A i)) :
    T.internalize V ⊢ H 🡒 relativizedImp d A C 🡒 relativizedImp d B C := by
  have h₁ : ∀ i : Fin k, T.internalize V ⊢ Semiformula.shift^[k] H 🡒
      (Semiformula.shift^[k] d).subst ![Semiterm.fvar (i : V)] 🡒
        (Semiformula.shift^[k] (B i)).subst ![Semiterm.fvar (i : V)] 🡒
          (Semiformula.shift^[k] (A i)).subst ![Semiterm.fvar (i : V)] := by
    intro i
    have := TProof.shift_iterate! (hH i) k
    simp only [Semiformula.shift_iterate_imp, Semiformula.shift_iterate_all] at this
    have h₂ := TProof.all_imp_subst (T := T)
      (Semiformula.shift^[k] d 🡒 Semiformula.shift^[k] (B i) 🡒 Semiformula.shift^[k] (A i))
      (Semiterm.fvar (i : V))
    simp only [Semiformula.substs_imp] at h₂
    exact C_trans this h₂
  apply CC_of_CK
  apply TProof.allItr_generalize_imp
  simp only [relativizedImp, Semiformula.shift_iterate_and, Semiformula.shift_iterate_allItr]
  apply C_trans (CKK_of_C' (TProof.allItr_specialize _ fun i ↦ Semiterm.fvar (i : V)))
  simp only [Semiformula.shift_iterate_imp, Semiformula.substs_imp, Semiformula.shift_iterate_conj,
    Semiformula.substs_conj, Semiformula.shift_iterate_and, Semiformula.substs_and,
    Semiformula.subst_shift_iterate_subst_bvar, Fin.addCast_val]
  have h₂ := matrixConj_imp_matrixConj (𝓢 := T.internalize V)
    (v := fun i : Fin k ↦ (Semiformula.shift^[k] d).subst ![Semiterm.fvar (i : V)] ⋏
      (Semiformula.shift^[k] (B i)).subst ![Semiterm.fvar (i : V)])
    (u := fun i : Fin k ↦ (Semiformula.shift^[k] d).subst ![Semiterm.fvar (i : V)] ⋏
      (Semiformula.shift^[k] (A i)).subst ![Semiterm.fvar (i : V)]) fun i ↦ by
    have := h₁ i
    cl_prover [this]
  cl_prover [h₂]

lemma relativizedImp_imp_relativizedImp_of_imp {k : ℕ} (d d' : Semiformula V L 1)
    (A B : Fin k → Semiformula V L 1) (C C' : Semiformula V L (0 + k))
    (hA : ∀ i, T.internalize V ⊢ ∀¹ (d' ⋏ B i 🡒 d ⋏ A i))
    (hC : T.internalize V ⊢ (Semiformula.shift^[k] C).subst (fun i ↦ Semiterm.fvar (i : V)) 🡒
      (Semiformula.shift^[k] C').subst fun i ↦ Semiterm.fvar (i : V)) :
    T.internalize V ⊢ relativizedImp d A C 🡒 relativizedImp d' B C' := by
  have h₁ (i : Fin k) : T.internalize V ⊢
      (Semiformula.shift^[k] d').subst ![Semiterm.fvar (i : V)] ⋏
        (Semiformula.shift^[k] (B i)).subst ![Semiterm.fvar (i : V)] 🡒
      (Semiformula.shift^[k] d).subst ![Semiterm.fvar (i : V)] ⋏
        (Semiformula.shift^[k] (A i)).subst ![Semiterm.fvar (i : V)] := by
    have := TProof.shift_iterate! (hA i) k
    simp only [Semiformula.shift_iterate_imp, Semiformula.shift_iterate_all,
      Semiformula.shift_iterate_and] at this
    have h₂ := TProof.all_imp_subst (T := T)
      (Semiformula.shift^[k] d' ⋏ Semiformula.shift^[k] (B i) 🡒
        Semiformula.shift^[k] d ⋏ Semiformula.shift^[k] (A i)) (Semiterm.fvar (i : V))
    simp only [Semiformula.substs_imp, Semiformula.substs_and] at h₂
    exact h₂ ⨀ this
  apply TProof.allItr_generalize_imp
  simp only [relativizedImp, Semiformula.shift_iterate_allItr]
  apply C_trans (TProof.allItr_specialize _ fun i ↦ Semiterm.fvar (i : V))
  simp only [Semiformula.shift_iterate_imp, Semiformula.substs_imp, Semiformula.shift_iterate_conj,
    Semiformula.substs_conj, Semiformula.shift_iterate_and, Semiformula.substs_and,
    Semiformula.subst_shift_iterate_subst_bvar, Fin.addCast_val]
  have h₂ := matrixConj_imp_matrixConj (𝓢 := T.internalize V) (φ := ⊤)
    (v := fun i : Fin k ↦ (Semiformula.shift^[k] d').subst ![Semiterm.fvar (i : V)] ⋏
      (Semiformula.shift^[k] (B i)).subst ![Semiterm.fvar (i : V)])
    (u := fun i : Fin k ↦ (Semiformula.shift^[k] d).subst ![Semiterm.fvar (i : V)] ⋏
      (Semiformula.shift^[k] (A i)).subst ![Semiterm.fvar (i : V)]) fun i ↦ by
    have := h₁ i
    cl_prover [this]
  cl_prover [h₂, hC]

/-- Replacement of domain-equivalent hypotheses in `relativizedImp`. -/
theorem relativizedImp_congr {k : ℕ} (d : Semiformula V L 1) (A B : Fin k → Semiformula V L 1)
    (C : Semiformula V L (0 + k)) :
    T.internalize V ⊢ Matrix.conj (fun i ↦ ∀¹ (d 🡒 (A i 🡘 B i))) 🡒
      (relativizedImp d A C 🡘 relativizedImp d B C) := by
  have h₁ := relativizedImp_imp_relativizedImp (T := T) d A B C fun i ↦
    C_trans (matrixConj_elim (fun i ↦ ∀¹ (d 🡒 (A i 🡘 B i))) i)
      (all_iff_imp_all_imp_imp_left d (A i) (B i))
  have h₂ := relativizedImp_imp_relativizedImp (T := T) d B A C fun i ↦
    C_trans (matrixConj_elim (fun i ↦ ∀¹ (d 🡒 (A i 🡘 B i))) i)
      (all_iff_imp_all_imp_imp_right d (A i) (B i))
  cl_prover [h₁, h₂]

variable [L.Eq] [𝗘𝗤 L ⪯ T]

/-- If every instance of the domain `d` is provable and `X` is preserved by equal arguments, then
`∀ w⃗ (⋀ᵢ (d(wᵢ) ∧ wᵢ = uᵢ) → X(w⃗))` is provably equivalent to `X(u⃗)`. -/
lemma tprovable_relativizedImp_equal_iff {k : ℕ} (d : Semiformula V L 1)
    (hd : ∀ t : Term V L, T.internalize V ⊢ d.subst ![t]) (u : Fin k → Term V L)
    (X : Semiformula V L k)
    (hX : ∀ (j : ℕ) (s w : Fin k → Term V L), T.internalize V ⊢
      Matrix.conj (fun i ↦ Semiformula.equal (s i) (w i)) 🡒
        (Semiformula.shift^[j] X).subst w 🡒 (Semiformula.shift^[j] X).subst s) :
    T.internalize V ⊢ relativizedImp d (fun i ↦ Semiformula.equal (Semiterm.bvar 0) (u i).bShift)
      (X.subst fun i ↦ Semiterm.bvar (i.addCast 0)) 🡘 X.subst u := by
  have h₁ := TProof.allItr_specialize (T := T) (Matrix.conj (fun i : Fin k ↦
      d.subst ![Semiterm.bvar (i.addCast 0)] ⋏
        (Semiformula.equal (Semiterm.bvar 0) (u i).bShift).subst ![Semiterm.bvar (i.addCast 0)]) 🡒
      X.subst fun i ↦ Semiterm.bvar (i.addCast 0)) (fun j ↦ u (Fin.cast (zero_add k) j))
  simp only [Semiformula.substs_equal, Semiterm.substs_bvar, Matrix.cons_val_fin_one,
    Semiterm.bShift_substs_succ, Matrix.tail_cons, Semiformula.substs_imp, Semiformula.substs_conj,
    Semiformula.substs_and, Semiformula.substs_substs, Matrix.vecMap_cons', Matrix.head_cons,
    Matrix.vecMap_nil, Semiterm.substs_substs, Semiterm.bShift_substs_zero,
    Semiterm.substs_vecMap_bvar] at h₁
  have hc : T.internalize V ⊢ Matrix.conj fun i ↦ d.subst ![u i] ⋏ Semiformula.equal (u i) (u i) :=
    tprovable_conj T fun i ↦ K_intro (hd (u i)) (tprovable_equal_refl T (u i))
  have h₂ : T.internalize V ⊢ X.subst u 🡒 relativizedImp d
      (fun i ↦ Semiformula.equal (Semiterm.bvar 0) (u i).bShift)
      (X.subst fun i ↦ Semiterm.bvar (i.addCast 0)) := by
    unfold relativizedImp
    apply TProof.allItr_generalize_imp
    simp only [Semiformula.shift_iterate_subst, Semiformula.substs_equal, Semiterm.substs_bvar,
      Matrix.cons_val_fin_one, Semiterm.bShift_substs_succ, Matrix.tail_cons,
      Semiformula.shift_iterate_imp, Semiformula.shift_iterate_conj, Semiformula.shift_iterate_and,
      Matrix.vecMap_cons', Matrix.head_cons, Semiterm.shift_iterate_bvar, Matrix.vecMap_nil,
      Semiformula.shift_iterate_equal, Semiterm.shift_iterate_subst_nil,
      Semiterm.shift_iterate_vecMap_bvar, Semiformula.substs_imp, Semiformula.substs_conj,
      Semiformula.substs_and, Semiformula.substs_substs, Fin.addCast_val, Semiterm.subst_nil_subst,
      Semiterm.bShift_substs_zero, Semiterm.substs_vecMap_bvar]
    have h₃ := hX k (fun i ↦ Semiterm.fvar ((i : ℕ) : V)) (fun i ↦ Semiterm.shift^[k] (u i))
    have h₄ := matrixConj_imp_matrixConj (𝓢 := T.internalize V) (φ := ⊤)
      (v := fun i : Fin k ↦ (Semiformula.shift^[k] d).subst ![Semiterm.fvar ((i : ℕ) : V)] ⋏
        Semiformula.equal (Semiterm.fvar ((i : ℕ) : V)) (Semiterm.shift^[k] (u i)))
      (u := fun i : Fin k ↦
        Semiformula.equal (Semiterm.fvar ((i : ℕ) : V)) (Semiterm.shift^[k] (u i)))
      fun i ↦ by cl_prover
    cl_prover [h₃, h₄]
  unfold relativizedImp at h₂ ⊢
  simp only [Semiformula.substs_equal, Semiterm.substs_bvar, Matrix.cons_val_fin_one,
    Semiterm.bShift_substs_succ, Matrix.tail_cons] at h₂ ⊢
  cl_prover [h₁, h₂, hc]

end relativizedImp

section defines

variable {T : Theory L} [T.Δ₁]

section funcGraph

open _root_.FFL.Entailment

/-- `∀ w⃗ (⋀ᵢ (d(wᵢ) ∧ Aᵢ(wᵢ)) → γ(z, w⃗))` with `z` the outer variable. -/
noncomputable def funcGraph {k : ℕ} (d : Semiformula V L 1) (A : Fin k → Semiformula V L 1)
    (γ : Semiformula V L (k + 1)) : Semiformula V L 1 :=
  ∀¹^[k] (Matrix.conj (fun i : Fin k ↦
      d.subst ![Semiterm.bvar (i.addCast 1)] ⋏ (A i).subst ![Semiterm.bvar (i.addCast 1)]) 🡒
    γ.subst (Semiterm.bvar (Fin.cast (Nat.add_comm k 1) (Fin.last k)) :>
      fun i ↦ Semiterm.bvar (i.addCast 1)))

lemma shift_funcGraph {k : ℕ} (d : Semiformula V L 1) (A : Fin k → Semiformula V L 1)
    (γ : Semiformula V L (k + 1)) :
    (funcGraph d A γ).shift = funcGraph d.shift (fun i ↦ (A i).shift) γ.shift := by
  simp [funcGraph]

lemma allItr_subst_fvar {k : ℕ} (c : V) (B : Semiformula V L (1 + k)) :
    (∀¹^[k] B).subst ![Semiterm.fvar c] =
      ∀¹^[k] (B.subst fun j : Fin (1 + k) ↦
        if h : (j : ℕ) < k then Semiterm.bvar ((⟨j, h⟩ : Fin k).addCast 0)
          else Semiterm.fvar c) := by
  induction k with
  | zero =>
    rw [allItr_zero]
    congr 1
    funext j
    obtain rfl := Subsingleton.elim j 0
    simp
  | succ k ih =>
    rw [allItr_succ, allItr_succ, ih, Semiformula.substs_all]
    congr 3
    funext j
    cases j using Fin.cases with
    | zero => simp [Fin.ext_iff]
    | succ i =>
      by_cases hi : (i : ℕ) < k
      · simp [hi, Semiterm.bShift_bvar, Fin.ext_iff]
      · simp [hi]

lemma funcGraph_subst_fvar {k : ℕ} (c : V) (d : Semiformula V L 1)
    (A : Fin k → Semiformula V L 1) (γ : Semiformula V L (k + 1)) :
    (funcGraph d A γ).subst ![Semiterm.fvar c] =
      relativizedImp d A (γ.subst (Semiterm.fvar c :> fun i : Fin k ↦
        Semiterm.bvar (i.addCast 0))) := by
  unfold funcGraph relativizedImp
  rw [allItr_subst_fvar]
  congr 1
  simp

/-- Replacement of domain-equivalent hypotheses in `funcGraph`. -/
theorem funcGraph_congr {k : ℕ} (d : Semiformula V L 1) (A B : Fin k → Semiformula V L 1)
    (γ : Semiformula V L (k + 1)) :
    T.internalize V ⊢ Matrix.conj (fun i ↦ ∀¹ (d 🡒 (A i 🡘 B i))) 🡒
      ∀¹ (funcGraph d A γ 🡘 funcGraph d B γ) := by
  apply TProof.generalize_imp
  simp only [Semiformula.free, Semiformula.shift_conj, Semiformula.shift_all,
    Semiformula.shift_imp, Semiformula.shift_iff, shift_funcGraph, Semiformula.substs_imply,
    funcGraph_subst_fvar]
  exact relativizedImp_congr (T := T) d.shift (fun i ↦ (A i).shift) (fun i ↦ (B i).shift) _

end funcGraph

section definesElement

open _root_.FFL.Entailment

variable [L.Eq]

/-- The matrix `d(y) ∧ ∀ z (d(z) → (A(z) ↔ z = y))` of `definesElement`. -/
noncomputable def definesElementBody (d A : Semiformula V L 1) : Semiformula V L 1 :=
  d ⋏ (∀¹ (d.subst ![Semiterm.bvar 0] 🡒
    (A.subst ![Semiterm.bvar 0] 🡘 Semiformula.equal (Semiterm.bvar 0) (Semiterm.bvar 1))))

/-- `∃ y (d(y) ∧ ∀ z (d(z) → (A(z) ↔ z = y)))`: `A` defines a unique element of `d`. -/
noncomputable def definesElement (d A : Semiformula V L 1) : Formula V L :=
  ∃¹ definesElementBody d A

/-- The matrix `d(z) → (A(z) ↔ z = c)` of the uniqueness clause of `definesElement`. -/
noncomputable def uniqueAt (d A : Semiformula V L 1) (c : V) : Semiformula V L 1 :=
  d 🡒 (A 🡘 Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar c))

@[simp]
lemma shift_uniqueAt (d A : Semiformula V L 1) (c : V) :
    (uniqueAt d A c).shift = uniqueAt d.shift A.shift (c + 1) := by
  simp [uniqueAt]

@[simp]
lemma shift_definesElementBody (d A : Semiformula V L 1) :
    (definesElementBody d A).shift = definesElementBody d.shift A.shift := by
  simp [definesElementBody]

lemma shift_iterate_definesElementBody (d A : Semiformula V L 1) (k : ℕ) :
    Semiformula.shift^[k] (definesElementBody d A) =
      definesElementBody (Semiformula.shift^[k] d) (Semiformula.shift^[k] A) :=
  Function.Semiconj₂.iterate (op := definesElementBody) shift_definesElementBody k d A

lemma definesElementBody_subst_fvar (d A : Semiformula V L 1) (c : V) :
    ((definesElementBody d A).subst ![Semiterm.fvar c] : Formula V L) =
      d.subst ![Semiterm.fvar c] ⋏ (∀¹ (uniqueAt d A c)) := by
  simp [definesElementBody, uniqueAt]

lemma definesElementBody_free (d A : Semiformula V L 1) :
    (definesElementBody d A).free = d.free ⋏ (∀¹ (uniqueAt d.shift A.shift 0)) := by
  simp [Semiformula.free, definesElementBody_subst_fvar]

lemma tprovable_unique_specialize (d A : Semiformula V L 1) (c y : V) :
    T.internalize V ⊢ ∀¹ (uniqueAt d A c) 🡒
      d.subst ![Semiterm.fvar y] 🡒
        (A.subst ![Semiterm.fvar y] 🡘 Semiformula.equal (Semiterm.fvar y) (Semiterm.fvar c)) := by
  simpa [uniqueAt] using TProof.all_imp_subst (T := T) (uniqueAt d A c) (Semiterm.fvar y)

theorem definesElement_exists (d A : Semiformula V L 1) [𝗘𝗤 L ⪯ T] :
    T.internalize V ⊢ definesElement d A 🡒 ∃¹ (d ⋏ A) := by
  unfold definesElement
  apply FiniteContext.emptyPrf <| TProof.exs_imp_exs! (Γ := []) <| FiniteContext.of ?_
  have h₁ : T.internalize V ⊢ ∀¹ (uniqueAt d.shift A.shift 0) 🡒
        d.free 🡒 (A.free 🡘 Semiformula.equal (Semiterm.fvar 0) (Semiterm.fvar 0)) :=
    tprovable_unique_specialize d.shift A.shift 0 0
  have h₂ := tprovable_equal_refl (S := T) (Semiterm.fvar (0 : V))
  rw [definesElementBody_free, Semiformula.free_and]
  cl_prover [h₁, h₂]

omit [L.Eq] in
private lemma uniq_combine {Hq Dx Ax Dz Az Exc Ecx Ezc Ezx : Formula V L}
    (h₁ : T.internalize V ⊢ Hq 🡒 Dz 🡒 (Az 🡘 Ezc))
    (h₂ : T.internalize V ⊢ Hq 🡒 Dx 🡒 (Ax 🡘 Exc))
    (h₃ : T.internalize V ⊢ Exc 🡒 Ecx)
    (h₄ : T.internalize V ⊢ Ezc ⋏ Ecx 🡒 Ezx)
    (h₅ : T.internalize V ⊢ Ezx ⋏ Exc 🡒 Ezc) :
    T.internalize V ⊢ Hq 🡒 Dx 🡒 Ax 🡒 Dz 🡒 (Az 🡘 Ezx) := by
  have k₁ : T.internalize V ⊢ Hq 🡒 Dx 🡒 Ax 🡒 Exc := by cl_prover 128 [h₂]
  have k₂ : T.internalize V ⊢ Hq 🡒 Dz 🡒 (Az 🡒 Ezc) := by cl_prover 128 [h₁]
  have k₃ : T.internalize V ⊢ Hq 🡒 Dz 🡒 (Ezc 🡒 Az) := by cl_prover 128 [h₁]
  have g₁ : T.internalize V ⊢ Hq 🡒 Dx 🡒 Ax 🡒 Dz 🡒 (Az 🡒 Ezx) := by
    cl_prover 128 [k₁, k₂, h₃, h₄]
  have g₂ : T.internalize V ⊢ Hq 🡒 Dx 🡒 Ax 🡒 Dz 🡒 (Ezx 🡒 Az) := by
    cl_prover 128 [k₁, k₃, h₅]
  cl_prover 128 [g₁, g₂]

omit [L.Eq] in
private lemma conj_of_curry {P Q R S : Formula V L} (h : T.internalize V ⊢ P 🡒 Q 🡒 R 🡒 S) :
    T.internalize V ⊢ (P ⋏ Q ⋏ R) 🡒 S := by
  cl_prover [h]

omit [L.Eq] in
private lemma conj_of_curry_swap {P Q R S : Formula V L}
    (h : T.internalize V ⊢ P 🡒 Q 🡒 R 🡒 S) : T.internalize V ⊢ (Q ⋏ R) 🡒 (P 🡒 S) := by
  cl_prover [h]

lemma definesElement_imp_theta (d A : Semiformula V L 1) [𝗘𝗤 L ⪯ T] (c x : V) :
    T.internalize V ⊢ ∀¹ (uniqueAt d A c) 🡒 d.subst ![Semiterm.fvar x] 🡒
      A.subst ![Semiterm.fvar x] 🡒 ∀¹ (uniqueAt d A x) := by
  have key : T.internalize V ⊢ ((∀¹ (uniqueAt d A c)) ⋏ d.subst ![Semiterm.fvar x] ⋏
      A.subst ![Semiterm.fvar x]) 🡒 ∀¹ (uniqueAt d A x) := by
    apply TProof.generalize_imp
    have h := uniq_combine (tprovable_unique_specialize (T := T) d.shift A.shift (c + 1) 0)
      (tprovable_unique_specialize (T := T) d.shift A.shift (c + 1) (x + 1))
      (tprovable_equal_symm_imp T (Semiterm.fvar (x + 1)) (Semiterm.fvar (c + 1)))
      (tprovable_equal_trans_imp T (Semiterm.fvar 0) (Semiterm.fvar (c + 1))
        (Semiterm.fvar (x + 1)))
      (tprovable_equal_trans_imp T (Semiterm.fvar 0) (Semiterm.fvar (x + 1))
        (Semiterm.fvar (c + 1)))
    simpa [Semiformula.free, uniqueAt] using conj_of_curry h
  cl_prover [key]

theorem definesElement_iff_equal (d A : Semiformula V L 1) (b : V) [𝗘𝗤 L ⪯ T] :
    T.internalize V ⊢ definesElement d A 🡒 d.subst ![Semiterm.fvar b] 🡒
      A.subst ![Semiterm.fvar b] 🡒 ∀¹ (uniqueAt d A b) := by
  have hi := definesElement_imp_theta (T := T) d.shift A.shift 0 (b + 1)
  apply TProof.exs_imp_of_free
  rw [definesElementBody_free]
  have : T.internalize V ⊢ (d.free ⋏ (∀¹ (uniqueAt d.shift A.shift 0))) 🡒
      (d.shift.subst ![Semiterm.fvar (b + 1)] 🡒 A.shift.subst ![Semiterm.fvar (b + 1)] 🡒
        ∀¹ (uniqueAt d.shift A.shift (b + 1))) := by
    cl_prover [hi]
  simpa using this

/-- The conjunction of the witnessed definitions `definesElementBody d (A i)` at `c i`. -/
noncomputable def witnessConj (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c : Fin k → V) : Formula V L :=
  Matrix.conj (fun i ↦ (definesElementBody d (A i)).subst ![Semiterm.fvar (c i)])

lemma witnessConj_dA [𝗘𝗤 L ⪯ T] (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c : Fin k → V) :
    T.internalize V ⊢ witnessConj d A c 🡒
      Matrix.conj (fun i ↦
        d.subst ![Semiterm.fvar (c i)] ⋏ (A i).subst ![Semiterm.fvar (c i)]) := by
  apply matrixConj_intro
  intro i
  have h₁ := matrixConj_elim (𝓢 := T.internalize V)
    (fun i ↦ (definesElementBody d (A i)).subst ![Semiterm.fvar (c i)]) i
  rw [definesElementBody_subst_fvar] at h₁
  have h₂ := tprovable_unique_specialize (T := T) d (A i) (c i) (c i)
  have h₃ := tprovable_equal_refl (S := T) (Semiterm.fvar (c i))
  cl_prover [h₁, h₂, h₃]

@[simp]
private lemma cast_zero_add_addCast {k : ℕ} (i : Fin k) :
    Fin.cast (Nat.zero_add k) (Fin.addCast 0 i) = i := rfl

lemma funcGraph_specialize_witness [𝗘𝗤 L ⪯ T] {k : ℕ} (d : Semiformula V L 1)
    (γ : Semiformula V L (k + 1)) (A : Fin k → Semiformula V L 1) (z : V) (c : Fin k → V) :
    T.internalize V ⊢ (funcGraph d A γ).subst ![Semiterm.fvar z] 🡒
      (Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (c i)] ⋏ (A i).subst ![Semiterm.fvar (c i)]) 🡒
        γ.subst (Semiterm.fvar z :> fun i ↦ Semiterm.fvar (c i))) := by
  rw [funcGraph_subst_fvar]
  unfold relativizedImp
  have h₁ := TProof.allItr_specialize (T := T)
    (Matrix.conj (fun i : Fin k ↦ d.subst ![Semiterm.bvar (i.addCast 0)] ⋏
      (A i).subst ![Semiterm.bvar (i.addCast 0)]) 🡒
        γ.subst (Semiterm.fvar z :> fun i : Fin k ↦ Semiterm.bvar (i.addCast 0)))
    (fun i : Fin (0 + k) ↦ Semiterm.fvar (c (Fin.cast (Nat.zero_add k) i)))
  simpa using h₁

omit [L.Eq] in
lemma witnessConj_dom (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c : Fin k → V) :
    T.internalize V ⊢
      Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (c i)] ⋏ (A i).subst ![Semiterm.fvar (c i)]) 🡒
        Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (c i)]) := by
  apply matrixConj_intro
  intro i
  have h₁ := matrixConj_elim (𝓢 := T.internalize V)
    (fun i ↦ d.subst ![Semiterm.fvar (c i)] ⋏ (A i).subst ![Semiterm.fvar (c i)]) i
  cl_prover [h₁]

lemma witness_eq_mem [𝗘𝗤 L ⪯ T] (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c w : Fin k → V) (i : Fin k) :
    T.internalize V ⊢ witnessConj d A c 🡒
      (d.subst ![Semiterm.fvar (w i)] ⋏ (A i).subst ![Semiterm.fvar (w i)]) 🡒
        Semiformula.equal (Semiterm.fvar (c i)) (Semiterm.fvar (w i)) := by
  have h₁ := matrixConj_elim (𝓢 := T.internalize V)
    (fun i ↦ (definesElementBody d (A i)).subst ![Semiterm.fvar (c i)]) i
  rw [definesElementBody_subst_fvar] at h₁
  have h₂ := tprovable_unique_specialize (T := T) d (A i) (c i) (w i)
  have h₃ := tprovable_equal_symm_imp (S := T) (Semiterm.fvar (w i)) (Semiterm.fvar (c i))
  cl_prover [h₁, h₂, h₃]

@[simp]
lemma shift_iterate_equal {n : ℕ} (s t : Semiterm V L n) (k : ℕ) :
    Semiformula.shift^[k] (Semiformula.equal s t) =
      Semiformula.equal (Semiterm.shift^[k] s) (Semiterm.shift^[k] t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

@[simp]
lemma shift_witnessConj (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c : Fin k → V) :
    (witnessConj d A c).shift = witnessConj d.shift (fun i ↦ (A i).shift) (fun i ↦ c i + 1) := by
  simp [witnessConj]

lemma shift_iterate_witnessConj (d : Semiformula V L 1) {k : ℕ} (A : Fin k → Semiformula V L 1)
    (c : Fin k → V) (n : ℕ) :
    Semiformula.shift^[n] (witnessConj d A c) =
      witnessConj (Semiformula.shift^[n] d) (fun i ↦ Semiformula.shift^[n] (A i))
        (fun i ↦ c i + (n : V)) := by
  simp [witnessConj, shift_iterate_definesElementBody, Semiformula.shift_iterate_subst]

section funcGraphWitness

variable [𝗘𝗤 L ⪯ T] {k : ℕ} (d : Semiformula V L 1) (γ : Semiformula V L (k + 1))
  (hd : d.shift = d) (hγ : γ.shift = γ) (A : Fin k → Semiformula V L 1)
  (huniq : ∀ (y z : Term V L) (w : Fin k → Term V L), T.internalize V ⊢
    Matrix.conj (fun i ↦ d.subst ![w i]) ⋏ d.subst ![y] ⋏ d.subst ![z] ⋏
      γ.subst (y :> w) ⋏ γ.subst (z :> w) 🡒 Semiformula.equal y z)
  (hcongr : ∀ (y z : Term V L) (w w' : Fin k → Term V L), T.internalize V ⊢
    Semiformula.equal y z ⋏ Matrix.conj (fun i ↦ Semiformula.equal (w i) (w' i)) 🡒
      γ.subst (y :> w) 🡒 γ.subst (z :> w'))

include hcongr in
lemma back_core (c w : Fin k → V) (e z : V) :
    T.internalize V ⊢ witnessConj d A c 🡒 γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒
      Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e) 🡒
        Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (w i)] ⋏ (A i).subst ![Semiterm.fvar (w i)]) 🡒
          γ.subst (Semiterm.fvar z :> fun i ↦ Semiterm.fvar (w i)) := by
  have hcon : T.internalize V ⊢
      (witnessConj d A c ⋏ Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (w i)] ⋏
        (A i).subst ![Semiterm.fvar (w i)])) 🡒
          Matrix.conj (fun i ↦ Semiformula.equal (Semiterm.fvar (c i)) (Semiterm.fvar (w i))) := by
    apply matrixConj_intro
    intro i
    have h₁ := matrixConj_elim (𝓢 := T.internalize V) (fun i ↦ d.subst ![Semiterm.fvar (w i)] ⋏
      (A i).subst ![Semiterm.fvar (w i)]) i
    have h₂ := witness_eq_mem (T := T) d A c w i
    cl_prover [h₁, h₂]
  have hsymm := tprovable_equal_symm_imp (S := T) (Semiterm.fvar z) (Semiterm.fvar e)
  have hc := hcongr (Semiterm.fvar e) (Semiterm.fvar z) (fun i ↦ Semiterm.fvar (c i))
    (fun i ↦ Semiterm.fvar (w i))
  cl_prover [hcon, hsymm, hc]

include hd hγ hcongr in
lemma back_funcGraph (c : Fin k → V) (e z : V) :
    T.internalize V ⊢ witnessConj d A c 🡒 γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒
      Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e) 🡒
        (funcGraph d A γ).subst ![Semiterm.fvar z] := by
  rw [funcGraph_subst_fvar]
  unfold relativizedImp
  have key : T.internalize V ⊢
      (witnessConj d A c ⋏ γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) ⋏
        Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e)) 🡒
        ∀¹^[k] (Matrix.conj (fun i : Fin k ↦ d.subst ![Semiterm.bvar (i.addCast 0)] ⋏
          (A i).subst ![Semiterm.bvar (i.addCast 0)]) 🡒
            γ.subst (Semiterm.fvar z :> fun i : Fin k ↦ Semiterm.bvar (i.addCast 0))) := by
    apply TProof.allItr_generalize_imp (k := k)
    have hb := back_core (T := T) d γ (fun i ↦ Semiformula.shift^[k] (A i)) hcongr
      (fun i ↦ c i + (k : V)) (fun i : Fin k ↦ (i : V)) (e + k) (z + k)
    have hd' := Function.iterate_fixed hd k
    have hγ' := Function.iterate_fixed hγ k
    simpa [shift_iterate_witnessConj, hd', hγ'] using conj_of_curry hb
  cl_prover [key]

include huniq in
lemma front_core (c : Fin k → V) (z e : V) :
    T.internalize V ⊢ witnessConj d A c 🡒 (funcGraph d A γ).subst ![Semiterm.fvar z] 🡒
      d.subst ![Semiterm.fvar z] 🡒 d.subst ![Semiterm.fvar e] 🡒
        γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒
          Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e) := by
  have hsp := funcGraph_specialize_witness (T := T) d γ A z c
  have hdA := witnessConj_dA (T := T) d A c
  have hD := witnessConj_dom (T := T) d A c
  have hu := huniq (Semiterm.fvar z) (Semiterm.fvar e) (fun i ↦ Semiterm.fvar (c i))
  cl_prover [hu, hsp, hdA, hD]

include hd hγ huniq hcongr in
lemma funcGraph_iff_equal (c : Fin k → V) (e z : V) :
    T.internalize V ⊢ witnessConj d A c 🡒 d.subst ![Semiterm.fvar e] 🡒
      γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒 d.subst ![Semiterm.fvar z] 🡒
        ((funcGraph d A γ).subst ![Semiterm.fvar z] 🡘
          Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e)) := by
  have f := front_core (T := T) d γ A huniq c z e
  have b := back_funcGraph (T := T) d γ hd hγ A hcongr c e z
  have fwd : T.internalize V ⊢ witnessConj d A c 🡒 d.subst ![Semiterm.fvar e] 🡒
      γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒 d.subst ![Semiterm.fvar z] 🡒
        ((funcGraph d A γ).subst ![Semiterm.fvar z] 🡒
          Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e)) := by
    cl_prover 128 [f]
  have bwd : T.internalize V ⊢ witnessConj d A c 🡒 d.subst ![Semiterm.fvar e] 🡒
      γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒 d.subst ![Semiterm.fvar z] 🡒
        (Semiformula.equal (Semiterm.fvar z) (Semiterm.fvar e) 🡒
          (funcGraph d A γ).subst ![Semiterm.fvar z]) := by
    cl_prover 128 [b]
  cl_prover 128 [fwd, bwd]

include hd hγ huniq hcongr in
lemma witness_body_imp (c : Fin k → V) (e : V) :
    T.internalize V ⊢ (witnessConj d A c ⋏ d.subst ![Semiterm.fvar e] ⋏
      γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i))) 🡒
        (∀¹ (d 🡒 (funcGraph d A γ 🡘 Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar e)))) := by
  apply TProof.generalize_imp
  have hz := funcGraph_iff_equal (T := T) d γ hd hγ (fun i ↦ (A i).shift) huniq hcongr
    (fun i ↦ c i + 1) (e + 1) 0
  have hΦ : (funcGraph d A γ).shift = funcGraph d (fun i ↦ (A i).shift) γ := by
    rw [shift_funcGraph, hd, hγ]
  simpa [Semiformula.free, hd, hγ, hΦ] using conj_of_curry hz

include hd hγ huniq hcongr in
lemma exists_body (c : Fin k → V) (e : V) :
    T.internalize V ⊢ witnessConj d A c 🡒 d.subst ![Semiterm.fvar e] 🡒
      γ.subst (Semiterm.fvar e :> fun i ↦ Semiterm.fvar (c i)) 🡒
        ∃¹ definesElementBody d (funcGraph d A γ) := by
  have s₂ := witness_body_imp (T := T) d γ hd hγ A huniq hcongr c e
  have intro := TProof.subst_imp_exs (T := T) (definesElementBody d (funcGraph d A γ))
    (Semiterm.fvar e)
  rw [definesElementBody_subst_fvar] at intro
  cl_prover 128 [s₂, intro]

include hd hγ huniq hcongr in
lemma free_premise (c : Fin k → V) :
    T.internalize V ⊢
      (d ⋏ γ.subst (Semiterm.bvar 0 :> fun i ↦ (Semiterm.fvar (c i) : Semiterm V L 1))).free 🡒
        (witnessConj d A c 🡒 ∃¹ definesElementBody d (funcGraph d A γ)).shift := by
  have ex := exists_body (T := T) d γ hd hγ (fun i ↦ (A i).shift) huniq hcongr
    (fun i ↦ c i + 1) 0
  simpa [Semiformula.free, hd, hγ, shift_funcGraph] using conj_of_curry_swap ex

include hd hγ huniq hcongr in
theorem definesElement_funcGraph
    (hex : ∀ w : Fin k → Term V L, T.internalize V ⊢
      Matrix.conj (fun i ↦ d.subst ![w i]) 🡒
        ∃¹ (d ⋏ γ.subst (Semiterm.bvar 0 :> fun i ↦ (w i).bShift)))
    (c : Fin k → V) :
    T.internalize V ⊢
      Matrix.conj (fun i ↦ (definesElementBody d (A i)).subst ![Semiterm.fvar (c i)]) 🡒
        definesElement d (funcGraph d A γ) := by
  have h1 : T.internalize V ⊢ Matrix.conj (fun i ↦ d.subst ![Semiterm.fvar (c i)]) 🡒
      ∃¹ (d ⋏ γ.subst (Semiterm.bvar 0 :> fun i ↦ (Semiterm.fvar (c i) : Semiterm V L 1))) := by
    simpa using hex (fun i ↦ Semiterm.fvar (c i))
  have S1 : T.internalize V ⊢ witnessConj d A c 🡒
      ∃¹ (d ⋏ γ.subst (Semiterm.bvar 0 :> fun i ↦ (Semiterm.fvar (c i) : Semiterm V L 1))) := by
    have h₂ := witnessConj_dA (T := T) d A c
    have h₃ := witnessConj_dom (T := T) d A c
    cl_prover 128 [h1, h₂, h₃]
  have hex2 := TProof.exs_imp_of_free (T := T)
    (φ := d ⋏ γ.subst (Semiterm.bvar 0 :> fun i ↦ (Semiterm.fvar (c i) : Semiterm V L 1)))
    (R := witnessConj d A c 🡒 ∃¹ definesElementBody d (funcGraph d A γ))
    (free_premise (T := T) d γ hd hγ A huniq hcongr c)
  unfold definesElement
  cl_prover 128 [S1, hex2]

end funcGraphWitness

end definesElement

end defines

end

end DefinesElement

section ValueLemma

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

attribute [local simp] Semiformula.substs_substs



/-! ## Translation of typed formulas -/

section typedShapes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] {tbl : V}

/-- The coded translation of a closed typed term, as a typed formula in one variable. -/
noncomputable def varEqualT (hT : IsTable L₁ L₂ tbl) (t : Term V L₂) : Semiformula V L₁ 1 :=
  ⟨varEqual L₁ L₂ tbl t.val, by simpa using IsSemiformula.varEqual hT t.isSemiterm⟩

@[simp]
lemma varEqualT_val (hT : IsTable L₁ L₂ tbl) (t : Term V L₂) :
    (varEqualT hT t).val = varEqual L₁ L₂ tbl t.val := rfl

lemma varEqualT_fvar (hT : IsTable L₁ L₂ tbl) (x : V) :
    varEqualT hT (Semiterm.fvar x) =
      Semiformula.rel (Language.Eq.eq : L₁.Rel 2) ![Semiterm.bvar 0, Semiterm.fvar x] := by
  ext
  simp [varEqual_fvar]
  rfl

omit [L₁.Eq] in
lemma val_bvar_addCast_vec {k l : ℕ} :
    SemitermVec.val (fun i : Fin k ↦ (Semiterm.bvar (i.addCast l) : Semiterm V L₁ (l + k))) =
      bvarVec 0 (k : V) := by
  rw [bvarVec_zero_eq_matrixToVec (L := L₁) l k]
  rfl

lemma varEqualVec_typed (hT : IsTable L₁ L₂ tbl) {k : ℕ} (v : Fin k → Term V L₂) :
    varEqualVec L₁ L₂ tbl k (SemitermVec.val v) = matrixToVec fun i ↦ (varEqualT hT (v i)).val := by
  change varEqualVec L₁ L₂ tbl k (matrixToVec fun i ↦ (v i).val) = _
  have hv : IsUTermVec L₂ (k : V) (matrixToVec fun i ↦ (v i).val) :=
    (SemitermVec.isSemitermVec v).isUTerm
  rw [eq_matrixToVec_iff]
  constructor
  · exact (len_varEqualVec hv).symm
  · intro i
    rw [nth_varEqualVec (i := (i : V)) hv (by simp)]
    simp

omit [L₁.Eq] in
lemma domainAt_typed {n k : ℕ} (d : Semiformula V L₁ 1) (hd : d.val = tableDomain tbl)
    (i : Fin k) : domainAt L₁ tbl (i : V) = (d.subst ![Semiterm.bvar (i.addCast n)]).val := by
  rw [Semiformula.val_substs, hd, domainAt]
  simp

omit [L₁.Eq] in
lemma relocate_typed {n k : ℕ} (s : V) (A : Semiformula V L₁ 1) (i : Fin k) :
    relocate L₁ (i : V) s A.val = (A.subst ![Semiterm.bvar (i.addCast n)]).val := by
  rw [relocate_eq_subst (L := L₁) (n := 0) (by simp),
    Semiformula.val_substs]
  simp

omit [L₁.Eq] in
lemma guardVec_typed {n k : ℕ} (s : V) (d : Semiformula V L₁ 1) (hd : d.val = tableDomain tbl)
    (A : Fin k → Semiformula V L₁ 1) :
    guardVec L₁ tbl s (matrixToVec fun i ↦ (A i).val) k =
      matrixToVec fun i ↦ (d.subst ![Semiterm.bvar (i.addCast n)] ⋏
        (A i).subst ![Semiterm.bvar (i.addCast n)]).val := by
  rw [eq_matrixToVec_iff]
  constructor
  · simp
  · intro i
    rw [nth_guardVec _ _ _ _ _ (by simp), matrixToVec_nth, Semiformula.val_and,
      domainAt_typed d hd, relocate_typed]

section table

variable (hT : IsTable L₁ L₂ tbl)

lemma funcTail_typed {k : ℕ} (F : L₂.Func k) :
    funcTail L₁ tbl (k : V) (⌜F⌝ : V) =
      ((hT.funcT F).subst (Semiterm.bvar (Fin.cast (Nat.add_comm k 1) (Fin.last k)) :>
        fun i : Fin k ↦ Semiterm.bvar (i.addCast 1))).val := by
  have hw : SemitermVec.val (Semiterm.bvar (Fin.cast (Nat.add_comm k 1) (Fin.last k)) :>
      fun i : Fin k ↦ (Semiterm.bvar (i.addCast 1) : Semiterm V L₁ (1 + k))) =
        ^#(k : V) ∷ bvarVec 0 (k : V) := by
    rw [SemitermVec.val_cons, val_bvar_addCast_vec]
    simp
  rw [funcTail, Semiformula.val_substs, hw]
  rfl

lemma tableRel_typed {k : ℕ} (R : L₂.Rel k) :
    tableRel tbl (k : V) (⌜R⌝ : V) =
      ((hT.relT R).subst (fun i : Fin k ↦ Semiterm.bvar (i.addCast 0))).val := by
  rw [Semiformula.val_substs, val_bvar_addCast_vec]
  symm
  exact subst_eq_self (hT.relT R).isSemiformula (IsSemitermVec.bvarVec (by simp))
    (fun i hi ↦ by simp [nth_bvarVec _ _ _ hi])

lemma varEqualT_func {k : ℕ} (F : L₂.Func k) (v : Fin k → Term V L₂) :
    varEqualT hT (Semiterm.func F v) =
      funcGraph hT.domT (fun i ↦ varEqualT hT (v i)) (hT.funcT F) := by
  ext
  rw [varEqualT_val, Semiterm.func_val, varEqual_func (f := (⌜F⌝ : V)) (by simp)
    (SemitermVec.isUTermVec v), varEqualVec_typed hT v,
    guardVec_typed (A := fun i ↦ varEqualT hT (v i)) (d := hT.domT) (n := 1) (k + 1 : V) rfl,
    funcGraph, val_allItr_imp_conj, funcTail_typed hT F]

lemma translate_rel_typed {k : ℕ} (R : L₂.Rel k) (v : Fin k → Term V L₂) :
    translate L₁ L₂ tbl (Semiformula.rel R v : Formula V L₂).val =
      (relativizedImp hT.domT (fun i ↦ varEqualT hT (v i))
        ((hT.relT R).subst (fun i ↦ Semiterm.bvar (i.addCast 0)))).val := by
  rw [Semiformula.rel_val, translate_rel (by simp) (SemitermVec.isUTermVec v), translateRel,
    varEqualVec_typed hT v, guardVec_typed (A := fun i ↦ varEqualT hT (v i))
      (d := hT.domT) (n := 0) (k : V) rfl,
    tableRel_typed hT R, relativizedImp, val_allItr_imp_conj]

end table

end typedShapes

/-! ## Derivability of the defining formulas -/

section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section definesCode

variable (L : Language) [L.Encodable] [L.LORDefinable] [L.Eq]

/-- The code of `definesElement`. -/
noncomputable def definesCode (d e : V) : V :=
  ^∃ (d ^⋏ ^∀ (imp L (subst L ?[^#0] d) (iff L (subst L ?[^#0] e)
    (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#0, ^#1]))))

instance definesCode.definable : 𝚺ᴬ₁-Function₂[V] definesCode L := by
  definability

end definesCode

section definesElementVal

variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]

lemma definesElement_val (d A : Semiformula V L 1) :
    (definesElement d A).val = definesCode L d.val A.val := by
  simp only [definesElement, definesElementBody, definesCode, Semiformula.val_exs,
    Semiformula.val_and, Semiformula.val_all, Semiformula.val_imp, Semiformula.val_iff,
    Semiformula.val_substs]
  simp [Semiformula.equal]
  rfl

end definesElementVal

section fvar

variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq] {T : Theory L} [T.Δ₁]

lemma tprovable_definesElement_fvar [𝗘𝗤 L ⪯ T] (d : Semiformula V L 1) (x : V) :
    T.internalize V ⊢ d.subst ![Semiterm.fvar x] 🡒
      definesElement d
        (Semiformula.rel (Language.Eq.eq : L.Rel 2) ![Semiterm.bvar 0, Semiterm.fvar x]) := by
  change T.internalize V ⊢ d.subst ![Semiterm.fvar x] 🡒
    definesElement d (Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar x))
  have h₁ : T.internalize V ⊢
      ∀¹ (uniqueAt d (Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar x)) x) := by
    apply TProof.all!
    simp only [uniqueAt, Semiformula.free_imp, Semiformula.free_iff]
    cl_prover
  have h₂ : T.internalize V ⊢ d.subst ![Semiterm.fvar x] 🡒
      (definesElementBody d (Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar x))).subst
        ![Semiterm.fvar x] := by
    rw [definesElementBody_subst_fvar]
    cl_prover [h₁]
  have h₃ := TProof.subst_imp_exs (T := T)
    (definesElementBody d (Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar x)))
    (Semiterm.fvar x)
  unfold definesElement
  cl_prover [h₂, h₃]

end fvar

section value

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S]
  {tbl : V}

omit [𝗘𝗤 L₁ ⪯ S] in
lemma definesElement_domT_val (h : IsTranslationTable L₂ S tbl) (t : Term V L₂) :
    (definesElement h.domT (varEqualT h.toIsTable t)).val =
      definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl t.val) := by
  have hd : tbl.[0] = h.domT.val := rfl
  rw [definesElement_val, varEqualT_val, ← hd]

lemma derivable_definesElement_fvar (h : IsTranslationTable L₂ S tbl) (x : V) :
    Derivable S (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl ^&x))
      (negDomSet L₁ tbl.[0] ^&x)) := by
  have hT := h.toIsTable
  have hd : tbl.[0] = h.domT.val := rfl
  have hs : IsFormulaSet L₁ (negDomSet L₁ tbl.[0] ^&x) :=
    IsFormulaSet.negDomSet hT.domain.isSemiformula _
  have hφv : (h.domT.subst ![Semiterm.fvar x] : Formula V L₁).val = substs1 L₁ ^&x tbl.[0] := by
    rw [Semiformula.val_subst_fvar, hd]
  have hm : neg L₁ (h.domT.subst ![Semiterm.fvar x] : Formula V L₁).val ∈
      negDomSet L₁ tbl.[0] ^&x := by
    rw [mem_negDomSet_iff]
    exact ⟨x, var_lt_qqFvar x, by rw [hφv]⟩
  have hF : IsFormulaSet L₁ (insert (h.domT.subst ![Semiterm.fvar x] : Formula V L₁).val
      (negDomSet L₁ tbl.[0] ^&x)) :=
    IsFormulaSet.insert_iff.mpr ⟨Semiformula.isSemiformula_zero _, hs⟩
  have hφD : Derivable S (insert (h.domT.subst ![Semiterm.fvar x] : Formula V L₁).val
      (negDomSet L₁ tbl.[0] ^&x)) :=
    Derivable.em hF ((h.domT.subst ![Semiterm.fvar x] : Formula V L₁).val)
      (mem_bitInsert_iff.mpr (Or.inl rfl)) (mem_bitInsert_iff.mpr (Or.inr hm))
  have hTP := tprovable_definesElement_fvar (T := S) h.domT x
  rw [← varEqualT_fvar hT x] at hTP
  have h₁ := Derivable.of_tprovable_imp hTP hφD
  rwa [definesElement_domT_val h] at h₁

omit [L₂.Eq] in
lemma exists_func_termVec (hL₂ : L₂.SymbolsStandard V) {k f v : V}
    (ht : IsSemiterm L₂ 0 (^func k f v)) :
    ∃ (k' : ℕ) (F : L₂.Func k') (u : Fin k' → Term V L₂),
      k = k' ∧ f = (⌜F⌝ : V) ∧ SemitermVec.val u = v := by
  obtain ⟨hfun, hv⟩ := IsSemiterm.func.mp ht
  obtain ⟨k', F, rfl, rfl⟩ := hL₂.2 _ _ hfun
  obtain ⟨u, hu⟩ := exists_termVec hv
  exact ⟨k', F, u, rfl, rfl, hu⟩

lemma derivable_definesElement_func (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) {k : ℕ} (F : L₂.Func k) (u : Fin k → Term V L₂)
    (ih : ∀ i, Derivable S (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl (u i).val))
      (negDomSet L₁ tbl.[0] (u i).val))) :
    Derivable S (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl (Semiterm.func F u).val))
      (negDomSet L₁ tbl.[0] (Semiterm.func F u).val)) := by
  have hT := h.toIsTable
  have hd : tbl.[0] = h.domT.val := rfl
  have hsF : IsFormulaSet L₁ (negDomSet L₁ tbl.[0] (Semiterm.func F u).val) :=
    IsFormulaSet.negDomSet hT.domain.isSemiformula _
  have hlt (i : Fin k) : (u i).val < (Semiterm.func F u).val := by
    have h₁ := nth_lt_qqFunc_of_lt (i := ((i : ℕ) : V)) (k := (k : V)) (f := (⌜F⌝ : V))
      (v := SemitermVec.val u) (by simp)
    rw [Semiterm.func_val]
    simpa using h₁
  have hsU (i : Fin k) : Derivable S (insert (definesElement h.domT (varEqualT hT (u i))).val
      (negDomSet L₁ tbl.[0] (Semiterm.func F u).val)) := by
    have hv := definesElement_domT_val h (u i)
    have hF : IsFormulaSet L₁ (insert (definesElement h.domT (varEqualT hT (u i))).val
        (negDomSet L₁ tbl.[0] (Semiterm.func F u).val)) :=
      IsFormulaSet.insert_iff.mpr ⟨Semiformula.isSemiformula_zero _, hsF⟩
    have hsub : insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl (u i).val))
        (negDomSet L₁ tbl.[0] (u i).val) ⊆ insert (definesElement h.domT (varEqualT hT (u i))).val
          (negDomSet L₁ tbl.[0] (Semiterm.func F u).val) := by
      intro x hx
      rcases mem_bitInsert_iff.mp hx with rfl | hx
      · exact mem_bitInsert_iff.mpr (Or.inl hv.symm)
      · exact mem_bitInsert_iff.mpr (Or.inr ((negDomSet_mono (L := L₁) (hlt i).le) hx))
    exact Derivable.wk hF hsub (ih i)
  have hY (c : Fin k → V) : S.internalize V ⊢
      Matrix.conj (fun i ↦ (definesElementBody h.domT (varEqualT hT (u i))).subst
        ![Semiterm.fvar (c i)]) 🡒
        definesElement h.domT (funcGraph h.domT (fun i ↦ varEqualT hT (u i)) (h.funcT F)) :=
    definesElement_funcGraph h.domT (h.funcT F) (h.domT_shift) (h.funcT_shift F)
      (fun i ↦ varEqualT hT (u i)) (h.tprovable_func_unique F) (h.tprovable_func_congr F)
      (h.tprovable_func_exists F) c
  have hfin := Derivable.conj_exs_elim hS (fun i ↦ definesElementBody h.domT (varEqualT hT (u i)))
    (definesElement h.domT (funcGraph h.domT (fun i ↦ varEqualT hT (u i)) (h.funcT F))) hsF
    hY hsU
  have hYeq : definesElement h.domT (funcGraph h.domT (fun i ↦ varEqualT hT (u i))
      (h.funcT F)) = definesElement h.domT (varEqualT hT (Semiterm.func F u)) := by
    rw [varEqualT_func hT F u]
  rwa [hYeq, definesElement_domT_val h] at hfin

theorem derivable_definesElement (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t : V}
    (ht : IsSemiterm L₂ 0 t) :
    Derivable S
      (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl t)) (negDomSet L₁ tbl.[0] t)) := by
  have hP : 𝚺ᴬ₁-Predicate fun t : V ↦
      Derivable S
        (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl t)) (negDomSet L₁ tbl.[0] t)) := by
    definability
  exact IsSemiterm.sigma1_induction hP (fun z hz ↦ absurd hz (by simp))
    (fun x ↦ derivable_definesElement_fvar h x)
    (fun k f v hf hv ih ↦ by
      obtain ⟨k', F, u, rfl, rfl, rfl⟩ := exists_func_termVec hL₂ (IsSemiterm.func.mpr ⟨hf, hv⟩)
      have ih' (i : Fin k') : Derivable S
          (insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl (u i).val))
            (negDomSet L₁ tbl.[0] (u i).val)) := by
        simpa using ih ((i : ℕ) : V) (by simp)
      have h₂ := derivable_definesElement_func hS h F u ih'
      rw [Semiterm.func_val] at h₂
      exact h₂)
    t ht

end value

/-! ## Substitution of a closed term -/

section defs

variable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

/-- The coded set of `¬δ(&b)`, `¬E_t(&b)` and `¬δ(&i)` for `i < t`, where `δ` is the domain formula
of the table and `E_t` is the coded formula of the value of `t`. -/
noncomputable def substHyp (tbl t b : V) : V :=
  insert (neg L₁ (substs1 L₁ (^&b) tbl.[0]))
    (insert (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) (negDomSet L₁ tbl.[0] t))

instance substHyp.definable : 𝚺ᴬ₁-Function₃[V] substHyp L₁ L₂ := by
  definability

/-- The code of `∀ z (δ z → (E_{s[t]}(z) ↔ E_{s[&b]}(z)))`. -/
noncomputable def termSubstEquiv (tbl t b s : V) : V :=
  ^∀ (imp L₁ tbl.[0] (iff L₁ (varEqual L₁ L₂ tbl (termSubst L₂ ?[t] s))
    (varEqual L₁ L₂ tbl (termSubst L₂ ?[^&b] s))))

instance termSubstEquiv.definable : 𝚺ᴬ₁-Function₄[V] termSubstEquiv L₁ L₂ := by
  definability

end defs

section value

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S]
  {tbl : V}

omit [L₂.Eq] in
lemma isFormulaSet_substHyp (hT : IsTable L₁ L₂ tbl) {t : V} (ht : IsSemiterm L₂ 0 t) (b : V) :
    IsFormulaSet L₁ (substHyp L₁ L₂ tbl t b) := by
  have h₁ : IsSemiformula L₁ 1 (varEqual L₁ L₂ tbl t) := by
    simpa using IsSemiformula.varEqual hT ht
  exact IsFormulaSet.insert_iff.mpr
    ⟨(IsSemiformula.substs1 (n := 0) (by simp) hT.domain.isSemiformula).neg,
      IsFormulaSet.insert_iff.mpr ⟨(IsSemiformula.substs1 (n := 0) (by simp) h₁).neg,
        IsFormulaSet.negDomSet hT.domain.isSemiformula t⟩⟩

lemma derivable_definesElement_substHyp
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t : V}
    (ht : IsSemiterm L₂ 0 t) (b : V) :
    Derivable S (insert (definesElement h.domT
      (varEqualT h.toIsTable (⟨t, ht⟩ : Term V L₂))).val (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hd : tbl.[0] = h.domT.val := rfl
  have hv := definesElement_domT_val h (⟨t, ht⟩ : Term V L₂)
  have hF : IsFormulaSet L₁ (insert (definesElement h.domT
      (varEqualT hT (⟨t, ht⟩ : Term V L₂))).val (substHyp L₁ L₂ tbl t b)) :=
    IsFormulaSet.insert_iff.mpr ⟨Semiformula.isSemiformula_zero _, isFormulaSet_substHyp hT ht b⟩
  have hsub : insert (definesCode L₁ tbl.[0] (varEqual L₁ L₂ tbl t)) (negDomSet L₁ tbl.[0] t)
      ⊆ insert (definesElement h.domT (varEqualT hT (⟨t, ht⟩ : Term V L₂))).val
        (substHyp L₁ L₂ tbl t b) := by
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact mem_bitInsert_iff.mpr (Or.inl hv.symm)
    · exact mem_bitInsert_iff.mpr (Or.inr (by simp [substHyp, hx]))
  exact Derivable.wk hF hsub (derivable_definesElement hS h hL₂ ht)

omit [𝗘𝗤 L₁ ⪯ S] in
lemma termSubstEquiv_eq_typed (h : IsTranslationTable L₂ S tbl) {t b s : V}
    {u u' : Term V L₂} (hu : u.val = termSubst L₂ ?[t] s) (hu' : u'.val = termSubst L₂ ?[^&b] s) :
    termSubstEquiv L₁ L₂ tbl t b s =
      (∀¹ (h.domT 🡒 (varEqualT h.toIsTable u 🡘 varEqualT h.toIsTable u'))).val := by
  have hd : tbl.[0] = h.domT.val := rfl
  simp only [termSubstEquiv, Semiformula.val_all, Semiformula.val_imp, Semiformula.val_iff,
    varEqualT_val, hu, hu', hd]

omit [L₂.Eq] in
lemma termSubst_func_val {k : ℕ} (F : L₂.Func k) {c v : V} (hc : IsSemiterm L₂ 0 c)
    (hv : IsSemitermVec L₂ (k : V) 1 v) :
    ∃ u : Fin k → Term V L₂, (∀ i : Fin k, (u i).val = termSubst L₂ ?[c] v.[(i : ℕ)]) ∧
      termSubst L₂ ?[c] (^func (k : V) ⌜F⌝ v) = (Semiterm.func F u).val := by
  have hw : IsSemitermVec L₂ (1 : V) 0 ?[c] := by simp [hc]
  have hi (i : Fin k) : IsSemiterm L₂ 0 (termSubst L₂ ?[c] v.[(i : ℕ)]) :=
    IsSemitermVec.termSubst hw (hv.nth (by simp))
  use fun i ↦ ⟨termSubst L₂ ?[c] v.[(i : ℕ)], hi i⟩, fun i ↦ rfl
  rw [termSubst_func (codeIn_func_quote F) hv.isUTerm, Semiterm.func_val]
  congr 1
  change termSubstVec L₂ (k : V) ?[c] v = matrixToVec fun i : Fin k ↦ termSubst L₂ ?[c] v.[(i : ℕ)]
  rw [eq_matrixToVec_iff]
  constructor
  · simp [hv.isUTerm]
  · intro i
    rw [nth_termSubstVec hv.isUTerm (by simp)]

lemma derivable_termSubstEquiv_bvar
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t b : V}
    (ht : IsSemiterm L₂ 0 t) :
    Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b (^#0)) (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hd : tbl.[0] = h.domT.val := rfl
  have hH := isFormulaSet_substHyp hT ht b
  have hD := derivable_definesElement_substHyp hS h hL₂ ht b
  have hTP := definesElement_iff_equal (T := S) h.domT (varEqualT hT (⟨t, ht⟩ : Term V L₂)) b
  have h₁ := Derivable.of_tprovable_imp hTP hD
  have hφδ : (h.domT.subst ![Semiterm.fvar b] : Formula V L₁).val = substs1 L₁ (^&b) tbl.[0] := by
    rw [Semiformula.val_subst_fvar, hd]
  have hφA : ((varEqualT hT (⟨t, ht⟩ : Term V L₂)).subst ![Semiterm.fvar b] : Formula V L₁).val =
      substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t) := by
    rw [Semiformula.val_subst_fvar, varEqualT_val]
  have hm₁ : neg L₁ (substs1 L₁ (^&b) tbl.[0]) ∈ substHyp L₁ L₂ tbl t b :=
    mem_bitInsert_iff.mpr (Or.inl rfl)
  have hm₂ : neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t)) ∈ substHyp L₁ L₂ tbl t b :=
    mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl)))
  have hδ : Derivable S (insert (h.domT.subst ![Semiterm.fvar b] : Formula V L₁).val
      (substHyp L₁ L₂ tbl t b)) :=
    Derivable.em (IsFormulaSet.insert_iff.mpr ⟨Semiformula.isSemiformula_zero _, hH⟩)
      (h.domT.subst ![Semiterm.fvar b] : Formula V L₁).val
      (mem_bitInsert_iff.mpr (Or.inl rfl))
      (mem_bitInsert_iff.mpr (Or.inr (by rw [hφδ]; exact hm₁)))
  have hE : Derivable S (insert ((varEqualT hT (⟨t, ht⟩ : Term V L₂)).subst ![Semiterm.fvar b] :
      Formula V L₁).val (substHyp L₁ L₂ tbl t b)) :=
    Derivable.em (IsFormulaSet.insert_iff.mpr ⟨Semiformula.isSemiformula_zero _, hH⟩)
      ((varEqualT hT (⟨t, ht⟩ : Term V L₂)).subst ![Semiterm.fvar b] : Formula V L₁).val
      (mem_bitInsert_iff.mpr (Or.inl rfl))
      (mem_bitInsert_iff.mpr (Or.inr (by rw [hφA]; exact hm₂)))
  have h₂ := Derivable.modusPonens_typed h₁ hδ
  have h₃ := Derivable.modusPonens_typed h₂ hE
  have hu : (⟨t, ht⟩ : Term V L₂).val = termSubst L₂ ?[t] ^#0 := by simp
  have hu' : (Semiterm.fvar b : Term V L₂).val = termSubst L₂ ?[^&b] ^#0 := by simp
  have hC : (∀¹ (h.domT 🡒 (varEqualT hT (⟨t, ht⟩ : Term V L₂) 🡘
      varEqualT hT (Semiterm.fvar b)))) = ∀¹ (h.domT 🡒 (varEqualT hT (⟨t, ht⟩ : Term V L₂) 🡘
        Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar b))) := by
    rw [varEqualT_fvar]
    rfl
  rwa [termSubstEquiv_eq_typed h hu hu', hC]

omit [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_termSubstEquiv_fvar (h : IsTranslationTable L₂ S tbl)
    {t b : V} (ht : IsSemiterm L₂ 0 t) (x : V) :
    Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b (^&x)) (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hH := isFormulaSet_substHyp hT ht b
  have hA : S.internalize V ⊢ ∀¹ (h.domT 🡒 (varEqualT hT (Semiterm.fvar x : Term V L₂) 🡘
      varEqualT hT (Semiterm.fvar x : Term V L₂))) := by
    apply TProof.all!
    simp only [Semiformula.free, Nat.succ_eq_add_one, Nat.reduceAdd, Semiformula.shift_imp,
      Semiformula.shift_iff, Semiformula.substs_imp, Semiformula.substs_imply]
    cl_prover
  have hV := termSubstEquiv_eq_typed h (t := t) (b := b) (s := ^&x)
    (u := (Semiterm.fvar x : Term V L₂)) (u' := (Semiterm.fvar x : Term V L₂)) (by simp) (by simp)
  rw [hV]
  exact Derivable.of_tprovable hH hA

omit [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_termSubstEquiv_func
    (h : IsTranslationTable L₂ S tbl) {t b : V} (ht : IsSemiterm L₂ 0 t)
    {k : ℕ} (F : L₂.Func k) {v : V} (hv : IsSemitermVec L₂ (k : V) 1 v)
    (ih : ∀ i < (k : V), Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b v.[i])
      (substHyp L₁ L₂ tbl t b))) :
    Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b (^func (k : V) ⌜F⌝ v))
      (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hH := isFormulaSet_substHyp hT ht b
  obtain ⟨u, hu, hfu⟩ := termSubst_func_val F ht hv
  obtain ⟨u', hu', hfu'⟩ := termSubst_func_val F (c := ^&b) (by simp) hv
  have hΦ (i : Fin k) : Derivable S (insert (∀¹ (h.domT 🡒
      (varEqualT hT (u i) 🡘 varEqualT hT (u' i)))).val (substHyp L₁ L₂ tbl t b)) := by
    rw [← termSubstEquiv_eq_typed h (hu i) (hu' i)]
    exact ih ((i : ℕ) : V) (by simp)
  have hc : Derivable S (insert (Matrix.conj fun i : Fin k ↦ ∀¹ (h.domT 🡒
      (varEqualT hT (u i) 🡘 varEqualT hT (u' i)))).val (substHyp L₁ L₂ tbl t b)) :=
    Derivable.conj_typed hH hΦ
  have hg := Derivable.of_tprovable_imp (funcGraph_congr h.domT
    (fun i ↦ varEqualT hT (u i)) (fun i ↦ varEqualT hT (u' i)) (h.funcT F)) hc
  have hg' := Derivable.of_tprovable_imp (tprovable_all_imp_all (T := S) h.domT _) hg
  rw [termSubstEquiv_eq_typed h hfu.symm hfu'.symm, varEqualT_func hT F u,
    varEqualT_func hT F u']
  exact hg'

theorem derivable_termSubstEquiv (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t b s : V}
    (ht : IsSemiterm L₂ 0 t)
    (hs : IsSemiterm L₂ 1 s) :
    Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b s) (substHyp L₁ L₂ tbl t b)) := by
  have hP : 𝚺ᴬ₁-Predicate fun s : V ↦
      Derivable S (insert (termSubstEquiv L₁ L₂ tbl t b s) (substHyp L₁ L₂ tbl t b)) := by
    definability
  exact IsSemiterm.sigma1_induction hP
    (fun z hz ↦ by
      obtain rfl : z = 0 := by simpa using hz
      exact derivable_termSubstEquiv_bvar hS h hL₂ ht)
    (fun x ↦ derivable_termSubstEquiv_fvar h ht x)
    (fun k f v hf hv ih ↦ by
      obtain ⟨k', F, rfl, rfl⟩ := hL₂.2 _ _ hf
      exact derivable_termSubstEquiv_func h ht F hv ih)
    s hs

end value

end

end

end ValueLemma

section SoundnessRules

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


/-! ## Translated sets -/

section translateSets

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section translateSet

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

variable (L₁ L₂) in
lemma translate_sigmaOne (tbl : V) : 𝚺ᴬ₁-Function₁ (translate L₁ L₂ tbl) := by
  definability

variable (L₁ L₂) in
/-- `translateSet L₁ L₂ tbl s` is the coded set of the translations along `tbl` of the coded
`L₂`-formulas in `s`. -/
noncomputable def translateSet (tbl s : V) : V := by
  letI : 𝚺ᴬ₁-Function₁ (translate L₁ L₂ tbl) := translate_sigmaOne L₁ L₂ tbl
  exact hfsImage (translate L₁ L₂ tbl) s

variable (L₁ L₂) in
/-- The `𝚺ᴬ₁` graph of `translateSet`; argument order `(t, tbl, s)`,
`t = translateSet tbl s`. -/
noncomputable def translateSetGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t tbl s. (∀ z ∈' t, ∃ p ∈' s, !(translateGraph L₁ L₂) z tbl p) ∧
    (∀ p ∈' s, ∃ z, !(translateGraph L₁ L₂) z tbl p ∧ z ∈ t)”

@[simp]
lemma mem_translateSet_iff {tbl s x : V} :
    x ∈ translateSet L₁ L₂ tbl s ↔ ∃ p ∈ s, x = translate L₁ L₂ tbl p := by
  let _ : 𝚺ᴬ₁-Function₁ (translate L₁ L₂ tbl) := translate_sigmaOne L₁ L₂ tbl
  exact mem_hfsImage_iff

section graph

variable {Γ : SigmaPiDelta} {m : ℕ}

private lemma translateSet_graph (t tbl s : V) :
    t = translateSet L₁ L₂ tbl s ↔ (∀ z ∈ t, ∃ p ∈ s, z = translate L₁ L₂ tbl p) ∧
      (∀ p ∈ s, translate L₁ L₂ tbl p ∈ t) := by
  constructor
  · rintro rfl
    simp only [mem_translateSet_iff, forall_exists_index, and_imp]
    exact ⟨by grind, fun p hp ↦ ⟨p, hp, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro y
    grind [mem_translateSet_iff]

instance translateSet.defined : 𝚺ᴬ₁-Function₂[V] translateSet L₁ L₂ via translateSetGraph L₁ L₂ :=
  .mk fun v ↦ by simp [translateSetGraph, translateSet_graph]

instance translateSet.definable : 𝚺ᴬ₁-Function₂[V] translateSet L₁ L₂ :=
  translateSet.defined.to_definable

instance translateSet.definable' : Γᴬ_[m + 1]-Function₂[V] translateSet L₁ L₂ :=
  translateSet.definable.of_sigmaOne

end graph

@[simp]
lemma translateSet_empty (tbl : V) : translateSet L₁ L₂ tbl ∅ = ∅ := by
  let _ := translate_sigmaOne L₁ L₂ tbl
  exact hfsImage_empty

@[simp]
lemma translateSet_insert (tbl p s : V) :
    translateSet L₁ L₂ tbl (insert p s) =
      insert (translate L₁ L₂ tbl p) (translateSet L₁ L₂ tbl s) := by
  let _ := translate_sigmaOne L₁ L₂ tbl
  exact mem_hfsImage_insert

lemma translateSet_mono {tbl s s' : V} (h : s ⊆ s') :
    translateSet L₁ L₂ tbl s ⊆ translateSet L₁ L₂ tbl s' := by
  let _ := translate_sigmaOne L₁ L₂ tbl
  exact hfsImage_subset_of_subset h

lemma IsFormulaSet.translateSet {tbl s : V} (hT : IsTable L₁ L₂ tbl) (hs : IsFormulaSet L₂ s) :
    IsFormulaSet L₁ (Bootstrapping.translateSet L₁ L₂ tbl s) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_translateSet_iff.mp hp
  exact IsSemiformula.translate hT (hs q hq)

lemma translateSet_setShift {tbl s : V} (hT : IsTable L₁ L₂ tbl) (hs : IsFormulaSet L₂ s) :
    translateSet L₁ L₂ tbl (setShift L₂ s) = setShift L₁ (translateSet L₁ L₂ tbl s) := by
  apply mem_ext
  intro x
  simp only [mem_translateSet_iff, mem_setShift_iff]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨translate L₁ L₂ tbl q, ⟨q, hq, rfl⟩, translate_shift hT (hs q hq)⟩
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨shift L₂ q, ⟨q, hq, rfl⟩, (translate_shift hT (hs q hq)).symm⟩

lemma freshVec_fvar (j : V) : ∀ i < len (freshVec j : V), ∃ x, (freshVec j : V).[i] = ^&x := by
  intro i hi
  rw [len_freshVec] at hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h' | rfl
  · exact ⟨i + 1, nth_freshVec_of_lt h'⟩
  · exact ⟨0, by simp⟩

lemma fvSubstImage_freshVec_translateSet_of {tbl Γ j : V} (hT : IsTable L₁ L₂ tbl)
    (hΓ : IsFormulaSet L₂ Γ) (h : ∀ q ∈ Γ, fvSubst L₂ (freshVec j) q = shift L₂ q) :
    fvSubstImage (L := L₁) (freshVec j) (translateSet L₁ L₂ tbl Γ) =
      setShift L₁ (translateSet L₁ L₂ tbl Γ) := by
  have key : ∀ p ∈ Γ, fvSubst L₁ (freshVec j) (translate L₁ L₂ tbl p) =
      shift L₁ (translate L₁ L₂ tbl p) := by
    intro p hp
    rw [← translate_fvSubst hT (freshVec_fvar j) (hΓ p hp), h p hp, translate_shift hT (hΓ p hp)]
  apply mem_ext
  intro x
  simp only [mem_fvSubstImage_iff, mem_translateSet_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, key p hp⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (key p hp).symm⟩

end translateSet

end translateSets

/-! ## The rules of derivations -/

section rules

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open PeanoMinus ISigma0 ISigma1

section definition

variable {L₁ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
variable (S : Theory L₁) [S.Δ₁]
variable (L₂ : Language) [L₂.Encodable] [L₂.LORDefinable]
variable (tbl Γ : V)

/-- `translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ` is derivable in `S`.

- [Lin97, Fact 12]
-/
def TranslatedDerivable : Prop :=
  Derivable S (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ)

instance : 𝚺ᴬ₁-Predicate (TranslatedDerivable S L₂ tbl) := by
  unfold TranslatedDerivable
  definability

end definition

section generic

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma free_imp {δ q : V} (hδ : L.IsSemisentence 1 δ) (hq : IsSemiformula L 1 q) :
    free L (imp L δ q) = neg L (substs1 L (^&0) δ) ^⋎ free L q := by
  have hw : IsSemitermVec L 1 0 (?[^&0] : V) := IsSemitermVec.singleton.mpr (IsSemiterm.fvar _ _)
  rw [free, shift_imp hδ.isSemiformula hq, hδ.shift_eq, substs1,
    subst_imp hw hδ.isSemiformula hq.shift]
  rfl

end generic

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] {S : Theory L₁} [S.Δ₁] {tbl : V}

lemma isFormulaSet_translated_union {Γ : V} (hT : IsTable L₁ L₂ tbl) (hΓ : IsFormulaSet L₂ Γ)
    (M : V) : IsFormulaSet L₁ (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M) :=
  IsFormulaSet.union.mpr
    ⟨IsFormulaSet.translateSet hT hΓ, IsFormulaSet.negDomSet hT.domain.isSemiformula M⟩

lemma translateSet_insert_cup (p s t : V) :
    translateSet L₁ L₂ tbl (insert p s) ∪ t =
      insert (translate L₁ L₂ tbl p) (translateSet L₁ L₂ tbl s ∪ t) := by
  apply mem_ext
  intro x
  simp; grind

lemma domainAt_zero (hT : IsTable L₁ L₂ tbl) : domainAt L₁ tbl 0 = tbl.[0] := by
  unfold domainAt
  have hw : IsUTermVec L₁ (1 : V) ?[^#0] :=
    (IsSemitermVec.singleton.mpr (IsSemiterm.bvar.mpr (show (0 : V) < 1 by simp))).isUTerm
  have H : ∀ i < (1 : V), (?[^#0] : V).[i] = ^#i := by
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp
  exact subst_eq_self_of_le hT.domain.isSemiformula hw (le_refl _) H

lemma translate_free (hT : IsTable L₁ L₂ tbl) {p : V} (hp : IsSemiformula L₂ 1 p) :
    translate L₁ L₂ tbl (free L₂ p) = free L₁ (translate L₁ L₂ tbl p) := by
  unfold free
  rw [translate_substs1_fvar hT 0 hp.shift, translate_shift hT hp]

lemma elim_translateSet (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ₁ m M : V}
    (hΓ₁ : IsFormulaSet L₂ Γ₁) (hm : m ≤ M)
    (hfresh : ∀ j, m ≤ j → j < M → ∀ q ∈ Γ₁, fvSubst L₂ (freshVec j) q = shift L₂ q)
    (hd : Derivable S (translateSet L₁ L₂ tbl Γ₁ ∪ negDomSet L₁ tbl.[0] M)) :
    Derivable S (translateSet L₁ L₂ tbl Γ₁ ∪ negDomSet L₁ tbl.[0] m) :=
  Derivable.elim_negDomSet hS hT.domain hdom
    (IsFormulaSet.translateSet hT hΓ₁) hm
    (fun j hmj hjM ↦ fvSubstImage_freshVec_translateSet_of hT hΓ₁ (hfresh j hmj hjM)) hd

lemma translated_of_le (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ M : V} (hΓ : IsFormulaSet L₂ Γ)
    (hM : Γ ≤ M)
    (hd : Derivable S (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M)) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hfresh : ∀ j, Γ ≤ j → j < M → ∀ q ∈ Γ, fvSubst L₂ (freshVec j) q = shift L₂ q := by
    intro j hΓj _ q hq
    have hu : j < len (freshVec j : V) := by
      rw [len_freshVec]
      exact lt_add_one j
    exact fvSubst_eq_shift hu (fun x hx ↦ nth_freshVec_of_lt hx) (hΓ q hq)
      (le_trans (lt_of_mem hq).le hΓj)
  exact elim_translateSet hS hT hdom hΓ hM hfresh hd

lemma derivable_translated_bound (hT : IsTable L₁ L₂ tbl) {Γ M : V}
    (hΓ : IsFormulaSet L₂ Γ) (hM : Γ ≤ M) (hd : TranslatedDerivable S L₂ tbl Γ) :
    Derivable S (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M) := by
  unfold TranslatedDerivable at hd
  have hU : translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ ⊆
      translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M := by
    intro x hx
    exact mem_cup_iff.mpr ((mem_cup_iff.mp hx).imp id (negDomSet_mono hM ·))
  exact Derivable.wk (isFormulaSet_translated_union hT hΓ M) hU hd

lemma translated_insert (hT : IsTable L₁ L₂ tbl) {p Γ M : V}
    (hp : IsFormula L₂ p) (hΓ : IsFormulaSet L₂ Γ) (hM : insert p Γ ≤ M)
    (hd : TranslatedDerivable S L₂ tbl (insert p Γ)) :
    Derivable S
      (insert (translate L₁ L₂ tbl p) (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M)) := by
  have hw := derivable_translated_bound hT (IsFormulaSet.insert_iff.mpr ⟨hp, hΓ⟩) hM hd
  rwa [translateSet_insert_cup] at hw

lemma translated_em (hT : IsTable L₁ L₂ tbl) {Γ p : V}
    (hΓ : IsFormulaSet L₂ Γ) (hp : p ∈ Γ) (hnp : neg L₂ p ∈ Γ) :
    TranslatedDerivable S L₂ tbl Γ := by
  unfold TranslatedDerivable
  have hp' : translate L₁ L₂ tbl p ∈ translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ :=
    by simp; grind
  have hn : translate L₁ L₂ tbl (neg L₂ p) ∈ translateSet L₁ L₂ tbl Γ := by simp; grind
  rw [translate_neg hT (hΓ p hp)] at hn
  exact Derivable.em (isFormulaSet_translated_union hT hΓ Γ) _ hp'
    (mem_cup_iff.mpr (Or.inl hn))

lemma translated_verum (hT : IsTable L₁ L₂ tbl) {Γ : V}
    (hΓ : IsFormulaSet L₂ Γ) (hv : ^⊤ ∈ Γ) :
    TranslatedDerivable S L₂ tbl Γ := by
  unfold TranslatedDerivable
  have hv' : ^⊤ ∈ translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ :=
    by simp; grind [translate_verum]
  exact Derivable.verum (isFormulaSet_translated_union hT hΓ Γ) hv'

lemma translated_axm (hT : IsTable L₁ L₂ tbl) {Γ p : V}
    (hΓ : IsFormulaSet L₂ Γ) (hp : p ∈ Γ) (hax : Provable S (translate L₁ L₂ tbl p)) :
    TranslatedDerivable S L₂ tbl Γ := by
  unfold TranslatedDerivable
  exact Derivable.wk (isFormulaSet_translated_union hT hΓ Γ)
    (by intro x hx; simp at hx ⊢; grind) hax.toDerivable

lemma translated_and (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ p q : V}
    (hΓ : IsFormulaSet L₂ Γ) (hpq : p ^⋏ q ∈ Γ)
    (h₁ : TranslatedDerivable S L₂ tbl (insert p Γ))
    (h₂ : TranslatedDerivable S L₂ tbl (insert q Γ)) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hpq' := hΓ _ hpq
  have hp : IsFormula L₂ p := (IsSemiformula.and.mp hpq').1
  have hq : IsFormula L₂ q := (IsSemiformula.and.mp hpq').2
  have hpM : insert p Γ ≤ insert p Γ + insert q Γ + Γ := le_add_right (le_add_right le_rfl)
  have hqM : insert q Γ ≤ insert p Γ + insert q Γ + Γ := le_add_right (le_add_left le_rfl)
  have hΓM : Γ ≤ insert p Γ + insert q Γ + Γ := le_add_left le_rfl
  have d₁ := translated_insert hT hp hΓ hpM h₁
  have d₂ := translated_insert hT hq hΓ hqM h₂
  have hmem : translate L₁ L₂ tbl (p ^⋏ q) ∈
      translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] (insert p Γ + insert q Γ + Γ) :=
    by simp; grind
  rw [translate_and (IsSemiformula.isUFormula hp) (IsSemiformula.isUFormula hq)] at hmem
  exact translated_of_le hS hT hdom hΓ hΓM (Derivable.and_m hmem d₁ d₂)

lemma translated_or (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ p q : V}
    (hΓ : IsFormulaSet L₂ Γ) (hpq : p ^⋎ q ∈ Γ)
    (hd : TranslatedDerivable S L₂ tbl (insert p (insert q Γ))) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hpq' := hΓ _ hpq
  have hp : IsFormula L₂ p := (IsSemiformula.or.mp hpq').1
  have hq : IsFormula L₂ q := (IsSemiformula.or.mp hpq').2
  have hM : insert p (insert q Γ) ≤ insert p (insert q Γ) + Γ := le_add_right le_rfl
  have hΓM : Γ ≤ insert p (insert q Γ) + Γ := le_add_left le_rfl
  have hd' := derivable_translated_bound hT
    (IsFormulaSet.insert_iff.mpr ⟨hp, IsFormulaSet.insert_iff.mpr ⟨hq, hΓ⟩⟩) hM hd
  rw [translateSet_insert_cup, translateSet_insert_cup] at hd'
  have hmem : translate L₁ L₂ tbl p ^⋎ translate L₁ L₂ tbl q ∈
      translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] (insert p (insert q Γ) + Γ) := by
    rw [← translate_or (IsSemiformula.isUFormula hp) (IsSemiformula.isUFormula hq)]
    simp; grind
  exact translated_of_le hS hT hdom hΓ hΓM (Derivable.or_m hmem hd')

lemma translated_cut (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ p : V}
    (hΓ : IsFormulaSet L₂ Γ) (hp : IsFormula L₂ p)
    (h₁ : TranslatedDerivable S L₂ tbl (insert p Γ))
    (h₂ : TranslatedDerivable S L₂ tbl (insert (neg L₂ p) Γ)) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hnp : IsFormula L₂ (neg L₂ p) := IsSemiformula.neg hp
  have hpM : insert p Γ ≤ insert p Γ + insert (neg L₂ p) Γ + Γ :=
    le_add_right (le_add_right le_rfl)
  have hnpM : insert (neg L₂ p) Γ ≤ insert p Γ + insert (neg L₂ p) Γ + Γ :=
    le_add_right (le_add_left le_rfl)
  have hΓM : Γ ≤ insert p Γ + insert (neg L₂ p) Γ + Γ := le_add_left le_rfl
  have d₁ := translated_insert hT hp hΓ hpM h₁
  have d₂ := translated_insert hT hnp hΓ hnpM h₂
  rw [translate_neg hT hp] at d₂
  exact translated_of_le hS hT hdom hΓ hΓM (Derivable.cut (translate L₁ L₂ tbl p) d₁ d₂)

lemma translated_wk (hT : IsTable L₁ L₂ tbl) {Γ Γ' : V}
    (hΓ' : IsFormulaSet L₂ Γ') (hsub : Γ ⊆ Γ')
    (hd : TranslatedDerivable S L₂ tbl Γ) :
    TranslatedDerivable S L₂ tbl Γ' := by
  unfold TranslatedDerivable at hd ⊢
  have hU : translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ ⊆
      translateSet L₁ L₂ tbl Γ' ∪ negDomSet L₁ tbl.[0] Γ' := by
    intro x hx
    exact mem_cup_iff.mpr
      ((mem_cup_iff.mp hx).imp (translateSet_mono hsub ·) (negDomSet_mono (le_of_subset hsub) ·))
  exact Derivable.wk (isFormulaSet_translated_union hT hΓ' Γ') hU hd

lemma translated_shift (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ : V}
    (hΓ : IsFormulaSet L₂ Γ) (hd : TranslatedDerivable S L₂ tbl Γ) :
    TranslatedDerivable S L₂ tbl (setShift L₂ Γ) := by
  have hΓs : IsFormulaSet L₂ (setShift L₂ Γ) := IsFormulaSet.setShift hΓ
  have hM : setShift L₂ Γ ≤ Γ + setShift L₂ Γ + 1 := le_add_right (le_add_left le_rfl)
  unfold TranslatedDerivable at hd ⊢
  have hU : setShift L₁ (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ) ⊆
      translateSet L₁ L₂ tbl (setShift L₂ Γ) ∪ negDomSet L₁ tbl.[0] (Γ + setShift L₂ Γ + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_setShift_iff.mp hx
    rcases mem_cup_iff.mp hy with hy | hy
    · obtain ⟨q, hq, rfl⟩ := mem_translateSet_iff.mp hy
      exact mem_cup_iff.mpr (Or.inl (mem_translateSet_iff.mpr
        ⟨shift L₂ q, mem_setShift_iff.mpr ⟨q, hq, rfl⟩, (translate_shift hT (hΓ q hq)).symm⟩))
    · obtain ⟨i, hi, rfl⟩ := mem_negDomSet_iff.mp hy
      have hi' : i + 1 < Γ + setShift L₂ Γ + 1 :=
        lt_of_le_of_lt (le_trans (lt_iff_succ_le.mp hi) (le_add_right le_rfl)) (lt_add_one _)
      exact mem_cup_iff.mpr (Or.inr (mem_negDomSet_iff.mpr
        ⟨i + 1, hi', shift_neg_substs1_qqFvar hT.domain⟩))
  have hd' : Derivable S
      (translateSet L₁ L₂ tbl (setShift L₂ Γ) ∪ negDomSet L₁ tbl.[0] (Γ + setShift L₂ Γ + 1)) :=
    Derivable.wk (isFormulaSet_translated_union hT hΓs _) hU (Derivable.shift hd)
  exact translated_of_le hS hT hdom hΓs hM hd'

lemma translated_all (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) (hdom : Provable S (^∃ tbl.[0])) {Γ p : V}
    (hΓ : IsFormulaSet L₂ Γ) (hp : ^∀ p ∈ Γ)
    (hd : TranslatedDerivable S L₂ tbl (insert (free L₂ p) (setShift L₂ Γ))) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hpΓ : p ≤ Γ := le_trans (le_qqAll p) (lt_of_mem hp).le
  have hp1 : IsSemiformula L₂ 1 p := by simpa using IsSemiformula.all.mp (hΓ _ hp)
  have hΓ₁ : IsFormulaSet L₂ (insert (free L₂ p) (setShift L₂ Γ)) :=
    IsFormulaSet.insert_iff.mpr ⟨IsSemiformula.free hp1, IsFormulaSet.setShift hΓ⟩
  have hM₁ : insert (free L₂ p) (setShift L₂ Γ) ≤
      insert (free L₂ p) (setShift L₂ Γ) + (Γ + 1) := le_add_right le_rfl
  have hΓM : Γ + 1 ≤ insert (free L₂ p) (setShift L₂ Γ) + (Γ + 1) := le_add_left le_rfl
  have hfresh : ∀ j, Γ + 1 ≤ j → j < insert (free L₂ p) (setShift L₂ Γ) + (Γ + 1) →
      ∀ q ∈ insert (free L₂ p) (setShift L₂ Γ), fvSubst L₂ (freshVec j) q = shift L₂ q := by
    intro j hj _ q hq
    have hΓj : Γ < j := lt_of_lt_of_le (lt_add_one Γ) hj
    rcases mem_bitInsert_iff.mp hq with rfl | hq
    · exact fvSubst_freshVec_free hp1 hpΓ hΓj
    · obtain ⟨ψ, hψ, rfl⟩ := mem_setShift_iff.mp hq
      exact fvSubst_freshVec_shift (hΓ ψ hψ) (lt_of_mem hψ).le hΓj
  have hd' := derivable_translated_bound hT hΓ₁ hM₁ hd
  have hd'' := elim_translateSet hS hT hdom hΓ₁ hΓM hfresh hd'
  rw [translateSet_insert, translate_free hT hp1, translateSet_setShift hT hΓ,
    negDomSet_succ_eq_insert_setShift (d := tbl.[0]) hT.domain Γ] at hd''
  have hd3 : Derivable S (insert (neg L₁ (substs1 L₁ (^&0) tbl.[0]))
      (insert (free L₁ (translate L₁ L₂ tbl p))
        (setShift L₁ (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ)))) :=
    Derivable.ofSetEq
      (fun x ↦ by simp only [mem_setShift_union, mem_cup_iff, mem_bitInsert_iff]; tauto) hd''
  obtain ⟨hnd, hF₂⟩ := IsFormulaSet.insert_iff.mp hd3.isFormulaSet
  obtain ⟨htf, hs⟩ := IsFormulaSet.insert_iff.mp hF₂
  have hX := derivable_insert_or hs hnd htf hd3
  have hmem : ^∀ imp L₁ tbl.[0] (translate L₁ L₂ tbl p) ∈ translateSet L₁ L₂ tbl Γ := by
    have h₁ : translate L₁ L₂ tbl (^∀ p) ∈ translateSet L₁ L₂ tbl Γ :=
      by simp; grind
    rwa [translate_all (IsSemiformula.isUFormula hp1), domainAt_zero hT] at h₁
  have hfree : free L₁ (imp L₁ tbl.[0] (translate L₁ L₂ tbl p)) =
      neg L₁ (substs1 L₁ (^&0) tbl.[0]) ^⋎ free L₁ (translate L₁ L₂ tbl p) :=
    free_imp hT.domain (IsSemiformula.translate hT hp1)
  have hp' : Derivable S (insert (free L₁ (imp L₁ tbl.[0] (translate L₁ L₂ tbl p)))
      (setShift L₁ (translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] Γ))) := by
    rwa [hfree]
  unfold TranslatedDerivable
  exact Derivable.all_m (mem_cup_iff.mpr (Or.inl hmem)) hp'

end rules

end SoundnessRules

section TranslationSoundness

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


/-! ## Substitution of a closed term into translated formulas -/

section formSubst

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section defs

variable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable]

/-- The code of the equivalence between the translations of `φ[t]` and `φ[&b]`. -/
noncomputable def translateSubstEquiv (tbl t b p : V) : V :=
  iff L₁ (translate L₁ L₂ tbl (substs1 L₂ t p)) (translate L₁ L₂ tbl (substs1 L₂ (^&b) p))

instance translateSubstEquiv.definable : 𝚺ᴬ₁-Function₄[V] translateSubstEquiv L₁ L₂ := by
  definability

/-- The fresh free variable of the quantifier case, bounding the codes of `substHyp` and of the
equivalence of the translated matrices. It has no counterpart in the literature. -/
noncomputable def quantFresh (tbl t b x : V) : V :=
  max (substHyp L₁ L₂ tbl t b) (iff L₁ (translate L₁ L₂ tbl (subst L₂ ?[^#0, t] (π₂ (x - 1))))
    (translate L₁ L₂ tbl (subst L₂ ?[^#0, ^&b] (π₂ (x - 1)))))

instance quantFresh.definable : 𝚺ᴬ₁-Function₄[V] quantFresh L₁ L₂ := by
  definability

end defs

section value

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S] {tbl : V}

omit [L₂.Eq] in
lemma translate_substs1_all {t q : V} (ht : IsSemiterm L₂ 0 t)
    (hq : IsSemiformula L₂ 2 q) :
    translate L₁ L₂ tbl (substs1 L₂ t (^∀ q)) =
      ^∀ imp L₁ (domainAt L₁ tbl 0) (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q)) := by
  have h₁ : IsSemitermVec L₂ 2 1 (?[^#(0 : V), t] : V) := by simp [IsSemiterm.of_zero ht]
  unfold substs1
  rw [substs_all hq.isUFormula, qVec_closed ht, translate_all (hq.subst h₁).isUFormula]

omit [L₂.Eq] in
lemma translate_substs1_exs {t q : V} (ht : IsSemiterm L₂ 0 t)
    (hq : IsSemiformula L₂ 2 q) :
    translate L₁ L₂ tbl (substs1 L₂ t (^∃ q)) =
      ^∃ (domainAt L₁ tbl 0 ^⋏ translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q)) := by
  have h₁ : IsSemitermVec L₂ 2 1 (?[^#(0 : V), t] : V) := by simp [IsSemiterm.of_zero ht]
  unfold substs1
  rw [substs_ex hq.isUFormula, qVec_closed ht, translate_exs (hq.subst h₁).isUFormula]

omit [L₁.Eq] [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_all_iff_V {δ θ₁ θ₂ s : V} (hδ : IsSemiformula L₁ 1 δ)
    (hθ₁ : IsSemiformula L₁ 1 θ₁) (hθ₂ : IsSemiformula L₁ 1 θ₂)
    (h : Derivable S (insert (^∀ (iff L₁ θ₁ θ₂)) s)) :
    Derivable S (insert (iff L₁ (^∀ imp L₁ δ θ₁) (^∀ imp L₁ δ θ₂)) s) := by
  have h₁ : Derivable S (insert (∀¹ ((⟨θ₁, by simpa using hθ₁⟩ : Semiformula V L₁ 1) 🡘
      ⟨θ₂, by simpa using hθ₂⟩)).val s) := by
    simpa only [Semiformula.val_all, Semiformula.val_iff] using h
  have h₂ := Derivable.of_tprovable_imp
    (tprovable_all_iff_all_domain (T := S) ⟨δ, by simpa using hδ⟩
      ⟨θ₁, by simpa using hθ₁⟩ ⟨θ₂, by simpa using hθ₂⟩) h₁
  simpa only [Semiformula.val_all, Semiformula.val_iff, Semiformula.val_imp] using h₂

omit [L₁.Eq] [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_exs_iff_V {δ θ₁ θ₂ s : V} (hδ : IsSemiformula L₁ 1 δ)
    (hθ₁ : IsSemiformula L₁ 1 θ₁) (hθ₂ : IsSemiformula L₁ 1 θ₂)
    (h : Derivable S (insert (^∀ (iff L₁ θ₁ θ₂)) s)) :
    Derivable S (insert (iff L₁ (^∃ (δ ^⋏ θ₁)) (^∃ (δ ^⋏ θ₂))) s) := by
  have h₁ : Derivable S (insert (∀¹ ((⟨θ₁, by simpa using hθ₁⟩ : Semiformula V L₁ 1) 🡘
      ⟨θ₂, by simpa using hθ₂⟩)).val s) := by
    simpa only [Semiformula.val_all, Semiformula.val_iff] using h
  have h₂ := Derivable.of_tprovable_imp
    (tprovable_all_iff_exs_domain (T := S) ⟨δ, by simpa using hδ⟩
      ⟨θ₁, by simpa using hθ₁⟩ ⟨θ₂, by simpa using hθ₂⟩) h₁
  simpa only [Semiformula.val_exs, Semiformula.val_iff, Semiformula.val_and] using h₂

omit [L₁.Eq] [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_iff_and_V {X X' Y Y' s : V} (hX : IsSemiformula L₁ 0 X)
    (hX' : IsSemiformula L₁ 0 X') (hY : IsSemiformula L₁ 0 Y) (hY' : IsSemiformula L₁ 0 Y')
    (h₁ : Derivable S (insert (iff L₁ X X') s))
    (h₂ : Derivable S (insert (iff L₁ Y Y') s)) :
    Derivable S (insert (iff L₁ (X ^⋏ Y) (X' ^⋏ Y')) s) := by
  have h₃ : Derivable S (insert ((⟨X, hX⟩ : Formula V L₁) 🡘 ⟨X', hX'⟩).val s) := by
    simpa only [Semiformula.val_iff] using h₁
  have h₄ : Derivable S (insert ((⟨Y, hY⟩ : Formula V L₁) 🡘 ⟨Y', hY'⟩).val s) := by
    simpa only [Semiformula.val_iff] using h₂
  have h₅ : Derivable S (insert
      (((⟨X, hX⟩ : Formula V L₁) ⋏ ⟨Y, hY⟩) 🡘 ((⟨X', hX'⟩ : Formula V L₁) ⋏ ⟨Y', hY'⟩)).val s) :=
    Derivable.of_tprovable_imp₂ (by cl_prover) h₃ h₄
  simpa only [Semiformula.val_and, Semiformula.val_iff] using h₅

omit [L₁.Eq] [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_iff_or_V {X X' Y Y' s : V} (hX : IsSemiformula L₁ 0 X)
    (hX' : IsSemiformula L₁ 0 X') (hY : IsSemiformula L₁ 0 Y) (hY' : IsSemiformula L₁ 0 Y')
    (h₁ : Derivable S (insert (iff L₁ X X') s))
    (h₂ : Derivable S (insert (iff L₁ Y Y') s)) :
    Derivable S (insert (iff L₁ (X ^⋎ Y) (X' ^⋎ Y')) s) := by
  have h₃ : Derivable S (insert ((⟨X, hX⟩ : Formula V L₁) 🡘 ⟨X', hX'⟩).val s) := by
    simpa only [Semiformula.val_iff] using h₁
  have h₄ : Derivable S (insert ((⟨Y, hY⟩ : Formula V L₁) 🡘 ⟨Y', hY'⟩).val s) := by
    simpa only [Semiformula.val_iff] using h₂
  have h₅ : Derivable S (insert
      (((⟨X, hX⟩ : Formula V L₁) ⋎ ⟨Y, hY⟩) 🡘 ((⟨X', hX'⟩ : Formula V L₁) ⋎ ⟨Y', hY'⟩)).val s) :=
    Derivable.of_tprovable_imp₂ (by cl_prover) h₃ h₄
  simpa only [Semiformula.val_or, Semiformula.val_iff] using h₅

omit [L₁.Eq] [𝗘𝗤 L₁ ⪯ S] in
lemma derivable_iff_neg_V {X X' s : V} (hX : IsSemiformula L₁ 0 X)
    (hX' : IsSemiformula L₁ 0 X') (h : Derivable S (insert (iff L₁ X X') s)) :
    Derivable S (insert (iff L₁ (neg L₁ X) (neg L₁ X')) s) := by
  have h₁ : Derivable S (insert ((⟨X, hX⟩ : Formula V L₁) 🡘 ⟨X', hX'⟩).val s) := by
    simpa only [Semiformula.val_iff] using h
  have h₂ : Derivable S (insert
      ((∼(⟨X, hX⟩ : Formula V L₁)) 🡘 ∼(⟨X', hX'⟩ : Formula V L₁)).val s) :=
    Derivable.of_tprovable_imp (by cl_prover) h₁
  simpa only [Semiformula.val_neg, Semiformula.val_iff] using h₂

omit [L₂.Eq] in
lemma translate_substs1_nrel {t k R v : V} (ht : IsSemiterm L₂ 0 t)
    (hR : L₂.IsRel k R) (hv : IsSemitermVec L₂ k 1 v) :
    translate L₁ L₂ tbl (substs1 L₂ t (^nrel k R v)) =
      neg L₁ (translate L₁ L₂ tbl (substs1 L₂ t (^rel k R v))) := by
  have hw : IsSemitermVec L₂ 1 0 (?[t] : V) := by simp [ht]
  unfold substs1
  rw [substs_nrel hR hv.isUTerm, substs_rel hR hv.isUTerm,
    translate_nrel hR (hw.termSubstVec hv).isUTerm, translate_rel hR (hw.termSubstVec hv).isUTerm]

omit [L₂.Eq] in
lemma substs_rel_val {k : ℕ} (R : L₂.Rel k) {c v : V} (hc : IsSemiterm L₂ 0 c)
    (hv : IsSemitermVec L₂ (k : V) 1 v) :
    ∃ u : Fin k → Term V L₂, (∀ i : Fin k, (u i).val = termSubst L₂ ?[c] v.[(i : ℕ)]) ∧
      subst L₂ ?[c] (^rel (k : V) ⌜R⌝ v) = (Semiformula.rel R u).val := by
  have hw : IsSemitermVec L₂ (1 : V) 0 ?[c] := by simp [hc]
  obtain ⟨u, hu⟩ := exists_termVec (IsSemitermVec.termSubstVec hw hv)
  use u
  and_intros
  · intro i
    rw [← nth_termSubstVec hv.isUTerm (by simp), ← hu]
    simp
  · rw [substs_rel (codeIn_rel_quote R) hv.isUTerm, Semiformula.rel_val, hu]

lemma derivable_iff_translate_rel (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t b : V}
    (ht : IsSemiterm L₂ 0 t)
    {k : ℕ} (R : L₂.Rel k) {v : V} (hv : IsSemitermVec L₂ (k : V) 1 v) :
    Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (^rel (k : V) ⌜R⌝ v))
      (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hH := isFormulaSet_substHyp hT ht b
  obtain ⟨u₁, hu₁, hf₁⟩ := substs_rel_val R ht hv
  obtain ⟨u₂, hu₂, hf₂⟩ := substs_rel_val R (c := ^&b) (by simp) hv
  unfold translateSubstEquiv substs1
  rw [hf₁, hf₂, translate_rel_typed hT R u₁, translate_rel_typed hT R u₂]
  have hΦ (i : Fin k) : Derivable S (insert (∀¹ (h.domT 🡒
      (varEqualT hT (u₁ i) 🡘 varEqualT hT (u₂ i)))).val (substHyp L₁ L₂ tbl t b)) := by
    rw [← termSubstEquiv_eq_typed h (hu₁ i) (hu₂ i)]
    exact derivable_termSubstEquiv hS h hL₂ ht (hv.nth (by simp))
  have hc := Derivable.conj_typed hH hΦ
  let C : Semiformula V L₁ (0 + k) :=
    (h.relT R).subst (fun i ↦ Semiterm.bvar (i.addCast 0))
  have hg := Derivable.of_tprovable_imp
    (relativizedImp_congr (T := S) h.domT (fun i ↦ varEqualT hT (u₁ i))
      (fun i ↦ varEqualT hT (u₂ i)) C) hc
  simpa only [Semiformula.val_iff] using hg

omit [L₂.Eq] in
lemma isSemiformula_translate_subst (hT : IsTable L₁ L₂ tbl) {t q : V} (ht : IsSemiterm L₂ 0 t)
    (hq : IsSemiformula L₂ 2 q) :
    IsSemiformula L₁ 1 (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q)) :=
  have h : IsSemitermVec L₂ 2 1 (?[^#(0 : V), t] : V) := by simp [IsSemiterm.of_zero ht]
  IsSemiformula.translate hT (hq.subst h)

omit [𝗘𝗤 _ ⪯ S] [L₂.Eq] in
lemma derivable_all_of_quantFresh (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (hT : IsTable L₁ L₂ tbl) {t b q x : V} (ht : IsSemiterm L₂ 0 t) (hq : IsSemiformula L₂ 2 q)
    (hx : π₂(x - 1) = q)
    (ih : Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b
      (subst L₂ ?[^&(quantFresh L₁ L₂ tbl t b x), ^#(0 : V)] q)) (substHyp L₁ L₂ tbl t b))) :
    Derivable S (insert (^∀ iff L₁ (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q))
      (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), ^&b] q))) (substHyp L₁ L₂ tbl t b)) := by
  have hb : IsSemiterm L₂ 0 (^&b) := by simp
  have hA₁ := isSemiformula_translate_subst (tbl := tbl) (L₁ := L₁) hT ht hq
  have hA₂ := isSemiformula_translate_subst (tbl := tbl) (L₁ := L₁) hT hb hq
  unfold translateSubstEquiv at ih
  have hθ₁ : IsSemiformula L₂ 1 (subst L₂ ?[^#(0 : V), t] q) :=
    hq.subst (by simp [IsSemiterm.of_zero ht])
  have hθ₂ : IsSemiformula L₂ 1 (subst L₂ ?[^#(0 : V), ^&b] q) := hq.subst (by simp)
  rw [substs1_subst_fvar_bvar ht hq, substs1_subst_fvar_bvar hb hq,
    translate_substs1_fvar hT _ hθ₁, translate_substs1_fvar hT _ hθ₂] at ih
  have e : substs1 L₁ (^&(quantFresh L₁ L₂ tbl t b x))
      (iff L₁ (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q))
        (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), ^&b] q))) =
      iff L₁ (substs1 L₁ (^&(quantFresh L₁ L₂ tbl t b x))
          (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q)))
        (substs1 L₁ (^&(quantFresh L₁ L₂ tbl t b x))
          (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), ^&b] q))) := by
    unfold substs1
    exact subst_iff (m := 0) hA₁ hA₂ (by simp)
  have hsu : substHyp L₁ L₂ tbl t b ≤ quantFresh L₁ L₂ tbl t b x := le_max_left _ _
  have hpu : iff L₁ (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), t] q))
      (translate L₁ L₂ tbl (subst L₂ ?[^#(0 : V), ^&b] q)) ≤ quantFresh L₁ L₂ tbl t b x := by
    unfold quantFresh
    rw [hx]
    exact le_max_right _ _
  exact Derivable.all_of_fresh hS hsu hpu (IsSemiformula.iff.mpr ⟨hA₁, hA₂⟩)
    (by rw [e]; exact ih)

theorem derivable_translateSubstEquiv
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t b p : V}
    (ht : IsSemiterm L₂ 0 t) (hp : IsSemiformula L₂ 1 p) :
    Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b p) (substHyp L₁ L₂ tbl t b)) := by
  have hT := h.toIsTable
  have hH := isFormulaSet_substHyp hT ht b
  have hb : IsSemiterm L₂ 0 (^&b) := by simp
  have hδ : IsSemiformula L₁ 1 (domainAt L₁ tbl 0) := hT.isSemiformula_domainAt (by simp)
  have hP : 𝚺ᴬ₁-Predicate fun p : V ↦
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b p) (substHyp L₁ L₂ tbl t b)) := by
    definability
  have hg : 𝚺ᴬ₁-Function₁ (quantFresh L₁ L₂ tbl t b) := by
    definability
  have hrel : ∀ k r v, L₂.IsRel k r → IsSemitermVec L₂ k 1 v →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (^rel k r v))
        (substHyp L₁ L₂ tbl t b)) := by
    intro k r v hR hv
    obtain ⟨k', R', rfl, rfl⟩ := hL₂.1 _ _ hR
    exact derivable_iff_translate_rel hS h hL₂ ht R' hv
  have hnrel : ∀ k r v, L₂.IsRel k r → IsSemitermVec L₂ k 1 v →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (^nrel k r v))
        (substHyp L₁ L₂ tbl t b)) := by
    intro k r v hR hv
    obtain ⟨k', R', rfl, rfl⟩ := hL₂.1 _ _ hR
    have hX := derivable_iff_translate_rel (b := b) hS h hL₂ ht R' hv
    have hX₁ : IsSemiformula L₁ 0 (translate L₁ L₂ tbl (substs1 L₂ t (^rel (k' : V) ⌜R'⌝ v))) :=
      IsSemiformula.translate hT (IsSemiformula.substs1 ht (IsSemiformula.rel.mpr ⟨hR, hv⟩))
    have hX₂ : IsSemiformula L₁ 0 (translate L₁ L₂ tbl (substs1 L₂ (^&b) (^rel (k' : V) ⌜R'⌝ v))) :=
      IsSemiformula.translate hT (IsSemiformula.substs1 hb (IsSemiformula.rel.mpr ⟨hR, hv⟩))
    unfold translateSubstEquiv at hX ⊢
    rw [translate_substs1_nrel ht hR hv, translate_substs1_nrel hb hR hv]
    exact derivable_iff_neg_V hX₁ hX₂ hX
  have hverum : Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b ^⊤)
      (substHyp L₁ L₂ tbl t b)) := by
    have h₁ := Derivable.of_tprovable (T := S) (φ := (⊤ : Formula V L₁) 🡘 ⊤) hH (by cl_prover)
    simp only [translateSubstEquiv, substs1, substs_verum, translate_verum]
    simpa only [Semiformula.val_iff, Semiformula.val_verum] using h₁
  have hfalsum : Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b ^⊥)
      (substHyp L₁ L₂ tbl t b)) := by
    have h₁ := Derivable.of_tprovable (T := S) (φ := (⊥ : Formula V L₁) 🡘 ⊥) hH (by cl_prover)
    simp only [translateSubstEquiv, substs1, substs_falsum, translate_falsum]
    simpa only [Semiformula.val_iff, Semiformula.val_falsum] using h₁
  have hand : ∀ p q, IsSemiformula L₂ 1 p → IsSemiformula L₂ 1 q →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b p) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b q) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (p ^⋏ q))
        (substHyp L₁ L₂ tbl t b)) := by
    intro p q hp₁ hq₁ ih₁ ih₂
    unfold translateSubstEquiv at ih₁ ih₂ ⊢
    rw [substs1_and hp₁ hq₁, substs1_and hp₁ hq₁ (t := ^&b),
      translate_and (IsSemiformula.substs1 ht hp₁).isUFormula
        (IsSemiformula.substs1 ht hq₁).isUFormula,
      translate_and (IsSemiformula.substs1 hb hp₁).isUFormula
        (IsSemiformula.substs1 hb hq₁).isUFormula]
    exact derivable_iff_and_V (IsSemiformula.translate hT (IsSemiformula.substs1 ht hp₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 hb hp₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 ht hq₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 hb hq₁)) ih₁ ih₂
  have hor : ∀ p q, IsSemiformula L₂ 1 p → IsSemiformula L₂ 1 q →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b p) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b q) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (p ^⋎ q))
        (substHyp L₁ L₂ tbl t b)) := by
    intro p q hp₁ hq₁ ih₁ ih₂
    unfold translateSubstEquiv at ih₁ ih₂ ⊢
    rw [substs1_or hp₁ hq₁, substs1_or hp₁ hq₁ (t := ^&b),
      translate_or (IsSemiformula.substs1 ht hp₁).isUFormula
        (IsSemiformula.substs1 ht hq₁).isUFormula,
      translate_or (IsSemiformula.substs1 hb hp₁).isUFormula
        (IsSemiformula.substs1 hb hq₁).isUFormula]
    exact derivable_iff_or_V (IsSemiformula.translate hT (IsSemiformula.substs1 ht hp₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 hb hp₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 ht hq₁))
      (IsSemiformula.translate hT (IsSemiformula.substs1 hb hq₁)) ih₁ ih₂
  have hall : ∀ q, IsSemiformula L₂ 2 q →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b
        (subst L₂ ?[^&(quantFresh L₁ L₂ tbl t b (^∀ q)), ^#(0 : V)] q)) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (^∀ q))
        (substHyp L₁ L₂ tbl t b)) := by
    intro q hq ih
    have hA := derivable_all_of_quantFresh hS hT ht hq (pi2_qqAll_sub_one q) ih
    unfold translateSubstEquiv
    rw [translate_substs1_all ht hq, translate_substs1_all hb hq]
    exact derivable_all_iff_V hδ (isSemiformula_translate_subst hT ht hq)
      (isSemiformula_translate_subst hT hb hq) hA
  have hexs : ∀ q, IsSemiformula L₂ 2 q →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b
        (subst L₂ ?[^&(quantFresh L₁ L₂ tbl t b (^∃ q)), ^#(0 : V)] q)) (substHyp L₁ L₂ tbl t b)) →
      Derivable S (insert (translateSubstEquiv L₁ L₂ tbl t b (^∃ q))
        (substHyp L₁ L₂ tbl t b)) := by
    intro q hq ih
    have hA := derivable_all_of_quantFresh hS hT ht hq (pi2_qqExs_sub_one q) ih
    unfold translateSubstEquiv
    rw [translate_substs1_exs ht hq, translate_substs1_exs hb hq]
    exact derivable_exs_iff_V hδ (isSemiformula_translate_subst hT ht hq)
      (isSemiformula_translate_subst hT hb hq) hA
  exact IsSemiformula.sigma1_induction_fvar hP hg hrel hnrel hverum hfalsum hand hor hall hexs hp
end value

end formSubst

/-! ## The existential rule -/

section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open PeanoMinus ISigma0 ISigma1

section rules

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S] {tbl : V}

omit [𝗘𝗤 _ ⪯ S] [L₂.Eq] in
lemma derivable_insert_translate_substs (hT : IsTable L₁ L₂ tbl) {t b p Θ : V}
    (ht : IsSemiterm L₂ 0 t) (hp : IsSemiformula L₂ 1 p) (hΘ : IsFormulaSet L₁ Θ)
    (hD : negDomSet L₁ tbl.[0] t ⊆ Θ)
    (hX : Derivable S (insert (translate L₁ L₂ tbl (substs1 L₂ t p)) Θ))
    (hI : Derivable S (insert (iff L₁ (translate L₁ L₂ tbl (substs1 L₂ t p))
      (translate L₁ L₂ tbl (substs1 L₂ (^&b) p))) (substHyp L₁ L₂ tbl t b))) :
    Derivable S (insert (translate L₁ L₂ tbl (substs1 L₂ (^&b) p))
      (insert (neg L₁ (substs1 L₁ (^&b) tbl.[0]))
        (insert (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) Θ))) := by
  have hn₁ : IsFormula L₁ (neg L₁ (substs1 L₁ (^&b) tbl.[0])) :=
    (IsSemiformula.substs1 (n := 0) (by simp) hT.domain.isSemiformula).neg
  have hE : IsSemiformula L₁ 1 (varEqual L₁ L₂ tbl t) := by
    simpa using IsSemiformula.varEqual hT ht
  have hn₂ : IsFormula L₁ (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) :=
    (IsSemiformula.substs1 (n := 0) (by simp) hE).neg
  have hpt : IsFormula L₂ (substs1 L₂ t p) := IsSemiformula.substs1 (n := 0) ht hp
  have hpb : IsFormula L₂ (substs1 L₂ (^&b) p) := IsSemiformula.substs1 (n := 0) (by simp) hp
  have hX' : IsFormula L₁ (translate L₁ L₂ tbl (substs1 L₂ t p)) := IsSemiformula.translate hT hpt
  have hY' : IsFormula L₁ (translate L₁ L₂ tbl (substs1 L₂ (^&b) p)) :=
    IsSemiformula.translate hT hpb
  have hs : IsFormulaSet L₁ (insert (neg L₁ (substs1 L₁ (^&b) tbl.[0]))
      (insert (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) Θ)) :=
    IsFormulaSet.insert_iff.mpr ⟨hn₁, IsFormulaSet.insert_iff.mpr ⟨hn₂, hΘ⟩⟩
  have hXs := Derivable.wk (IsFormulaSet.insert_iff.mpr ⟨hX', hs⟩) (by
    intro x hx
    grind [mem_bitInsert_iff]) hX
  have hIs := Derivable.wk (IsFormulaSet.insert_iff.mpr
    ⟨IsSemiformula.iff.mpr ⟨hX', hY'⟩, hs⟩) (by
    intro x hx
    have := @hD x
    grind [substHyp, mem_bitInsert_iff]) hI
  exact derivable_of_iff_mp (⟨_, hX'⟩ : Formula V L₁) ⟨_, hY'⟩ hIs hXs

omit [𝗘𝗤 _ ⪯ S] [L₂.Eq] in
lemma derivable_exs_body (hT : IsTable L₁ L₂ tbl) {p b s : V} (hs : IsFormulaSet L₁ s)
    (hp : IsSemiformula L₂ 1 p) (hm : ^∃ (tbl.[0] ^⋏ translate L₁ L₂ tbl p) ∈ s)
    (hn : neg L₁ (substs1 L₁ (^&b) tbl.[0]) ∈ s)
    (hd : Derivable S (insert (translate L₁ L₂ tbl (substs1 L₂ (^&b) p)) s)) :
    Derivable S s := by
  have hδ : IsSemiformula L₁ 1 tbl.[0] := hT.domain.isSemiformula
  have hp' : IsSemiformula L₁ 1 (translate L₁ L₂ tbl p) := IsSemiformula.translate hT hp
  have hA : IsFormula L₁ (substs1 L₁ (^&b) tbl.[0]) := IsSemiformula.substs1 (n := 0) (by simp) hδ
  have hB : IsFormula L₁ (substs1 L₁ (^&b) (translate L₁ L₂ tbl p)) :=
    IsSemiformula.substs1 (n := 0) (by simp) hp'
  have hAB : IsFormula L₁ (substs1 L₁ (^&b) tbl.[0] ^⋏ substs1 L₁ (^&b) (translate L₁ L₂ tbl p)) :=
    IsSemiformula.and.mpr ⟨hA, hB⟩
  have hs' : IsFormulaSet L₁ (insert (substs1 L₁ (^&b) tbl.[0] ^⋏
      substs1 L₁ (^&b) (translate L₁ L₂ tbl p)) s) :=
    IsFormulaSet.insert_iff.mpr ⟨hAB, hs⟩
  have hmem : substs1 L₁ (^&b) (tbl.[0] ^⋏ translate L₁ L₂ tbl p) =
      substs1 L₁ (^&b) tbl.[0] ^⋏ substs1 L₁ (^&b) (translate L₁ L₂ tbl p) := by
    unfold substs1
    rw [substs_and hδ.isUFormula hp'.isUFormula]
  rw [translate_substs1_fvar hT b hp] at hd
  have d₁ := Derivable.em (T := S) (IsFormulaSet.insert_iff.mpr ⟨hA, hs'⟩)
    (substs1 L₁ (^&b) tbl.[0])
    (mem_bitInsert_iff.mpr (Or.inl rfl))
    (mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr hn))))
  have d₂ := Derivable.wk (IsFormulaSet.insert_iff.mpr ⟨hB, hs'⟩) (by
    intro x hx
    grind [mem_bitInsert_iff]) hd
  have h₁ : Derivable S (insert (substs1 L₁ (^&b) (tbl.[0] ^⋏ translate L₁ L₂ tbl p)) s) := by
    rw [hmem]
    exact Derivable.and_m (mem_bitInsert_iff.mpr (Or.inl rfl)) d₁ d₂
  exact Derivable.ex_m hm (by simp) h₁

omit [𝗘𝗤 _ ⪯ S] [L₂.Eq] in
lemma derivable_neg_exs_definesElement
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p) (hT : IsTable L₁ L₂ tbl)
    {t b Θ : V} (ht : IsSemiterm L₂ 0 t) (hΘ : IsFormulaSet L₁ Θ) (hsu : Θ ≤ b)
    (hpu : tbl.[0] ^⋏ varEqual L₁ L₂ tbl t ≤ b)
    (hd : Derivable S (insert (neg L₁ (substs1 L₁ (^&b) tbl.[0]))
      (insert (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) Θ))) :
    Derivable S (insert (neg L₁ (^∃ (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t))) Θ) := by
  have hδ : IsSemiformula L₁ 1 tbl.[0] := hT.domain.isSemiformula
  have hE : IsSemiformula L₁ 1 (varEqual L₁ L₂ tbl t) := by
    simpa using IsSemiformula.varEqual hT ht
  have hn₁ : IsFormula L₁ (neg L₁ (substs1 L₁ (^&b) tbl.[0])) :=
    (IsSemiformula.substs1 (n := 0) (by simp) hδ).neg
  have hn₂ : IsFormula L₁ (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) :=
    (IsSemiformula.substs1 (n := 0) (by simp) hE).neg
  have hA : IsFormula L₁ (substs1 L₁ (^&b) tbl.[0]) := IsSemiformula.substs1 (n := 0) (by simp) hδ
  have hB : IsFormula L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t)) :=
    IsSemiformula.substs1 (n := 0) (by simp) hE
  have hsub : substs1 L₁ (^&b) (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t) =
      substs1 L₁ (^&b) tbl.[0] ^⋏ substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t) := by
    unfold substs1
    rw [substs_and hδ.isUFormula hE.isUFormula]
  have hneg : neg L₁ (substs1 L₁ (^&b) (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t)) =
      neg L₁ (substs1 L₁ (^&b) tbl.[0]) ^⋎ neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t)) := by
    rw [hsub, neg_and hA.isUFormula hB.isUFormula]
  have hp : IsSemiformula L₁ 1 (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t) := IsSemiformula.and.mpr ⟨hδ, hE⟩
  have h₁ := derivable_insert_or hΘ hn₁ hn₂ hd
  rw [← hneg] at h₁
  exact Derivable.neg_exs_of_fresh hS hsu hpu hp h₁

lemma derivable_exs_definesElement
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {t Θ : V}
    (ht : IsSemiterm L₂ 0 t)
    (hΘ : IsFormulaSet L₁ Θ) (hD : negDomSet L₁ tbl.[0] t ⊆ Θ) :
    Derivable S (insert (^∃ (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t)) Θ) := by
  have hT := h.toIsTable
  have hd : tbl.[0] = h.domT.val := rfl
  have hDef : Derivable S (insert (definesElement h.domT
      (varEqualT hT (⟨t, ht⟩ : Term V L₂))).val (negDomSet L₁ tbl.[0] t)) := by
    rw [definesElement_domT_val h]
    exact derivable_definesElement hS h hL₂ ht
  have h₁ := Derivable.of_tprovable_imp
    (definesElement_exists (T := S) h.domT (varEqualT hT (⟨t, ht⟩ : Term V L₂))) hDef
  have hval : (∃¹ (h.domT ⋏ varEqualT hT (⟨t, ht⟩ : Term V L₂))).val =
      ^∃ (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t) := by
    simp only [Semiformula.val_exs, Semiformula.val_and, varEqualT_val, ← hd]
  rw [hval] at h₁
  have hδ : IsSemiformula L₁ 1 tbl.[0] := hT.domain.isSemiformula
  have hE : IsSemiformula L₁ 1 (varEqual L₁ L₂ tbl t) := by
    simpa using IsSemiformula.varEqual hT ht
  have hδE : IsSemiformula L₁ 1 (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t) :=
    IsSemiformula.and.mpr ⟨hδ, hE⟩
  have hF : IsFormulaSet L₁ (insert (^∃ (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t)) Θ) :=
    IsFormulaSet.insert_iff.mpr ⟨IsSemiformula.exs.mpr (by simpa using hδE), hΘ⟩
  exact Derivable.wk hF (by
    intro x hx
    have := @hD x
    grind [mem_bitInsert_iff]) h₁

lemma translated_exs (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {Γ p t : V}
    (hΓ : IsFormulaSet L₂ Γ)
    (hp : ^∃ p ∈ Γ) (ht : IsTerm L₂ t)
    (hd : TranslatedDerivable S L₂ tbl (insert (substs1 L₂ t p) Γ)) :
    TranslatedDerivable S L₂ tbl Γ := by
  have hT := h.toIsTable
  have hp1 : IsSemiformula L₂ 1 p := by simpa using IsSemiformula.exs.mp (hΓ _ hp)
  have hpt : IsFormula L₂ (substs1 L₂ t p) := IsSemiformula.substs1 (n := 0) ht hp1
  set M := insert (substs1 L₂ t p) Γ + t
  set Θ := translateSet L₁ L₂ tbl Γ ∪ negDomSet L₁ tbl.[0] M
  have hM : insert (substs1 L₂ t p) Γ ≤ M := le_add_right le_rfl
  have htM : t ≤ M := le_add_left le_rfl
  have hΓM : Γ ≤ M := by
    have h₁ : Γ ≤ insert (substs1 L₂ t p) Γ := le_of_subset (by
      intro x hx
      simp [hx])
    exact le_trans h₁ hM
  have hΘf : IsFormulaSet L₁ Θ := isFormulaSet_translated_union hT hΓ M
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b, Θ ≤ b ∧ tbl.[0] ^⋏ varEqual L₁ L₂ tbl t ≤ b :=
    ⟨Θ + (tbl.[0] ^⋏ varEqual L₁ L₂ tbl t), le_add_right le_rfl, le_add_left le_rfl⟩
  have hX := translated_insert hT hpt hΓ hM hd
  have hD : negDomSet L₁ tbl.[0] t ⊆ Θ := by
    intro x hx
    exact mem_cup_iff.mpr (Or.inr (negDomSet_mono htM hx))
  have hK := derivable_insert_translate_substs hT ht hp1 hΘf hD hX
    (derivable_translateSubstEquiv (t := t) (b := b) hS h hL₂ ht hp1)
  have hm0 : translate L₁ L₂ tbl (^∃ p) ∈ translateSet L₁ L₂ tbl Γ :=
    by simp; grind
  rw [translate_exs (IsSemiformula.isUFormula hp1), domainAt_zero hT] at hm0
  have hm : ^∃ (tbl.[0] ^⋏ translate L₁ L₂ tbl p) ∈
      insert (neg L₁ (substs1 L₁ (^&b) tbl.[0]))
        (insert (neg L₁ (substs1 L₁ (^&b) (varEqual L₁ L₂ tbl t))) Θ) :=
    mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inl hm0)))))
  have hS2 := derivable_exs_body hT (IsFormulaSet.insert_iff.mp hK.isFormulaSet).2 hp1 hm
    (mem_bitInsert_iff.mpr (Or.inl rfl)) hK
  have hS3 := derivable_neg_exs_definesElement hS hT ht hΘf hb₁ hb₂ hS2
  have hS4 := derivable_exs_definesElement hS h hL₂ ht hΘf hD
  exact translated_of_le hS hT h.exs_domain hΓ hΓM (Derivable.cut _ hS4 hS3)

end rules

/-! ## Translated derivability of derivable sets -/

section rules

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S] {tbl : V}

theorem TranslatedDerivable.of_derivable
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {S' : Theory L₂} [S'.Δ₁]
    (hax : ∀ p ∈ S'.Δ₁Class (V := V), IsFormula L₂ p →
      Provable S (Bootstrapping.translate L₁ L₂ tbl p)) {s : V}
    (hs : Derivable S' s) : TranslatedDerivable S L₂ tbl s := by
  have hT := h.toIsTable
  have hdom := h.exs_domain
  obtain ⟨d, hds, hd⟩ := hs
  subst hds
  apply Derivation.induction1 𝚺 (P := fun d ↦ TranslatedDerivable S L₂ tbl (fstIdx d)) ?_ hd
  · intro s hs p hp hn
    rw [fstIdx_axL]
    exact translated_em hT hs hp hn
  · intro s hs hv
    rw [fstIdx_verumIntro]
    exact translated_verum hT hs hv
  · intro s hs p q dp dq hpq hdp hdq ihp ihq
    rw [hdp.1] at ihp
    rw [hdq.1] at ihq
    rw [fstIdx_andIntro]
    exact translated_and hS hT hdom hs hpq ihp ihq
  · intro s hs p q d hpq hd ih
    rw [hd.1] at ih
    rw [fstIdx_orIntro]
    exact translated_or hS hT hdom hs hpq ih
  · intro s hs p d hp hd ih
    rw [hd.1] at ih
    rw [fstIdx_allIntro]
    exact translated_all hS hT hdom hs hp ih
  · intro s hs p t d hp ht hd ih
    rw [hd.1] at ih
    rw [fstIdx_exsIntro]
    exact translated_exs hS h hL₂ hs hp ht ih
  · intro s hs d hsub _ ih
    rw [fstIdx_wkRule]
    exact translated_wk hT hs hsub ih
  · intro s hs d hds hd' ih
    rw [fstIdx_shiftRule]
    subst hds
    exact translated_shift hS hT hdom (Derivation.isFormulaSet hd') ih
  · intro s hs p d₁ d₂ h₁ h₂ ih₁ ih₂
    rw [h₁.1] at ih₁
    rw [h₂.1] at ih₂
    rw [fstIdx_cutRule]
    have hp : IsFormula L₂ p := (IsFormulaSet.insert_iff.mp h₁.isFormulaSet).1
    exact translated_cut hS hT hdom hs hp ih₁ ih₂
  · intro s hs p hps hpT
    rw [fstIdx_axm]
    exact translated_axm hT hs hps (hax p hpT (hs p hps))
  · definability

end rules

/-! ## Corollaries -/

section translation

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S] {tbl : V}

/-- A sentence code provable in `S'` has its translation provable in `S`.
- [Lin97, Corollary 6.1]
- [HP98, Lemma III.2.42] -/
theorem provable_translate (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {S' : Theory L₂} [S'.Δ₁]
    (hax : ∀ p ∈ S'.Δ₁Class (V := V), IsFormula L₂ p →
      Provable S (Bootstrapping.translate L₁ L₂ tbl p)) {φ : V}
    (hφ : L₂.IsSentence φ) (hpr : Provable S' φ) :
    Provable S (Bootstrapping.translate L₁ L₂ tbl φ) := by
  have hΓ : IsFormulaSet L₂ (insert φ ∅ : V) := hpr.toDerivable.isFormulaSet
  have hφF : IsFormula L₂ φ := (IsFormulaSet.insert_iff.mp hΓ).1
  have hfresh : ∀ j, 0 ≤ j → j < (insert φ ∅ : V) → ∀ q ∈ (insert φ ∅ : V),
      fvSubst L₂ (freshVec j) q = shift L₂ q := by
    intro j _ _ q hq
    obtain rfl : q = φ := by simpa using hq
    exact hφ.fvSubst_eq_self.trans hφ.shift_eq.symm
  have hd : Derivable S (translateSet L₁ L₂ tbl (insert φ ∅) ∪
      negDomSet L₁ tbl.[0] (insert φ ∅)) :=
    TranslatedDerivable.of_derivable hS h hL₂ hax hpr.toDerivable
  have h₀ := elim_translateSet hS h.toIsTable h.exs_domain hΓ zero_le hfresh hd
  rw [negDomSet_zero, translateSet_insert, translateSet_empty] at h₀
  exact internal_provable_iff_internal_derivable.mpr (Derivable.ofSetEq (fun x ↦ by simp) h₀)

/-- If `S` is consistent in `V`, then so is `S'`.
- [Lin97, Corollary 6.1]
- [HP98, Lemma III.2.42] -/
theorem consistent_of_translate (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (h : IsTranslationTable L₂ S tbl) (hL₂ : L₂.SymbolsStandard V) {S' : Theory L₂} [S'.Δ₁]
    (hax : ∀ p ∈ S'.Δ₁Class (V := V), IsFormula L₂ p →
      Provable S (Bootstrapping.translate L₁ L₂ tbl p))
    (hcon : S.Consistent V) : S'.Consistent V := by
  intro hp
  apply hcon
  have h₁ := provable_translate hS h hL₂ hax (φ := (⌜(⊥ : Sentence L₂)⌝ : V))
    (.quote _) hp
  have h₂ : Bootstrapping.translate L₁ L₂ tbl (⌜(⊥ : Sentence L₂)⌝ : V) =
      (⌜(⊥ : Sentence L₁)⌝ : V) :=
    translate_falsum tbl
  rwa [h₂] at h₁

end translation

section finite

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S]

/-- For a finite theory `S'` interpreted in `S`, provability of a sentence code from `S'` yields
provability of its translation in `S`, without assuming the hypothesis on the axioms.
- [Lin97, Corollary 6.1]
- [HP98, Lemma III.2.42] -/
theorem provable_translate_of_finite (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p)
    (l : List (Sentence L₂)) (π : S ⊳ {φ | φ ∈ l})
    {tbl : V} (h : IsTableOf π.trln tbl) (hL₂ : L₂.SymbolsStandard V) {φ : V}
    (hφ : L₂.IsSentence φ) :
    letI := Theory.Δ₁.ofList l
    Provable ({φ | φ ∈ l} : Theory L₂) φ → Provable S (Bootstrapping.translate L₁ L₂ tbl φ) := by
  let _ := Theory.Δ₁.ofList l
  intro hpr
  have hax : ∀ p ∈ Theory.Δ₁Class (V := V) ({φ | φ ∈ l} : Theory L₂),
      Provable S (Bootstrapping.translate L₁ L₂ tbl p) := by
    intro p hp
    obtain ⟨σ, hσ, rfl⟩ := (Derivation.mem_deltaClass_ofList_iff l p).mp hp
    rw [h.translate_quote_sentence σ]
    exact internalize_provability (π.interpret_theory σ hσ)
  exact provable_translate hS (h.isTranslationTable hL₂) hL₂ (fun p hp _ ↦ hax p hp) hφ hpr

end finite

end

end TranslationSoundness

end FFL.FirstOrder.Arithmetic.Bootstrapping
