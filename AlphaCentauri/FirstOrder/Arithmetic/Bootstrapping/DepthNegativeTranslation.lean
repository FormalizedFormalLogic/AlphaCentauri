module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DepthDerivability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.GödelGentzen
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Closure
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Bounded
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# The Gödel–Gentzen translation of coded derivations with a bound on the depth

Inside every model of `𝗜𝚺₁`, the Gödel–Gentzen translation turns coded derivations from `𝗣𝗔` in
formulas of complexity at most `n` into derivations from the axioms of `𝗛𝗔` of depth at most
`3 * n + k`, where `k` is a standard number.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {N a b c d p q r s t : V} {i j : ℕ} {k : V}

/-! ### Room below the bound -/

section fits

/-- `p` is a formula with `k` bound variables whose depth is at least `j` below `N`. -/
private def Fits (N : V) (j : ℕ) (k p : V) : Prop :=
  IsSemiformulaᵢ ℒₒᵣ k p ∧ depthᵢ ℒₒᵣ p + j ≤ N

private lemma Fits.of_le (h : Fits N j k p) : ∀ i ≤ j, Fits N i k p := by
  intro i hi
  exact ⟨h.1, (add_le_add_right (Nat.cast_le.mpr hi) _).trans h.2⟩

private lemma Fits.depth_le (h : Fits N j k p) : depthᵢ ℒₒᵣ p ≤ N := le_self_add.trans h.2

private lemma Fits.falsum (h : Fits N j k p) : ∀ i ≤ j, ∀ k, Fits N i k ^⊥ := by
  intro i hi k
  exact ⟨by simp, by simpa using le_add_self.trans (h.of_le i hi).2⟩

@[simp]
private lemma fits_and : Fits N j k (p ^⋏ q) ↔ Fits N j k p ∧ Fits N j k q := by
  by_cases h : IsSemiformulaᵢ ℒₒᵣ k p ∧ IsSemiformulaᵢ ℒₒᵣ k q
  · simp [Fits, h, h.1.isUFormulaᵢ, h.2.isUFormulaᵢ, ← max_add_add_right]
  · simp only [Fits, IsSemiformulaᵢ.and]
    tauto

@[simp]
private lemma fits_imp : Fits N j k (p ^🡒 q) ↔ Fits N (j + 1) k p ∧ Fits N (j + 1) k q := by
  by_cases h : IsSemiformulaᵢ ℒₒᵣ k p ∧ IsSemiformulaᵢ ℒₒᵣ k q
  · simp [Fits, h, h.1.isUFormulaᵢ, h.2.isUFormulaᵢ, ← max_add_add_right, add_right_comm,
      ← add_assoc]
  · simp only [Fits, IsSemiformulaᵢ.imp]
    tauto

@[simp]
private lemma fits_all : Fits N j k (^∀ p) ↔ Fits N (j + 1) (k + 1) p := by
  by_cases h : IsSemiformulaᵢ ℒₒᵣ (k + 1) p
  · simp [Fits, h, h.isUFormulaᵢ, add_assoc, add_comm]
  · simp [Fits, h]

@[simp]
private lemma fits_shift : Fits N j k (shiftᵢ ℒₒᵣ p) ↔ Fits N j k p := by simp [Fits]

@[simp]
private lemma fits_free (h : Fits N j 1 p) : Fits N j 0 (freeᵢ ℒₒᵣ p) :=
  ⟨h.1.free, by simpa [depthᵢ_freeᵢ h.1] using h.2⟩

private def FitsSet (N s : V) : Prop := ∀ x ∈ s, Fits N 0 0 x

@[simp]
private lemma fitsSet_empty : FitsSet N ∅ := by simp [FitsSet]

@[simp]
private lemma fitsSet_insert : FitsSet N (insert p s) ↔ Fits N 0 0 p ∧ FitsSet N s := by
  simp [FitsSet]

@[simp]
private lemma fitsSet_singleton : FitsSet N {p} ↔ Fits N 0 0 p := by simp [FitsSet]

@[simp]
private lemma fitsSet_setShift : FitsSet N (setShiftᵢ ℒₒᵣ s) ↔ FitsSet N s := by
  simp [FitsSet, mem_setShiftᵢ_iff]

namespace FitsSet

private lemma initial (hs : FitsSet N s) (h : r ∈ s) : DepthDerivableᵢ N s r :=
  .initial (fun x hx ↦ (hs x hx).1) (fun x hx ↦ (hs x hx).depth_le) h

private lemma weakening (hs : FitsSet N s) (h : t ⊆ s) (hd : DepthDerivableᵢ N t r) :
    DepthDerivableᵢ N s r :=
  hd.weakening le_rfl (fun x hx ↦ (hs x hx).1) (fun x hx ↦ (hs x hx).depth_le) h

/-- Instantiating a shifted quantifier with `&0` undoes the shift. -/
private lemma free_of_mem (hs : FitsSet N s) (h : ^∀ (shiftᵢ ℒₒᵣ p) ∈ s) :
    DepthDerivableᵢ N s (freeᵢ ℒₒᵣ p) :=
  (hs.initial h).specialize (by simp)

end FitsSet

private lemma Fits.impRight (h : Fits N 0 0 (p ^🡒 q)) (hd : DepthDerivableᵢ N (insert p s) q) :
    DepthDerivableᵢ N s (p ^🡒 q) := hd.impRight h.depth_le

private lemma Fits.allRight (h : Fits N 0 0 (^∀ p))
    (hd : DepthDerivableᵢ N (setShiftᵢ ℒₒᵣ s) (freeᵢ ℒₒᵣ p)) : DepthDerivableᵢ N s (^∀ p) :=
  hd.allRight (by simpa using h.1) h.depth_le

end fits

open DepthDerivableᵢ (andRight andLeft negLeft allLeft cut mp)

/-! ### Opposite formulas -/

section opposite

/-- `p` and `q` behave in derivations of depth at most `N` as the translations of a formula and of
its negation. -/
private structure Opposite (N p q : V) : Prop where
  contra : DepthDerivableᵢ N (insert p (insert q ∅)) ^⊥
  left : DepthDerivableᵢ N (insert (p ^🡒 ^⊥) ∅) q
  right : DepthDerivableᵢ N (insert (q ^🡒 ^⊥) ∅) p

private lemma Opposite.contra_of_mem (h : Opposite N p q) (hs : FitsSet N s)
    (hp : p ∈ s) (hq : q ∈ s) : DepthDerivableᵢ N s ^⊥ :=
  hs.weakening (fun x hx ↦ by
    rcases show x = p ∨ x = q by simpa using hx with rfl | rfl <;> assumption) h.contra

private lemma Opposite.left_of_mem (h : Opposite N p q) (hs : FitsSet N s)
    (hp : p ^🡒 ^⊥ ∈ s) : DepthDerivableᵢ N s q :=
  hs.weakening (fun x hx ↦ by
    obtain rfl : x = p ^🡒 ^⊥ := by simpa using hx
    exact hp) h.left

private lemma Opposite.right_of_mem (h : Opposite N p q) (hs : FitsSet N s)
    (hq : q ^🡒 ^⊥ ∈ s) : DepthDerivableᵢ N s p :=
  hs.weakening (fun x hx ↦ by
    obtain rfl : x = q ^🡒 ^⊥ := by simpa using hx
    exact hq) h.right

private lemma Opposite.symm (h : Opposite N p q) : Opposite N q p := by
  have hs := h.contra.isFormulaSetᵢ
  have hn := h.contra.depthᵢ_antecedent_le
  have hf : FitsSet N (insert q (insert p ∅)) := by
    simp only [IsFormulaSetᵢ.insert_iff, mem_bitInsert_iff, forall_eq_or_imp] at hs hn
    simp [Fits, hs, hn]
  exact ⟨h.contra_of_mem hf (by simp) (by simp), h.right, h.left⟩

private lemma opposite_rel (hr : Fits N 1 0 ((r ^🡒 ^⊥) ^🡒 ^⊥)) :
    Opposite N ((r ^🡒 ^⊥) ^🡒 ^⊥) (r ^🡒 ^⊥) := by
  simp only [fits_imp] at hr
  have hb := hr.1.1.falsum
  replace hr := hr.1.1.of_le
  constructor
  · exact negLeft (p := r ^🡒 ^⊥) (by simp) (FitsSet.initial (by simp [hr, hb]) (by simp))
  · apply Fits.impRight (by simp [hr, hb])
    apply negLeft (p := (r ^🡒 ^⊥) ^🡒 ^⊥) (by simp)
    apply Fits.impRight (by simp [hr, hb])
    exact negLeft (p := r) (by simp) (FitsSet.initial (by simp [hr, hb]) (by simp))
  · exact FitsSet.initial (by simp [hr, hb]) (by simp)

private lemma opposite_verum (h : Fits N 1 0 (^⊥ ^🡒 ^⊥)) : Opposite N (^⊥ ^🡒 ^⊥) ^⊥ := by
  simp only [fits_imp] at h
  have hb := h.1.falsum
  constructor
  · exact FitsSet.initial (by simp [hb]) (by simp)
  · apply negLeft (p := ^⊥ ^🡒 ^⊥) (by simp)
    exact Fits.impRight (by simp [hb]) (FitsSet.initial (by simp [hb]) (by simp))
  · exact FitsSet.initial (by simp [hb]) (by simp)

private lemma opposite_and (ha : Opposite N a c) (hb : Opposite N b d)
    (h₁ : Fits N 1 0 (a ^⋏ b)) (h₂ : Fits N 1 0 (((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥)) :
    Opposite N (a ^⋏ b) (((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) := by
  simp only [fits_and, fits_imp] at h₁ h₂
  have fa := h₁.1.of_le
  have fb := h₁.2.of_le
  have fc := h₂.1.1.1.of_le
  have fd := h₂.1.2.1.of_le
  have f₀ := h₂.1.1.1.falsum
  constructor
  · apply andLeft (p := a) (q := b) (by simp)
    apply negLeft (p := (c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) (by simp)
    apply andRight
    · apply Fits.impRight (by simp [fc, f₀])
      exact ha.contra_of_mem (by simp [fa, fb, fc, fd, f₀]) (by simp) (by simp)
    · apply Fits.impRight (by simp [fd, f₀])
      exact hb.contra_of_mem (by simp [fa, fb, fc, fd, f₀]) (by simp) (by simp)
  · apply Fits.impRight (by simp [fc, fd, f₀])
    apply andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
    apply negLeft (p := a ^⋏ b) (by simp)
    apply andRight
    · exact ha.right_of_mem (by simp [fa, fb, fc, fd, f₀]) (by simp)
    · exact hb.right_of_mem (by simp [fa, fb, fc, fd, f₀]) (by simp)
  · apply andRight
    · apply cut (p := c ^🡒 ^⊥)
      · apply Fits.impRight (by simp [fc, f₀])
        apply negLeft (p := ((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) (by simp)
        apply Fits.impRight (by simp [fc, fd, f₀])
        apply andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
        exact negLeft (p := c) (by simp) (FitsSet.initial (by simp [fc, fd, f₀]) (by simp))
      · exact ha.right_of_mem (by simp [fc, fd, f₀]) (by simp)
    · apply cut (p := d ^🡒 ^⊥)
      · apply Fits.impRight (by simp [fd, f₀])
        apply negLeft (p := ((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) (by simp)
        apply Fits.impRight (by simp [fc, fd, f₀])
        apply andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
        exact negLeft (p := d) (by simp) (FitsSet.initial (by simp [fc, fd, f₀]) (by simp))
      · exact hb.right_of_mem (by simp [fc, fd, f₀]) (by simp)

private lemma opposite_all (h : Opposite N (freeᵢ ℒₒᵣ a) (freeᵢ ℒₒᵣ c))
    (h₁ : Fits N 1 0 (^∀ a)) (h₂ : Fits N 1 0 ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥)) :
    Opposite N (^∀ a) ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) := by
  simp only [fits_all, fits_imp, zero_add] at h₁ h₂
  have fa := h₁.of_le
  have fc := h₂.1.1.of_le
  have f₀ := h₂.1.1.falsum
  have hc := fc 0 (by simp) |>.1.isUFormulaᵢ
  have hsnc : shiftᵢ ℒₒᵣ (c ^🡒 ^⊥) = shiftᵢ ℒₒᵣ c ^🡒 ^⊥ := by simp [hc]
  have hfnc : freeᵢ ℒₒᵣ (c ^🡒 ^⊥) = freeᵢ ℒₒᵣ c ^🡒 ^⊥ := by simp [hc]
  have hsall : shiftᵢ ℒₒᵣ (^∀ a) = ^∀ (shiftᵢ ℒₒᵣ a) :=
    shiftᵢ_all (fa 0 (by simp)).1.isUFormulaᵢ
  constructor
  · apply negLeft (p := ^∀ (c ^🡒 ^⊥)) (by simp)
    apply Fits.allRight (by simp [fc, f₀])
    rw [hfnc]
    apply Fits.impRight (by simp [fc, f₀])
    apply cut (p := freeᵢ ℒₒᵣ a)
    · exact FitsSet.free_of_mem (by simp [fa, fc, f₀]) (by simp [hsall])
    · exact h.contra_of_mem (by simp [fa, fc, f₀]) (by simp) (by simp)
  · apply Fits.impRight (by simp [fc, f₀])
    apply negLeft (p := ^∀ a) (by simp)
    apply Fits.allRight (by simp [fa])
    apply cut (p := freeᵢ ℒₒᵣ c ^🡒 ^⊥)
    · rw [← hfnc]
      exact FitsSet.free_of_mem (by simp [fa, fc, f₀]) (by simp [hsnc, hc])
    · exact h.right_of_mem (by simp [fa, fc, f₀]) (by simp)
  · apply Fits.allRight (by simp [fa])
    apply cut (p := freeᵢ ℒₒᵣ c ^🡒 ^⊥)
    · apply Fits.impRight (by simp [fc, f₀])
      apply negLeft (p := (^∀ (shiftᵢ ℒₒᵣ c ^🡒 ^⊥)) ^🡒 ^⊥) (by simp [hc])
      apply Fits.impRight (by simp [fc, f₀])
      apply mp (p := freeᵢ ℒₒᵣ c)
      · rw [← hfnc]
        exact FitsSet.free_of_mem (by simp [fc, f₀]) (by simp [hsnc])
      · exact FitsSet.initial (by simp [fc, f₀]) (by simp)
    · exact h.right_of_mem (by simp [fc, f₀]) (by simp)

end opposite

/-! ### Non-contradiction and stability of the translation -/

private lemma free_neg {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    free ℒₒᵣ (neg ℒₒᵣ p) = neg ℒₒᵣ (free ℒₒᵣ p) := by
  have h : IsSemitermVec ℒₒᵣ 1 0 (?[^&0] : V) := by simp
  rw [free, free, shift_neg hp, substs1, substs1, substs_neg hp.shift h]

private instance : 𝚺ᴬ₁-Relation₃[V] Opposite := by
  have e : (Opposite : V → V → V → Prop) = fun N p q ↦
      DepthDerivableᵢ N (insert p (insert q ∅)) ^⊥ ∧ DepthDerivableᵢ N (insert (p ^🡒 ^⊥) ∅) q ∧
        DepthDerivableᵢ N (insert (q ^🡒 ^⊥) ∅) p := by
    funext N p q
    exact propext ⟨fun h ↦ ⟨h.contra, h.left, h.right⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  definability

private lemma fits_doubleNegationᵢ (hp : IsSemiformula ℒₒᵣ k p)
    (h : 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N) : Fits N 1 k (doubleNegationᵢ ℒₒᵣ p) := by
  use hp.doubleNegationᵢ
  apply le_trans _ h
  rw [Nat.cast_one, ← two_add_one_eq_three, ← add_assoc, two_add_one_eq_three]
  exact add_le_add_left (depthᵢ_doubleNegationᵢ_le hp.isUFormula) 1

/-- The translations of a formula and of its negation are opposite also after shifts and a
substitution. The shifts come from going under a quantifier in the induction. -/
private lemma opposite_substᵢ_shiftIterᵢ (p w n m : V) : IsSemiformula ℒₒᵣ n p →
    IsSemitermVec ℒₒᵣ n 0 w → 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N →
    Opposite N (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ p) m))
      (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) m)) := by
  let fw : V → V → V → V → V := fun _ w n _ ↦ Max.max w (^&0 ∷ termShiftVec ℒₒᵣ n w)
  have hfw : 𝚺ᴬ₁-Function₄ fw := by definability
  let fn : V → V → V → V → V := fun _ _ n _ ↦ n + 1
  have hfn : 𝚺ᴬ₁-Function₄ fn := by definability
  let fm : V → V → V → V → V := fun _ _ _ m ↦ m + 1
  have hfm : 𝚺ᴬ₁-Function₄ fm := by definability
  apply bounded_all_sigma1_order_induction₃ hfw hfn hfm _ _ p w n m
  · definability
  intro p w n m ih hp hw h
  have hN {n q : V} (hq : IsSemiformula ℒₒᵣ n q) :
      IsUFormulaᵢ ℒₒᵣ (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ q) m) :=
    hq.isUFormula.doubleNegationᵢ.shiftIter m
  have hle {q : V} (hq : formulaComplexity ℒₒᵣ q ≤ formulaComplexity ℒₒᵣ p) :
      3 * formulaComplexity ℒₒᵣ q + 3 ≤ N := le_trans (by gcongr) h
  have fits {q : V} (hq : IsSemiformula ℒₒᵣ n q)
      (h : formulaComplexity ℒₒᵣ q ≤ formulaComplexity ℒₒᵣ p) :
      Fits N 1 0 (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ q) m)) := by
    have hq' := hq.doubleNegationᵢ.shiftIter m
    exact ⟨hq'.subst hw,
      by simpa [depthᵢ_substᵢ hq' hw] using (fits_doubleNegationᵢ hq <| hle h).2⟩
  have hmax (a b : V) : a ≤ max a b + 1 ∧ b ≤ max a b + 1 :=
    ⟨(le_max_left _ _).trans le_self_add, (le_max_right _ _).trans le_self_add⟩
  have f := fits hp le_rfl
  have f' := fits hp.neg (formulaComplexity_neg hp.isUFormula).le
  have ih' {q : V} (hlt : q < p) (hq : IsSemiformula ℒₒᵣ n q)
      (h : formulaComplexity ℒₒᵣ q ≤ formulaComplexity ℒₒᵣ p) :=
    ih q hlt w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) hq hw (hle h)
  have instances {q : V} (hlt : q < p) (hq : IsSemiformula ℒₒᵣ (n + 1) q)
      (h : formulaComplexity ℒₒᵣ q ≤ formulaComplexity ℒₒᵣ p) :
      Opposite N
        (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ w) (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ q) m)))
        (freeᵢ ℒₒᵣ <|
          substᵢ ℒₒᵣ (qVec ℒₒᵣ w) (shiftIterᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) m)) := by
    have h := ih q hlt (^&0 ∷ termShiftVec ℒₒᵣ n w) (by simp [fw]) (n + 1) (by simp [fn])
      (m + 1) (by simp [fm]) hq (hw.termShiftVec.adjoin (by simp)) (hle h)
    rwa [shiftIterᵢ_succ, shiftIterᵢ_succ,
      ← freeᵢ_substᵢ_qVec (hq.doubleNegationᵢ.shiftIter m) hw,
      ← freeᵢ_substᵢ_qVec (hq.neg.doubleNegationᵢ.shiftIter m) hw] at h
  have atomic {k R v : V} (hR : Language.IsRel ℒₒᵣ k R) (hv : IsSemitermVec ℒₒᵣ k n v)
      (h : Fits N 1 0 (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ (((^rel k R v) ^🡒 ^⊥) ^🡒 ^⊥) m))) :
      Opposite N (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ (((^rel k R v) ^🡒 ^⊥) ^🡒 ^⊥) m))
        (substᵢ ℒₒᵣ w (shiftIterᵢ ℒₒᵣ ((^rel k R v) ^🡒 ^⊥) m)) := by
    have hr := (IsSemiformulaᵢ.rel.mpr ⟨hR, hv⟩).isUFormulaᵢ
    simp only [shiftIterᵢ_imp, shiftIterᵢ_falsum, substᵢ_imp, substᵢ_falsum, hr, hr.shiftIter,
      IsUFormulaᵢ.imp, IsUFormulaᵢ.falsum, and_self] at h ⊢
    exact opposite_rel h
  rcases IsSemiformula.case_iff.mp hp with
    (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
      ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
  · rw [neg_rel hR hv.isUTerm, doubleNegationᵢ_rel hR hv.isUTerm,
      doubleNegationᵢ_nrel hR hv.isUTerm] at *
    exact atomic hR hv f
  · rw [neg_nrel hR hv.isUTerm, doubleNegationᵢ_rel hR hv.isUTerm,
      doubleNegationᵢ_nrel hR hv.isUTerm] at *
    exact (atomic hR hv f').symm
  · simpa using opposite_verum (by simpa using f)
  · simpa using (opposite_verum (by simpa using f')).symm
  · have u₁ := h₁.isUFormula
    have u₂ := h₂.isUFormula
    simpa [u₁, u₂, hN h₁, hN h₂, hN h₁.neg, hN h₂.neg] using
      opposite_and (ih' (by simp) h₁ (by simp [u₁, u₂, hmax]))
        (ih' (by simp) h₂ (by simp [u₁, u₂, hmax])) (by simpa [u₁, u₂, hN h₁, hN h₂] using f)
        (by simpa [u₁, u₂, hN h₁.neg, hN h₂.neg] using f')
  · have u₁ := h₁.isUFormula
    have u₂ := h₂.isUFormula
    simpa [u₁, u₂, hN h₁, hN h₂, hN h₁.neg, hN h₂.neg] using
      (opposite_and (ih' (by simp) h₁ (by simp [u₁, u₂, hmax])).symm
        (ih' (by simp) h₂ (by simp [u₁, u₂, hmax])).symm
        (by simpa [u₁, u₂, hN h₁.neg, hN h₂.neg] using f')
        (by simpa [u₁, u₂, hN h₁, hN h₂] using f)).symm
  · have u₁ := h₁.isUFormula
    simpa [u₁, hN h₁, hN h₁.neg] using opposite_all (instances (by simp) h₁ (by simp [u₁]))
      (by simpa [u₁, hN h₁] using f) (by simpa [u₁, hN h₁.neg] using f')
  · have u₁ := h₁.isUFormula
    simpa [u₁, hN h₁, hN h₁.neg] using (opposite_all (instances (by simp) h₁ (by simp [u₁])).symm
      (by simpa [u₁, hN h₁.neg] using f') (by simpa [u₁, hN h₁] using f)).symm

private lemma opposite_doubleNegationᵢ (hp : IsFormula ℒₒᵣ p)
    (h : 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N) :
    Opposite N (doubleNegationᵢ ℒₒᵣ p) (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := by
  have e {q : V} (hq : IsFormula ℒₒᵣ q) :
      substᵢ ℒₒᵣ 0 (doubleNegationᵢ ℒₒᵣ q) = doubleNegationᵢ ℒₒᵣ q :=
    substᵢ_eq_self₀ hq.doubleNegationᵢ (.empty (L := ℒₒᵣ) 0)
  simpa [e hp, e hp.neg] using opposite_substᵢ_shiftIterᵢ p 0 0 0 hp (by simp) h

/-! ### The induction axioms -/

section induction

private lemma coe_substCode {k : ℕ} (t : ArithmeticSemiterm ℕ k) :
    (substCode t : V) = (?[⌜t⌝] : V) := by
  have h : substCode t = adjoin (Encodable.encode t) (0 : ℕ) := by
    simp [substCode, Matrix.vecToNat, Matrix.foldr, adjoin, nat_pair_eq]
  rw [h]
  simp only [adjoin, nat_pair_eq, Nat.cast_add, coe_pair_eq_pair_coe, Nat.cast_zero, Nat.cast_one,
    add_left_inj, pair_ext_iff, and_true]
  exact (Semiterm.quote_eq_encode t).symm

private lemma doubleNegationᵢ_indBody {K K₀ K₁ : V} (hK : IsUFormula ℒₒᵣ K)
    (h₀ : IsUFormula ℒₒᵣ K₀) (h₁ : IsUFormula ℒₒᵣ K₁) :
    doubleNegationᵢ ℒₒᵣ (K₀ ^⋎ ((^∃ (K ^⋏ K₁)) ^⋎ ^∀ K)) =
      ((doubleNegationᵢ ℒₒᵣ K₀ ^🡒 ^⊥) ^⋏
        ((((((^∀ ((doubleNegationᵢ ℒₒᵣ K ^⋏ doubleNegationᵢ ℒₒᵣ K₁) ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥) ^⋏
          ((^∀ (doubleNegationᵢ ℒₒᵣ K)) ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥)) ^🡒 ^⊥ := by
  simp [*]

/-- The formula `N (indBody K)` follows from the induction axiom of `N K`. -/
private lemma depthDerivableᵢ_doubleNegationᵢ_indBody {K z t : V} (hK : IsSemiformula ℒₒᵣ 1 K)
    (hz : IsSemitermVec ℒₒᵣ 1 0 (?[z] : V)) (ht : IsSemitermVec ℒₒᵣ 1 1 (?[t] : V))
    (hN : 3 * formulaComplexity ℒₒᵣ K + 3 ≤ N) (hs : FitsSet N s)
    (hf : Fits N 0 0 (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K) ^⋎
      ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) ^⋎ ^∀ K))))
    (h : DepthDerivableᵢ N s
      ((substs1ᵢ ℒₒᵣ z (doubleNegationᵢ ℒₒᵣ K) ^⋏
        ^∀ (doubleNegationᵢ ℒₒᵣ K ^🡒 substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ K))) ^🡒
          ^∀ (doubleNegationᵢ ℒₒᵣ K))) :
    DepthDerivableᵢ N s (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K) ^⋎
      ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) ^⋎ ^∀ K))) := by
  have hK₀ : IsFormula ℒₒᵣ (subst ℒₒᵣ ?[z] K) := hK.subst hz
  have hK₁ : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ ?[t] K) := hK.subst ht
  have hz' : substs1ᵢ ℒₒᵣ z (doubleNegationᵢ ℒₒᵣ K) =
      doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[z] K) := substᵢ_doubleNegationᵢ hK hz
  have ht' : substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ K) =
      doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[t] K) := substᵢ_doubleNegationᵢ hK ht
  rw [hz', ht'] at h
  have opp₀ := opposite_doubleNegationᵢ (N := N) hK₀ (by rwa [fomulaComplexity_substs hK hz])
  have opp₁ := opposite_doubleNegationᵢ (N := N) hK₁.free (by
    rwa [free, fomulaComplexity_substs1 hK₁.shift (m := 0) (by simp),
      formulaComplexity_shift hK₁.isUFormula, fomulaComplexity_substs hK ht])
  rw [← free_neg hK₁, ← freeᵢ_doubleNegationᵢ hK₁, ← freeᵢ_doubleNegationᵢ hK₁.neg] at opp₁
  rw [doubleNegationᵢ_indBody hK.isUFormula hK₀.neg.isUFormula hK₁.neg.isUFormula] at hf ⊢
  set A := doubleNegationᵢ ℒₒᵣ K
  set A₀ := doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[z] K)
  set A₁ := doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[t] K)
  set C₀ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K))
  set C₁ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))
  have hA : IsSemiformulaᵢ ℒₒᵣ 1 A := hK.doubleNegationᵢ
  have hA₁ : IsSemiformulaᵢ ℒₒᵣ 1 A₁ := hK₁.doubleNegationᵢ
  have hC₁ : IsSemiformulaᵢ ℒₒᵣ 1 C₁ := hK₁.neg.doubleNegationᵢ
  have fh : Fits N 0 0 ((A₀ ^⋏ ^∀ (A ^🡒 A₁)) ^🡒 ^∀ A) :=
    ⟨h.isFormulaᵢ, by simpa using h.depthᵢ_succedent_le⟩
  simp only [fits_and, fits_imp, fits_all, zero_add, Nat.reduceAdd] at hf fh
  obtain ⟨⟨fA₀, -, fA₁⟩, -⟩ := fh
  obtain ⟨⟨⟨fC₀, -⟩, ⟨⟨⟨⟨⟨⟨fA, fC₁⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have f₀ := fA.falsum
  replace fA₀ := fA₀.of_le
  replace fA₁ := fA₁.of_le
  replace fC₀ := fC₀.of_le
  replace fC₁ := fC₁.of_le
  replace fA := fA.of_le
  set F := ^∀ ((A ^⋏ C₁) ^🡒 ^⊥)
  have fF := (show Fits N 5 0 F by simp [F, fA, fC₁, f₀]).of_le
  apply Fits.impRight (by simp [fF, fA, fC₀, f₀])
  apply andLeft (p := C₀ ^🡒 ^⊥)
    (q := ((((F ^🡒 ^⊥) ^🡒 ^⊥) ^⋏ ((^∀ A) ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥) (by simp)
  apply negLeft (p := ((F ^🡒 ^⊥) ^🡒 ^⊥) ^⋏ ((^∀ A) ^🡒 ^⊥) ^🡒 ^⊥) (by simp)
  apply Fits.impRight (by simp [fF, fA, f₀])
  apply andLeft (p := (F ^🡒 ^⊥) ^🡒 ^⊥) (q := (^∀ A) ^🡒 ^⊥) (by simp)
  set Γ : V := insert ((F ^🡒 ^⊥) ^🡒 ^⊥) _
  have fΓ : FitsSet N Γ := by simp [Γ, fF, fA, fC₀, f₀, hs]
  apply negLeft (p := ^∀ A) (by simp [Γ])
  apply mp (p := A₀ ^⋏ ^∀ (A ^🡒 A₁)) (fΓ.weakening (fun x hx ↦ by simp [Γ, hx]) h)
  apply andRight
  · exact opp₀.right_of_mem fΓ (by simp [Γ])
  apply Fits.allRight (by simp [fA, fA₁])
  rw [freeᵢ_imp hA.isUFormulaᵢ hA₁.isUFormulaᵢ]
  apply Fits.impRight (by simp [fA, fA₁])
  apply cut (p := freeᵢ ℒₒᵣ C₁ ^🡒 ^⊥)
  swap
  · exact opp₁.right_of_mem (by simp [fA, fC₁, f₀, fΓ]) (by simp)
  apply Fits.impRight (by simp [fC₁, f₀])
  have hF : IsFormulaᵢ ℒₒᵣ F := (fF 0 (by simp)).1
  apply negLeft (p := shiftᵢ ℒₒᵣ F ^🡒 ^⊥) (by simp [Γ, hF.isUFormulaᵢ])
  apply Fits.impRight (by simp [fF, f₀])
  have fΔ : FitsSet N (insert (shiftᵢ ℒₒᵣ F) (insert (freeᵢ ℒₒᵣ C₁)
      (insert (freeᵢ ℒₒᵣ A) (setShiftᵢ ℒₒᵣ Γ)))) := by simp [fF, fA, fC₁, fΓ]
  apply mp (p := freeᵢ ℒₒᵣ A ^⋏ freeᵢ ℒₒᵣ C₁)
  · have e : freeᵢ ℒₒᵣ ((A ^⋏ C₁) ^🡒 ^⊥) = (freeᵢ ℒₒᵣ A ^⋏ freeᵢ ℒₒᵣ C₁) ^🡒 ^⊥ := by
      simp [hA.isUFormulaᵢ, hC₁.isUFormulaᵢ]
    rw [← e]
    exact fΔ.free_of_mem (by simp [F, hA.isUFormulaᵢ, hC₁.isUFormulaᵢ])
  · exact andRight (fΔ.initial (by simp)) (fΔ.initial (by simp))

private lemma indBodyVal_eq {K : V} (hK : IsSemiformula ℒₒᵣ 1 K) :
    indBodyVal K = neg ℒₒᵣ (subst ℒₒᵣ ?[⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝] K) ^⋎
      ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝] K))) ^⋎ ^∀ K) := by
  have hK₁ : IsSemiformula ℒₒᵣ 1
      (subst ℒₒᵣ ?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝] K) := hK.subst (by simp)
  have h : IsSemiformula ℒₒᵣ 1 (neg ℒₒᵣ K ^⋎ subst ℒₒᵣ
      ?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝] K) := by simp [hK, hK₁]
  rw [indBodyVal, coe_substCode, coe_substCode]
  simp only [imp]
  rw [neg_all h.isUFormula, neg_or hK.neg.isUFormula hK₁.isUFormula,
    IsUFormula.neg_neg hK.isUFormula]

/-- If the body `b` of a sentence is that of the induction axiom of `K` with bound variables for the
free ones, then so is some formula for the induction axiom of `N K`. -/
private lemma exists_eq_qqSuccIndᵢ {b K : V} (hb : IsUFormula ℒₒᵣ b) (hbs : shift ℒₒᵣ b = b)
    (hK : IsSemiformula ℒₒᵣ 1 K) (e : subst ℒₒᵣ (fvarVec (bv ℒₒᵣ b)) b = indBodyVal K) :
    ∃ H, IsUFormulaᵢ ℒₒᵣ H ∧ shiftᵢ ℒₒᵣ H = H ∧ bvᵢ ℒₒᵣ H ≤ bv ℒₒᵣ b ∧
      substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ H + 1)) H = qqSuccIndᵢ (doubleNegationᵢ ℒₒᵣ K) := by
  set m := bv ℒₒᵣ b
  have hbm : IsSemiformula ℒₒᵣ m b := hb.isSemiformula
  have hf : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  rw [indBodyVal_eq hK] at e
  set z : V := ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ with hz'
  set t : V := ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ with ht'
  have hz : IsSemitermVec ℒₒᵣ 1 0 (?[z] : V) := by simp [hz']
  have ht : IsSemitermVec ℒₒᵣ 1 1 (?[t] : V) := by simp [ht']
  have hK₀ : IsFormula ℒₒᵣ (subst ℒₒᵣ ?[z] K) := hK.subst hz
  have hK₁ : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ ?[t] K) := hK.subst ht
  obtain ⟨b₀, b', eb, e₀, e'⟩ := exists_eq_or_of_subst_eq hbm.isUFormula e
  obtain ⟨hb₀, hb'⟩ := IsSemiformula.or.mp (eb ▸ hbm)
  obtain ⟨b₁, b₂, eb', e₁, e₂⟩ := exists_eq_or_of_subst_eq hb'.isUFormula e'
  obtain ⟨hb₁, hb₂⟩ := IsSemiformula.or.mp (eb' ▸ hb')
  obtain ⟨b₃, eb₁, e₃⟩ := exists_eq_exs_of_subst_eq hb₁.isUFormula e₁
  have hb₃ := IsSemiformula.exs.mp (eb₁ ▸ hb₁)
  obtain ⟨c, d, eb₃, -, ed⟩ := exists_eq_and_of_subst_eq hb₃.isUFormula e₃
  obtain ⟨-, hd⟩ := IsSemiformula.and.mp (eb₃ ▸ hb₃)
  obtain ⟨a, eb₂, ea⟩ := exists_eq_all_of_subst_eq hb₂.isUFormula e₂
  have ha := IsSemiformula.all.mp (eb₂ ▸ hb₂)
  have hshift : shift ℒₒᵣ b₀ = b₀ ∧ shift ℒₒᵣ d = d ∧ shift ℒₒᵣ a = a := by
    have := hbs
    have hc : IsUFormula ℒₒᵣ c := by
      have : IsUFormula ℒₒᵣ (c ^⋏ d) := eb₃ ▸ hb₃.isUFormula
      exact (IsUFormula.and.mp this).1
    rw [eb, eb', eb₁, eb₃, eb₂] at this
    rw [shift_or hb₀.isUFormula (by simp [hc, hd.isUFormula, ha.isUFormula]),
      shift_or (by simp [hc, hd.isUFormula]) (by simp [ha.isUFormula]),
      shift_exs (by simp [hc, hd.isUFormula]), shift_and hc hd.isUFormula,
      shift_all ha.isUFormula] at this
    simp only [qqOr_inj, qqExs_inj, qqAnd_inj, qqAll_inj] at this
    exact ⟨this.1, this.2.1.2, this.2.2⟩
  -- The body of an induction axiom of `N K` with bound variables for the free ones.
  set A := doubleNegationᵢ ℒₒᵣ a with hA'
  set A₀ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ b₀) with hA₀'
  set A₁ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ d) with hA₁'
  set H := (A₀ ^⋏ ^∀ (A ^🡒 A₁)) ^🡒 ^∀ A with hH'
  have hA : IsSemiformulaᵢ ℒₒᵣ (m + 1) A := ha.doubleNegationᵢ
  have hA₀ : IsSemiformulaᵢ ℒₒᵣ m A₀ := hb₀.neg.doubleNegationᵢ
  have hA₁ : IsSemiformulaᵢ ℒₒᵣ (m + 1) A₁ := hd.neg.doubleNegationᵢ
  have hH : IsSemiformulaᵢ ℒₒᵣ m H := by simp [hH', hA, hA₀, hA₁]
  have hHs : shiftᵢ ℒₒᵣ H = H := by
    have h₀ : shiftᵢ ℒₒᵣ A₀ = A₀ := by
      rw [hA₀', shiftᵢ_doubleNegationᵢ hb₀.neg.isUFormula, shift_neg hb₀, hshift.1]
    have h₁ : shiftᵢ ℒₒᵣ A₁ = A₁ := by
      rw [hA₁', shiftᵢ_doubleNegationᵢ hd.neg.isUFormula, shift_neg hd, hshift.2.1]
    have h₂ : shiftᵢ ℒₒᵣ A = A := by
      rw [hA', shiftᵢ_doubleNegationᵢ ha.isUFormula, hshift.2.2]
    have u := hA.isUFormulaᵢ
    have u₀ := hA₀.isUFormulaᵢ
    have u₁ := hA₁.isUFormulaᵢ
    simp [hH', u, u₀, u₁, h₀, h₁, h₂]
  have hfq : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by simpa using hf.qVec
  have eA : substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) A = doubleNegationᵢ ℒₒᵣ K := by
    rw [hA', substᵢ_doubleNegationᵢ ha hfq, ea]
  have eA₀ : substᵢ ℒₒᵣ (fvarVec m) A₀ =
      substs1ᵢ ℒₒᵣ z (doubleNegationᵢ ℒₒᵣ K) := by
    rw [hA₀', substᵢ_doubleNegationᵢ hb₀.neg hf, substs_neg hb₀ hf, e₀,
      IsUFormula.neg_neg hK₀.isUFormula]
    exact (substᵢ_doubleNegationᵢ hK hz).symm
  have eA₁ : substᵢ ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) A₁ =
      substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ K) := by
    rw [hA₁', substᵢ_doubleNegationᵢ hd.neg hfq, substs_neg hd hfq, ed,
      IsUFormula.neg_neg hK₁.isUFormula]
    exact (substᵢ_doubleNegationᵢ hK ht).symm
  have eH : substᵢ ℒₒᵣ (fvarVec m) H = qqSuccIndᵢ (doubleNegationᵢ ℒₒᵣ K) := by
    have u := hA.isUFormulaᵢ
    have u₀ := hA₀.isUFormulaᵢ
    have u₁ := hA₁.isUFormulaᵢ
    rw [hH', substᵢ_imp (by simp [u, u₀, u₁]) (by simp [u]), substᵢ_and u₀ (by simp [u, u₁]),
      substᵢ_all (by simp [u, u₁]), substᵢ_all u, substᵢ_imp u u₁, eA, eA₀, eA₁]
    rfl
  have hHm : bvᵢ ℒₒᵣ H ≤ m := hH.bv_le
  use H, hH.isUFormulaᵢ, hHs, hHm
  rw [← eH]
  apply substᵢ_congr hH.isUFormulaᵢ.isSemiformulaᵢ
    (isSemitermVec_fvarVec (bvᵢ ℒₒᵣ H + 1) 0) hf le_self_add hHm
  intro i hi
  rw [nth_fvarVec _ _ (lt_of_lt_of_le hi le_self_add), nth_fvarVec _ _ (lt_of_lt_of_le hi hHm)]

private lemma depthᵢ_qqSuccIndᵢ (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) :
    depthᵢ ℒₒᵣ (qqSuccIndᵢ p) = depthᵢ ℒₒᵣ p + 1 + 1 + 1 := by
  have hz : IsSemiterm ℒₒᵣ 0 (⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ : V) := by simp
  have ht : IsSemiterm ℒₒᵣ 1 (⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ : V) := by simp
  have h₁ : depthᵢ ℒₒᵣ p ≤ depthᵢ ℒₒᵣ p + 1 + 1 := by simp [add_assoc]
  have h₂ : depthᵢ ℒₒᵣ p + 1 ≤ depthᵢ ℒₒᵣ p + 1 + 1 := by simp
  simp [qqSuccIndᵢ, hp.isUFormulaᵢ, (hp.substs1 hz).isUFormulaᵢ, (hp.substs1 ht).isUFormulaᵢ,
    depthᵢ_substs1ᵢ hz hp, depthᵢ_substs1ᵢ ht hp, h₁, h₂]

private lemma depthDerivableᵢ_of_inductionR (hp : InductionR (fun _ ↦ True) p)
    (hσ : Language.IsSentence ℒₒᵣ p) (hN : 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N) :
    DepthDerivableᵢ N ∅ (doubleNegationᵢ ℒₒᵣ p) := by
  have f := (fits_doubleNegationᵢ hσ.isSemiformula hN).of_le 0 (by simp)
  obtain ⟨b, K, rfl, hb, hK, -, e⟩ := hp
  have hbs : shift ℒₒᵣ b = b := by
    apply (shift_eq_self_iff hb).mpr
    rw [← freeVariables_qqAlls hb (bv ℒₒᵣ b)]
    exact hσ.freeVariables_eq
  obtain ⟨H, hH, hHs, hHm, eH⟩ := exists_eq_qqSuccIndᵢ hb hbs hK e
  rw [indBodyVal_eq hK] at e
  set m := bv ℒₒᵣ b
  have hbm : IsSemiformula ℒₒᵣ m b := hb.isSemiformula
  have hf : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  rw [doubleNegationᵢ_qqAlls hb] at f ⊢
  have hbN : IsSemiformulaᵢ ℒₒᵣ m (doubleNegationᵢ ℒₒᵣ b) := hbm.doubleNegationᵢ
  have eb := congrArg (doubleNegationᵢ ℒₒᵣ) e
  rw [← substᵢ_doubleNegationᵢ hbm hf] at eb
  have hdb := depthᵢ_substᵢ hbN hf
  have hdN : depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ b) + m ≤ N := by simpa [hbN.isUFormulaᵢ] using f.2
  have hz : IsSemitermVec ℒₒᵣ 1 0 (?[⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝] : V) := by simp
  have ht : IsSemitermVec ℒₒᵣ 1 1 (?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝] : V) := by simp
  have hK₀ := hK.subst hz
  have hK₁ := hK.subst ht
  have hdA : depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + (7 : ℕ) ≤
      depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ b) := by
    have h : Fits (depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ b)) 0 0
        (substᵢ ℒₒᵣ (fvarVec m) (doubleNegationᵢ ℒₒᵣ b)) := ⟨hbN.subst hf, by simp [hdb]⟩
    rw [eb, doubleNegationᵢ_indBody hK.isUFormula hK₀.neg.isUFormula hK₁.neg.isUFormula] at h
    simp only [fits_and, fits_imp, fits_all, zero_add, Nat.reduceAdd] at h
    exact h.1.2.1.1.1.1.1.1.1.2
  have hH₁ : IsSemiformulaᵢ ℒₒᵣ (bvᵢ ℒₒᵣ H + 1) H := ⟨hH, le_self_add⟩
  have hdH : depthᵢ ℒₒᵣ H = depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + 1 + 1 + 1 := by
    rw [← depthᵢ_qqSuccIndᵢ hK.doubleNegationᵢ, ← eH,
      depthᵢ_substᵢ hH₁ (isSemitermVec_fvarVec _ 0)]
  have dH : DepthDerivableᵢ N ∅ (qqSuccIndᵢ (doubleNegationᵢ ℒₒᵣ K)) := by
    rw [← eH]
    apply substᵢ_of_qqAlls (P := DepthDerivableᵢ N ∅) (by definability)
      (fun p t _ ht h ↦ h.specialize ht) hH₁ (isSemitermVec_fvarVec (bvᵢ ℒₒᵣ H + 1) 0)
    have hx : IsFormulaᵢ ℒₒᵣ (qqAlls H (bvᵢ ℒₒᵣ H + 1)) :=
      IsSemiformulaᵢ.qqAlls (by simpa using hH₁)
    apply DepthDerivableᵢ.of_isAxiom
    · use hx
      apply (shiftᵢ_eq_self_iff hx.isUFormulaᵢ).mp
      rw [shiftᵢ_qqAlls hH, hHs]
    · exact .inr ⟨H, doubleNegationᵢ ℒₒᵣ K, rfl, hH, hK.doubleNegationᵢ, eH⟩
    · rw [depthᵢ_qqAlls hH, hdH]
      calc
        depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + 1 + 1 + 1 + (bvᵢ ℒₒᵣ H + 1)
          ≤ depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + 1 + 1 + 1 + (m + 1) := by gcongr
        _ = depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + (1 + 1 + 1 + 1) + m := by abel
        _ ≤ depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ K) + (7 : ℕ) + m := by
          gcongr
          exact_mod_cast (show 1 + 1 + 1 + 1 ≤ 7 by simp)
        _ ≤ depthᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ b) + m := by gcongr
        _ ≤ N := hdN
  apply qqAlls_of_substᵢ_fvarVec (P := fun r ↦ depthᵢ ℒₒᵣ r ≤ N → DepthDerivableᵢ N ∅ r)
    (by definability) _ hbN _ _ f.depth_le
  · intro p hp h hn
    apply DepthDerivableᵢ.allRight hp hn
    rw [setShiftᵢ_eq_self (by simp)]
    exact h <| by
      rw [depthᵢ_freeᵢ hp]
      rw [depthᵢ_all hp.isUFormulaᵢ] at hn
      exact le_self_add.trans hn
  · rw [shiftᵢ_doubleNegationᵢ hb, hbs]
  · intro hn
    rw [eb]
    apply depthDerivableᵢ_doubleNegationᵢ_indBody hK hz ht _ (by simp) _ dH
    · apply le_trans _ hN
      rw [formulaComplexity_qqAlls hb, ← fomulaComplexity_substs hbm hf, e]
      gcongr
      have h₂ : IsUFormula ℒₒᵣ ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ
          ?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝] K))) ^⋎ ^∀ K) := by
        simp [hK.isUFormula, hK₁.isUFormula]
      rw [formulaComplexity_or hK₀.neg.isUFormula h₂, formulaComplexity_neg hK₀.isUFormula,
        fomulaComplexity_substs hK hz]
      exact (le_max_left _ _).trans <| le_self_add.trans le_self_add
    · rw [← eb]
      exact ⟨hbN.subst hf, by simpa using hn⟩

end induction

/-! ### Derivations -/

private instance : 𝚺ᴬ₁-Function₁[V] fun q ↦ doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q) := by definability

private noncomputable def negImage (s : V) : V :=
  hfsImage (fun q ↦ doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) s

private lemma mem_negImage_iff {s x : V} :
    x ∈ negImage s ↔ ∃ q ∈ s, x = doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q) := mem_hfsImage_iff

private instance negImage.definable : 𝚺ᴬ₁-Function₁[V] negImage := by
  have h : 𝚺ᴬ₁-Relation[V] fun t s ↦ (∀ y ∈ t, ∃ x ∈ s, y = doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ x)) ∧
      ∀ x ∈ s, doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ x) ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

private lemma negImage_insert (q s : V) :
    negImage (insert q s) = insert (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) (negImage s) :=
  mem_hfsImage_insert

private lemma negImage_setShift {s : V} (hs : IsFormulaSet ℒₒᵣ s) :
    negImage (setShift ℒₒᵣ s) = setShiftᵢ ℒₒᵣ (negImage s) := mem_ext fun x ↦ by
  have e (q : V) (hq : q ∈ s) : shiftᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) =
      doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (shift ℒₒᵣ q)) := by
    rw [shiftᵢ_doubleNegationᵢ (hs q hq).neg.isUFormula, shift_neg (hs q hq)]
  simp only [mem_negImage_iff, mem_setShiftᵢ_iff, mem_setShift_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (e q hq).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, e q hq⟩

/-- If the translations of the axioms of `T` are derivable from `u`, then the translations of the
negated formulas of a sequent derivable from `T` are refutable from `u`. -/
private lemma depthDerivableᵢ_of_boundedDerivable {T : ArithmeticTheory} [T.Presentation 𝚺 1]
    {n u : V} (hu : FitsSet N u) (hsh : setShiftᵢ ℒₒᵣ u = u) (hN : 3 * n + 3 ≤ N)
    (hT : ∀ p ∈ T.axiomClass, Language.IsSentence ℒₒᵣ p → formulaComplexity ℒₒᵣ p ≤ n →
      DepthDerivableᵢ N u (doubleNegationᵢ ℒₒᵣ p))
    (h : BoundedDerivable T n s) : DepthDerivableᵢ N (u ∪ negImage s) ^⊥ := by
  have hN' {p : V} (hp : formulaComplexity ℒₒᵣ p ≤ n) : 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N :=
    le_trans (by gcongr) hN
  have hu_insert (q s : V) : u ∪ negImage (insert q s) =
      insert (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) (u ∪ negImage s) := mem_ext fun x ↦ by
    simp only [negImage_insert, mem_cup_iff, mem_bitInsert_iff]
    tauto
  have hu_shift {s : V} (hs : IsFormulaSet ℒₒᵣ s) :
      u ∪ negImage (setShift ℒₒᵣ s) = setShiftᵢ ℒₒᵣ (u ∪ negImage s) := by
    rw [negImage_setShift hs, setShiftᵢ_union, hsh]
  apply h.induction (by definability)
  intro s hs hn h
  have fneg {q : V} (hq : q ∈ s) : Fits N 1 0 (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) :=
    fits_doubleNegationᵢ (hs q hq).neg <| hN' <| by
      simpa [(hs q hq).isUFormula] using hn q hq
  have fΓ : FitsSet N (u ∪ negImage s) := by
    intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact hu x hx
    · obtain ⟨q, hq, rfl⟩ := mem_negImage_iff.mp hx
      exact (fneg hq).of_le 0 (by simp)
  have mem {q r : V} (hq : q ∈ s) (e : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q) = r) :
      r ∈ u ∪ negImage s := mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨q, hq, e.symm⟩
  cases h with
  | axL p h h' =>
    apply (opposite_doubleNegationᵢ (hs p h) (hN' (hn p h))).contra_of_mem fΓ _ (mem h rfl)
    exact mem h' (by rw [IsUFormula.neg_neg (hs p h).isUFormula])
  | verum h => exact fΓ.initial (mem h (by simp))
  | and p q h h₁ h₂ =>
    have hpq := IsSemiformula.and.mp (hs _ h)
    have e : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (p ^⋏ q)) =
        ((doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥) ^⋏
          (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q) ^🡒 ^⊥)) ^🡒 ^⊥ := by
      simp [hpq.1.isUFormula, hpq.2.isUFormula]
    have f := fneg h
    simp only [e, fits_imp, fits_and] at f
    have f₀ := f.1.1.1.falsum
    apply negLeft (mem h e)
    apply andRight
    · exact Fits.impRight (by simp [f.1.1.1.of_le, f₀]) (by simpa only [hu_insert] using h₁.2)
    · exact Fits.impRight (by simp [f.1.2.1.of_le, f₀]) (by simpa only [hu_insert] using h₂.2)
  | or p q h h₁ =>
    have hpq := IsSemiformula.or.mp (hs _ h)
    apply andLeft (mem h _) (by simpa only [hu_insert] using h₁.2)
    simp [hpq.1.isUFormula, hpq.2.isUFormula]
  | all p h h₁ =>
    have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ h
    have hC := hp.neg.doubleNegationᵢ.isUFormulaᵢ
    have e : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (^∀ p)) =
        (^∀ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥)) ^🡒 ^⊥ := by simp [hp.isUFormula]
    have f := fneg h
    simp only [e, fits_imp, fits_all, zero_add] at f
    have f₀ := f.1.1.falsum
    apply negLeft (mem h e)
    apply Fits.allRight (by simp [f.1.1.of_le, f₀])
    rw [freeᵢ_imp hC (by simp), freeᵢ_falsum]
    apply Fits.impRight (by simp [f.1.1.of_le, f₀])
    simpa only [hu_insert, hu_shift hs, ← free_neg hp, ← freeᵢ_doubleNegationᵢ hp.neg] using h₁.2
  | exs p t h ht h₁ =>
    have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ h
    have e : neg ℒₒᵣ (substs1 ℒₒᵣ t p) = substs1 ℒₒᵣ t (neg ℒₒᵣ p) :=
      (substs_neg hp (m := 0) (by simp [ht])).symm
    apply allLeft (p := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) (mem h (by simp [hp.isUFormula])) ht
    simpa only [hu_insert, e, ← substs1ᵢ_doubleNegationᵢ ht hp.neg] using h₁.2
  | weakening s' h h₁ =>
    apply fΓ.weakening _ h₁.2
    intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact mem_cup_iff.mpr <| .inl hx
    · obtain ⟨q, hq, rfl⟩ := mem_negImage_iff.mp hx
      exact mem (h hq) rfl
  | shift s' h h₁ =>
    rw [h, hu_shift h₁.1.isFormulaSet]
    simpa using h₁.2.shift
  | cut p h₁ h₂ =>
    have hp : IsFormula ℒₒᵣ p := h₁.1.isFormulaSet p (by simp)
    have hp' := hN' <| h₁.1.formulaComplexity_le p (by simp)
    have f := fits_doubleNegationᵢ hp hp'
    replace h₁ := h₁.2
    replace h₂ := h₂.2
    rw [hu_insert] at h₁ h₂
    rw [IsUFormula.neg_neg hp.isUFormula] at h₂
    apply cut _ h₁
    have f' : Fits N 0 0 (doubleNegationᵢ ℒₒᵣ p ^🡒 ^⊥) := by simp [f, f.falsum]
    apply cut (Fits.impRight f' h₂)
    exact (opposite_doubleNegationᵢ hp hp').left_of_mem (by simp [f', fΓ]) (by simp)
  | axm p h hσ hp =>
    have hp' := hn p h
    apply cut (p := doubleNegationᵢ ℒₒᵣ p)
    · exact fΓ.weakening (fun x hx ↦ mem_cup_iff.mpr <| .inl hx) (hT p hp hσ hp')
    · apply (opposite_doubleNegationᵢ (hs p h) (hN' hp')).contra_of_mem _ (by simp)
        (mem_bitInsert_iff.mpr <| .inr <| mem h rfl)
      simpa [fΓ] using (fits_doubleNegationᵢ (hs p h) (hN' hp')).of_le 0 (by simp)

private lemma depthDerivableᵢ_doubleNegationᵢ {T : ArithmeticTheory} [T.Presentation 𝚺 1]
    {n u : V} (hu : FitsSet N u) (hsh : setShiftᵢ ℒₒᵣ u = u) (hN : 3 * n + 3 ≤ N)
    (hT : ∀ p ∈ T.axiomClass, Language.IsSentence ℒₒᵣ p → formulaComplexity ℒₒᵣ p ≤ n →
      DepthDerivableᵢ N u (doubleNegationᵢ ℒₒᵣ p))
    (h : BoundedProvable T n p) : DepthDerivableᵢ N u (doubleNegationᵢ ℒₒᵣ p) := by
  have hp : IsFormula ℒₒᵣ p := by simpa using h.isFormulaSet
  have hpn : formulaComplexity ℒₒᵣ p ≤ n := h.formulaComplexity_le p (by simp)
  have hpN : 3 * formulaComplexity ℒₒᵣ p + 3 ≤ N := le_trans (by gcongr) hN
  have f := fits_doubleNegationᵢ (N := N) hp.neg (by rwa [formulaComplexity_neg hp.isUFormula])
  have f' : Fits N 0 0 (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥) := by simp [f, f.falsum]
  apply cut (Fits.impRight f' _) <|
    (opposite_doubleNegationᵢ hp hpN).right_of_mem (by simp [f', hu]) (by simp)
  have e : u ∪ negImage {p} = insert (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) u := mem_ext fun x ↦ by
    simp [mem_negImage_iff, or_comm]
  rw [← e]
  exact depthDerivableᵢ_of_boundedDerivable hu hsh hN hT h

/-! ### Axioms of `𝗣𝗔` -/

universe u

private lemma exists_forall_depthDerivableᵢ_of_mem_axiomClass :
    ∃ k : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (N p : V), ↑k ≤ N →
      3 * formulaComplexity ℒₒᵣ p + 3 ≤ N → p ∈ 𝗣𝗔.axiomClass → Language.IsSentence ℒₒᵣ p →
      DepthDerivableᵢ N ∅ (doubleNegationᵢ ℒₒᵣ p) := by
  have h (σ : ArithmeticSentence) : ∃ k : ℕ, σ ∈ 𝗣𝗔⁻ →
      ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (N : V), ↑k ≤ N →
        DepthDerivableᵢ N ∅ ⌜σᴺ⌝ := by
    by_cases hσ : σ ∈ 𝗣𝗔⁻
    · have hσ' : 𝗛𝗔 ⊢ σᴺ :=
        Entailment.WeakerThan.pbl <| PeanoMinus.provable_iff_doubleNegation.mp <|
          Entailment.by_axm hσ
      obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_of_provable hσ'
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨0, fun h ↦ absurd h hσ⟩
  choose k hk using h
  obtain ⟨m, hm⟩ := (PeanoMinus.finite.image k).bddAbove
  use m
  intro V _ _ N p hN hp h hσ
  rcases Peano.mem_axiomClass_iff.mp h with h | h
  · obtain ⟨σ, hm', rfl⟩ := (mem_axiomClass_ofFinite_iff PeanoMinus.finite p).mp h
    rw [← Sentence.quote_doubleNegation]
    exact hk σ hm' V N <| le_trans (Nat.cast_le.mpr <| hm ⟨σ, hm', rfl⟩) hN
  · exact depthDerivableᵢ_of_inductionR h hσ hp

/-! ### Theorems of `𝗣𝗔` -/

/-- If, inside a model of `𝗜𝚺₁`, a formula has a derivation from `𝗣𝗔` in which every formula has
complexity at most `n`, then its Gödel–Gentzen translation has one from the axioms of `𝗛𝗔` in which
every formula has depth at most `3 * n + k`. The number `k` is the same for all models and
formulas. -/
theorem exists_forall_depthDerivableᵢ_doubleNegationᵢ_of_boundedProvable_peano :
    ∃ k : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n p : V),
      BoundedProvable 𝗣𝗔 n p → DepthDerivableᵢ (3 * n + k) ∅ (doubleNegationᵢ ℒₒᵣ p) := by
  obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_of_mem_axiomClass.{u}
  use k + 3
  intro V _ _ n p h
  have hN : 3 * n + 3 ≤ 3 * n + ↑(k + 3) := by simp
  apply depthDerivableᵢ_doubleNegationᵢ (by simp) (setShiftᵢ_eq_self (by simp)) hN _ h
  intro p hp hσ hn
  exact hk V _ p (by simp [← add_assoc]) (le_trans (by gcongr) hN) hp hσ

/-- If, inside a model of `𝗜𝚺₁`, `𝗣𝗔` with the axiom `θ` is refuted by a derivation in which every
formula has complexity at most `n`, then `∼θⁱ` has a derivation from the axioms of `𝗛𝗔` in which
every formula has depth at most `3 * n + k`. -/
theorem exists_forall_depthDerivableᵢ_neg_of_boundedProvable_insert (θ : ArithmeticSentence) :
    ∃ k : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V),
      BoundedProvable (insert θ 𝗣𝗔) n ^⊥ → DepthDerivableᵢ (3 * n + k) ∅ ⌜∼θⁱ⌝ := by
  obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_of_mem_axiomClass.{u}
  obtain ⟨l, hl⟩ := exists_forall_depthDerivableᵢ_of_provable.{u} (σ := ∼θᴺ 🡒 ∼θⁱ) <|
    Entailment.contra <| Theoryᵢ.provable_toIntuitionistic_imp_doubleNegation θ
  use k + l + 3
  intro V _ _ n h
  set N : V := 3 * n + ↑(k + l + 3)
  have hN : 3 * n + 3 ≤ N := by simp [N]
  have hle {m : ℕ} (hm : m ≤ k + l + 3) : (m : V) ≤ N := (Nat.cast_le.mpr hm).trans le_add_self
  have d := hl V N <| hle (by omega)
  have f : Fits N 0 0 (⌜∼θᴺ 🡒 ∼θⁱ⌝ : V) := ⟨d.isFormulaᵢ, by simpa using d.depthᵢ_succedent_le⟩
  have e : (⌜∼θᴺ⌝ : V) = ⌜θᴺ⌝ ^🡒 ^⊥ := by simp [Semiformulaᵢ.neg_def]
  rw [Sentenceᵢ.quote_imp, e] at d f
  simp only [fits_imp] at f
  have f₀ := f.1.1.falsum
  replace f := f.1.1.of_le
  apply d.mp
  apply Fits.impRight (by simp [f, f₀])
  have fs : FitsSet N (insert ⌜θᴺ⌝ ∅) := by simp [f]
  suffices DepthDerivableᵢ N (insert ⌜θᴺ⌝ ∅) (doubleNegationᵢ ℒₒᵣ ^⊥) by simpa using this
  apply depthDerivableᵢ_doubleNegationᵢ fs _ hN _ h
  · apply setShiftᵢ_eq_self
    simpa using (IsSentenceᵢ.quote θᴺ).shift_eq
  intro p hp hσ hn
  rcases Theory.mem_axiomClass_union.mp
    (show p ∈ (𝗣𝗔 ∪ {θ} : ArithmeticTheory).axiomClass from hp) with hp | hp
  · exact fs.weakening (by simp) <|
      hk V N p (hle (by omega)) (le_trans (by gcongr) hN) hp hσ
  · obtain rfl := (mem_axiomClass_singleton_iff θ p).mp hp
    exact fs.initial (by simp [Sentence.quote_doubleNegation])

/-- `𝗜𝚺₁` proves for all `n` that, if `∼θⁱ` has no derivation from the axioms of `𝗛𝗔` of depth at
most `3 * n + k`, then `𝗣𝗔` with the axiom `θ` is not refuted by a derivation in which every formula
has complexity at most `n`. -/
theorem exists_provable_not_boundedProvable_insert (θ : ArithmeticSentence) :
    ∃ k : ℕ, 𝗜𝚺₁ ⊢ ∀¹ (∼(depthDerivableᵢ.val ⇜ ![‘3 * #0 + ↑k’, ‘0’, ⌜∼θⁱ⌝]) 🡒
      ∼((boundedProvable (insert θ 𝗣𝗔)).val ⇜ ![#0, ⌜(⊥ : ArithmeticSentence)⌝])) := by
  obtain ⟨k, hk⟩ := exists_forall_depthDerivableᵢ_neg_of_boundedProvable_insert.{0} θ
  use k
  exact complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons', emptyset_def,
      Matrix.constant_eq_singleton, Sentence.quote_falsum] using fun n ↦ mt (hk V n)

end FFL.FirstOrder.Arithmetic.Bootstrapping
