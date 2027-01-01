module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.FefermanProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.GödelGentzen
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Closure
public import AlphaCentauri.FirstOrder.Arithmetic.HA.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import Foundation.FirstOrder.Incompleteness.StandardProvability

/-!
# The Gödel–Gentzen translation of coded derivations

Inside every model of `𝗜𝚺₁`, the Gödel–Gentzen translation maps the codes of the theorems of `𝗣𝗔`
to codes of theorems of `𝗛𝗔`. Hence `𝗛𝗔` proves that provability of `σ` in `𝗣𝗔` implies
provability of `σᴺ` in `𝗛𝗔`.

- [Iem01A]
- [Fri78]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.FirstOrder.Arithmetic
open PeanoMinus ISigma0 ISigma1

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Opposite formulas -/

section opposite

/-- `p` and `q` behave in coded `LJ` as the translations of a formula and of its negation. -/
private structure Opposite (L : Language) [L.Encodable] [L.LORDefinable] (p q : V) : Prop where
  contra : Derivableᵢ L (insert p (insert q (∅ : V))) ^⊥
  left : Derivableᵢ L (insert (p ^🡒 ^⊥) (∅ : V)) q
  right : Derivableᵢ L (insert (q ^🡒 ^⊥) (∅ : V)) p

variable {p q : V}

private lemma Opposite.contra_of_mem {s : V} (h : Opposite L p q) (hs : IsFormulaSetᵢ L s)
    (hp : p ∈ s) (hq : q ∈ s) : Derivableᵢ L s ^⊥ :=
  .weakening hs (fun x hx ↦ by
    rcases show x = p ∨ x = q by simpa using hx with rfl | rfl <;> assumption) h.contra

private lemma Opposite.left_of_mem {s : V} (h : Opposite L p q) (hs : IsFormulaSetᵢ L s)
    (hp : p ^🡒 ^⊥ ∈ s) : Derivableᵢ L s q :=
  .weakening hs (fun x hx ↦ by
    obtain rfl : x = p ^🡒 ^⊥ := by simpa using hx
    exact hp) h.left

private lemma Opposite.right_of_mem {s : V} (h : Opposite L p q) (hs : IsFormulaSetᵢ L s)
    (hq : q ^🡒 ^⊥ ∈ s) : Derivableᵢ L s p :=
  .weakening hs (fun x hx ↦ by
    obtain rfl : x = q ^🡒 ^⊥ := by simpa using hx
    exact hq) h.right

private lemma Opposite.isFormulaᵢ (h : Opposite L p q) : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by
  have := h.contra.isFormulaSetᵢ
  simp only [IsFormulaSetᵢ.insert_iff] at this
  exact ⟨this.1, this.2.1⟩

private lemma Opposite.symm (h : Opposite L p q) : Opposite L q p :=
  ⟨h.contra_of_mem (by simp [h.isFormulaᵢ]) (by simp) (by simp), h.right, h.left⟩

private lemma opposite_rel {r : V} (hr : IsFormulaᵢ L r) :
    Opposite L ((r ^🡒 ^⊥) ^🡒 ^⊥) (r ^🡒 ^⊥) := by
  constructor
  · exact .negLeft (p := r ^🡒 ^⊥) (by simp) (.initial (by simp [hr]) (by simp))
  · apply Derivableᵢ.impRight
    apply Derivableᵢ.negLeft (p := (r ^🡒 ^⊥) ^🡒 ^⊥) (by simp)
    apply Derivableᵢ.impRight
    exact .negLeft (p := r) (by simp) (.initial (by simp [hr]) (by simp))
  · exact .initial (by simp [hr]) (by simp)

private lemma opposite_verum : Opposite L (^⊥ ^🡒 ^⊥ : V) ^⊥ := by
  constructor
  · exact .falsum (by simp) (by simp) (by simp)
  · apply Derivableᵢ.negLeft (p := ^⊥ ^🡒 ^⊥) (by simp)
    exact .impRight (.initial (by simp) (by simp))
  · exact .initial (by simp) (by simp)

private lemma opposite_and {a b c d : V} (ha : Opposite L a c) (hb : Opposite L b d) :
    Opposite L (a ^⋏ b) (((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) := by
  obtain ⟨hfa, hfc⟩ := ha.isFormulaᵢ
  obtain ⟨hfb, hfd⟩ := hb.isFormulaᵢ
  constructor
  · apply Derivableᵢ.andLeft (p := a) (q := b) (by simp)
    apply Derivableᵢ.negLeft (p := (c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) (by simp)
    apply Derivableᵢ.andRight
    · apply Derivableᵢ.impRight
      exact ha.contra_of_mem (by simp [hfa, hfb, hfc, hfd]) (by simp) (by simp)
    · apply Derivableᵢ.impRight
      exact hb.contra_of_mem (by simp [hfa, hfb, hfc, hfd]) (by simp) (by simp)
  · apply Derivableᵢ.impRight
    apply Derivableᵢ.andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
    apply Derivableᵢ.negLeft (p := a ^⋏ b) (by simp)
    apply Derivableᵢ.andRight
    · exact ha.right_of_mem (by simp [hfa, hfb, hfc, hfd]) (by simp)
    · exact hb.right_of_mem (by simp [hfa, hfb, hfc, hfd]) (by simp)
  · apply Derivableᵢ.andRight
    · apply Derivableᵢ.cut (p := c ^🡒 ^⊥)
      · apply Derivableᵢ.impRight
        apply Derivableᵢ.negLeft
          (p := ((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) (by simp)
        apply Derivableᵢ.impRight
        apply Derivableᵢ.andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
        exact .negLeft (p := c) (by simp) (.initial (by simp [hfc, hfd]) (by simp))
      · exact ha.right_of_mem (by simp [hfc, hfd]) (by simp)
    · apply Derivableᵢ.cut (p := d ^🡒 ^⊥)
      · apply Derivableᵢ.impRight
        apply Derivableᵢ.negLeft
          (p := ((c ^🡒 ^⊥) ^⋏ (d ^🡒 ^⊥)) ^🡒 ^⊥) (by simp)
        apply Derivableᵢ.impRight
        apply Derivableᵢ.andLeft (p := c ^🡒 ^⊥) (q := d ^🡒 ^⊥) (by simp)
        exact .negLeft (p := d) (by simp) (.initial (by simp [hfc, hfd]) (by simp))
      · exact hb.right_of_mem (by simp [hfc, hfd]) (by simp)

private lemma opposite_all {a c : V} (ha : IsSemiformulaᵢ L 1 a) (hc : IsSemiformulaᵢ L 1 c)
    (h : Opposite L (freeᵢ L a) (freeᵢ L c)) :
    Opposite L (^∀ a) ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) := by
  have hfa : IsFormulaᵢ L (freeᵢ L a) := ha.free
  have hfc : IsFormulaᵢ L (freeᵢ L c) := hc.free
  have hsa : IsSemiformulaᵢ L 1 (shiftᵢ L a) := ha.shift
  have hsc : IsSemiformulaᵢ L 1 (shiftᵢ L c) := hc.shift
  have hnc : IsSemiformulaᵢ L 1 (c ^🡒 ^⊥) := by simp [hc]
  have hsnc : shiftᵢ L (c ^🡒 ^⊥) = shiftᵢ L c ^🡒 ^⊥ := by simp [hc.isUFormulaᵢ]
  have hfnc : freeᵢ L (c ^🡒 ^⊥) = freeᵢ L c ^🡒 ^⊥ := by simp [hc.isUFormulaᵢ]
  have hsall : shiftᵢ L (^∀ a) = ^∀ (shiftᵢ L a) := shiftᵢ_all ha.isUFormulaᵢ
  have hsq : shiftᵢ L ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) = (^∀ (shiftᵢ L c ^🡒 ^⊥)) ^🡒 ^⊥ := by
    simp [hc.isUFormulaᵢ]
  constructor
  · apply Derivableᵢ.negLeft (p := ^∀ (c ^🡒 ^⊥)) (by simp)
    apply Derivableᵢ.allRight hnc
    rw [hfnc]
    apply Derivableᵢ.impRight
    have hs : IsFormulaSetᵢ L (insert (freeᵢ L c)
        (setShiftᵢ L (insert (^∀ a) (insert ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) ∅) : V))) := by
      simp [hfc, ha, hc]
    apply Derivableᵢ.cut (p := freeᵢ L a)
    · exact .free_of_mem hs (by simp [hsall])
    · have hs' : IsFormulaSetᵢ L (insert (freeᵢ L a) (insert (freeᵢ L c)
          (setShiftᵢ L (insert (^∀ a) (insert ((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) ∅)))) : V) :=
        IsFormulaSetᵢ.insert_iff.mpr ⟨hfa, hs⟩
      exact h.contra_of_mem hs' (by simp) (by simp)
  · apply Derivableᵢ.impRight
    apply Derivableᵢ.negLeft (p := ^∀ a) (by simp)
    apply Derivableᵢ.allRight ha
    have hs : IsFormulaSetᵢ L (setShiftᵢ L
        (insert (^∀ (c ^🡒 ^⊥)) (insert ((^∀ a) ^🡒 ^⊥) ∅) : V)) := by
      simp [ha, hc]
    apply Derivableᵢ.cut (p := freeᵢ L c ^🡒 ^⊥)
    · rw [← hfnc]
      exact .free_of_mem hs (by simp [hsnc, hc.isUFormulaᵢ])
    · exact h.right_of_mem (by simp only [IsFormulaSetᵢ.insert_iff]; exact ⟨by simp [hfc], hs⟩)
        (by simp)
  · apply Derivableᵢ.allRight ha
    have hs : IsFormulaSetᵢ L (setShiftᵢ L
        (insert (((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥) ∅) : V) := by
      simp [hc]
    apply Derivableᵢ.cut (p := freeᵢ L c ^🡒 ^⊥)
    · apply Derivableᵢ.impRight
      apply Derivableᵢ.negLeft (p := (^∀ (shiftᵢ L c ^🡒 ^⊥)) ^🡒 ^⊥) (by
        simp [hc.isUFormulaᵢ])
      apply Derivableᵢ.impRight
      have hs' : IsFormulaSetᵢ L (insert (^∀ (shiftᵢ L c ^🡒 ^⊥)) (insert (freeᵢ L c)
          (setShiftᵢ L (insert (((^∀ (c ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥) ∅))) : V) := by
        simp only [IsFormulaSetᵢ.insert_iff]
        exact ⟨by simp [hsc], hfc, hs⟩
      apply Derivableᵢ.mp (p := freeᵢ L c)
      · rw [← hfnc]
        exact .free_of_mem hs' (by simp [hsnc])
      · exact .initial hs' (by simp)
    · exact h.right_of_mem (by simp only [IsFormulaSetᵢ.insert_iff]; exact ⟨by simp [hfc], hs⟩)
        (by simp)

end opposite

/-! ### Non-contradiction and stability of the translation -/

private lemma free_neg {p : V} (hp : IsSemiformula L 1 p) :
    free L (neg L p) = neg L (free L p) := by
  have h : IsSemitermVec L 1 0 (?[^&0] : V) := by simp
  rw [free, free, shift_neg hp, substs1, substs1, substs_neg hp.shift h]

private instance (L : Language) [L.Encodable] [L.LORDefinable] :
    𝚺ᴬ₁-Relation[V] Opposite L := by
  have e : (Opposite L : V → V → Prop) = fun p q ↦
      Derivableᵢ L (insert p (insert q (∅ : V))) ^⊥ ∧ Derivableᵢ L (insert (p ^🡒 ^⊥) (∅ : V)) q ∧
        Derivableᵢ L (insert (q ^🡒 ^⊥) (∅ : V)) p := by
    funext p q
    exact propext ⟨fun h ↦ ⟨h.contra, h.left, h.right⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  definability

private lemma opposite_doubleNegationᵢ {p : V} (hp : IsFormula L p) :
    Opposite L (doubleNegationᵢ L p) (doubleNegationᵢ L (neg L p)) := by
  -- Going under a quantifier shifts the free variables, so the statement is about all the
  -- substitution instances of the shifts of the translations.
  have key : ∀ p w n m : V, IsSemiformula L n p → IsSemitermVec L n 0 w →
      Opposite L (substᵢ L w (shiftIterᵢ L (doubleNegationᵢ L p) m))
        (substᵢ L w (shiftIterᵢ L (doubleNegationᵢ L (neg L p)) m)) := by
    intro p w n m
    let fw : V → V → V → V → V := fun _ w n _ ↦ Max.max w (^&0 ∷ termShiftVec L n w)
    have hfw : 𝚺ᴬ₁-Function₄ fw := by definability
    let fn : V → V → V → V → V := fun _ _ n _ ↦ n + 1
    have hfn : 𝚺ᴬ₁-Function₄ fn := by definability
    let fm : V → V → V → V → V := fun _ _ _ m ↦ m + 1
    have hfm : 𝚺ᴬ₁-Function₄ fm := by definability
    apply bounded_all_sigma1_order_induction₃ hfw hfn hfm _ _ p w n m
    · definability
    intro p w n m ih hp hw
    have hN {n q : V} (hq : IsSemiformula L n q) :
        IsUFormulaᵢ L (shiftIterᵢ L (doubleNegationᵢ L q) m) :=
      hq.isUFormula.doubleNegationᵢ.shiftIter m
    have ih' {q : V} (hlt : q < p) (hq : IsSemiformula L n q) :=
      ih q hlt w (by simp [fw]) n (by simp [fn]) m (by simp [fm]) hq hw
    have hs {q : V} (hq : IsSemiformula L (n + 1) q) :
        IsSemiformulaᵢ L 1 (substᵢ L (qVec L w) (shiftIterᵢ L (doubleNegationᵢ L q) m)) := by
      simpa using (hq.doubleNegationᵢ.shiftIter m).subst hw.qVec
    have instances {q : V} (hlt : q < p) (hq : IsSemiformula L (n + 1) q) :
        Opposite L (freeᵢ L (substᵢ L (qVec L w) (shiftIterᵢ L (doubleNegationᵢ L q) m)))
          (freeᵢ L (substᵢ L (qVec L w) (shiftIterᵢ L (doubleNegationᵢ L (neg L q)) m))) := by
      have h := ih q hlt (^&0 ∷ termShiftVec L n w) (by simp [fw]) (n + 1) (by simp [fn]) (m + 1)
        (by simp [fm]) hq (hw.termShiftVec.adjoin (by simp))
      rwa [shiftIterᵢ_succ, shiftIterᵢ_succ,
        ← freeᵢ_substᵢ_qVec (hq.doubleNegationᵢ.shiftIter m) hw,
        ← freeᵢ_substᵢ_qVec (hq.neg.doubleNegationᵢ.shiftIter m) hw] at h
    have atomic {k R v : V} (hR : L.IsRel k R) (hv : IsSemitermVec L k n v) :
        Opposite L (substᵢ L w (shiftIterᵢ L (((^rel k R v) ^🡒 ^⊥) ^🡒 ^⊥) m))
          (substᵢ L w (shiftIterᵢ L ((^rel k R v) ^🡒 ^⊥) m)) := by
      have hr := IsSemiformulaᵢ.rel.mpr ⟨hR, hv⟩
      simpa [hr.isUFormulaᵢ] using opposite_rel ((hr.shiftIter m).subst hw)
    rcases IsSemiformula.case_iff.mp hp with
      (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl | ⟨p₁, p₂, h₁, h₂, rfl⟩ |
        ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
    · simpa [hR, hv.isUTerm] using atomic hR hv
    · simpa [hR, hv.isUTerm] using (atomic hR hv).symm
    · simpa using opposite_verum
    · simpa using opposite_verum.symm
    · simpa [h₁.isUFormula, h₂.isUFormula, hN h₁, hN h₂, hN h₁.neg, hN h₂.neg] using
        opposite_and (ih' (by simp) h₁) (ih' (by simp) h₂)
    · simpa [h₁.isUFormula, h₂.isUFormula, hN h₁, hN h₂, hN h₁.neg, hN h₂.neg] using
        (opposite_and (ih' (by simp) h₁).symm (ih' (by simp) h₂).symm).symm
    · simpa [h₁.isUFormula, hN h₁, hN h₁.neg] using
        opposite_all (hs h₁) (hs h₁.neg) (instances (by simp) h₁)
    · simpa [h₁.isUFormula, hN h₁, hN h₁.neg] using
        (opposite_all (hs h₁.neg) (hs h₁) (instances (by simp) h₁).symm).symm
  have e {q : V} (hq : IsFormula L q) : substᵢ L 0 (doubleNegationᵢ L q) = doubleNegationᵢ L q :=
    substᵢ_eq_self₀ hq.doubleNegationᵢ (.empty (L := L) 0)
  simpa [e hp, e hp.neg] using key p 0 0 0 hp (by simp)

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

/-- The formula `N (indBody K)` follows from the induction axiom of `N K`. -/
private lemma derivableᵢ_doubleNegationᵢ_indBody {s K z t : V} (hK : IsSemiformula ℒₒᵣ 1 K)
    (hz : IsSemitermVec ℒₒᵣ 1 0 (?[z] : V)) (ht : IsSemitermVec ℒₒᵣ 1 1 (?[t] : V))
    (h : Derivableᵢ ℒₒᵣ s
      ((substs1ᵢ ℒₒᵣ z (doubleNegationᵢ ℒₒᵣ K) ^⋏
        ^∀ (doubleNegationᵢ ℒₒᵣ K ^🡒 substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ K))) ^🡒
          ^∀ (doubleNegationᵢ ℒₒᵣ K))) :
    Derivableᵢ ℒₒᵣ s (doubleNegationᵢ ℒₒᵣ
      (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K) ^⋎
        ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) ^⋎ ^∀ K))) := by
  have hK₀ : IsFormula ℒₒᵣ (subst ℒₒᵣ ?[z] K) := hK.subst hz
  have hK₁ : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ ?[t] K) := hK.subst ht
  have hz' : substs1ᵢ ℒₒᵣ z (doubleNegationᵢ ℒₒᵣ K) =
      doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[z] K) := substᵢ_doubleNegationᵢ hK hz
  have ht' : substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ K) =
      doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[t] K) := substᵢ_doubleNegationᵢ hK ht
  rw [hz', ht'] at h
  set A := doubleNegationᵢ ℒₒᵣ K with hA'
  set A₀ := doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[z] K) with hA₀'
  set A₁ := doubleNegationᵢ ℒₒᵣ (subst ℒₒᵣ ?[t] K) with hA₁'
  set C₀ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K)) with hC₀'
  set C₁ := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[t] K)) with hC₁'
  have hA : IsSemiformulaᵢ ℒₒᵣ 1 A := hK.doubleNegationᵢ
  have hA₀ : IsFormulaᵢ ℒₒᵣ A₀ := hK₀.doubleNegationᵢ
  have hA₁ : IsSemiformulaᵢ ℒₒᵣ 1 A₁ := hK₁.doubleNegationᵢ
  have hC₀ : IsFormulaᵢ ℒₒᵣ C₀ := hK₀.neg.doubleNegationᵢ
  have hC₁ : IsSemiformulaᵢ ℒₒᵣ 1 C₁ := hK₁.neg.doubleNegationᵢ
  have opp₀ : Opposite ℒₒᵣ A₀ C₀ := opposite_doubleNegationᵢ hK₀
  have opp₁ : Opposite ℒₒᵣ (freeᵢ ℒₒᵣ A₁) (freeᵢ ℒₒᵣ C₁) := by
    rw [hA₁', hC₁', freeᵢ_doubleNegationᵢ hK₁, freeᵢ_doubleNegationᵢ hK₁.neg, free_neg hK₁]
    exact opposite_doubleNegationᵢ hK₁.free
  have e : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (subst ℒₒᵣ ?[z] K) ^⋎
        ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) ^⋎ ^∀ K)) =
      ((C₀ ^🡒 ^⊥) ^⋏
        ((((((^∀ ((A ^⋏ C₁) ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥) ^⋏ ((^∀ A) ^🡒 ^⊥)) ^🡒 ^⊥) ^🡒 ^⊥))
          ^🡒 ^⊥ := by
    have uK := hK.isUFormula
    have u₀ := hK₀.neg.isUFormula
    have u₁ := hK₁.neg.isUFormula
    have uand : IsUFormula ℒₒᵣ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K)) := IsUFormula.and.mpr ⟨uK, u₁⟩
    have uexs : IsUFormula ℒₒᵣ (^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) := by simp [uK, u₁]
    have uall : IsUFormula ℒₒᵣ (^∀ K) := IsUFormula.all.mpr uK
    rw [doubleNegationᵢ_or u₀ (IsUFormula.or.mpr ⟨uexs, uall⟩), doubleNegationᵢ_or uexs uall,
      doubleNegationᵢ_exs uand, doubleNegationᵢ_and uK u₁, doubleNegationᵢ_all uK]
  rw [e]
  set F := ^∀ ((A ^⋏ C₁) ^🡒 ^⊥) with hF'
  set P := (F ^🡒 ^⊥) ^🡒 ^⊥ with hP'
  set Q := (^∀ A) ^🡒 (^⊥ : V) with hQ'
  set nC₀ := C₀ ^🡒 (^⊥ : V) with hnC₀'
  set R := ((P ^⋏ Q) ^🡒 ^⊥) ^🡒 (^⊥ : V) with hR'
  have hF : IsSemiformulaᵢ ℒₒᵣ 1 ((A ^⋏ C₁) ^🡒 ^⊥) := by simp [hA, hC₁]
  have hFf : IsFormulaᵢ ℒₒᵣ F := by simpa [hF'] using hF
  have hP : IsFormulaᵢ ℒₒᵣ P := by simp [hP', hFf]
  have hQ : IsFormulaᵢ ℒₒᵣ Q := by simp [hQ', hA]
  have hnC₀ : IsFormulaᵢ ℒₒᵣ nC₀ := by simp [hnC₀', hC₀]
  have hR : IsFormulaᵢ ℒₒᵣ R := by simp [hR', hP, hQ]
  have hs := h.isFormulaSetᵢ
  apply Derivableᵢ.impRight
  apply Derivableᵢ.andLeft (p := nC₀) (q := R) (by simp)
  apply Derivableᵢ.negLeft (p := (P ^⋏ Q) ^🡒 ^⊥) (by simp [← hR'])
  apply Derivableᵢ.impRight
  apply Derivableᵢ.andLeft (p := P) (q := Q) (by simp)
  set Γ : V := insert P (insert Q (insert (P ^⋏ Q)
    (insert nC₀ (insert R (insert (nC₀ ^⋏ R) s))))) with hΓ'
  have hΓ : IsFormulaSetᵢ ℒₒᵣ Γ := by simp [hΓ', hP, hQ, hnC₀, hR, hs]
  have hsΓ : s ⊆ Γ := fun x hx ↦ by simp [hΓ', hx]
  apply Derivableᵢ.negLeft (p := ^∀ A) (by simp [hΓ', ← hQ'])
  apply Derivableᵢ.mp (p := A₀ ^⋏ ^∀ (A ^🡒 A₁)) (.weakening hΓ hsΓ h)
  apply Derivableᵢ.andRight
  · exact opp₀.right_of_mem hΓ (by simp [hΓ', ← hnC₀'])
  have himp : IsSemiformulaᵢ ℒₒᵣ 1 (A ^🡒 A₁) := by simp [hA, hA₁]
  apply Derivableᵢ.allRight himp
  rw [freeᵢ_imp hA.isUFormulaᵢ hA₁.isUFormulaᵢ]
  apply Derivableᵢ.impRight
  set Δ : V := insert (freeᵢ ℒₒᵣ A) (setShiftᵢ ℒₒᵣ Γ) with hΔ'
  have hfA : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ A) := hA.free
  have hfC : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ C₁) := hC₁.free
  have hΔ : IsFormulaSetᵢ ℒₒᵣ Δ := by
    rw [hΔ', IsFormulaSetᵢ.insert_iff, IsFormulaSetᵢ.setShiftᵢ_iff]
    exact ⟨hfA, hΓ⟩
  apply Derivableᵢ.cut (p := freeᵢ ℒₒᵣ C₁ ^🡒 ^⊥)
  swap
  · exact opp₁.right_of_mem (by simp only [IsFormulaSetᵢ.insert_iff]; exact ⟨by simp [hfC], hΔ⟩)
      (by simp)
  apply Derivableᵢ.impRight
  have hsF : IsSemiformulaᵢ ℒₒᵣ 1 (shiftᵢ ℒₒᵣ ((A ^⋏ C₁) ^🡒 ^⊥)) := hF.shift
  have esF : shiftᵢ ℒₒᵣ F = ^∀ (shiftᵢ ℒₒᵣ ((A ^⋏ C₁) ^🡒 ^⊥)) := shiftᵢ_all hF.isUFormulaᵢ
  have esP : shiftᵢ ℒₒᵣ P = (shiftᵢ ℒₒᵣ F ^🡒 ^⊥) ^🡒 ^⊥ := by
    have := hFf.isUFormulaᵢ
    simp [hP', this]
  have hsFf : IsFormulaᵢ ℒₒᵣ (shiftᵢ ℒₒᵣ F) := hFf.shift
  apply Derivableᵢ.negLeft (p := shiftᵢ ℒₒᵣ F ^🡒 ^⊥)
  · simp only [mem_bitInsert_iff, hΔ', mem_setShiftᵢ_iff]
    exact .inr <| .inr <| ⟨P, by simp [hΓ'], esP.symm⟩
  apply Derivableᵢ.impRight
  have hΔ₁ : IsFormulaSetᵢ ℒₒᵣ (insert (shiftᵢ ℒₒᵣ F) (insert (freeᵢ ℒₒᵣ C₁) Δ)) := by
    simp only [IsFormulaSetᵢ.insert_iff]
    exact ⟨hsFf, hfC, hΔ⟩
  have d : Derivableᵢ ℒₒᵣ (insert (shiftᵢ ℒₒᵣ F) (insert (freeᵢ ℒₒᵣ C₁) Δ))
      (freeᵢ ℒₒᵣ ((A ^⋏ C₁) ^🡒 ^⊥)) := .free_of_mem hΔ₁ (by simp [← esF])
  rw [freeᵢ_imp (by simp [hA.isUFormulaᵢ, hC₁.isUFormulaᵢ]) (by simp), freeᵢ_falsum,
    freeᵢ_and hA.isUFormulaᵢ hC₁.isUFormulaᵢ] at d
  apply d.mp
  apply Derivableᵢ.andRight
  · exact .initial hΔ₁ (by simp [hΔ'])
  · exact .initial hΔ₁ (by simp)

private lemma fefermanProvableᵢ_of_inductionR {p : V} (hp : InductionR (fun _ ↦ True) p)
    (hσ : Language.IsSentence ℒₒᵣ p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (doubleNegationᵢ ℒₒᵣ p) := by
  obtain ⟨b, K, rfl, hb, hK, -, e⟩ := hp
  set m := bv ℒₒᵣ b with hm
  have hbm : IsSemiformula ℒₒᵣ m b := hb.isSemiformula
  have hbs : shift ℒₒᵣ b = b := by
    apply (shift_eq_self_iff hb).mpr
    rw [← freeVariables_qqAlls hb m]
    exact hσ.freeVariables_eq
  have hf : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := isSemitermVec_fvarVec m 0
  set z : V := ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ with hz'
  set t : V := ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ with ht'
  have hz : IsSemitermVec ℒₒᵣ 1 0 (?[z] : V) := by simp [hz']
  have ht : IsSemitermVec ℒₒᵣ 1 1 (?[t] : V) := by simp [ht']
  have hK₀ : IsFormula ℒₒᵣ (subst ℒₒᵣ ?[z] K) := hK.subst hz
  have hK₁ : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ ?[t] K) := hK.subst ht
  -- The shape of `b` is the one of the body of an induction axiom.
  have eK : subst ℒₒᵣ (fvarVec m) b =
      neg ℒₒᵣ (subst ℒₒᵣ ?[z] K) ^⋎
        ((^∃ (K ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[t] K))) ^⋎ ^∀ K) := by
    have h : IsSemiformula ℒₒᵣ 1 (neg ℒₒᵣ K ^⋎ subst ℒₒᵣ ?[t] K) := by simp [hK, hK₁]
    rw [e, indBodyVal, coe_substCode, coe_substCode, ← hz', ← ht']
    simp only [imp]
    rw [neg_all h.isUFormula, neg_or hK.neg.isUFormula hK₁.isUFormula,
      IsUFormula.neg_neg hK.isUFormula]
  obtain ⟨b₀, b', eb, e₀, e'⟩ := exists_eq_or_of_subst_eq hbm.isUFormula eK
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
  set k := bvᵢ ℒₒᵣ H with hk
  have hHk : IsSemiformulaᵢ ℒₒᵣ k H := hH.isUFormulaᵢ.isSemiformulaᵢ
  have hkm : k ≤ m := hH.bv_le
  have hfk : IsSemitermVec ℒₒᵣ (k + 1) 0 (fvarVec (k + 1)) := isSemitermVec_fvarVec (k + 1) 0
  have eHk : substᵢ ℒₒᵣ (fvarVec (k + 1)) H = qqSuccIndᵢ (doubleNegationᵢ ℒₒᵣ K) := by
    rw [← eH]
    apply substᵢ_congr hHk hfk hf le_self_add hkm
    intro i hi
    rw [nth_fvarVec _ _ (lt_of_lt_of_le hi le_self_add), nth_fvarVec _ _ (lt_of_lt_of_le hi hkm)]
  set x := qqAlls H (k + 1) with hx'
  have hHk₁ : IsSemiformulaᵢ ℒₒᵣ (k + 1) H := ⟨hH.isUFormulaᵢ, le_self_add⟩
  have hx : IsSentenceᵢ ℒₒᵣ x := by
    have h : IsFormulaᵢ ℒₒᵣ x := IsSemiformulaᵢ.qqAlls (by simpa using hHk₁)
    use h
    apply (shiftᵢ_eq_self_iff h.isUFormulaᵢ).mp
    rw [hx', shiftᵢ_qqAlls hH.isUFormulaᵢ, hHs]
  have hax : HeytingArithmetic.IsAxiom x :=
    .inr ⟨H, doubleNegationᵢ ℒₒᵣ K, rfl, hH.isUFormulaᵢ, hK.doubleNegationᵢ, eHk⟩
  have hu : IsFormulaSetᵢ ℒₒᵣ ({x} : V) := IsFormulaSetᵢ.singleton.mpr hx.isFormulaᵢ
  use {x}
  and_intros
  · intro y hy
    obtain rfl : y = x := by simpa using hy
    exact ⟨hx, HeytingArithmetic.models_isAxiom_iff.mpr hax⟩
  have dH : Derivableᵢ ℒₒᵣ ({x} : V) (qqSuccIndᵢ (doubleNegationᵢ ℒₒᵣ K)) := by
    rw [← eHk]
    exact .of_qqAlls hHk₁ hfk (.initial hu (by simp [← hx']))
  have dN := derivableᵢ_doubleNegationᵢ_indBody hK hz ht dH
  rw [← eK, ← substᵢ_doubleNegationᵢ hbm hf] at dN
  rw [doubleNegationᵢ_qqAlls hb]
  apply Derivableᵢ.qqAlls_of_fvarVec hbm.doubleNegationᵢ
  · rw [shiftᵢ_doubleNegationᵢ hb, hbs]
  · apply setShiftᵢ_eq_self
    intro y hy
    obtain rfl : y = x := by simpa using hy
    exact hx.shift_eq
  · exact dN

end induction

/-! ### Axioms of `𝗣𝗔` -/

private lemma fefermanProvableᵢ_of_mem_axiomClass {p : V} (hp : p ∈ 𝗣𝗔.axiomClass)
    (hσ : Language.IsSentence ℒₒᵣ p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (doubleNegationᵢ ℒₒᵣ p) := by
  rcases Peano.mem_axiomClass_iff.mp hp with h | h
  · obtain ⟨σ, hm, rfl⟩ := (mem_axiomClass_ofFinite_iff PeanoMinus.finite p).mp h
    rw [← Sentence.quote_doubleNegation]
    apply FefermanProvableᵢ.of_provable (T := 𝗶𝗣𝗔⁻)
    · intro π hπ
      exact HeytingArithmetic.models_isAxiom_iff.mpr (.inl ⟨π, hπ, rfl⟩)
    · exact PeanoMinus.provable_iff_doubleNegation.mp (Entailment.by_axm hm)
  · exact fefermanProvableᵢ_of_inductionR h hσ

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

/-- The translations of the negated formulas of `s` are refutable in `LJ` from finitely many axioms
of `𝗛𝗔`. -/
private def Refutable (s : V) : Prop :=
  ∃ u : V, (∀ x ∈ u, IsSentenceᵢ ℒₒᵣ x ∧ HeytingArithmetic.IsAxiom x) ∧
    Derivableᵢ ℒₒᵣ (u ∪ negImage s) ^⊥

private instance Refutable.definable : 𝚺ᴬ₁-Predicate[V] Refutable := by
  unfold Refutable
  definability

private lemma isFormulaSetᵢ_union_negImage {s u : V} (hs : IsFormulaSet ℒₒᵣ s)
    (hu : ∀ x ∈ u, IsSentenceᵢ ℒₒᵣ x ∧ HeytingArithmetic.IsAxiom x) :
    IsFormulaSetᵢ ℒₒᵣ (u ∪ negImage s) := by
  intro x hx
  rcases mem_cup_iff.mp hx with hx | hx
  · exact (hu x hx).1.isFormulaᵢ
  · obtain ⟨q, hq, rfl⟩ := mem_negImage_iff.mp hx
    exact (hs q hq).neg.doubleNegationᵢ

private lemma refutable_of_derivation {d : V} (hd : Derivation 𝗣𝗔 d) : Refutable (fstIdx d) := by
  induction hd using Bootstrapping.Derivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn =>
    have hp' := hs p hp
    use ∅, by simp
    rw [fstIdx_axL]
    apply (opposite_doubleNegationᵢ hp').contra_of_mem
      (isFormulaSetᵢ_union_negImage hs (by simp))
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr
        ⟨_, hn, by rw [IsUFormula.neg_neg hp'.isUFormula]⟩
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨_, hp, rfl⟩
  | hVerumIntro s hs hv =>
    use ∅, by simp
    rw [fstIdx_verumIntro]
    have hΓ := isFormulaSetᵢ_union_negImage hs (u := ∅) (by simp)
    exact .falsum hΓ (by simp) <| mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr
      ⟨_, hv, by simp⟩
  | hAnd s hs p q dp dq hpq hdp hdq ihp ihq =>
    obtain ⟨u₁, hu₁, d₁⟩ := ihp
    obtain ⟨u₂, hu₂, d₂⟩ := ihq
    rw [hdp.1, negImage_insert] at d₁
    rw [hdq.1, negImage_insert] at d₂
    have hu : ∀ x ∈ u₁ ∪ u₂, IsSentenceᵢ ℒₒᵣ x ∧ HeytingArithmetic.IsAxiom x :=
      fun x hx ↦ (mem_cup_iff.mp hx).elim (hu₁ x) (hu₂ x)
    have hf : IsSemiformula ℒₒᵣ 0 p ∧ IsSemiformula ℒₒᵣ 0 q :=
      IsSemiformula.and.mp (hs _ hpq)
    use u₁ ∪ u₂, hu
    rw [fstIdx_andIntro]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu
    have hC : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := hf.1.neg.doubleNegationᵢ
    have hD : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) := hf.2.neg.doubleNegationᵢ
    apply Derivableᵢ.negLeft
      (p := (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥) ^⋏
        (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q) ^🡒 ^⊥))
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨_, hpq, by
        rw [neg_and hf.1.isUFormula hf.2.isUFormula,
          doubleNegationᵢ_or hf.1.neg.isUFormula hf.2.neg.isUFormula]⟩
    apply Derivableᵢ.andRight
    · apply Derivableᵢ.impRight
      apply Derivableᵢ.weakening (by simp [hC, hΓ]) _ d₁
      intro x hx
      simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
      tauto
    · apply Derivableᵢ.impRight
      apply Derivableᵢ.weakening (by simp [hD, hΓ]) _ d₂
      intro x hx
      simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
      tauto
  | hOr s hs p q d hpq hd ih =>
    obtain ⟨u, hu, d₁⟩ := ih
    rw [hd.1, negImage_insert, negImage_insert] at d₁
    have hf : IsSemiformula ℒₒᵣ 0 p ∧ IsSemiformula ℒₒᵣ 0 q :=
      IsSemiformula.or.mp (hs _ hpq)
    use u, hu
    rw [fstIdx_orIntro]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu
    have hC : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := hf.1.neg.doubleNegationᵢ
    have hD : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q)) := hf.2.neg.doubleNegationᵢ
    apply Derivableᵢ.andLeft (p := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p))
      (q := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ q))
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨_, hpq, by
        rw [neg_or hf.1.isUFormula hf.2.isUFormula,
          doubleNegationᵢ_and hf.1.neg.isUFormula hf.2.neg.isUFormula]⟩
    apply Derivableᵢ.weakening (by simp [hC, hD, hΓ]) _ d₁
    intro x hx
    simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
    tauto
  | hAll s hs p d hp hd ih =>
    obtain ⟨u, hu, d₁⟩ := ih
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    rw [hd.1, negImage_insert, negImage_setShift hs] at d₁
    use u, hu
    rw [fstIdx_allIntro]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu
    have hC : IsSemiformulaᵢ ℒₒᵣ 1 (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) :=
      hf.neg.doubleNegationᵢ
    have eC : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (free ℒₒᵣ p)) =
        freeᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := by
      rw [freeᵢ_doubleNegationᵢ hf.neg, free_neg hf]
    have eu : setShiftᵢ ℒₒᵣ (u ∪ negImage s) = u ∪ setShiftᵢ ℒₒᵣ (negImage s) := by
      rw [setShiftᵢ_union, setShiftᵢ_eq_self fun x hx ↦ (hu x hx).1.shift_eq]
    apply Derivableᵢ.negLeft
      (p := ^∀ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥))
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨_, hp, by
        rw [neg_all hf.isUFormula, doubleNegationᵢ_exs hf.neg.isUFormula]⟩
    apply Derivableᵢ.allRight (by simp [hC])
    rw [freeᵢ_imp hC.isUFormulaᵢ (by simp), freeᵢ_falsum, eu]
    apply Derivableᵢ.impRight
    rw [eC] at d₁
    have hfC : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p))) := hC.free
    have hΓ' : IsFormulaSetᵢ ℒₒᵣ (u ∪ setShiftᵢ ℒₒᵣ (negImage s)) := by
      rw [← eu, IsFormulaSetᵢ.setShiftᵢ_iff]
      exact hΓ
    apply Derivableᵢ.weakening (by simp [hfC, hΓ']) _ d₁
    intro x hx
    simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
    tauto
  | hExs s hs p t d hp ht hd ih =>
    obtain ⟨u, hu, d₁⟩ := ih
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    rw [hd.1, negImage_insert] at d₁
    use u, hu
    rw [fstIdx_exsIntro]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu
    have htv : IsSemitermVec ℒₒᵣ 1 0 (?[t] : V) := by simp [ht]
    have eC : doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (substs1 ℒₒᵣ t p)) =
        substs1ᵢ ℒₒᵣ t (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := by
      rw [substs1ᵢ_doubleNegationᵢ ht hf.neg, substs1, substs1, substs_neg hf htv]
    apply Derivableᵢ.allLeft (p := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) (u := t) _ ht
    · rw [← eC]
      have hC : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ (substs1 ℒₒᵣ t p))) :=
        (IsSemiformula.substs1 ht hf).neg.doubleNegationᵢ
      apply Derivableᵢ.weakening (by simp [hC, hΓ]) _ d₁
      intro x hx
      simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
      tauto
    · exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨_, hp, by
        rw [neg_ex hf.isUFormula, doubleNegationᵢ_all hf.neg.isUFormula]⟩
  | hWk s hs d h _ ih =>
    obtain ⟨u, hu, d₁⟩ := ih
    use u, hu
    rw [fstIdx_wkRule]
    apply Derivableᵢ.weakening (isFormulaSetᵢ_union_negImage hs hu) _ d₁
    intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact mem_cup_iff.mpr <| .inl hx
    · obtain ⟨q, hq, rfl⟩ := mem_negImage_iff.mp hx
      exact mem_cup_iff.mpr <| .inr <| mem_negImage_iff.mpr ⟨q, h hq, rfl⟩
  | hShift s hs d h hd ih =>
    obtain ⟨u, hu, d₁⟩ := ih
    have hs' : IsFormulaSet ℒₒᵣ (fstIdx d) := Derivation.isFormulaSet hd
    use u, hu
    rw [fstIdx_shiftRule, h, negImage_setShift hs']
    have eu : setShiftᵢ ℒₒᵣ (u ∪ negImage (fstIdx d)) =
        u ∪ setShiftᵢ ℒₒᵣ (negImage (fstIdx d)) := by
      rw [setShiftᵢ_union, setShiftᵢ_eq_self fun x hx ↦ (hu x hx).1.shift_eq]
    simpa [eu] using d₁.shift
  | hCut s hs p d₁ d₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁, e₁⟩ := ih₁
    obtain ⟨u₂, hu₂, e₂⟩ := ih₂
    have hp : IsFormula ℒₒᵣ p :=
      (show IsFormulaSet ℒₒᵣ (insert p s) from h₁.isFormulaSet) p (by simp)
    rw [h₁.1, negImage_insert] at e₁
    rw [h₂.1, negImage_insert, IsUFormula.neg_neg hp.isUFormula] at e₂
    have hu : ∀ x ∈ u₁ ∪ u₂, IsSentenceᵢ ℒₒᵣ x ∧ HeytingArithmetic.IsAxiom x :=
      fun x hx ↦ (mem_cup_iff.mp hx).elim (hu₁ x) (hu₂ x)
    use u₁ ∪ u₂, hu
    rw [fstIdx_cutRule]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu
    have hA : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ p) := hp.doubleNegationᵢ
    have hC : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := hp.neg.doubleNegationᵢ
    apply Derivableᵢ.cut (p := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p))
    · apply Derivableᵢ.cut (p := doubleNegationᵢ ℒₒᵣ p ^🡒 ^⊥)
      · apply Derivableᵢ.impRight
        apply Derivableᵢ.weakening (by simp [hA, hΓ]) _ e₂
        intro x hx
        simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
        tauto
      · exact (opposite_doubleNegationᵢ hp).left_of_mem (by simp [hA, hΓ]) (by simp)
    · apply Derivableᵢ.weakening (by simp [hC, hΓ]) _ e₁
      intro x hx
      simp only [mem_cup_iff, mem_bitInsert_iff] at hx ⊢
      tauto
  | hRoot s hs p w hps hσ hw =>
    have hp := hs p hps
    obtain ⟨u, hu, e⟩ := fefermanProvableᵢ_of_mem_axiomClass
      (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩) hσ
    have hu' : ∀ x ∈ u, IsSentenceᵢ ℒₒᵣ x ∧ HeytingArithmetic.IsAxiom x := fun x hx ↦
      ⟨(hu x hx).1, HeytingArithmetic.models_isAxiom_iff.mp (hu x hx).2⟩
    use u, hu'
    rw [fstIdx_axm]
    have hΓ := isFormulaSetᵢ_union_negImage hs hu'
    have hA : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ p) := hp.doubleNegationᵢ
    apply Derivableᵢ.cut (p := doubleNegationᵢ ℒₒᵣ p)
    · exact .weakening hΓ (fun x hx ↦ mem_cup_iff.mpr <| .inl hx) e
    · apply (opposite_doubleNegationᵢ hp).contra_of_mem (by simp [hA, hΓ]) (by simp)
      exact mem_bitInsert_iff.mpr <| .inr <| mem_cup_iff.mpr <| .inr <|
        mem_negImage_iff.mpr ⟨p, hps, rfl⟩

/-- The Gödel–Gentzen translation of a theorem of `𝗣𝗔`, inside a model of `𝗜𝚺₁`, is a theorem of
`𝗛𝗔`.

- [Iem01A] -/
theorem fefermanProvableᵢ_doubleNegationᵢ_of_provable_peano {p : V} (h : Provable 𝗣𝗔 p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (doubleNegationᵢ ℒₒᵣ p) := by
  obtain ⟨d, hd⟩ := h
  have hp : IsFormula ℒₒᵣ p :=
    (DerivationOf.isFormulaSet hd) p (by simp)
  obtain ⟨u, hu, e⟩ := refutable_of_derivation hd.2
  rw [hd.1] at e
  have hu' : IsFormulaSetᵢ ℒₒᵣ u := fun x hx ↦ (hu x hx).1.isFormulaᵢ
  have hA : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ p) := hp.doubleNegationᵢ
  have hC : IsFormulaᵢ ℒₒᵣ (doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)) := hp.neg.doubleNegationᵢ
  use u, fun x hx ↦
    ⟨(hu x hx).1, HeytingArithmetic.models_isAxiom_iff.mpr (hu x hx).2⟩
  apply Derivableᵢ.cut (p := doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p) ^🡒 ^⊥)
  · apply Derivableᵢ.impRight
    apply Derivableᵢ.weakening (by simp [hC, hu']) _ e
    intro x hx
    have en : negImage (V := V) {p} = {doubleNegationᵢ ℒₒᵣ (neg ℒₒᵣ p)} :=
      mem_ext fun y ↦ by simp [mem_negImage_iff]
    rw [en] at hx
    simp only [mem_cup_iff, mem_singleton_iff, mem_bitInsert_iff] at hx ⊢
    tauto
  · exact (opposite_doubleNegationᵢ hp).right_of_mem (by simp [hC, hu']) (by simp)

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open Bootstrapping ProvabilityAbstraction

private lemma provable_provabilityPred_imp (σ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ provabilityPred 𝗣𝗔 σ 🡒 fefermanProvabilityPredᵢ isAxiom.val σᴺ :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simpa [Sentence.quote_doubleNegation] using
      fun h ↦ fefermanProvableᵢ_doubleNegationᵢ_of_provable_peano (V := V) (p := ⌜σ⌝) h

/-- `𝗛𝗔` proves that a sentence provable in `𝗣𝗔` has its Gödel–Gentzen translation provable in
`𝗛𝗔`.

- [Iem01A]
- [Fri78] -/
theorem provable_standardProvability_doubleNegation (σ : ArithmeticSentence) :
    𝗛𝗔 ⊢ (𝗣𝗔.standardProvability σ)ⁱ 🡒 𝗛𝗔.standardProvability σᴺ := by
  have h : 𝗣𝗔 ⊢ provabilityPred 𝗣𝗔 σ 🡒 fefermanProvabilityPredᵢ isAxiom.val σᴺ :=
    Entailment.weakening inferInstance (provable_provabilityPred_imp σ)
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  exact provable_imp_of_peano (k := 0)
    (hierarchy_fefermanProvabilityPredᵢ 𝗛𝗔 σᴺ) h

/-- `𝗛𝗔` proves that the consistency of `𝗛𝗔` implies that of `𝗣𝗔`. -/
theorem provable_consistent_imp_consistent_peano_heyting :
    𝗛𝗔 ⊢ ∼𝗛𝗔.standardProvability ⊥ 🡒 ∼(𝗣𝗔.standardProvability ⊥)ⁱ := by
  have h := provable_standardProvability_doubleNegation ⊥
  simp only [Semiformula.doubleNegation_falsum] at h
  exact Entailment.contra h

/-- `𝗜𝚺₁` proves that the consistency of `𝗛𝗔` implies that of `𝗣𝗔`. -/
theorem provable_consistent_imp_consistent_peano :
    𝗜𝚺₁ ⊢ ∼fefermanProvabilityPredᵢ isAxiom.val ⊥ 🡒 𝗣𝗔.standardProvability.con := by
  have h := provable_provabilityPred_imp ⊥
  simp only [Semiformula.doubleNegation_falsum] at h
  exact complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have := models_of_provable (M := V) inferInstance h
    simp only [Semantics.Imp.models_imply, Semantics.Not.models_not, models_iff,
      Semiformula.eval_substs, Matrix.comp_vecCons'', Sentenceᵢ.val_quote,
      Sentenceᵢ.quote_falsum, Matrix.comp₀, models_fefermanProvableᵢ_iff, Provability.con,
      standardProvability_def] at this ⊢
    exact mt this

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
