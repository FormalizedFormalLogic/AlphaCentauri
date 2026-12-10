module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Model
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness

/-! # Models of arithmetic agreeing up to an element

Models of $\mathsf{PA}^-$ agreeing up to an element decide $\Delta_0$ formulas alike on small
arguments.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula

variable {M N : Type*} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

variable (M N) in
/-- Models $M$ and $N$ of $\mathsf{PA}^-$ agree up to $e \in M$ and $e' \in N$: an order
isomorphism of $[0, e]$ onto $[0, e']$ preserves the graphs of addition and multiplication.
- [FRW13, Definition 3.9] -/
structure AgreeUpTo (e : M) (e' : N) where
  toOrderIso : Set.Iic e ≃o Set.Iic e'
  add_iff (a b c : Set.Iic e) : (a : M) + b = c ↔ (toOrderIso a : N) + toOrderIso b = toOrderIso c
  mul_iff (a b c : Set.Iic e) : (a : M) * b = c ↔ (toOrderIso a : N) * toOrderIso b = toOrderIso c

namespace AgreeUpTo

variable {e a b c : M} {e' : N} (h : AgreeUpTo M N e e')

private noncomputable def map (x : M) : N := if hx : x ≤ e then h.toOrderIso ⟨x, hx⟩ else 0

private lemma map_of_le (ha : a ≤ e) : h.map a = h.toOrderIso ⟨a, ha⟩ := by simp [map, ha]

private lemma map_le (ha : a ≤ e) : h.map a ≤ e' := by
  rw [h.map_of_le ha]
  exact (h.toOrderIso _).prop

private lemma map_lt_map_iff (ha : a ≤ e) (hb : b ≤ e) : h.map a < h.map b ↔ a < b := by
  rw [h.map_of_le ha, h.map_of_le hb, Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

private lemma map_inj (ha : a ≤ e) (hb : b ≤ e) : h.map a = h.map b ↔ a = b := by
  rw [h.map_of_le ha, h.map_of_le hb, Subtype.coe_inj, EquivLike.apply_eq_iff_eq, Subtype.mk.injEq]

private lemma exists_map_eq {y' : N} (hy : y' ≤ e') : ∃ y ≤ e, h.map y = y' := by
  use h.toOrderIso.symm ⟨y', hy⟩
  and_intros
  · exact (h.toOrderIso.symm ⟨y', hy⟩).prop
  · simp [h.map_of_le (h.toOrderIso.symm ⟨y', hy⟩).prop]

private lemma map_add (hc : a + b ≤ e) : h.map (a + b) = h.map a + h.map b := by
  have ha : a ≤ e := le_self_add.trans hc
  have hb : b ≤ e := le_add_self.trans hc
  rw [h.map_of_le ha, h.map_of_le hb, h.map_of_le hc]
  exact ((h.add_iff ⟨a, ha⟩ ⟨b, hb⟩ ⟨a + b, hc⟩).mp rfl).symm

private lemma map_mul (ha : a ≤ e) (hb : b ≤ e) (hc : a * b ≤ e) :
    h.map (a * b) = h.map a * h.map b := by
  rw [h.map_of_le ha, h.map_of_le hb, h.map_of_le hc]
  exact ((h.mul_iff ⟨a, ha⟩ ⟨b, hb⟩ ⟨a * b, hc⟩).mp rfl).symm

private lemma map_zero : h.map 0 = 0 := by
  have h₀ := h.map_add (a := 0) (b := 0) (by simp)
  rw [add_zero] at h₀
  exact add_eq_left.mp h₀.symm

private lemma map_one (he : 1 ≤ e) : h.map 1 = 1 := by
  have h₁ : h.map 1 * h.map 1 = h.map 1 * 1 := by
    rw [mul_one, ← h.map_mul he he (by rwa [mul_one]), mul_one]
  have hpos : 0 < h.map 1 := by
    simpa [h.map_zero] using (h.map_lt_map_iff zero_le he).mpr zero_lt_one
  exact mul_left_cancel₀ hpos.ne' h₁

omit [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] in
private lemma pow_le_of_le {k l : ℕ} (hkl : k ≤ l) (he : (b + 2) ^ l ≤ e) : (b + 2) ^ k ≤ e :=
  (pow_le_pow_right₀ (one_le_two.trans le_add_self) hkl).trans he

private lemma exists_map_val {ξ n} (t : Semiterm ℒₒᵣ ξ n) :
    ∃ k : ℕ, ∀ (b : M) (v : Fin n → M) (ε : ξ → M), (∀ i, v i ≤ b) → (∀ x, ε x ≤ b) →
      (b + 2) ^ k ≤ e →
        t.val v ε ≤ (b + 2) ^ k ∧ h.map (t.val v ε) = t.val (h.map ∘ v) (h.map ∘ ε) := by
  induction t with
  | bvar x =>
    use 1
    intro b v ε hv _ he
    simpa using (hv x).trans le_self_add
  | fvar x =>
    use 1
    intro b v ε _ hε he
    simpa using (hε x).trans le_self_add
  | func f w ih =>
    choose k hk using ih
    obtain ⟨l, hl⟩ := Semiterm.exists_val_le_pow (M := M) (Semiterm.func f w)
    use max l (Finset.univ.sup k)
    intro b v ε hv hε he
    have hw : ∀ i, (w i).val v ε ≤ e ∧
        h.map ((w i).val v ε) = (w i).val (h.map ∘ v) (h.map ∘ ε) := by
      intro i
      have he' := pow_le_of_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) he
      obtain ⟨hi, hmap⟩ := hk i b v ε hv hε he'
      exact ⟨hi.trans he', hmap⟩
    have ht : (Semiterm.func f w).val v ε ≤ (b + 2) ^ max l (Finset.univ.sup k) :=
      (hl b v ε hv hε).trans (pow_le_pow_right₀ (one_le_two.trans le_add_self) (le_max_left _ _))
    constructor
    · exact ht
    replace ht := ht.trans he
    cases f with
    | zero => exact h.map_zero
    | one => exact h.map_one ht
    | add =>
      change h.map ((w 0).val v ε + (w 1).val v ε) =
        (w 0).val (h.map ∘ v) (h.map ∘ ε) + (w 1).val (h.map ∘ v) (h.map ∘ ε)
      rw [h.map_add ht, (hw 0).2, (hw 1).2]
    | mul =>
      change h.map ((w 0).val v ε * (w 1).val v ε) =
        (w 0).val (h.map ∘ v) (h.map ∘ ε) * (w 1).val (h.map ∘ v) (h.map ∘ ε)
      rw [h.map_mul (hw 0).1 (hw 1).1 ht, (hw 0).2, (hw 1).2]

private lemma forall_lt_map_iff (hc : c ≤ e) {P : N → Prop} :
    (∀ y' < h.map c, P y') ↔ ∀ y < c, P (h.map y) := by
  constructor
  · intro H y hy
    exact H _ ((h.map_lt_map_iff (hy.le.trans hc) hc).mpr hy)
  · intro H y' hy'
    obtain ⟨y, hye, rfl⟩ := h.exists_map_eq (hy'.le.trans (h.map_le hc))
    exact H y ((h.map_lt_map_iff hye hc).mp hy')

private lemma exists_lt_map_iff (hc : c ≤ e) {P : N → Prop} :
    (∃ y' < h.map c, P y') ↔ ∃ y < c, P (h.map y) := by
  constructor
  · rintro ⟨y', hy', hP⟩
    obtain ⟨y, hye, rfl⟩ := h.exists_map_eq (hy'.le.trans (h.map_le hc))
    use y
    and_intros
    · exact (h.map_lt_map_iff hye hc).mp hy'
    · exact hP
  · rintro ⟨y, hy, hP⟩
    use h.map y
    and_intros
    · exact (h.map_lt_map_iff (hy.le.trans hc) hc).mpr hy
    · exact hP

private lemma rel_iff {k} (r : (ℒₒᵣ).Rel k) (u : Fin k → M) (hu : ∀ i, u i ≤ e) :
    Tarski.Structure.rel r u ↔ Tarski.Structure.rel r (h.map ∘ u) := by
  cases r with
  | eq => exact (h.map_inj (hu 0) (hu 1)).symm
  | lt => exact (h.map_lt_map_iff (hu 0) (hu 1)).symm

private lemma exists_eval_iff {ξ n} {φ : Semiformula ℒₒᵣ ξ n} (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∃ k : ℕ, ∀ (b : M) (v : Fin n → M) (ε : ξ → M), (∀ i, v i ≤ b) → (∀ x, ε x ≤ b) →
      (b + 2) ^ k ≤ e → (φ.Eval v ε ↔ φ.Eval (h.map ∘ v) (h.map ∘ ε)) := by
  induction hφ with
  | verum | falsum =>
    use 0
    simp
  | rel r w | nrel r w =>
    choose k hk using fun i ↦ h.exists_map_val (w i)
    use Finset.univ.sup k
    intro b v ε hv hε he
    have hw : ∀ i, (w i).val v ε ≤ e ∧
        h.map ((w i).val v ε) = (w i).val (h.map ∘ v) (h.map ∘ ε) := by
      intro i
      have he' := pow_le_of_le (Finset.le_sup (Finset.mem_univ i)) he
      obtain ⟨hi, hmap⟩ := hk i b v ε hv hε he'
      exact ⟨hi.trans he', hmap⟩
    have hcomp : Semiterm.val (h.map ∘ v) (h.map ∘ ε) ∘ w = h.map ∘ (Semiterm.val v ε ∘ w) :=
      funext fun i ↦ (hw i).2.symm
    simp only [eval_rel, eval_nrel, hcomp, ← h.rel_iff r (Semiterm.val v ε ∘ w) fun i ↦ (hw i).1]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ =>
    obtain ⟨k₁, hk₁⟩ := ihφ
    obtain ⟨k₂, hk₂⟩ := ihψ
    use max k₁ k₂
    intro b v ε hv hε he
    simp [hk₁ b v ε hv hε (pow_le_of_le (le_max_left _ _) he),
      hk₂ b v ε hv hε (pow_le_of_le (le_max_right _ _) he)]
  | @ball n R φ t hR ht _ ih | @bexs n R φ t hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨l, hl⟩ := h.exists_map_val t
    obtain ⟨k, hk⟩ := ih
    use (l + 1) * k + l
    intro b v ε hv hε he
    obtain ⟨hc, hmap⟩ := hl b v ε hv hε (pow_le_of_le (Nat.le_add_left l _) he)
    have hce := hc.trans (pow_le_of_le (Nat.le_add_left l _) he)
    have H : ∀ y < t.val v ε,
        (φ.Eval (y :> v) ε ↔ φ.Eval (h.map y :> h.map ∘ v) (h.map ∘ ε)) := by
      intro y hy
      have hB : 1 ≤ (b + 2) ^ l := one_le_pow₀ (one_le_two.trans le_add_self)
      have hy₂ : max b y + 2 ≤ (b + 2) ^ (l + 1) := by
        rw [← max_add_add_right, pow_succ]
        apply max_le
        · exact le_mul_of_one_le_left zero_le hB
        · calc
            y + 2 = (y + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
            _ ≤ (b + 2) ^ l + (b + 2) ^ l := add_le_add (lt_iff_succ_le.mp (hy.trans_le hc)) hB
            _ = (b + 2) ^ l * 2 := (mul_two _).symm
            _ ≤ (b + 2) ^ l * (b + 2) := mul_le_mul_of_nonneg_left le_add_self zero_le
      have := hk (max b y) (y :> v) ε (fun i ↦ by cases i using Fin.cases <;> simp [hv])
        (fun x ↦ (hε x).trans (le_max_left _ _))
        ((pow_le_pow_left₀ zero_le hy₂ k).trans
          (by rw [← pow_mul]; exact pow_le_of_le (Nat.le_add_right _ _) he))
      rwa [Matrix.comp_vecCons''] at this
    simp only [eval_ball, eval_bexs, eval_operator, Matrix.comp₂, Semiterm.val_bvar,
      Matrix.cons_val_zero, Semiterm.val_bShift, Tarski.Structure.lt_iff_lt, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, LogicalConnective.Prop.and_eq, ← hmap, h.forall_lt_map_iff hce,
      h.exists_lt_map_iff hce]
    first
    | exact forall₂_congr H
    | exact exists_congr fun y ↦ and_congr_right (H y)

/-- If $M$ and $N$ agree up to $e$ and $e'$ via $f$, then for each $\Delta_0$ formula
$\theta(\vec{x})$ there is a standard $m$ such that $M \models \theta(\vec{d})$ iff
$N \models \theta(f(\vec{d}))$ whenever $(d_i + 2)^m \le e$ for all $i$.
- [FRW13, Definition 3.9]
- [DP82, Proposition 1] -/
theorem evalb_iff {k : ℕ} (θ : 𝚺ᴬ₀.Semisentence k) :
    ∃ m : ℕ, ∀ d : Fin k → Set.Iic e, (∀ i, ((d i : M) + 2) ^ m ≤ e) →
      (θ.val.Evalb (fun i ↦ (d i : M)) ↔ θ.val.Evalb (fun i ↦ (h.toOrderIso (d i) : N))) := by
  obtain ⟨m, hm⟩ := h.exists_eval_iff (Bounding.Hierarchy.zero_iff_bounded.mp θ.sigma_prop)
  use m
  intro d hd
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [Subsingleton.elim (fun i ↦ (d i : M)) (Nat.cast ∘ ![]),
      Subsingleton.elim (fun i ↦ (h.toOrderIso (d i) : N)) (Nat.cast ∘ ![]),
      ← sigmaZero_absolute M θ ![], ← sigmaZero_absolute N θ ![]]
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ (d i : M)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hcomp : h.map ∘ (fun i ↦ (d i : M)) = fun i ↦ (h.toOrderIso (d i) : N) :=
    funext fun i ↦ h.map_of_le (d i).prop
  simpa [Semiformula.Evalb, hcomp, Empty.eq_elim] using
    hm (d j) (fun i ↦ d i) Empty.elim (fun i ↦ hj i (Finset.mem_univ i)) (fun x ↦ x.elim) (hd j)

end AgreeUpTo

end FFL.FirstOrder.Arithmetic
