module

public import AlphaCentauri.ToMathlib.Computability.Halting
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Computability.TuringDegree

/-!
# Sets recursive in another set
-/

@[expose] public section

open Encodable

lemma ComputablePred.computable_indicator {A : Set ℕ} (hA : ComputablePred (· ∈ A)) :
    Computable (A.indicator 1 : ℕ → ℕ) := by
  classical
  obtain ⟨_, hA⟩ := hA
  apply (Computable.cond hA (.const 1) (.const 0)).of_eq
  intro n
  by_cases hn : n ∈ A <;> simp [hn]

namespace Nat.RecursiveIn

variable {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}

/-! ## Total functions recursive in a set of oracles -/

lemma of_computable (hf : Computable f) : Nat.RecursiveIn O f := (Partrec.nat_iff.mp hf).recursiveIn

lemma comp_total (hf : Nat.RecursiveIn O f) (hg : Nat.RecursiveIn O g) :
    Nat.RecursiveIn O ((f ∘ g : ℕ → ℕ) : ℕ →. ℕ) :=
  (hf.comp hg).of_eq fun n ↦ Part.bind_some (g n) (f : ℕ →. ℕ)

lemma computable_comp₂ {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) (hf : Nat.RecursiveIn O f)
    (hg : Nat.RecursiveIn O g) : Nat.RecursiveIn O ((fun n ↦ F (f n) (g n) : ℕ → ℕ) : ℕ →. ℕ) := by
  have h : Computable fun n : ℕ ↦ F n.unpair.1 n.unpair.2 :=
    hF.comp (.comp .fst .unpair) (.comp .snd .unpair)
  have h₁ : Nat.RecursiveIn O ((fun n ↦ Nat.pair (f n) (g n) : ℕ → ℕ) : ℕ →. ℕ) :=
    (hf.pair hg).of_eq <| by simp [Seq.seq]
  exact ((of_computable h).comp_total h₁).of_eq <| by simp

lemma prec_total (hf : Nat.RecursiveIn O f) (hg : Nat.RecursiveIn O g) :
    Nat.RecursiveIn O ((fun p ↦ p.unpair.2.rec (f p.unpair.1)
      fun y i ↦ g (Nat.pair p.unpair.1 (Nat.pair y i)) : ℕ → ℕ) : ℕ →. ℕ) := by
  apply (hf.prec hg).of_eq
  intro p
  simp only [PFun.coe_val]
  induction p.unpair.2 with
  | zero => rfl
  | succ n ih =>
    simp only [ih]
    exact Part.bind_some _ _

lemma rfind_total (hf : Nat.RecursiveIn O f) (h : ∀ n, ∃ k, f (Nat.pair n k) = 0) :
    Nat.RecursiveIn O ((fun n ↦ Nat.find (h n) : ℕ → ℕ) : ℕ →. ℕ) := by
  apply hf.rfind.of_eq_tot
  intro n
  apply Nat.mem_rfind.mpr
  and_intros
  · simpa using Nat.find_spec (h n)
  · intro m hm
    simpa using Nat.find_min (h n) hm

/-- Whether all members of a computable finite list are in `A` is decided recursively in `A`. -/
lemma forall_mem_list {A : Set ℕ} (hA : Nat.RecursiveIn O (A.indicator 1 : ℕ → ℕ))
    {l : ℕ → List ℕ} (hl : Computable l) :
    Nat.RecursiveIn O ({n | ∀ a ∈ l n, a ∈ A}.indicator 1 : ℕ → ℕ) := by
  classical
  have h₁ : Computable fun z : ℕ ↦ (l z.unpair.1).getD z.unpair.2.unpair.1 0 :=
    (Primrec.list_getD 0).to_comp.comp (hl.comp <| .comp .fst .unpair) <|
      .comp .fst <| .comp .unpair <| .comp .snd .unpair
  have h₂ : Computable fun z : ℕ ↦ z.unpair.2.unpair.2 :=
    .comp .snd <| .comp .unpair <| .comp .snd .unpair
  have h₃ : Computable fun n ↦ Nat.pair n (l n).length :=
    Primrec₂.natPair.to_comp.comp .id (Computable.list_length.comp hl)
  apply (((of_computable (Computable.const 1)).prec_total <|
    computable_comp₂ Primrec.nat_mul.to_comp (of_computable h₂) <|
      hA.comp_total (of_computable h₁)).comp_total (of_computable h₃)).of_eq
  intro n
  simp only [PFun.coe_val, Function.comp_apply, Nat.unpair_pair]
  congr 1
  suffices ∀ k ≤ (l n).length,
      (k.rec 1 fun y i ↦ i * A.indicator 1 ((l n).getD y 0) : ℕ) =
        if ∀ a ∈ (l n).take k, a ∈ A then 1 else 0 by
    simpa [Set.indicator_apply] using this _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < (l n).length := hk
    simp only [ih hk'.le]
    have h₄ : (∀ a ∈ (l n).take (k + 1), a ∈ A) ↔ (∀ a ∈ (l n).take k, a ∈ A) ∧ (l n)[k] ∈ A := by
      rw [List.take_succ_eq_append_getElem hk', List.forall_mem_append, List.forall_mem_singleton]
    by_cases h₅ : (l n)[k] ∈ A <;> simp [h₄, h₅, hk']

end Nat.RecursiveIn

/-! ## Sets recursive in another set -/

namespace TuringReducible

variable {A B : Set ℕ}

variable (A) in
lemma indicator_compl :
    TuringReducible (Aᶜ.indicator 1 : ℕ → ℕ) (A.indicator 1 : ℕ → ℕ) := by
  apply RecursiveIn.iff_nat.mpr
  apply ((Nat.RecursiveIn.of_computable (Primrec.nat_sub.comp (.const 1) .id).to_comp).comp_total
    (.oracle _ rfl)).of_eq
  intro n
  simp only [PFun.coe_val, Function.comp_apply]
  congr 1
  by_cases hn : n ∈ A <;> simp [hn]

/-- The image of `A` under a computable injection that does not decrease any number is recursive
in `A`. -/
lemma indicator_image {F : ℕ → ℕ} (hF : Computable F) (hF' : F.Injective)
    (hle : ∀ n, n ≤ F n) :
    TuringReducible ((F '' A).indicator 1 : ℕ → ℕ) (A.indicator 1 : ℕ → ℕ) := by
  classical
  let G (m : ℕ) : ℕ := (m + 1).rec 0 fun i a ↦ if F i = m then i else a
  have hG : Computable G := by
    have h : Computable fun x : ℕ × ℕ × ℕ ↦ if F x.2.1 = x.1 then x.2.1 else x.2.2 :=
      (Computable.cond (Primrec.eq.decide.to_comp.comp (hF.comp <| .comp .fst .snd) .fst)
        (.comp .fst .snd) (.comp .snd .snd)).of_eq fun _ ↦ by simp
    exact Computable.nat_rec .succ (.const 0) h.to₂
  have h₁ (n : ℕ) : G (F n) = n := by
    suffices ∀ k, n < k → (k.rec 0 fun i a ↦ if F i = F n then i else a : ℕ) = n from
      this _ (Nat.lt_succ_of_le (hle n))
    intro k hk
    induction k with
    | zero => simp at hk
    | succ k ih => grind [hF'.eq_iff]
  have h₂ : Computable fun x : ℕ × ℕ ↦ if F (G x.1) = x.1 then x.2 else 0 :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp (hF.comp <| hG.comp .fst) .fst)
      .snd (.const 0)).of_eq fun _ ↦ by simp
  apply RecursiveIn.iff_nat.mpr
  apply (Nat.RecursiveIn.computable_comp₂ h₂.to₂ (.of_computable .id) <|
    (Nat.RecursiveIn.oracle _ rfl).comp_total (.of_computable hG)).of_eq
  intro m
  simp only [PFun.coe_val, id, Function.comp_apply]
  congr 1
  by_cases hm : F (G m) = m
  · rw [ite_eq_left hm]
    nth_rw 2 [← hm]
    simp [Set.indicator_apply, hF'.mem_set_image]
  · have : m ∉ F '' A := by
      rintro ⟨n, -, rfl⟩
      exact hm (by rw [h₁])
    simp [hm, this]

/-- A set `B` is recursive in `A` if both membership and non-membership in `B` are witnessed, by
recursively enumerable relations, by finitely many members of `A`. -/
theorem indicator_of_rePred {p q : List ℕ × ℕ → Prop} (hp : REPred p) (hq : REPred q)
    (hpB : ∀ n, n ∈ B ↔ ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ p (l, n))
    (hqB : ∀ n, n ∉ B ↔ ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ q (l, n)) :
    TuringReducible (B.indicator 1 : ℕ → ℕ) (A.indicator 1 : ℕ → ℕ) := by
  classical
  obtain ⟨P, hP, -, hpP⟩ := hp.exists_primrecRel
  obtain ⟨Q, hQ, -, hqQ⟩ := hq.exists_primrecRel
  let w (m : ℕ) : (List ℕ × ℕ) × ℕ := Denumerable.ofNat _ m.unpair.2
  have hw : Primrec w := (Primrec.ofNat _).comp <| .comp .snd .unpair
  let C : Set ℕ := {m | ((w m).2 = 0 ∧ P ((w m).1.1, m.unpair.1) (w m).1.2) ∨
    ((w m).2 ≠ 0 ∧ Q ((w m).1.1, m.unpair.1) (w m).1.2)}
  have hC : ComputablePred (· ∈ C) := by
    have h₁ : Primrec fun m : ℕ ↦ ((w m).1.1, m.unpair.1) :=
      .pair (.comp .fst <| .comp .fst hw) (.comp .fst .unpair)
    have h₂ : Primrec fun m : ℕ ↦ (w m).1.2 := .comp .snd <| .comp .fst hw
    have h₃ : PrimrecPred fun m : ℕ ↦ (w m).2 = 0 := Primrec.eq.comp (.comp .snd hw) (.const 0)
    exact ((h₃.and <| hP.comp h₁ h₂).or (h₃.not.and <| hQ.comp h₁ h₂)).computablePred
  have hl : Computable fun m ↦ (w m).1.1 := (Primrec.fst.comp <| .comp .fst hw).to_comp
  let D : Set ℕ := {m | ∀ a ∈ (w m).1.1, a ∈ A}
  let f (m : ℕ) : ℕ := 1 - D.indicator 1 m * C.indicator 1 m
  have hf : Nat.RecursiveIn {((A.indicator 1 : ℕ → ℕ) : ℕ →. ℕ)} (f : ℕ →. ℕ) :=
    .computable_comp₂ (F := fun x y ↦ 1 - x * y)
      (Primrec.nat_sub.comp (.const 1) (Primrec.nat_mul.comp .fst .snd)).to_comp.to₂
      (.forall_mem_list (.oracle _ rfl) hl) (.of_computable hC.computable_indicator)
  have hf₀ (m : ℕ) : f m = 0 ↔ m ∈ D ∧ m ∈ C := by
    by_cases h₁ : m ∈ D <;> by_cases h₂ : m ∈ C <;> simp [f, h₁, h₂]
  have hex (n : ℕ) : ∃ k, f (Nat.pair n k) = 0 := by
    obtain ⟨x, hx⟩ : ∃ x : (List ℕ × ℕ) × ℕ, (∀ a ∈ x.1.1, a ∈ A) ∧
        ((x.2 = 0 ∧ P (x.1.1, n) x.1.2) ∨ (x.2 ≠ 0 ∧ Q (x.1.1, n) x.1.2)) := by
      by_cases hn : n ∈ B
      · obtain ⟨l, hl, h⟩ := (hpB n).mp hn
        obtain ⟨k, hk⟩ := (hpP _).mp h
        exact ⟨((l, k), 0), hl, by simp [hk]⟩
      · obtain ⟨l, hl, h⟩ := (hqB n).mp hn
        obtain ⟨k, hk⟩ := (hqQ _).mp h
        exact ⟨((l, k), 1), hl, by simp [hk]⟩
    use encode x
    rw [hf₀]
    simpa only [C, D, w, Set.mem_ofPred, Nat.unpair_pair, Denumerable.ofNat_encode] using hx
  apply RecursiveIn.iff_nat.mpr
  let v (k : ℕ) : ℕ := if (Denumerable.ofNat ((List ℕ × ℕ) × ℕ) k).2 = 0 then 1 else 0
  have hv : Computable v := Primrec.to_comp <|
    .ite (Primrec.eq.comp (.comp .snd <| .ofNat _) (.const 0)) (.const 1) (.const 0)
  apply ((Nat.RecursiveIn.of_computable hv).comp_total (hf.rfind_total hex)).of_eq
  intro n
  simp only [PFun.coe_val, Function.comp_apply]
  congr 1
  obtain ⟨h₁, h₂⟩ := (hf₀ _).mp <| Nat.find_spec (hex n)
  generalize Nat.find (hex n) = k at h₁ h₂
  simp only [w, C, D, Nat.unpair_pair, Set.mem_ofPred] at h₁ h₂
  rcases h₂ with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
  · have : n ∈ B := (hpB n).mpr ⟨_, h₁, (hpP _).mpr ⟨_, h₃⟩⟩
    simp only [v, ite_eq_left h₂, Set.indicator_of_mem this, Pi.one_apply]
  · have : n ∉ B := (hqB n).mpr ⟨_, h₁, (hqQ _).mpr ⟨_, h₃⟩⟩
    simp only [v, ite_eq_right h₂, Set.indicator_of_notMem this]

end TuringReducible
