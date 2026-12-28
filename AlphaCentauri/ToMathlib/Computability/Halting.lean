module

public import Mathlib.Computability.Halting
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Computable and recursively enumerable predicates

Existential projections, stages of an enumeration, partial recursive choice, recursively inseparable
sets, and a decision criterion through an iterated computable function.
-/

@[expose] public section

lemma Primrec.nat_prime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ ↦ p % m ≠ 0 ∨ m = 1 :=
    (Primrec.eq.comp (Primrec.nat_mod.comp .snd .fst) (.const 0)).not.or
      (Primrec.eq.comp .fst (.const 1))
  apply ((Primrec.nat_le.comp (.const 2) .id).and ((PrimrecRel.forall_lt h).comp .id .id)).of_eq
  intro p
  simp [Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]

lemma Primrec.vecCons {α : Type*} [Primcodable α] {n : ℕ} :
    Primrec₂ fun (a : α) (v : Fin n → α) ↦ Matrix.vecCons a v := by
  apply Primrec.fin_curry.mpr
  apply Primrec₂.swap (f := fun i (w : α × (Fin n → α)) ↦ Matrix.vecCons w.1 w.2 i)
  apply Primrec.fin_curry₁.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact Primrec.fst
  | succ j => simpa using Primrec.fin_app.comp (Primrec.snd (α := α) (β := Fin n → α)) (.const j)

lemma Computable₂.iterate {α β : Type*} [Primcodable α] [Primcodable β] {f : β → α → β}
    (hf : Computable₂ f) (z : β) : Computable₂ fun m x ↦ (f · x)^[m] z := by
  apply (Computable.nat_rec Computable.fst (Computable.const z)
    (hf.comp (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst)).to₂).of_eq
  rintro ⟨m, x⟩
  induction m with
  | zero => rfl
  | succ m ih => simp_all [Function.iterate_succ_apply']

/-- No computable set contains `A` and is disjoint from `B`.
- [Kay91, §11.3] -/
def RecursivelyInseparable {α : Type*} [Primcodable α] (A B : Set α) : Prop :=
  ∀ C : Set α, A ⊆ C → Disjoint C B → ¬ComputablePred (· ∈ C)

namespace ComputablePred

open Nat.Partrec Encodable Denumerable

variable {α β : Type*} [Primcodable α] [Primcodable β]

lemma rePred_exists {p : α → β → Prop} (hp : ComputablePred fun x : α × β ↦ p x.1 x.2) :
    REPred fun a ↦ ∃ b, p a b := by
  classical
  have h : Computable₂ fun (a : α) (n : ℕ) ↦
      (decode (α := β) n).elim false fun b ↦ decide (p a b) :=
    (Computable.option_casesOn (Computable.decode.comp .snd) (.const false)
      (hp.decide.comp (.pair (Computable.fst.comp .fst) .snd)).to₂).of_eq <| by
        rintro ⟨a, n⟩
        rcases hb : decode (α := β) n with - | b <;> simp [hb]
  apply (Partrec.rfind (p := fun a n ↦
    Part.some ((decode (α := β) n).elim false fun b ↦ decide (p a b))) h.partrec).dom_re.of_eq
  intro a
  apply Nat.rfind_dom.trans
  constructor
  · rintro ⟨n, hn, -⟩
    rcases hb : decode (α := β) n with - | b
    · simp [hb] at hn
    · use b
      simpa [hb] using hn
  · rintro ⟨b, hb⟩
    use encode b
    simpa using hb

/-- There are disjoint recursively enumerable sets of natural numbers such that no computable set
contains the first and is disjoint from the second.
- [Kay91, §11.3] -/
lemma exists_recursivelyInseparable : ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
    Disjoint A B ∧ RecursivelyInseparable A B := by
  have h (i : ℕ) : REPred fun n ↦ i ∈ (ofNat Code n).eval n := by
    have h₁ : PrimrecPred fun x : ℕ × ℕ ↦ i ∈ Code.evaln x.2 (ofNat Code x.1) x.1 :=
      Primrec.eq.comp (Code.primrec_evaln.comp (.pair (.pair .snd ((Primrec.ofNat Code).comp .fst))
        .fst)) (.const (some i))
    exact (rePred_exists h₁.computablePred).of_eq fun n ↦ Code.evaln_complete.symm
  use {n | 0 ∈ (ofNat Code n).eval n}, {n | 1 ∈ (ofNat Code n).eval n}
  and_intros
  · exact h 0
  · exact h 1
  · apply Set.disjoint_left.mpr
    intro n h₀ h₁
    exact zero_ne_one (Part.mem_unique h₀ h₁)
  · intro C hA hB ⟨_, hC⟩
    obtain ⟨c, hc⟩ := Code.exists_code.mp <| Partrec.nat_iff.mp <|
      (Computable.cond hC (Computable.const 1) (Computable.const 0)).partrec
    by_cases h₁ : encode c ∈ C
    · apply Set.disjoint_left.mp hB h₁
      simp [hc, h₁]
    · apply h₁ (hA _)
      simp [hc, h₁]

lemma _root_.REPred.image {A : Set ℕ} (hA : REPred (· ∈ A)) {g : ℕ → ℕ} (hg : Computable g) :
    REPred (· ∈ g '' A) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hA
  have h (n : ℕ) : n ∈ A ↔ ∃ k, (Code.evaln k c n).isSome := by
    have h₁ : n ∈ A ↔ (Code.eval c n).Dom := by simp [hc, Part.assert]
    rw [h₁, Part.dom_iff_mem]
    simpa [Code.evaln_complete, Option.isSome_iff_exists] using exists_comm
  apply (rePred_exists
    (p := fun u w : ℕ ↦ g w.unpair.1 = u ∧ (Code.evaln w.unpair.2 c w.unpair.1).isSome) _).of_eq
  · intro u
    constructor
    · rintro ⟨w, rfl, hw⟩
      use w.unpair.1
      exact ⟨(h _).mpr ⟨_, hw⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, hk⟩ := (h n).mp hn
      use Nat.pair n k
      simpa using hk
  · have h₁ : Primrec fun w : ℕ ↦ (Code.evaln w.unpair.2 c w.unpair.1).isSome :=
      Primrec.option_isSome.comp <| Code.primrec_evaln.comp <|
        ((Primrec.snd.comp .unpair).pair (.const c)).pair (Primrec.fst.comp .unpair)
    apply Computable.computablePred
    apply (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp
      (hg.comp (Computable.fst.comp (Primrec.unpair.to_comp.comp .snd))) .fst)
      (h₁.to_comp.comp .snd)).of_eq
    simp

lemma _root_.RecursivelyInseparable.image {A B : Set ℕ} (h : RecursivelyInseparable A B)
    {g : ℕ → ℕ} (hg : Computable g) : RecursivelyInseparable (g '' A) (g '' B) := by
  intro C hA hB ⟨_, hC⟩
  apply h (g ⁻¹' C) (Set.image_subset_iff.mp hA)
  · apply Set.disjoint_left.mpr
    intro n hn hnB
    exact Set.disjoint_left.mp hB hn (Set.mem_image_of_mem g hnB)
  · exact (hC.comp hg).computablePred

lemma exists_recursivelyInseparable_prime : ∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
    Disjoint A B ∧ RecursivelyInseparable A B ∧ ∀ p ∈ A ∪ B, p.Prime := by
  obtain ⟨A, B, hA, hB, hAB, hC⟩ := exists_recursivelyInseparable
  let g (n : ℕ) : ℕ := Nat.rec 2 (fun _ q ↦ Nat.find (Nat.exists_infinite_primes (q + 1))) n
  have hg : Computable g := by
    have h : ComputablePred fun x : ℕ × ℕ ↦ x.1 + 1 ≤ x.2 ∧ x.2.Prime :=
      ((Primrec.nat_le.comp (Primrec.succ.comp .fst) .snd).and
        (Primrec.nat_prime.comp .snd)).computablePred
    have h₁ := Computable.find h fun q ↦ Nat.exists_infinite_primes (q + 1)
    exact Computable.nat_rec .id (.const 2) (h₁.comp (Computable.snd.comp .snd)).to₂
  have hmono : StrictMono g :=
    strictMono_nat_of_lt_succ fun n ↦ (Nat.find_spec (Nat.exists_infinite_primes (g n + 1))).1
  have hprime (n : ℕ) : (g n).Prime := by
    cases n
    exacts [Nat.prime_two, (Nat.find_spec (Nat.exists_infinite_primes _)).2]
  use g '' A, g '' B
  and_intros
  · exact hA.image hg
  · exact hB.image hg
  · exact (Set.disjoint_image_iff hmono.injective).mpr hAB
  · exact hC.image hg
  · rintro _ (⟨n, -, rfl⟩ | ⟨n, -, rfl⟩) <;> exact hprime n

lemma of_iterate {f : β → α → β} (hf : Computable₂ f) {z c c' : β}
    (h : ∀ p, p.Prime → ((¬∃ t, c = (f · t)^[p] z) ↔ ∃ t, c' = (f · t)^[p] z)) :
    ComputablePred fun p ↦ p.Prime → ∃ t, c = (f · t)^[p] z := by
  have hprime : Computable fun w : ℕ × α ↦ decide w.1.Prime :=
    (Primrec.nat_prime.decide.comp .fst).to_comp
  classical
  have hiter (c : β) : Computable fun w : ℕ × α ↦ decide (c = (f · w.2)^[w.1] z) :=
    Primrec.eq.decide.to_comp.comp (.const c) (hf.iterate z)
  rcases isEmpty_or_nonempty α with _ | _
  · exact Primrec.nat_prime.not.computablePred.of_eq <| by simp
  apply computable_iff_re_compl_re'.mpr
  and_intros
  · apply (rePred_exists (p := fun p t ↦ ¬p.Prime ∨ c = (f · t)^[p] z) <|
      Computable.computablePred <| (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hprime)
        (hiter c)).of_eq <| by simp).of_eq
    intro p
    by_cases hp : p.Prime <;> simp [hp]
  · apply (rePred_exists (p := fun p t ↦ p.Prime ∧ c' = (f · t)^[p] z) <|
      Computable.computablePred <| (Primrec.and.to_comp.comp hprime (hiter c')).of_eq <|
        by simp).of_eq
    intro p
    by_cases hp : p.Prime
    · simpa [hp] using (h p hp).symm
    · simp [hp]

end ComputablePred

namespace REPred

open Nat.Partrec Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop}

lemma exists_primrecRel (hp : REPred p) : ∃ R : α → ℕ → Prop, PrimrecRel R ∧
    (∀ a, Monotone (R a)) ∧ ∀ a, p a ↔ ∃ n, R a n := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hp
  use fun a n ↦ (Code.evaln n c (encode a)).isSome
  and_intros
  · exact Primrec.primrecPred <| Primrec.option_isSome.comp <| Code.primrec_evaln.comp <|
      (Primrec.snd.pair (.const c)).pair (Primrec.encode.comp .fst)
  · intro a m n hmn h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono hmn hx⟩
  · intro a
    have h : p a ↔ (Code.eval c (encode a)).Dom := by simp [hc, Part.assert]
    rw [h, Part.dom_iff_mem]
    simpa [Code.evaln_complete, Option.isSome_iff_exists] using exists_comm

lemma forall_mem_list (hp : REPred p) : REPred fun l : List α ↦ ∀ a ∈ l, p a := by
  obtain ⟨R, hR, hmono, h⟩ := hp.exists_primrecRel
  apply (ComputablePred.rePred_exists (p := fun l n ↦ ∀ a ∈ l, R a n)
    hR.forall_mem_list.computablePred).of_eq
  intro l
  suffices (∃ n, ∀ a ∈ l, R a n) ↔ ∀ a ∈ l, ∃ n, R a n by simpa [h] using this
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨n, h₁, h₂⟩
      exact ⟨⟨n, h₁⟩, n, h₂⟩
    · rintro ⟨⟨m, h₁⟩, n, h₂⟩
      exact ⟨max m n, hmono a (le_max_left m n) h₁, fun b hb ↦ hmono b (le_max_right m n) (h₂ b hb)⟩

lemma exists_partrec {p : α × β → Prop} (hp : REPred p) : ∃ c : α →. β, Partrec c ∧
    (∀ a, ∀ b ∈ c a, p (a, b)) ∧ ∀ a, (c a).Dom ↔ ∃ b, p (a, b) := by
  classical
  obtain ⟨R, hR, -, h⟩ := hp.exists_primrecRel
  let f (a : α) (n : ℕ) : Option β := (decode (α := β) n.unpair.1).bind fun b ↦
    if R (a, b) n.unpair.2 then some b else none
  have hf : Primrec₂ f := by
    have h₁ : Primrec fun x : α × ℕ ↦ x.2.unpair := .comp .unpair .snd
    exact Primrec.option_bind (Primrec.decode.comp <| Primrec.fst.comp h₁) <| Primrec.ite
      (hR.comp ((Primrec.fst.comp .fst).pair .snd) (Primrec.snd.comp <| h₁.comp .fst))
      (Primrec.option_some.comp .snd) (.const none)
  have hf₁ (a : α) (n : ℕ) (b : β) (hb : b ∈ f a n) : p (a, b) := by
    obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.mp hb
    grind
  use fun a ↦ Nat.rfindOpt (f a), Partrec.rfindOpt hf.to_comp
  and_intros
  · intro a b hb
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
    exact hf₁ a n b hn
  · intro a
    apply Nat.rfindOpt_dom.trans
    constructor
    · rintro ⟨n, b, hb⟩
      exact ⟨b, hf₁ a n b hb⟩
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := (h _).mp hb
      use Nat.pair (encode b) n, b
      simp [f, hn]

end REPred
