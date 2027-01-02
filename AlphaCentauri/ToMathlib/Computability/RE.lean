module

public import AlphaCentauri.ToMathlib.Computability.Halting
public import AlphaCentauri.ToMathlib.Computability.Primrec.List

/-!
# Recursively enumerable sets as ranges of recursive functions

- [Kay91]
-/

@[expose] public section

open Encodable Nat.Partrec

variable {α : Type*} [Primcodable α]

lemma Computable.rePred_range {β : Type*} [Primcodable β] {f : β → α} (hf : Computable f) :
    REPred (· ∈ Set.range f) := by
  classical
  exact ComputablePred.rePred_exists (p := fun a b ↦ f b = a) <| Computable.computablePred <|
    Primrec.eq.decide.to_comp.comp (hf.comp .snd) .fst

lemma REPred.exists_primrec_range {A : Set α} (hA : REPred (· ∈ A)) (hA' : A.Nonempty) :
    ∃ f : ℕ → α, Primrec f ∧ Set.range f = A := by
  obtain ⟨a₀, ha₀⟩ := hA'
  obtain ⟨c, hc⟩ := Code.exists_code.mp <| hA.map (Computable.fst (α := α) (β := Unit)).to₂
  have h (n x : ℕ) : x ∈ c.eval n ↔ ∃ a ∈ A, decode n = some a ∧ encode a = x := by
    simp [hc, Part.assert, and_left_comm, and_assoc, and_comm]
  use fun n ↦ ((Code.evaln n.unpair.1 c n.unpair.2).bind decode).getD a₀
  constructor
  · exact Primrec.option_getD.comp (Primrec.option_bind (Code.primrec_evaln.comp <|
      ((Primrec.fst.comp .unpair).pair (.const c)).pair (Primrec.snd.comp .unpair))
        (Primrec.decode.comp .snd)) (.const a₀)
  · ext a
    constructor
    · rintro ⟨n, rfl⟩
      rcases hx : Code.evaln n.unpair.1 c n.unpair.2 with - | x
      · simpa [hx] using ha₀
      · obtain ⟨a, ha, -, rfl⟩ := (h _ _).mp <| Code.evaln_sound hx
        simpa [hx] using ha
    · intro ha
      obtain ⟨k, hk⟩ := Code.evaln_complete.mp <| (h _ _).mpr ⟨a, ha, encodek a, rfl⟩
      use Nat.pair k (encode a)
      simp [Option.mem_def.mp hk]

/-- A nonempty set is recursively enumerable if and only if it is the range of a recursive function
on the natural numbers.
- [Kay91]
-/
theorem rePred_iff_exists_computable_range {A : Set α} (hA : A.Nonempty) :
    REPred (· ∈ A) ↔ ∃ f : ℕ → α, Computable f ∧ Set.range f = A := by
  constructor
  · intro h
    obtain ⟨f, hf, h⟩ := h.exists_primrec_range hA
    exact ⟨f, hf.to_comp, h⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf.rePred_range

/-!
## Inductively defined recursively enumerable predicates

The least predicate closed under a recursively enumerable set of finitary rules is recursively
enumerable.
-/

variable {α : Type*} [Primcodable α]

/-- The least predicate `p` closed under the rules `r`, where `r l a` allows to infer `a` from the
members of `l`, is recursively enumerable if `r` is. -/
theorem REPred.of_rules {r : List α → α → Prop} (hr : REPred fun x : List α × α ↦ r x.1 x.2)
    {p : α → Prop} (hp : ∀ l a, r l a → (∀ b ∈ l, p b) → p a)
    (hmin : ∀ q : α → Prop, (∀ l a, r l a → (∀ b ∈ l, q b) → q a) → ∀ a, p a → q a) :
    REPred p := by
  classical
  obtain ⟨R, hR, -, h⟩ := hr.exists_primrecRel
  let step (x : (List α × α) × ℕ) (l : List α) : List α :=
    if R x.1 x.2 ∧ ∀ b ∈ x.1.1, b ∈ l then x.1.2 :: l else l
  have hstep : Primrec₂ step := by
    have h₁ : Primrec fun y : ((List α × α) × ℕ) × List α ↦ y.1.1 := Primrec.fst.comp .fst
    have h₂ : PrimrecPred fun y : ((List α × α) × ℕ) × List α ↦ ∀ b ∈ y.1.1.1, b ∈ y.2 :=
      PrimrecRel.list_mem.forall_mem_list.comp (Primrec.fst.comp h₁) .snd
    exact Primrec.ite ((hR.comp h₁ (Primrec.snd.comp .fst)).and h₂)
      (Primrec.list_cons.comp (Primrec.snd.comp h₁) .snd) .snd
  let run (d : List ((List α × α) × ℕ)) : List α := d.foldr step []
  have hrun : Primrec run :=
    Primrec.list_foldr .id (.const []) <|
      (hstep.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  have hsub (x : (List α × α) × ℕ) (l : List α) : l ⊆ step x l := by grind
  have hmono {d : List ((List α × α) × ℕ)} {l l' : List α} (hl : l ⊆ l') :
      d.foldr step l ⊆ d.foldr step l' := by
    induction d with
    | nil => exact hl
    | cons x d ih => grind
  have happ (d d' : List ((List α × α) × ℕ)) : run d ⊆ run (d ++ d') := by
    simpa [run] using hmono (List.nil_subset _)
  have happ' (d d' : List ((List α × α) × ℕ)) : run d' ⊆ run (d ++ d') := by
    induction d with
    | nil => simp
    | cons x d ih => exact ih.trans <| hsub x _
  apply (ComputablePred.rePred_exists (p := fun a d ↦ a ∈ run d)
    (PrimrecRel.list_mem.comp .fst (hrun.comp .snd)).computablePred).of_eq
  intro a
  constructor
  · rintro ⟨d, ha⟩
    induction d generalizing a with
    | nil => simp [run] at ha
    | cons x d ih => grind
  · apply hmin
    intro l a hla hl
    obtain ⟨n, hn⟩ := (h (l, a)).mp hla
    have h' : ∃ d, ∀ b ∈ l, b ∈ run d := by
      clear hla hn
      induction l with
      | nil => simp
      | cons b l ih =>
        simp only [List.forall_mem_cons] at hl ⊢
        obtain ⟨⟨d, hd⟩, hl⟩ := hl
        obtain ⟨d', hd'⟩ := ih hl
        exact ⟨d ++ d', happ d d' hd, fun c hc ↦ happ' d d' <| hd' c hc⟩
    obtain ⟨d, hd⟩ := h'
    use ((l, a), n) :: d
    change a ∈ step ((l, a), n) (run d)
    simp only [step]
    rw [ite_eq_left ⟨hn, hd⟩]
    exact List.mem_cons_self
