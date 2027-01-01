module

public import AlphaCentauri.ToMathlib.Computability.Halting
public import AlphaCentauri.ToMathlib.Computability.Primrec.List

/-!
# Inductively defined recursively enumerable predicates

The least predicate closed under a recursively enumerable set of finitary rules is recursively
enumerable.
-/

@[expose] public section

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
