/-
Released under Apache 2.0 license by its authors.

Adapted from `PaperLib/Computability/Halting/MyhillIsomorphism.lean` in
https://github.com/google-deepmind/formal-papers at commit
8391c739c56881e15eedc60678b787bd7d558f9f, with changes.
-/
module

public import AlphaCentauri.ToMathlib.Computability.Halting
public import AlphaCentauri.ToMathlib.Data.List.Basic
public import Mathlib.Computability.Reduce

/-!
# Computable isomorphism of one-one equivalent predicates

- [Myh55]
-/

@[expose] public section

namespace BackAndForth

variable {f g : ℕ → ℕ} {p q : ℕ → Prop} {L : List (ℕ × ℕ)} {x y m n : ℕ}

variable (p q L) in
-- `L` is a finite partial bijection which relates only numbers on which `p` and `q` agree.
private structure IsMatching : Prop where
  eq_iff : ∀ z ∈ L, ∀ w ∈ L, z.1 = w.1 ↔ z.2 = w.2
  iff : ∀ z ∈ L, p z.1 ↔ q z.2

private lemma IsMatching.swap (hL : IsMatching p q L) : IsMatching q p (L.map Prod.swap) := by
  constructor
  · simp only [List.forall_mem_map]
    exact fun z hz w hw ↦ (hL.eq_iff z hz w hw).symm
  · simp only [List.forall_mem_map]
    exact fun z hz ↦ (hL.iff z hz).symm

private lemma IsMatching.cons (hL : IsMatching p q L) (h : ∀ z ∈ L, x ≠ z.1 ∧ y ≠ z.2)
    (hxy : p x ↔ q y) : IsMatching p q ((x, y) :: L) := by
  constructor
  · simp only [List.forall_mem_cons]
    exact ⟨⟨by simp, fun w hw ↦ by simp [h w hw]⟩,
      fun z hz ↦ ⟨by simp [(h z hz).1.symm, (h z hz).2.symm], hL.eq_iff z hz⟩⟩
  · exact List.forall_mem_cons.mpr ⟨hxy, hL.iff⟩

private lemma mem_of_lookup (h : L.lookup x = some y) : (x, y) ∈ L := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

private lemma isSome_lookup : (L.lookup x).isSome ↔ x ∈ L.map Prod.fst := by
  rw [List.lookup_isSome_iff, List.mem_map]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ beq_iff_eq.trans eq_comm

variable (f L y) in
private def chase : ℕ := ((L.map Prod.swap).lookup y).elim y f

variable (f L y) in
private lemma chase_cases :
    (y ∉ L.map Prod.snd ∧ chase f L y = y) ∨ ∃ x, (x, y) ∈ L ∧ chase f L y = f x := by
  rcases h : (L.map Prod.swap).lookup y with - | x
  · have h₁ : y ∉ L.map Prod.snd := by
      rw [show L.map Prod.snd = (L.map Prod.swap).map Prod.fst by simp, ← isSome_lookup, h]
      simp
    exact .inl ⟨h₁, by simp [chase, h]⟩
  · exact .inr ⟨x, by simpa using mem_of_lookup h, by simp [chase, h]⟩

variable (f L x) in
private def extend : List (ℕ × ℕ) :=
  bif (L.lookup x).isSome then L else (x, (chase f L)^[L.length] (f x)) :: L

variable (x) in
private lemma subset_extend : L ⊆ extend f L x := by
  rw [extend]
  cases (L.lookup x).isSome
  · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

variable (x) in
private lemma mem_fst_extend : x ∈ (extend f L x).map Prod.fst := by
  rw [extend]
  cases h : (L.lookup x).isSome
  · simp
  · exact isSome_lookup.mp h

section

variable (hfi : f.Injective)

include hfi

private lemma iterate_chase_notMem (hL : IsMatching p q L) (hx : x ∉ L.map Prod.fst) :
    (chase f L)^[L.length] (f x) ∉ L.map Prod.snd := by
  intro hn
  set u : ℕ → ℕ := fun k ↦ (chase f L)^[k] (f x) with hu
  -- once the chase leaves the matched numbers, it stays there
  have h₁ : ∀ k ≤ L.length, u k ∈ L.map Prod.snd := by
    intro k hk
    by_contra h
    have h₂ : chase f L (u k) = u k :=
      ((chase_cases f L (u k)).resolve_right fun ⟨_, hz, _⟩ ↦ h (List.mem_map_of_mem hz)).2
    have h₃ : u L.length = u k := by
      simp only [hu]
      conv_lhs => rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply]
      exact Function.iterate_fixed h₂ _
    exact h (h₃ ▸ hn)
  have h₂ : ∀ k < L.length, ∃ x', (x', u k) ∈ L ∧ u (k + 1) = f x' := by
    intro k hk
    rcases chase_cases f L (u k) with ⟨h, -⟩ | ⟨x', hx', h⟩
    · exact absurd (h₁ k hk.le) h
    · exact ⟨x', hx', by simpa only [hu, Function.iterate_succ_apply'] using h⟩
  have h₃ : ∀ i j, i < j → j ≤ L.length → u i ≠ u j := by
    intro i
    induction i with
    | zero =>
      intro j hij hj h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt hij)
      obtain ⟨x', hx', hm⟩ := h₂ m (by omega)
      have : x = x' := hfi (h.trans hm)
      exact hx (this ▸ List.mem_map_of_mem hx')
    | succ i ih =>
      intro j hij hj h
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hij))
      obtain ⟨x₁, hx₁, hi⟩ := h₂ i (by omega)
      obtain ⟨x₂, hx₂, hm⟩ := h₂ m (by omega)
      have : x₁ = x₂ := hfi (by rw [← hi, ← hm, h])
      exact ih m (by omega) (by omega) ((hL.eq_iff _ hx₁ _ hx₂).mp this)
  have h₄ : Set.InjOn u (Set.Iic (L.map Prod.snd).length) := by
    rw [List.length_map]
    intro i hi j hj h
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact absurd h (h₃ i j hij hj)
    · exact hij
    · exact absurd h.symm (h₃ j i hij hi)
  obtain ⟨k, hk, h⟩ := (L.map Prod.snd).exists_le_length_notMem h₄
  rw [List.length_map] at hk
  exact h (h₁ k hk)

variable (x) in
private lemma IsMatching.extend (hL : IsMatching p q L) (hpq : ∀ x, p x ↔ q (f x)) :
    IsMatching p q (extend f L x) := by
  rw [BackAndForth.extend]
  cases h : (L.lookup x).isSome
  · have hx : x ∉ L.map Prod.fst := by simp [← isSome_lookup, h]
    have hy := iterate_chase_notMem hfi hL hx
    apply hL.cons
    · exact fun z hz ↦
        ⟨fun h ↦ hx (h ▸ List.mem_map_of_mem hz), fun h ↦ hy (h ▸ List.mem_map_of_mem hz)⟩
    · suffices ∀ k, p x ↔ q ((chase f L)^[k] (f x)) from this _
      intro k
      induction k with
      | zero => exact hpq x
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases chase_cases f L ((chase f L)^[k] (f x)) with ⟨-, h⟩ | ⟨x', hx', h⟩
        · rwa [h]
        · rw [h]
          exact ih.trans <| (hL.iff _ hx').symm.trans (hpq x')
  · exact hL

end

variable (f g) in
private def table : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (extend g ((extend f (table n) n).map Prod.swap) n).map Prod.swap

variable (L x) in
private lemma map_swap_subset_extend : L ⊆ (extend g (L.map Prod.swap) x).map Prod.swap := by
  simpa using List.map_subset Prod.swap (subset_extend (f := g) (L := L.map Prod.swap) x)

private lemma table_mono (h : m ≤ n) : table f g m ⊆ table f g n := by
  induction n, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ n _ ih => exact ih.trans <| (subset_extend n).trans <| map_swap_subset_extend _ n

variable (f g x) in
private def toFun : ℕ := ((table f g (x + 1)).lookup x).getD 0

variable (f g y) in
private def invFun : ℕ := (((table f g (y + 1)).map Prod.swap).lookup y).getD 0

variable (x) in
private lemma mem_toFun : (x, toFun f g x) ∈ table f g (x + 1) := by
  have h₁ : x ∈ (table f g (x + 1)).map Prod.fst :=
    List.map_subset _ (map_swap_subset_extend _ x) (mem_fst_extend x)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (isSome_lookup.mpr h₁)
  simpa [toFun, hy] using mem_of_lookup hy

variable (y) in
private lemma mem_invFun : (invFun f g y, y) ∈ table f g (y + 1) := by
  have h₁ : y ∈ ((table f g (y + 1)).map Prod.swap).map Prod.fst := by
    rw [table, List.map_map, List.map_map]
    simpa using mem_fst_extend (f := g) (L := (extend f (table f g y) y).map Prod.swap) y
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (isSome_lookup.mpr h₁)
  simpa [invFun, hx] using mem_of_lookup hx

private lemma primrec_map_swap : Primrec (List.map (Prod.swap : ℕ × ℕ → ℕ × ℕ)) :=
  Primrec.list_map .id (Primrec.pair (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).to₂

section

variable (hfc : Computable f) (hgc : Computable g)

include hfc in
private lemma computable_extend : Computable₂ (extend f) := by
  have h₁ : Computable₂ (chase f) :=
    (Computable.option_casesOn (Primrec.listLookup.comp .snd (primrec_map_swap.comp .fst)).to_comp
      .snd (hfc.comp .snd).to₂).of_eq fun ⟨L, y⟩ ↦ by
      dsimp only [chase]
      cases (L.map Prod.swap).lookup y <;> rfl
  have h₂ : Computable fun a : List (ℕ × ℕ) × ℕ ↦ (chase f a.1)^[a.1.length] (f a.2) :=
    Computable.nat_iterate (Primrec.list_length.comp .fst).to_comp (hfc.comp .snd)
      (h₁.comp (Computable.fst.comp .fst) .snd).to₂
  exact Computable.cond
    (Primrec.option_isSome.comp <| Primrec.listLookup.comp .snd .fst).to_comp .fst
    (Computable.list_cons.comp (Computable.snd.pair h₂) .fst)

include hfc hgc in
private lemma computable_table : Computable (table f g) := by
  have h₁ : Computable₂ fun (n : ℕ) (L : List (ℕ × ℕ)) ↦
      (extend g ((extend f L n).map Prod.swap) n).map Prod.swap :=
    primrec_map_swap.to_comp.comp <| (computable_extend hgc).comp
      (primrec_map_swap.to_comp.comp <| (computable_extend hfc).comp .snd .fst) .fst
  apply (Computable.nat_rec .id (.const []) (h₁.comp (Computable.fst.comp .snd)
    (Computable.snd.comp .snd)).to₂).of_eq
  intro n
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih => rw [table, ← ih]

section

variable (hfi : f.Injective) (hgi : g.Injective)

include hfi hgi

private lemma isMatching_table (hpq : ∀ x, p x ↔ q (f x)) (hqp : ∀ y, q y ↔ p (g y)) :
    ∀ n, IsMatching p q (table f g n)
  | 0 => by constructor <;> simp [table]
  | n + 1 =>
    (((isMatching_table hpq hqp n).extend n hfi hpq).swap.extend n hgi hqp).swap

private lemma eq_iff_of_mem_table {z w : ℕ × ℕ} (hz : z ∈ table f g m)
    (hw : w ∈ table f g n) : z.1 = w.1 ↔ z.2 = w.2 :=
  (isMatching_table (p := fun _ ↦ True) (q := fun _ ↦ True) hfi hgi (by simp) (by simp)
    (max m n)).eq_iff z (table_mono (le_max_left m n) hz) w (table_mono (le_max_right m n) hw)

private def equiv : ℕ ≃ ℕ where
  toFun := toFun f g
  invFun := invFun f g
  left_inv x := (eq_iff_of_mem_table hfi hgi (mem_invFun _) (mem_toFun x)).mpr rfl
  right_inv y := (eq_iff_of_mem_table hfi hgi (mem_toFun _) (mem_invFun y)).mp rfl

include hfc hgc in
private lemma computable_equiv : (equiv hfi hgi).Computable := by
  have h₁ : Computable fun n ↦ table f g (n + 1) := (computable_table hfc hgc).comp .succ
  constructor
  · exact Computable.option_getD (Primrec.listLookup.to_comp.comp .id h₁) (.const 0)
  · exact Computable.option_getD
      (Primrec.listLookup.to_comp.comp .id (primrec_map_swap.to_comp.comp h₁)) (.const 0)

end

end

private lemma exists_computable_equiv (h : OneOneEquiv p q) :
    ∃ e : ℕ ≃ ℕ, e.Computable ∧ ∀ x, p x ↔ q (e x) := by
  obtain ⟨⟨f, hfc, hfi, hpq⟩, g, hgc, hgi, hqp⟩ := h
  exact ⟨equiv hfi hgi, computable_equiv hfc hgc hfi hgi,
    fun x ↦ (isMatching_table hfi hgi hpq hqp (x + 1)).iff _ (mem_toFun x)⟩

end BackAndForth

variable {α β : Type*} [Denumerable α] [Denumerable β] {p : α → Prop} {q : β → Prop}

/-- Two predicates are one-one equivalent if and only if a computable bijection carries one to the
other.

- [Myh55]
-/
theorem oneOneEquiv_iff_exists_computable_equiv :
    OneOneEquiv p q ↔ ∃ e : α ≃ β, e.Computable ∧ ∀ a, p a ↔ q (e a) := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := BackAndForth.exists_computable_equiv <|
      (OneOneEquiv.of_equiv (Computable.eqv α).symm).trans <|
        h.trans (OneOneEquiv.of_equiv (Computable.eqv β).symm).symm
    refine ⟨(Denumerable.eqv α).trans (e.trans (Denumerable.eqv β).symm),
      (Computable.eqv α).trans (he.trans (Computable.eqv β).symm), ?_⟩
    intro a
    simpa using h (Denumerable.eqv α a)
  · rintro ⟨e, he, h⟩
    obtain rfl : p = q ∘ e := funext fun a ↦ propext (h a)
    exact OneOneEquiv.of_equiv he

/-- Myhill's isomorphism theorem. -/
alias myhill_isomorphism := oneOneEquiv_iff_exists_computable_equiv
