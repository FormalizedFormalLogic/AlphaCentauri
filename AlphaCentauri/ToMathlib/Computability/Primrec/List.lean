module

public import Foundation.Vorspiel.Computability.Primrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Sublists

/-!
# Codes of lists and primitive recursion

Membership in a list is primitive recursive, and the members have smaller codes than the list.
-/

@[expose] public section

lemma Encodable.encode_lt_encode_of_mem {α : Type*} [Encodable α] {a : α} :
    ∀ {l : List α}, a ∈ l → encode a < encode l
  | b :: l, h => by
    have h₁ := Nat.left_le_pair (encode b) (encode l)
    have h₂ := Nat.right_le_pair (encode b) (encode l)
    rw [encode_list_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := encode_lt_encode_of_mem h
      omega

lemma PrimrecRel.list_mem {α : Type*} [Primcodable α] :
    PrimrecRel fun (a : α) (l : List α) ↦ a ∈ l :=
  (PrimrecRel.exists_mem_list Primrec.eq).swap.of_eq <| by simp

lemma Primrec.list_map_prodSwap {α β : Type*} [Primcodable α] [Primcodable β] :
    Primrec (List.map (Prod.swap : α × β → β × α)) :=
  Primrec.list_map .id (Primrec.pair (Primrec.snd.comp .snd) (Primrec.fst.comp .snd)).to₂

@[primrec]
lemma PrimrecPred.list_mem {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    {l : α → List β} (hf : Primrec f) (hl : Primrec l) : PrimrecPred fun x ↦ f x ∈ l x :=
  PrimrecRel.list_mem.comp hf hl

lemma Primrec.list_filter_range {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    [DecidableRel p] (hn : Primrec n) (hp : PrimrecRel p) :
    Primrec fun x ↦ (List.range (n x)).filter fun y ↦ p x y :=
  (PrimrecRel.listFilter hp.swap).comp (Primrec.list_range.comp hn) .id

lemma Primrec.list_sublists' {α : Type*} [Primcodable α] :
    Primrec (List.sublists' : List α → List (List α)) := by
  have h₁ : Primrec₂ fun (_ : List α) (x : α × List (List α)) ↦ x.2 ++ x.2.map (x.1 :: ·) :=
    Primrec.list_append.comp (Primrec.snd.comp .snd) <| Primrec.list_map (Primrec.snd.comp .snd) <|
      Primrec.list_cons.comp (Primrec.fst.comp <| Primrec.snd.comp .fst) .snd
  have h := Primrec.list_foldr .id (.const [[]]) h₁
  apply h.of_eq
  intro l
  induction l <;> simp_all
