module

public import AlphaCentauri.ToMathlib.Data.Vector.Basic
public import Foundation.Vorspiel.Computability.Primrec
public import Mathlib.Computability.Primrec.List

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

/-- Primitive recursive functions are closed under composition with a family of primitive recursive
functions indexed by `Fin n`. -/
lemma Nat.Primrec'.comp_get {m n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : Nat.Primrec' fun v ↦ f v.get)
    {g : Fin n → List.Vector ℕ m → ℕ} (hg : ∀ i, Nat.Primrec' (g i)) :
    Nat.Primrec' fun v ↦ f fun i ↦ g i v :=
  (hf.comp g hg).of_eq fun _ ↦ by simp
