module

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
