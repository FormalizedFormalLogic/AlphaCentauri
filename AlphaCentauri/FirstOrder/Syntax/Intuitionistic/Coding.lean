module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.Syntax.Classical.Coding

@[expose] public section
/-!
# Gödel numbering of intuitionistic formulas

An encoding of intuitionistic formulas into natural numbers. Atomic formulas, `⊥`, `⋏`, `⋎`, `∀`
and `∃` carry the same tags as in the encoding of classical formulas; `🡒` carries the tag `8`.
-/

namespace FFL.FirstOrder.Semiformulaᵢ

open Encodable

variable {L : Language} [(k : ℕ) → Encodable (L.Func k)] [(k : ℕ) → Encodable (L.Rel k)]
  {ξ : Type*} [Encodable ξ] {n : ℕ}

def toNat {n : ℕ} : Semiformulaᵢ L ξ n → ℕ
  | rel (arity := arity) R v =>
    (Nat.pair 0 <| arity.pair <| (encode R).pair <| Matrix.vecToNat fun i ↦ encode (v i)) + 1
  |                         ⊥ => (Nat.pair 3 0) + 1
  |                     φ ⋏ ψ => (Nat.pair 4 <| φ.toNat.pair ψ.toNat) + 1
  |                     φ ⋎ ψ => (Nat.pair 5 <| φ.toNat.pair ψ.toNat) + 1
  |                      ∀¹ φ => (Nat.pair 6 <| φ.toNat) + 1
  |                      ∃¹ φ => (Nat.pair 7 <| φ.toNat) + 1
  |                     φ 🡒 ψ => (Nat.pair 8 <| φ.toNat.pair ψ.toNat) + 1

def ofNat : (n : ℕ) → ℕ → Option (Semiformulaᵢ L ξ n)
  | _,     0 => none
  | n, e + 1 =>
    let idx := e.unpair.1
    let c := e.unpair.2
    match idx with
    | 0 =>
      let arity := c.unpair.1
      let eR := c.unpair.2.unpair.1
      let ev := c.unpair.2.unpair.2
      match ev.natToVec arity with
      | some v' =>
          (decode eR).bind fun R : L.Rel arity ↦
          (Matrix.getM fun i ↦ decode (v' i)).map fun v : Fin arity → Semiterm L ξ n ↦
          rel R v
      | none => none
    | 3 => some ⊥
    | 4 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ ← ofNat n c.unpair.1
        let ψ ← ofNat n c.unpair.2
        return φ ⋏ ψ
    | 5 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ ← ofNat n c.unpair.1
        let ψ ← ofNat n c.unpair.2
        return φ ⋎ ψ
    | 6 =>
      have : c < e + 1 := Nat.lt_succ_iff.mpr <| Nat.unpair_right_le _
      do
        let φ ← ofNat (n + 1) c
        return ∀¹ φ
    | 7 =>
      have : c < e + 1 := Nat.lt_succ_iff.mpr <| Nat.unpair_right_le _
      do
        let φ ← ofNat (n + 1) c
        return ∃¹ φ
    | 8 =>
      have : c.unpair.1 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_left_le _) <| Nat.unpair_right_le _
      have : c.unpair.2 < e + 1 :=
        Nat.lt_succ_iff.mpr <| le_trans (Nat.unpair_right_le _) <| Nat.unpair_right_le _
      do
        let φ ← ofNat n c.unpair.1
        let ψ ← ofNat n c.unpair.2
        return φ 🡒 ψ
    | _ => none

lemma ofNat_toNat {n : ℕ} : ∀ φ : Semiformulaᵢ L ξ n, ofNat n (toNat φ) = some φ
  |  rel R v => by
    simp only [toNat, ofNat, Nat.unpair_pair]
    rw [Nat.unpair_pair, Nat.unpair_pair]
    simp
  |        ⊥ => by simp [toNat, ofNat]
  |    φ ⋏ ψ => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  |    φ ⋎ ψ => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]
  |     ∀¹ φ => by simp [toNat, ofNat, ofNat_toNat φ]
  |     ∃¹ φ => by simp [toNat, ofNat, ofNat_toNat φ]
  |    φ 🡒 ψ => by simp [toNat, ofNat, ofNat_toNat φ, ofNat_toNat ψ]

instance encodable : Encodable (Semiformulaᵢ L ξ n) where
  encode := toNat
  decode := ofNat n
  encodek := ofNat_toNat

lemma encode_eq_toNat (φ : Semiformulaᵢ L ξ n) : encode φ = toNat φ := rfl

lemma encode_rel {arity : ℕ} (R : L.Rel arity) (v : Fin arity → Semiterm L ξ n) :
    encode (rel R v) =
      (Nat.pair 0 <| arity.pair <| (encode R).pair <|
        Matrix.vecToNat fun i ↦ encode (v i)) + 1 := rfl

lemma encode_falsum : encode (⊥ : Semiformulaᵢ L ξ n) = (Nat.pair 3 0) + 1 := rfl

lemma encode_and (φ ψ : Semiformulaᵢ L ξ n) :
    encode (φ ⋏ ψ) = (Nat.pair 4 <| φ.toNat.pair ψ.toNat) + 1 := rfl

lemma encode_or (φ ψ : Semiformulaᵢ L ξ n) :
    encode (φ ⋎ ψ) = (Nat.pair 5 <| φ.toNat.pair ψ.toNat) + 1 := rfl

lemma encode_all (φ : Semiformulaᵢ L ξ (n + 1)) : encode (∀¹ φ) = (Nat.pair 6 <| φ.toNat) + 1 :=
  rfl

lemma encode_exs (φ : Semiformulaᵢ L ξ (n + 1)) : encode (∃¹ φ) = (Nat.pair 7 <| φ.toNat) + 1 :=
  rfl

lemma encode_imp (φ ψ : Semiformulaᵢ L ξ n) :
    encode (φ 🡒 ψ) = (Nat.pair 8 <| φ.toNat.pair ψ.toNat) + 1 := rfl

@[simp] lemma encode_emb (σ : Semisentenceᵢ L n) :
    encode (Rewriting.emb σ : Semiformulaᵢ L ξ n) = encode σ := by
  induction σ using rec' <;>
    simp [rew_rel, Rewriting.emb, encode_rel, encode_falsum, encode_and, encode_or, encode_all,
      encode_exs, encode_imp, ← encode_eq_toNat, *]

@[simp] lemma encode_inj_sentence {σ : Semisentenceᵢ L n} {φ : Semiformulaᵢ L ξ n} :
    encode φ = encode σ ↔ φ = Rewriting.emb σ := by
  constructor
  · intro h; apply encode_inj.mp; simpa
  · rintro rfl; simp

@[simp] lemma encode_inj_sentence' {σ : Semisentenceᵢ L n} {φ : Semiformulaᵢ L ξ n} :
    encode σ = encode φ ↔ φ = Rewriting.emb σ := by rw [← encode_inj_sentence, eq_comm]

end FFL.FirstOrder.Semiformulaᵢ

namespace FFL.FirstOrder

instance Semiformulaᵢ.countable {L : Language} [∀ k, Countable (L.Func k)]
    [∀ k, Countable (L.Rel k)] {ξ : Type*} [Countable ξ] {n : ℕ} :
    Countable (Semiformulaᵢ L ξ n) := by
  let : L.Encodable := ⟨fun _ ↦ Encodable.ofCountable _, fun _ ↦ Encodable.ofCountable _⟩
  have : Encodable ξ := Encodable.ofCountable ξ
  exact Encodable.countable

end FFL.FirstOrder

end
