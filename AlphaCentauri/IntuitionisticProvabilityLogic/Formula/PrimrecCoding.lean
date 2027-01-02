module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Formula
public import Foundation.Vorspiel.Computability.Primrec

/-!
# Coding of modal formulas

A bijection between the modal formulas over a denumerable type of atoms and `ℕ`, for which the
connectives and the functions defined by recursion on formulas are primitive recursive.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Formula

open Encodable Denumerable

variable {α : Type*} [Denumerable α]

/-- The code of a formula. -/
def toNat : Formula α → ℕ
  | ⊥        => 0
  | #a       => 5 * encode a + 1
  | .and A B => 5 * Nat.pair A.toNat B.toNat + 2
  | .or A B  => 5 * Nat.pair A.toNat B.toNat + 3
  | .imp A B => 5 * Nat.pair A.toNat B.toNat + 4
  | .box A   => 5 * A.toNat + 5

/-- The formula with a given code. -/
def ofNat : ℕ → Formula α
  | 0     => ⊥
  | n + 1 =>
    have h : n / 5 < n + 1 := Nat.lt_succ_of_le <| Nat.div_le_self _ _
    have : (n / 5).unpair.1 < n + 1 := (Nat.unpair_left_le _).trans_lt h
    have : (n / 5).unpair.2 < n + 1 := (Nat.unpair_right_le _).trans_lt h
    match n % 5 with
    | 0 => #(Denumerable.ofNat α (n / 5))
    | 1 => ofNat (n / 5).unpair.1 ⋏ ofNat (n / 5).unpair.2
    | 2 => ofNat (n / 5).unpair.1 ⋎ ofNat (n / 5).unpair.2
    | 3 => ofNat (n / 5).unpair.1 🡒 ofNat (n / 5).unpair.2
    | _ => □(ofNat (n / 5))

lemma ofNat_toNat (A : Formula α) : ofNat A.toNat = A := by
  have h (m r : ℕ) (hr : r < 5) : (5 * m + r) / 5 = m ∧ (5 * m + r) % 5 = r := by omega
  induction A with
  | falsum => simp [toNat, ofNat]
  | atom a =>
    obtain ⟨h₁, h₂⟩ := h (encode a) 0 (by omega)
    simp_all [toNat, ofNat]
  | and A B ihA ihB =>
    obtain ⟨h₁, h₂⟩ := h (Nat.pair A.toNat B.toNat) 1 (by omega)
    change ofNat (5 * Nat.pair A.toNat B.toNat + 1 + 1) = _
    simp [ofNat, h₁, h₂, ihA, ihB]
  | or A B ihA ihB =>
    obtain ⟨h₁, h₂⟩ := h (Nat.pair A.toNat B.toNat) 2 (by omega)
    change ofNat (5 * Nat.pair A.toNat B.toNat + 2 + 1) = _
    simp [ofNat, h₁, h₂, ihA, ihB]
  | imp A B ihA ihB =>
    obtain ⟨h₁, h₂⟩ := h (Nat.pair A.toNat B.toNat) 3 (by omega)
    change ofNat (5 * Nat.pair A.toNat B.toNat + 3 + 1) = _
    simp [ofNat, h₁, h₂, ihA, ihB]
  | box A ih =>
    obtain ⟨h₁, h₂⟩ := h A.toNat 4 (by omega)
    change ofNat (5 * A.toNat + 4 + 1) = _
    simp [ofNat, h₁, h₂, ih]

lemma toNat_ofNat (n : ℕ) : (ofNat n : Formula α).toNat = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with - | n
    · simp [ofNat, toNat]
    have h : n / 5 < n + 1 := by omega
    have h₁ := ih _ h
    have h₂ := ih _ <| (Nat.unpair_left_le _).trans_lt h
    have h₃ := ih _ <| (Nat.unpair_right_le _).trans_lt h
    rw [ofNat]
    split
    · simp only [toNat, encode_ofNat]; omega
    · change 5 * Nat.pair _ _ + 2 = _
      rw [h₂, h₃, Nat.pair_unpair]; omega
    · change 5 * Nat.pair _ _ + 3 = _
      rw [h₂, h₃, Nat.pair_unpair]; omega
    · change 5 * Nat.pair _ _ + 4 = _
      rw [h₂, h₃, Nat.pair_unpair]; omega
    · change 5 * _ + 5 = _
      rw [h₁]; grind

instance : Denumerable (Formula α) := Denumerable.mk' ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

lemma encode_eq : (encode : Formula α → ℕ) = toNat := rfl

lemma ofNat_eq : Denumerable.ofNat (Formula α) = ofNat := rfl

/-! ### Connectives -/

section

variable {γ : Type*} [Primcodable γ] {f g : γ → Formula α}

@[primrec]
lemma primrec_atom {f : γ → α} (hf : Primrec f) : Primrec fun x ↦ #(f x) :=
  Primrec.encode_iff.mp <| show Primrec fun x ↦ 5 * encode (f x) + 1 by primrec

private lemma primrec_binary (k : ℕ) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x ↦ 5 * Nat.pair (f x).toNat (g x).toNat + k := by
  have hf := Primrec.encode_iff.mpr hf
  have hg := Primrec.encode_iff.mpr hg
  simp only [encode_eq] at hf hg
  primrec

@[primrec]
lemma primrec_and (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x ⋏ g x :=
  Primrec.encode_iff.mp <| primrec_binary 2 hf hg

@[primrec]
lemma primrec_or (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x ⋎ g x :=
  Primrec.encode_iff.mp <| primrec_binary 3 hf hg

@[primrec]
lemma primrec_imp (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x 🡒 g x :=
  Primrec.encode_iff.mp <| primrec_binary 4 hf hg

@[primrec]
lemma primrec_box (hf : Primrec f) : Primrec fun x ↦ □(f x) := by
  have hf := Primrec.encode_iff.mpr hf
  exact Primrec.encode_iff.mp <| show Primrec fun x ↦ 5 * encode (f x) + 5 by primrec

private lemma primrec_list_rec {s : Formula α} {c : Formula α → Formula α → Formula α}
    (hc : Primrec₂ c) : Primrec fun l : List (Formula α) ↦
      (l.rec s fun A l' ih ↦ l'.casesOn A fun _ _ ↦ c A ih : Formula α) := by
  apply Primrec.list_rec (h := fun _ x ↦ x.2.1.casesOn x.1 fun _ _ ↦ c x.1 x.2.2)
    .id (.const s)
  have h : Primrec fun x : List (Formula α) × Formula α × List (Formula α) × Formula α ↦ x.2.1 :=
    Primrec.fst.comp .snd
  exact Primrec.list_casesOn (h := fun x _ ↦ c x.2.1 x.2.2.2) (Primrec.fst.comp <|
    Primrec.snd.comp .snd) h
    ((hc.comp h (Primrec.snd.comp <| Primrec.snd.comp .snd)).comp .fst).to₂

lemma primrec_conj₂ : Primrec fun l : List (Formula α) ↦ ⋀l := by
  apply (primrec_list_rec (s := ⊤) (primrec_and .fst .snd)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons A l ih => cases l <;> simp_all

lemma primrec_disj₂ : Primrec fun l : List (Formula α) ↦ ⋁l := by
  apply (primrec_list_rec (s := ⊥) (primrec_or .fst .snd)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons A l ih => cases l <;> simp_all

end

/-! ### Recursion -/

section

variable {γ σ : Type*} [Primcodable γ] [Primcodable σ]

/-- A function defined by recursion on formulas from primitive recursive functions is primitive
recursive. -/
theorem primrec₂_of_rec {f : γ → Formula α → σ} {g₁ g₂ g₃ : γ → (Formula α × Formula α) × σ × σ → σ}
    {g₄ : γ → Formula α × σ → σ} (hatom : Primrec₂ fun x a ↦ f x #a)
    (hfalsum : Primrec fun x ↦ f x ⊥) (hg₁ : Primrec₂ g₁) (hg₂ : Primrec₂ g₂) (hg₃ : Primrec₂ g₃)
    (hg₄ : Primrec₂ g₄) (hand : ∀ x A B, f x (A ⋏ B) = g₁ x ((A, B), f x A, f x B))
    (hor : ∀ x A B, f x (A ⋎ B) = g₂ x ((A, B), f x A, f x B))
    (himp : ∀ x A B, f x (A 🡒 B) = g₃ x ((A, B), f x A, f x B))
    (hbox : ∀ x A, f x (□A) = g₄ x (A, f x A)) : Primrec₂ f := by
  let F (m : ℕ) : Formula α := Denumerable.ofNat (Formula α) m
  let G₂ (k : ℕ) (x : γ) (y : (Formula α × Formula α) × σ × σ) : σ :=
    if k = 1 then g₁ x y else if k = 2 then g₂ x y else g₃ x y
  let G (x : γ) (l : List σ) : Option σ := l.length.casesOn (some (f x ⊥)) fun n ↦
    if n % 5 = 0 then some (f x #(Denumerable.ofNat α (n / 5)))
    else if n % 5 = 4 then l[n / 5]?.map fun s ↦ g₄ x (F (n / 5), s)
    else l[(n / 5).unpair.1]?.bind fun s ↦ l[(n / 5).unpair.2]?.map fun t ↦
      G₂ (n % 5) x ((F (n / 5).unpair.1, F (n / 5).unpair.2), s, t)
  have hF : Primrec F := Primrec.ofNat _
  have hG : Primrec₂ G := by
    have h₁ : Primrec fun n ↦ n / 5 := by primrec
    have h₂ : Primrec fun n ↦ (n / 5).unpair := by primrec
    have h₃ (k : ℕ) : PrimrecPred fun n ↦ n % 5 = k := by primrec
    have h₄ : Primrec fun n ↦ (F (n / 5).unpair.1, F (n / 5).unpair.2) :=
      .pair (hF.comp <| Primrec.fst.comp h₂) (hF.comp <| Primrec.snd.comp h₂)
    have h₅ : Primrec₂ fun (y : (γ × List σ) × ℕ) s ↦ g₄ y.1.1 (F (y.2 / 5), s) :=
      hg₄.comp (Primrec.fst.comp <| Primrec.fst.comp .fst) <|
        .pair (hF.comp <| h₁.comp <| Primrec.snd.comp .fst) .snd
    have h₆ : Primrec₂ fun (y : ((γ × List σ) × ℕ) × σ) t ↦ G₂ (y.1.2 % 5) y.1.1.1
        ((F (y.1.2 / 5).unpair.1, F (y.1.2 / 5).unpair.2), y.2, t) := by
      have h₇ : Primrec fun z : (((γ × List σ) × ℕ) × σ) × σ ↦ z.1.1.1.1 :=
        Primrec.fst.comp <| Primrec.fst.comp <| Primrec.fst.comp .fst
      have h₈ : Primrec fun z : (((γ × List σ) × ℕ) × σ) × σ ↦ z.1.1.2 :=
        Primrec.snd.comp <| Primrec.fst.comp .fst
      have h₉ := (h₄.comp h₈).pair <| (Primrec.snd.comp .fst).pair .snd
      exact .ite ((h₃ 1).comp h₈) (hg₁.comp h₇ h₉) <|
        .ite ((h₃ 2).comp h₈) (hg₂.comp h₇ h₉) (hg₃.comp h₇ h₉)
    have h₇ : Primrec fun y : (γ × List σ) × ℕ ↦ y.1.2 := Primrec.snd.comp .fst
    exact Primrec.nat_casesOn (Primrec.list_length.comp .snd)
      (Primrec.option_some.comp <| hfalsum.comp .fst) <| .ite ((h₃ 0).comp .snd)
        (Primrec.option_some.comp <| hatom.comp (Primrec.fst.comp .fst) <|
          (Primrec.ofNat α).comp <| h₁.comp .snd) <|
        .ite ((h₃ 4).comp .snd) (.option_map (Primrec.list_getElem?.comp h₇ (h₁.comp .snd)) h₅) <|
        .option_bind (Primrec.list_getElem?.comp h₇ <| Primrec.fst.comp <| h₂.comp .snd) <|
        .option_map (Primrec.list_getElem?.comp (h₇.comp .fst) <| Primrec.snd.comp <| h₂.comp <|
          Primrec.snd.comp .fst) h₆
  have h : Primrec₂ fun x n ↦ f x (F n) := by
    apply Primrec.nat_strong_rec _ hG
    intro x n
    rcases n with - | n
    · simp [G, F, ofNat_eq, ofNat]
    have h₀ : n / 5 < n + 1 := by omega
    have h₁ : (n / 5).unpair.1 < n + 1 := (Nat.unpair_left_le _).trans_lt h₀
    have h₂ : (n / 5).unpair.2 < n + 1 := (Nat.unpair_right_le _).trans_lt h₀
    have h₃ : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    have h₄ : F (n + 1) = ofNat (n + 1) := rfl
    rcases h₃ with h₃ | h₃ | h₃ | h₃ | h₃ <;>
      simp [G, G₂, h₀, h₁, h₂, h₃, h₄, ofNat, hand, hor, himp, hbox] <;> rfl
  exact (h.comp .fst (Primrec.encode.comp .snd)).of_eq fun x ↦ by simp [F]

end

end FFL.IntuitionisticProvabilityLogic.Formula

end
