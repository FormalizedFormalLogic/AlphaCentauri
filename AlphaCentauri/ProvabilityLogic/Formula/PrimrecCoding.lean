module

public import Foundation.ProvabilityLogic.Formula
public import Foundation.Vorspiel.Computability.Primrec

/-!
# Coding of modal formulas

A bijection between the modal formulas with countably infinitely many propositional variables and
`ℕ`, for which the connectives and the functions defined by recursion on formulas are primitive
recursive.
-/

@[expose] public section

namespace FFL.ProvabilityLogic.Formula

open Encodable Denumerable

variable {α : Type*} [Denumerable α]

/-- The code of a formula. -/
def toNat : Formula α → ℕ
  | ⊥     => 0
  | #a    => 3 * encode a + 1
  | A 🡒 B => 3 * Nat.pair A.toNat B.toNat + 2
  | □A    => 3 * A.toNat + 3

/-- The formula with a given code. -/
def ofNat : ℕ → Formula α
  | 0     => ⊥
  | n + 1 =>
    have h : n / 3 < n + 1 := Nat.lt_succ_of_le <| Nat.div_le_self _ _
    have : (n / 3).unpair.1 < n + 1 := (Nat.unpair_left_le _).trans_lt h
    have : (n / 3).unpair.2 < n + 1 := (Nat.unpair_right_le _).trans_lt h
    match n % 3 with
    | 0 => #(Denumerable.ofNat α (n / 3))
    | 1 => ofNat (n / 3).unpair.1 🡒 ofNat (n / 3).unpair.2
    | _ => □(ofNat (n / 3))

lemma ofNat_toNat (A : Formula α) : ofNat A.toNat = A := by
  have h (m r : ℕ) (hr : r < 3) : (3 * m + r) / 3 = m ∧ (3 * m + r) % 3 = r := by omega
  induction A with
  | falsum => simp [toNat, ofNat]
  | atom a =>
    obtain ⟨h₁, h₂⟩ := h (encode a) 0 (by omega)
    simp_all [toNat, ofNat]
  | imp A B ihA ihB =>
    obtain ⟨h₁, h₂⟩ := h (Nat.pair A.toNat B.toNat) 1 (by omega)
    change ofNat (3 * Nat.pair A.toNat B.toNat + 1 + 1) = _
    simp [ofNat, h₁, h₂, ihA, ihB]
  | box A ih =>
    obtain ⟨h₁, h₂⟩ := h A.toNat 2 (by omega)
    change ofNat (3 * A.toNat + 2 + 1) = _
    simp [ofNat, h₁, h₂, ih]

lemma toNat_ofNat (n : ℕ) : (ofNat n : Formula α).toNat = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with - | n
    · simp [ofNat, toNat]
    have h : n / 3 < n + 1 := by omega
    have h₁ := ih _ h
    have h₂ := ih _ <| (Nat.unpair_left_le _).trans_lt h
    have h₃ := ih _ <| (Nat.unpair_right_le _).trans_lt h
    rw [ofNat]
    split
    · simp only [toNat, encode_ofNat]
      omega
    · change 3 * Nat.pair _ _ + 2 = _
      rw [h₂, h₃, Nat.pair_unpair]
      omega
    · change 3 * _ + 3 = _
      rw [h₁]
      grind

instance : Denumerable (Formula α) := Denumerable.mk' ⟨toNat, ofNat, ofNat_toNat, toNat_ofNat⟩

lemma encode_eq : (encode : Formula α → ℕ) = toNat := rfl

lemma ofNat_eq : Denumerable.ofNat (Formula α) = ofNat := rfl

/-! ### Connectives -/

section

variable {γ : Type*} [Primcodable γ] {f g : γ → Formula α}

@[primrec]
lemma primrec_atom {f : γ → α} (hf : Primrec f) : Primrec fun x ↦ #(f x) :=
  Primrec.encode_iff.mp <| show Primrec fun x ↦ 3 * encode (f x) + 1 by primrec

@[primrec]
lemma primrec_imp (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x 🡒 g x := by
  replace hf := Primrec.encode_iff.mpr hf
  replace hg := Primrec.encode_iff.mpr hg
  exact Primrec.encode_iff.mp <|
    show Primrec fun x ↦ 3 * Nat.pair (encode (f x)) (encode (g x)) + 2 by primrec

@[primrec]
lemma primrec_box (hf : Primrec f) : Primrec fun x ↦ □(f x) := by
  replace hf := Primrec.encode_iff.mpr hf
  exact Primrec.encode_iff.mp <| show Primrec fun x ↦ 3 * encode (f x) + 3 by primrec

@[primrec]
lemma primrec_neg (hf : Primrec f) : Primrec fun x ↦ ∼(f x) := primrec_imp hf <| .const ⊥

@[primrec]
lemma primrec_and (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x ⋏ g x :=
  primrec_neg <| primrec_imp hf <| primrec_neg hg

@[primrec]
lemma primrec_or (hf : Primrec f) (hg : Primrec g) : Primrec fun x ↦ f x ⋎ g x :=
  primrec_imp (primrec_neg hf) hg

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

lemma primrec_boxItr {γ : Type*} [Primcodable γ] {n : γ → ℕ} {f : γ → Formula α} (hn : Primrec n)
    (hf : Primrec f) : Primrec fun x ↦ □^[n x](f x) :=
  Primrec.nat_iterate hn hf (h := fun _ A ↦ □A) (primrec_box .snd)

end

/-! ### Recursion -/

section

variable {γ σ : Type*} [Primcodable γ] [Primcodable σ]

/-- A function defined by recursion on formulas from primitive recursive functions is primitive
recursive. -/
theorem primrec₂_of_rec {f : γ → Formula α → σ} {g₁ : γ → (Formula α × Formula α) × σ × σ → σ}
    {g₂ : γ → Formula α × σ → σ} (hatom : Primrec₂ fun x a ↦ f x #a)
    (hfalsum : Primrec fun x ↦ f x ⊥) (hg₁ : Primrec₂ g₁) (hg₂ : Primrec₂ g₂)
    (himp : ∀ x A B, f x (A 🡒 B) = g₁ x ((A, B), f x A, f x B))
    (hbox : ∀ x A, f x (□A) = g₂ x (A, f x A)) : Primrec₂ f := by
  let F (m : ℕ) : Formula α := Denumerable.ofNat (Formula α) m
  let G (x : γ) (l : List σ) : Option σ := l.length.casesOn (some (f x ⊥)) fun n ↦
    if n % 3 = 0 then some (f x #(Denumerable.ofNat α (n / 3)))
    else if n % 3 = 1 then l[(n / 3).unpair.1]?.bind fun s ↦ l[(n / 3).unpair.2]?.map fun t ↦
      g₁ x ((F (n / 3).unpair.1, F (n / 3).unpair.2), s, t)
    else l[n / 3]?.map fun s ↦ g₂ x (F (n / 3), s)
  have hF : Primrec F := Primrec.ofNat _
  have hG : Primrec₂ G := by
    have h₁ : Primrec fun n ↦ n / 3 := by primrec
    have h₂ : Primrec fun n ↦ (n / 3).unpair := by primrec
    have h₃ (k : ℕ) : PrimrecPred fun n ↦ n % 3 = k := by primrec
    have h₄ : Primrec fun n ↦ (F (n / 3).unpair.1, F (n / 3).unpair.2) :=
      .pair (hF.comp <| Primrec.fst.comp h₂) (hF.comp <| Primrec.snd.comp h₂)
    have h₅ : Primrec₂ fun (y : (γ × List σ) × ℕ) s ↦ g₂ y.1.1 (F (y.2 / 3), s) :=
      hg₂.comp (Primrec.fst.comp <| Primrec.fst.comp .fst) <|
        .pair (hF.comp <| h₁.comp <| Primrec.snd.comp .fst) .snd
    have h₆ : Primrec₂ fun (y : ((γ × List σ) × ℕ) × σ) t ↦ g₁ y.1.1.1
        ((F (y.1.2 / 3).unpair.1, F (y.1.2 / 3).unpair.2), y.2, t) :=
      hg₁.comp (Primrec.fst.comp <| Primrec.fst.comp <| Primrec.fst.comp .fst) <|
        (h₄.comp <| Primrec.snd.comp <| Primrec.fst.comp .fst).pair <|
          (Primrec.snd.comp .fst).pair .snd
    have h₇ : Primrec fun y : (γ × List σ) × ℕ ↦ y.1.2 := Primrec.snd.comp .fst
    exact Primrec.nat_casesOn (Primrec.list_length.comp .snd)
      (Primrec.option_some.comp <| hfalsum.comp .fst) <| .ite ((h₃ 0).comp .snd)
        (Primrec.option_some.comp <| hatom.comp (Primrec.fst.comp .fst) <|
          (Primrec.ofNat α).comp <| h₁.comp .snd) <|
        .ite ((h₃ 1).comp .snd)
          (.option_bind (Primrec.list_getElem?.comp h₇ <| Primrec.fst.comp <| h₂.comp .snd) <|
            .option_map (Primrec.list_getElem?.comp (h₇.comp .fst) <| Primrec.snd.comp <|
              h₂.comp <| Primrec.snd.comp .fst) h₆) <|
          .option_map (Primrec.list_getElem?.comp h₇ <| h₁.comp .snd) h₅
  have h : Primrec₂ fun x n ↦ f x (F n) := by
    apply Primrec.nat_strong_rec _ hG
    intro x n
    rcases n with - | n
    · simp [G, F, ofNat_eq, ofNat]
    have h₀ : n / 3 < n + 1 := by omega
    have h₁ : (n / 3).unpair.1 < n + 1 := (Nat.unpair_left_le _).trans_lt h₀
    have h₂ : (n / 3).unpair.2 < n + 1 := (Nat.unpair_right_le _).trans_lt h₀
    have h₃ : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    have h₄ : F (n + 1) = ofNat (n + 1) := rfl
    rcases h₃ with h₃ | h₃ | h₃ <;>
      simp [G, h₀, h₁, h₂, h₃, h₄, ofNat, himp, hbox] <;> rfl
  exact (h.comp .fst (Primrec.encode.comp .snd)).of_eq fun x ↦ by simp [F]

end

lemma primrec_boxdotTranslate : Primrec (boxdotTranslate (α := α)) := by
  have h : Primrec₂ fun (_ : Unit) (A : Formula α) ↦ Aᵇ := by
    apply primrec₂_of_rec (g₁ := fun _ x ↦ x.2.1 🡒 x.2.2) (g₂ := fun _ x ↦ x.2 ⋏ □x.2)
    · exact primrec_atom .snd
    · exact .const ⊥
    · exact primrec_imp (Primrec.fst.comp <| Primrec.snd.comp .snd)
        (Primrec.snd.comp <| Primrec.snd.comp .snd)
    · exact primrec_and (Primrec.snd.comp .snd) (primrec_box <| Primrec.snd.comp .snd)
    all_goals intros; rfl
  exact h.comp (.const ()) .id

/-- The formulas `B` such that `□B` is a subformula, with repetitions. -/
def boxedSubfmls : Formula α → List (Formula α)
  | #_    => []
  | ⊥     => []
  | A 🡒 B => A.boxedSubfmls ++ B.boxedSubfmls
  | □A    => A :: A.boxedSubfmls

omit [Denumerable α] in
@[simp, grind =]
lemma mem_boxedSubfmls [DecidableEq α] {A B : Formula α} :
    B ∈ A.boxedSubfmls ↔ □B ∈ A.subfmls := by
  induction A <;> simp_all [boxedSubfmls, subfmls]

lemma primrec_boxedSubfmls : Primrec (boxedSubfmls (α := α)) := by
  have h : Primrec₂ fun (_ : Unit) (A : Formula α) ↦ A.boxedSubfmls := by
    apply primrec₂_of_rec (g₁ := fun _ x ↦ x.2.1 ++ x.2.2) (g₂ := fun _ x ↦ x.1 :: x.2)
    · exact .const []
    · exact .const []
    · exact Primrec.list_append.comp (Primrec.fst.comp <| Primrec.snd.comp .snd)
        (Primrec.snd.comp <| Primrec.snd.comp .snd)
    · exact Primrec.list_cons.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
    all_goals intros; rfl
  exact h.comp (.const ()) .id

end FFL.ProvabilityLogic.Formula

end
