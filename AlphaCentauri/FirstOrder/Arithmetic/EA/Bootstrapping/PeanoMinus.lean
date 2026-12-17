module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.UniformlyProvable
/-! # Computations with numerals provable in `𝗣𝗔⁻`, in models of `𝗘𝗔` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic
namespace EA
namespace Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder Arithmetic Theory.ElementaryPresented

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {k l m : ℕ}

section rew

/-- Substituting the numerals of `w` into the term `u` gives the numeral of `a`. -/
def IsNumeralInstance (w : Fin m → V) (u : ArithmeticSemiterm Empty m) (a : V) : Prop :=
  IsSemiterm ℒₒᵣ (m : V) ((⌜(Rew.emb u : SyntacticSemiterm ℒₒᵣ m)⌝ : ℕ) : V) ∧
    termSubst ℒₒᵣ (matrixToVec fun j ↦ numeral (w j))
      ((⌜(Rew.emb u : SyntacticSemiterm ℒₒᵣ m)⌝ : ℕ) : V) = numeral a

namespace IsNumeralInstance

variable (w : Fin m → V)

lemma bvar (a : Fin m) : IsNumeralInstance w #a (w a) := by
  rw [IsNumeralInstance, natCast_quote_bvar]
  exact ⟨by simp, by simp [matrixToVec_nth]⟩

lemma bvar_of_eq (a : Fin m) {b : V} (h : w a = b) : IsNumeralInstance w #a b :=
  h ▸ bvar w a

lemma bvar_add_one (a : Fin m) (ha : 0 < w a) : IsNumeralInstance w ‘#a + 1’ (w a + 1) := by
  rw [IsNumeralInstance, natCast_quote_bvar_add_one, numeral_succ_pos ha]
  have h₁ : IsUTerm ℒₒᵣ (^#(a : V) : V) := by simp
  have h₂ : IsUTerm ℒₒᵣ (𝟏 : V) := by simpa using numeral_uterm (1 : V)
  constructor
  · simp [qqAdd]
  · rw [termSubst_qqAdd h₁ h₂]
    simp [matrixToVec_nth, qqOne_eq_qqFunc]

lemma numeral (c : ℕ) {a : V} (ha : (c : V) = a) : IsNumeralInstance w ↑c a := by
  rw [IsNumeralInstance, natCast_quote_numeral, ha]
  exact ⟨numeral_semiterm _ _, numeral_substs (isSemitermVec_numerals w 0) _⟩

end IsNumeralInstance

/-- The instance by the numerals of `w` of `φ` with the terms `u` substituted, when each `u i`
becomes the numeral of `g i`. -/
lemma substNumerals_natCast_quote_rew_subst (w : Fin m → V) (φ : ArithmeticSemisentence k)
    (u : Fin k → ArithmeticSemiterm Empty m) {g : Fin k → V}
    (hu : ∀ i, IsNumeralInstance w (u i) (g i)) :
    substNumerals ((⌜Rew.subst u ▹ φ⌝ : ℕ) : V) w = substNumerals ((⌜φ⌝ : ℕ) : V) g := by
  rw [substNumerals, subst_natCast_quote_rew_subst φ u (fun _ ↦ rfl) (fun i ↦ (hu i).1)
    (isSemitermVec_numerals w 0)]
  simp only [fun i ↦ (hu i).2]
  rfl

end rew

variable {T : ArithmeticTheory} [T.ElementaryPresented]

namespace UniformlyProvable

variable {P : (Fin k → V) → Prop}

lemma rew_subst {φ : ArithmeticSemisentence l} {u : Fin l → ArithmeticSemiterm Empty m}
    {f : Fin m → (Fin k → V) → V} {g : Fin l → (Fin k → V) → V}
    (h : UniformlyProvable T P fun v ↦ substNumerals ((⌜Rew.subst u ▹ φ⌝ : ℕ) : V) fun i ↦ f i v)
    (hu : ∀ v, P v → ∀ i, IsNumeralInstance (fun j ↦ f j v) (u i) (g i v)) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ g i v :=
  h.congr fun v hv ↦ substNumerals_natCast_quote_rew_subst _ φ u (hu v hv)

lemma of_provable_rew_subst {φ : ArithmeticSemisentence l} {u : Fin l → ArithmeticSemiterm Empty m}
    (h : T ⊢ ∀¹* (Rew.subst u ▹ φ)) {f : Fin m → (Fin k → V) → V}
    (hf : ∀ i, LocallyDelta0Function (f i)) {g : Fin l → (Fin k → V) → V}
    (hu : ∀ v, P v → ∀ i, IsNumeralInstance (fun j ↦ f j v) (u i) (g i v)) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ g i v :=
  rew_subst (substNumerals_of_provable _ h hf) hu

lemma to_rew_subst {φ : ArithmeticSemisentence l} {u : Fin l → ArithmeticSemiterm Empty m}
    {f : Fin m → (Fin k → V) → V} {g : Fin l → (Fin k → V) → V}
    (h : UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ g i v)
    (hu : ∀ v, P v → ∀ i, IsNumeralInstance (fun j ↦ f j v) (u i) (g i v)) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜Rew.subst u ▹ φ⌝ : ℕ) : V) fun i ↦ f i v :=
  h.congr fun v hv ↦ (substNumerals_natCast_quote_rew_subst _ φ u (hu v hv)).symm

end UniformlyProvable

open UniformlyProvable

variable [𝗣𝗔⁻ ⪯ T]

omit [T.ElementaryPresented] in
lemma provable_of_models_PeanoMinus {σ : ArithmeticSentence}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻], M↓[ℒₒᵣ] ⊧ σ) : T ⊢ σ :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  Arithmetic.complete.{0} T _ fun M _ hM ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hM
    exact h M

/-- `n = n` for the numeral of each `n`. -/
theorem numeral_eq :
    UniformlyProvable T (fun _ ↦ True) fun v : Fin 1 → V ↦
      substNumerals ((⌜(“x y. x = y” : ArithmeticSemisentence 2)⌝ : ℕ) : V) ![v 0, v 0] := by
  have : T ⊢ ∀¹* (Rew.subst (![#0, #0] : Fin 2 → ArithmeticSemiterm Empty 1) ▹
      (“x y. x = y” : ArithmeticSemisentence 2)) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by simp [models_iff]
  apply rew_subst (substNumerals_of_provable (f := fun i v ↦ v i) _ this LocallyDelta0Function.var)
  intro v _ i
  match i with
  | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
  | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)

open LocallyDelta0Function in
/-- `n + m = n + m`, the right side being the numeral of the sum. -/
theorem numeral_add :
    UniformlyProvable T (fun _ ↦ True) fun v : Fin 2 → V ↦
      substNumerals ((⌜(“x y z. x + y = z” : ArithmeticSemisentence 3)⌝ : ℕ) : V)
        ![v 0, v 1, v 0 + v 1] := by
  set φ : ArithmeticSemisentence 3 := “x y z. x + y = z”
  have hf : ∀ i, LocallyDelta0Function fun v : Fin 2 → V ↦ ![v 1, v 0, v 1 + v 0] i := by
    intro i
    match i with
    | 0 => exact var 1
    | 1 => exact var 0
    | 2 => exact add.comp₂ (var 1) (var 0)
  have hchain : UniformlyProvable T (fun _ ↦ True) fun v : Fin 2 → V ↦
      substNumerals ((⌜φ⌝ : ℕ) : V) ![v 1, v 0, v 1 + v 0] := by
    apply UniformlyProvable.mono (P := fun v : Fin 2 → V ↦ ∀ y < v 0, True) _
      fun _ _ _ _ ↦ trivial
    apply chain_of_pos (P := fun _ ↦ True) (substNumerals_locallyDelta0 _ hf)
      (fun _ ↦ isFormula_substNumerals_natCast_quote φ _)
    -- `n + 0 = n`
    · have : T ⊢ ∀¹* (Rew.subst
          (![#0, ↑(0 : ℕ), #0] : Fin 3 → ArithmeticSemiterm Empty 1) ▹ φ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by simp [φ, models_iff]
      apply of_provable_rew_subst this (f := fun i p ↦ p i) var
      intro p _ i
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
      | 1 => exact IsNumeralInstance.numeral _ 0 (by simp)
      | 2 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    -- `n + 1 = n + 1`, split at `n = 0`
    · apply cases fun p ↦ p 0 = 0
      · have : T ⊢ ∀¹* (Rew.subst
            (![↑(0 : ℕ), ↑(1 : ℕ), ↑(1 : ℕ)] : Fin 3 → ArithmeticSemiterm Empty 0) ▹ φ) :=
          provable_of_models_PeanoMinus fun M _ _ ↦ by simp [φ, models_iff]
        apply of_provable_rew_subst this (f := ![]) nofun
        intro p hp i
        match i with
        | 0 => exact IsNumeralInstance.numeral _ 0 (by simp [hp.2])
        | 1 => exact IsNumeralInstance.numeral _ 1 (by simp)
        | 2 => exact IsNumeralInstance.numeral _ 1 (by simp [hp.2])
      · have : T ⊢ ∀¹* (Rew.subst
            (![#0, ↑(1 : ℕ), ‘#0 + 1’] : Fin 3 → ArithmeticSemiterm Empty 1) ▹ φ) :=
          provable_of_models_PeanoMinus fun M _ _ ↦ by simp [φ, models_iff]
        apply of_provable_rew_subst this (f := fun i p ↦ p i) var
        intro p hp i
        have hp : 0 < p 0 := pos_iff_ne_zero.mpr hp.2
        match i with
        | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
        | 1 => exact IsNumeralInstance.numeral _ 1 (by simp)
        | 2 => exact IsNumeralInstance.bvar_add_one p 0 hp
    -- `x + y = z → x + (y + 1) = z + 1`
    · have : T ⊢ ∀¹* (φ 🡒 Rew.subst
          (![#0, ‘#1 + 1’, ‘#2 + 1’] : Fin 3 → ArithmeticSemiterm Empty 3) ▹ φ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by
          simpa [φ, models_iff] using fun (e : Fin 3 → M) (h : e 0 + e 1 = e 2) ↦ by
            rw [← add_assoc, h]
      apply (substNumerals_of_provable _ this hf).congr
      intro v hv
      set w : Fin 3 → V := ![v 1, v 0, v 1 + v 0]
      rw [substNumerals_natCast_quote_imply, substNumerals_natCast_quote_rew_subst w _ _
        (g := ![v 1, v 0 + 1, v 1 + v 0 + 1])]
      · simp [w, add_assoc]
      · intro i
        match i with
        | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp [w])
        | 1 => simpa [w] using IsNumeralInstance.bvar_add_one w 1 (by simpa [w] using hv.1)
        | 2 => simpa [w] using IsNumeralInstance.bvar_add_one w 2 (by simp [w, hv.1])
  apply (hchain.comp (f := ![fun v ↦ v 1, fun v ↦ v 0]) fun i ↦ by
    match i with
    | 0 => exact var 1
    | 1 => exact var 0) |>.congr
  intro v _
  simp

open LocallyDelta0Function in
/-- `n * m = n * m`, the right side being the numeral of the product. -/
theorem numeral_mul :
    UniformlyProvable T (fun _ ↦ True) fun v : Fin 2 → V ↦
      substNumerals ((⌜(“x y z. x * y = z” : ArithmeticSemisentence 3)⌝ : ℕ) : V)
        ![v 0, v 1, v 0 * v 1] := by
  set φ : ArithmeticSemisentence 3 := “x y z. x * y = z”
  set ψ : ArithmeticSemisentence 3 := “x y z. x + y = z”
  have hf : ∀ i, LocallyDelta0Function fun v : Fin 2 → V ↦ ![v 1, v 0, v 1 * v 0] i := by
    intro i
    match i with
    | 0 => exact var 1
    | 1 => exact var 0
    | 2 => exact mul.comp₂ (var 1) (var 0)
  have hchain : UniformlyProvable T (fun _ ↦ True) fun v : Fin 2 → V ↦
      substNumerals ((⌜φ⌝ : ℕ) : V) ![v 1, v 0, v 1 * v 0] := by
    apply UniformlyProvable.mono (P := fun v : Fin 2 → V ↦ ∀ y < v 0, True) _
      fun _ _ _ _ ↦ trivial
    apply chain_of_pos (P := fun _ ↦ True) (substNumerals_locallyDelta0 _ hf)
      (fun _ ↦ isFormula_substNumerals_natCast_quote φ _)
    -- `n * 0 = 0`
    · have : T ⊢ ∀¹* (Rew.subst
          (![#0, ↑(0 : ℕ), ↑(0 : ℕ)] : Fin 3 → ArithmeticSemiterm Empty 1) ▹ φ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by simp [φ, models_iff]
      apply of_provable_rew_subst this (f := fun i p ↦ p i) var
      intro p _ i
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
      | 1 => exact IsNumeralInstance.numeral _ 0 (by simp)
      | 2 => exact IsNumeralInstance.numeral _ 0 (by simp)
    -- `n * 1 = n`
    · have : T ⊢ ∀¹* (Rew.subst
          (![#0, ↑(1 : ℕ), #0] : Fin 3 → ArithmeticSemiterm Empty 1) ▹ φ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by simp [φ, models_iff]
      apply of_provable_rew_subst this (f := fun i p ↦ p i) var
      intro p _ i
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
      | 1 => exact IsNumeralInstance.numeral _ 1 (by simp)
      | 2 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    -- `z + x = w → x * y = z → x * (y + 1) = w`
    · have : T ⊢ ∀¹* (Rew.subst (![#2, #0, #3] : Fin 3 → ArithmeticSemiterm Empty 4) ▹ ψ 🡒
          Rew.subst (![#0, #1, #2] : Fin 3 → ArithmeticSemiterm Empty 4) ▹ φ 🡒
          Rew.subst (![#0, ‘#1 + 1’, #3] : Fin 3 → ArithmeticSemiterm Empty 4) ▹ φ) :=
        provable_of_models_PeanoMinus fun M _ _ ↦ by
          simpa [φ, ψ, models_iff] using
            fun (e : Fin 4 → M) (h₁ : e 2 + e 0 = e 3) (h₂ : e 0 * e 1 = e 2) ↦ by
              rw [mul_add_one, h₂, h₁]
      have hg : ∀ i, LocallyDelta0Function fun v : Fin 2 → V ↦
          ![v 1, v 0, v 1 * v 0, v 1 * v 0 + v 1] i := by
        intro i
        match i with
        | 0 => exact var 1
        | 1 => exact var 0
        | 2 => exact mul.comp₂ (var 1) (var 0)
        | 3 => exact add.comp₂ (mul.comp₂ (var 1) (var 0)) (var 1)
      have hadd := (numeral_add (T := T)).comp
        (f := (![fun v ↦ v 1 * v 0, fun v ↦ v 1] : Fin 2 → (Fin 2 → V) → V))
        fun i ↦ by
          match i with
          | 0 => exact mul.comp₂ (var 1) (var 0)
          | 1 => exact var 1
      apply (of_provable_imp this hg <| hadd.mono (fun _ _ ↦ trivial) |>.congr fun v _ ↦ ?_).congr
      · intro v hv
        set w : Fin 4 → V := ![v 1, v 0, v 1 * v 0, v 1 * v 0 + v 1]
        rw [substNumerals_natCast_quote_imply, substNumerals_natCast_quote_rew_subst w _ _
          (g := ![v 1, v 0, v 1 * v 0]), substNumerals_natCast_quote_rew_subst w _ _
          (g := ![v 1, v 0 + 1, v 1 * v 0 + v 1])]
        · simp [mul_add_one]
        · intro i
          match i with
          | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp [w])
          | 1 => simpa [w] using IsNumeralInstance.bvar_add_one w 1 (by simpa [w] using hv.1)
          | 2 => exact IsNumeralInstance.bvar_of_eq _ 3 (by simp [w])
        · intro i
          match i with
          | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp [w])
          | 1 => exact IsNumeralInstance.bvar_of_eq _ 1 (by simp [w])
          | 2 => exact IsNumeralInstance.bvar_of_eq _ 2 (by simp [w])
      · set w : Fin 4 → V := ![v 1, v 0, v 1 * v 0, v 1 * v 0 + v 1]
        rw [substNumerals_natCast_quote_rew_subst w _ _ (g := ![v 1 * v 0, v 1, v 1 * v 0 + v 1])]
        · simp [ψ]
        · intro i
          match i with
          | 0 => exact IsNumeralInstance.bvar_of_eq _ 2 (by simp [w])
          | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp [w])
          | 2 => exact IsNumeralInstance.bvar_of_eq _ 3 (by simp [w])
  apply (hchain.comp (f := ![fun v ↦ v 1, fun v ↦ v 0]) fun i ↦ by
    match i with
    | 0 => exact var 1
    | 1 => exact var 0) |>.congr
  intro v _
  simp

open LocallyDelta0Function in
/-- `n < m` for the numerals of `n < m`. -/
theorem numeral_lt :
    UniformlyProvable T (fun v ↦ v 0 < v 1) fun v : Fin 2 → V ↦
      substNumerals ((⌜(“x y. x < y” : ArithmeticSemisentence 2)⌝ : ℕ) : V) ![v 0, v 1] := by
  set ψ : ArithmeticSemisentence 3 := “x y z. x + y = z”
  -- `d + n = z → z + 1 = m → n < m` with `d = m - (n + 1)`
  have : T ⊢ ∀¹* (Rew.subst (![#1, #0, #2] : Fin 3 → ArithmeticSemiterm Empty 4) ▹ ψ 🡒
      Rew.subst (![#2, ↑(1 : ℕ), #3] : Fin 3 → ArithmeticSemiterm Empty 4) ▹ ψ 🡒
      Rew.subst (![#0, #3] : Fin 2 → ArithmeticSemiterm Empty 4) ▹
        (“x y. x < y” : ArithmeticSemisentence 2)) :=
    provable_of_models_PeanoMinus fun M _ _ ↦ by
      simpa [ψ, models_iff] using
        fun (e : Fin 4 → M) (h₁ : e 1 + e 0 = e 2) (h₂ : e 2 + 1 = e 3) ↦ by
          rw [← h₂, ← h₁]
          exact lt_of_le_of_lt le_add_self (lt_add_one _)
  set d : (Fin 2 → V) → V := fun v ↦ v 1 - (v 0 + 1)
  have hd : LocallyDelta0Function d := LocallyDelta0Function.sub.comp₂ (var 1) (add_one (var 0))
  have hg : ∀ i, LocallyDelta0Function fun v : Fin 2 → V ↦
      ![v 0, d v, d v + v 0, d v + v 0 + 1] i := by
    intro i
    match i with
    | 0 => exact var 0
    | 1 => exact hd
    | 2 => exact add.comp₂ hd (var 0)
    | 3 => exact add_one (add.comp₂ hd (var 0))
  have h₁ := (numeral_add (T := T)).comp
    (f := (![d, fun v ↦ v 0] : Fin 2 → (Fin 2 → V) → V)) fun i ↦ by
      match i with
      | 0 => exact hd
      | 1 => exact var 0
  have h₂ := (numeral_add (T := T)).comp
    (f := (![fun v ↦ d v + v 0, fun _ ↦ 1] : Fin 2 → (Fin 2 → V) → V)) fun i ↦ by
      match i with
      | 0 => exact add.comp₂ hd (var 0)
      | 1 => exact const 1
  have := of_provable_imp₂ (P := fun v ↦ v 0 < v 1) this hg
    ((h₁.mono fun _ _ ↦ trivial).to_rew_subst fun v _ i ↦ by
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 1 (by simp)
      | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
      | 2 => exact IsNumeralInstance.bvar _ 2)
    ((h₂.mono fun _ _ ↦ trivial).to_rew_subst fun v _ i ↦ by
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 2 (by simp)
      | 1 => exact IsNumeralInstance.numeral _ 1 Nat.cast_one
      | 2 => exact IsNumeralInstance.bvar _ 3)
  apply this.rew_subst
  intro v hv i
  have hm : d v + v 0 + 1 = v 1 := by
    simpa [d, add_assoc] using sub_add_self_of_le (succ_le_iff_lt.mpr hv)
  match i with
  | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
  | 1 => exact hm ▸ IsNumeralInstance.bvar _ 3

open LocallyDelta0Function in
/-- `¬n < m` for the numerals of `m ≤ n`. -/
theorem numeral_nlt :
    UniformlyProvable T (fun v ↦ v 1 ≤ v 0) fun v : Fin 2 → V ↦
      substNumerals ((⌜(“x y. ¬x < y” : ArithmeticSemisentence 2)⌝ : ℕ) : V) ![v 0, v 1] := by
  set χ : ArithmeticSemisentence 2 := “x y. ¬x < y”
  apply cases fun v ↦ v 1 = v 0
  · have : T ⊢ ∀¹* (Rew.subst (![#0, #0] : Fin 2 → ArithmeticSemiterm Empty 1) ▹ χ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp [χ, models_iff]
    apply of_provable_rew_subst this (f := ![fun v ↦ v 0]) fun i ↦ by
      match i with
      | 0 => exact var 0
    intro v hv i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp [hv.2])
  · have : T ⊢ ∀¹* (Rew.subst (![#1, #0] : Fin 2 → ArithmeticSemiterm Empty 2) ▹
        (“x y. x < y” : ArithmeticSemisentence 2) 🡒 χ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simpa [χ, models_iff] using fun (e : Fin 2 → M) (h : e 1 < e 0) ↦ le_of_lt h
    apply of_provable_imp this (f := fun i v ↦ v i) var
    apply ((numeral_lt (T := T)).comp (f := (![fun v ↦ v 1, fun v ↦ v 0] :
      Fin 2 → (Fin 2 → V) → V)) fun i ↦ by
        match i with
        | 0 => exact var 1
        | 1 => exact var 0).mono (fun v hv ↦ by simpa using lt_of_le_of_ne hv.1 hv.2)
      |>.to_rew_subst
    intro v _ i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 1 (by simp)
    | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)

open LocallyDelta0Function in
/-- `n ≠ m` for the numerals of `n ≠ m`. -/
theorem numeral_ne :
    UniformlyProvable T (fun v ↦ v 0 ≠ v 1) fun v : Fin 2 → V ↦
      substNumerals ((⌜(“x y. x ≠ y” : ArithmeticSemisentence 2)⌝ : ℕ) : V) ![v 0, v 1] := by
  set χ : ArithmeticSemisentence 2 := “x y. x ≠ y”
  have hlt := numeral_lt (T := T) (V := V)
  apply cases fun v ↦ v 0 < v 1
  · have : T ⊢ ∀¹* ((“x y. x < y” : ArithmeticSemisentence 2) 🡒 χ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simpa [χ, models_iff] using fun (e : Fin 2 → M) (h : e 0 < e 1) ↦ ne_of_lt h
    apply of_provable_imp this (f := fun i v ↦ v i) var
    exact (hlt.mono fun _ hv ↦ hv.2).congr fun v _ ↦ by
      congr 1
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
  · have : T ⊢ ∀¹* (Rew.subst (![#1, #0] : Fin 2 → ArithmeticSemiterm Empty 2) ▹
        (“x y. x < y” : ArithmeticSemisentence 2) 🡒 χ) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by
        simpa [χ, models_iff] using fun (e : Fin 2 → M) (h : e 1 < e 0) ↦ ne_of_gt h
    apply of_provable_imp this (f := fun i v ↦ v i) var
    apply (hlt.comp (f := (![fun v ↦ v 1, fun v ↦ v 0] : Fin 2 → (Fin 2 → V) → V)) fun i ↦ by
        match i with
        | 0 => exact var 1
        | 1 => exact var 0).mono (fun v hv ↦ by
          simpa using lt_of_le_of_ne (not_lt.mp hv.2) (Ne.symm hv.1)) |>.to_rew_subst
    intro v _ i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 1 (by simp)
    | 1 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)

open LocallyDelta0Function in
lemma valb_locallyDelta0 (t : ArithmeticSemiterm Empty k) :
    LocallyDelta0Function fun v : Fin k → V ↦ t.valb v :=
  match t with
  | #z => var z
  | &x => x.elim
  | .func Language.Zero.zero _ => by simpa using const (k := k) (0 : V)
  | .func Language.One.one _ => by simpa using const (k := k) (1 : V)
  | .func Language.Add.add w => by
    simpa [Semiterm.val_func] using add.comp₂ (valb_locallyDelta0 (w 0)) (valb_locallyDelta0 (w 1))
  | .func Language.Mul.mul w => by
    simpa [Semiterm.val_func] using mul.comp₂ (valb_locallyDelta0 (w 0)) (valb_locallyDelta0 (w 1))

omit [𝗣𝗔⁻ ⪯ T] in
open LocallyDelta0Function in
private lemma term_complete_func {F : (ℒₒᵣ).Func 2} {w : Fin 2 → ArithmeticSemiterm Empty k}
    {o : V → V → V}
    (ho : ∀ v : Fin k → V, (Semiterm.func F w).valb v = o ((w 0).valb v) ((w 1).valb v))
    (hoδ : LocallyDelta0Function₂ o) (χ : ArithmeticSemisentence 3)
    (hχ : UniformlyProvable T (fun _ ↦ True) fun v : Fin 2 → V ↦
      substNumerals ((⌜χ⌝ : ℕ) : V) ![v 0, v 1, o (v 0) (v 1)])
    (hT : T ⊢ ∀¹* (Rew.subst (#1 :> fun i ↦ #i.succ.succ.succ :
          Fin (k + 1) → ArithmeticSemiterm Empty (k + 3)) ▹
        (“#0 = !!(Rew.bShift (w 0))” : ArithmeticSemisentence (k + 1)) 🡒
      Rew.subst (#2 :> fun i ↦ #i.succ.succ.succ :
          Fin (k + 1) → ArithmeticSemiterm Empty (k + 3)) ▹
        (“#0 = !!(Rew.bShift (w 1))” : ArithmeticSemisentence (k + 1)) 🡒
      Rew.subst (![#1, #2, #0] : Fin 3 → ArithmeticSemiterm Empty (k + 3)) ▹ χ 🡒
      Rew.subst (#0 :> fun i ↦ #i.succ.succ.succ :
          Fin (k + 1) → ArithmeticSemiterm Empty (k + 3)) ▹
        (“#0 = !!(Rew.bShift (.func F w))” : ArithmeticSemisentence (k + 1))))
    (h₁ : UniformlyProvable T (fun _ ↦ True) fun v : Fin k → V ↦
      substNumerals ((⌜(“#0 = !!(Rew.bShift (w 0))” : ArithmeticSemisentence (k + 1))⌝ : ℕ) : V)
        ((w 0).valb v :> v))
    (h₂ : UniformlyProvable T (fun _ ↦ True) fun v : Fin k → V ↦
      substNumerals ((⌜(“#0 = !!(Rew.bShift (w 1))” : ArithmeticSemisentence (k + 1))⌝ : ℕ) : V)
        ((w 1).valb v :> v)) :
    UniformlyProvable T (fun _ ↦ True) fun v : Fin k → V ↦
      substNumerals
        ((⌜(“#0 = !!(Rew.bShift (.func F w))” : ArithmeticSemisentence (k + 1))⌝ : ℕ) : V)
        ((Semiterm.func F w).valb v :> v) := by
  set a : (Fin k → V) → V := fun v ↦ (w 0).valb v
  set b : (Fin k → V) → V := fun v ↦ (w 1).valb v
  have ha : LocallyDelta0Function a := valb_locallyDelta0 (w 0)
  have hb : LocallyDelta0Function b := valb_locallyDelta0 (w 1)
  set f : Fin (k + 3) → (Fin k → V) → V :=
    Fin.cons (fun v ↦ o (a v) (b v)) (Fin.cons a (Fin.cons b fun i v ↦ v i))
  have hf : ∀ i, LocallyDelta0Function (f i) :=
    Fin.cases (hoδ.comp₂ ha hb) (Fin.cases ha (Fin.cases hb var))
  have hχ' := hχ.comp (f := ![a, b]) fun i ↦ by
    match i with
    | 0 => exact ha
    | 1 => exact hb
  have := modusPonens_substNumerals hf (of_provable_imp₂ hT hf
    (h₁.to_rew_subst fun v _ i ↦ by
      cases i using Fin.cases with
      | zero => exact IsNumeralInstance.bvar_of_eq _ 1 rfl
      | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ.succ rfl)
    (h₂.to_rew_subst fun v _ i ↦ by
      cases i using Fin.cases with
      | zero => exact IsNumeralInstance.bvar_of_eq _ 2 rfl
      | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ.succ rfl))
    (hχ'.to_rew_subst fun v _ i ↦ by
      match i with
      | 0 => exact IsNumeralInstance.bvar_of_eq _ 1 rfl
      | 1 => exact IsNumeralInstance.bvar_of_eq _ 2 rfl
      | 2 => exact IsNumeralInstance.bvar_of_eq _ 0 rfl)
  apply this.rew_subst
  intro v _ i
  cases i using Fin.cases with
  | zero => exact IsNumeralInstance.bvar_of_eq _ 0 (ho v).symm
  | succ i => exact IsNumeralInstance.bvar_of_eq _ i.succ.succ.succ rfl

open LocallyDelta0Function in
/-- `z = t(x⃗)` for the numerals of `x⃗` and of the value `z` of `t` at `x⃗`. -/
theorem term_complete (t : ArithmeticSemiterm Empty k) :
    UniformlyProvable T (fun _ ↦ True) fun v : Fin k → V ↦
      substNumerals ((⌜(“#0 = !!(Rew.bShift t)” : ArithmeticSemisentence (k + 1))⌝ : ℕ) : V)
        (t.valb v :> v) := by
  have hf : ∀ i, LocallyDelta0Function fun v : Fin k → V ↦ (t.valb v :> v) i :=
    Fin.cases (valb_locallyDelta0 t) var
  match t with
  | #z =>
    have : T ⊢ ∀¹* (Rew.subst (![#0, #z.succ] : Fin 2 → ArithmeticSemiterm Empty (k + 1)) ▹
        (“x y. x = y” : ArithmeticSemisentence 2) 🡒
        (“#0 = !!(Rew.bShift #z)” : ArithmeticSemisentence (k + 1))) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp [models_iff]
    apply of_provable_imp this hf
    apply ((numeral_eq (T := T)).comp (f := ![fun v ↦ v z]) fun i ↦ by
      match i with
      | 0 => exact var z).to_rew_subst
    intro v _ i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    | 1 => exact IsNumeralInstance.bvar_of_eq _ z.succ (by simp)
  | &x => exact x.elim
  | .func Language.Zero.zero w =>
    have : T ⊢ ∀¹* (Rew.subst (![#0, ↑(0 : ℕ)] : Fin 2 → ArithmeticSemiterm Empty (k + 1)) ▹
        (“x y. x = y” : ArithmeticSemisentence 2) 🡒
        (“#0 = !!(Rew.bShift (.func Language.Zero.zero w))” : ArithmeticSemisentence (k + 1))) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp [models_iff]
    apply of_provable_imp this hf
    apply ((numeral_eq (T := T)).comp (f := ![fun _ ↦ 0]) fun i ↦ by
      match i with
      | 0 => exact const 0).to_rew_subst
    intro v _ i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    | 1 => exact IsNumeralInstance.numeral _ 0 Nat.cast_zero
  | .func Language.One.one w =>
    have : T ⊢ ∀¹* (Rew.subst (![#0, ↑(1 : ℕ)] : Fin 2 → ArithmeticSemiterm Empty (k + 1)) ▹
        (“x y. x = y” : ArithmeticSemisentence 2) 🡒
        (“#0 = !!(Rew.bShift (.func Language.One.one w))” : ArithmeticSemisentence (k + 1))) :=
      provable_of_models_PeanoMinus fun M _ _ ↦ by simp [models_iff]
    apply of_provable_imp this hf
    apply ((numeral_eq (T := T)).comp (f := ![fun _ ↦ 1]) fun i ↦ by
      match i with
      | 0 => exact const 1).to_rew_subst
    intro v _ i
    match i with
    | 0 => exact IsNumeralInstance.bvar_of_eq _ 0 (by simp)
    | 1 => exact IsNumeralInstance.numeral _ 1 Nat.cast_one
  | .func Language.Add.add w =>
    apply term_complete_func (o := (· + ·)) (fun v ↦ by simp [Semiterm.val_func]) add _
      numeral_add _ (term_complete (w 0)) (term_complete (w 1))
    apply provable_of_models_PeanoMinus
    intro M _ _
    simp only [Nat.succ_eq_add_one, Fin.isValue, Rew.hom_finitary2, Rew.subst_bvar,
        Matrix.cons_val_zero, Nat.reduceAdd, Rew.finitary2, Matrix.cons_val_one,
        Matrix.cons_app_two, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Rew.func, Function.comp_def,
        models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_operator, Tarski.Structure.eq_iff_eq, Semiterm.val_bvar, Semiterm.val_rew,
        Rew.subst_fvar, Semiterm.val_fvar, Rew.bShift_bvar, Matrix.cons_val_succ, Rew.bShift_fvar,
        Semiterm.val_operator, Semiterm.Operator.val, Semiterm.val_func,
        LogicalConnective.Prop.arrow_eq, Semiterm.Operator.Add.term_eq,
        Tarski.Structure.add_eq_of_lang]
    intro e h₁ h₂ h₃
    rw [← h₃, h₁, h₂]
  | .func Language.Mul.mul w =>
    apply term_complete_func (o := (· * ·)) (fun v ↦ by simp [Semiterm.val_func]) mul _
      numeral_mul _ (term_complete (w 0)) (term_complete (w 1))
    apply provable_of_models_PeanoMinus
    intro M _ _
    simp only [Nat.succ_eq_add_one, Fin.isValue, Rew.hom_finitary2, Rew.subst_bvar,
        Matrix.cons_val_zero, Nat.reduceAdd, Rew.finitary2, Matrix.cons_val_one,
        Matrix.cons_app_two, Fin.Fin1.eq_one, Matrix.cons_val_fin_one, Rew.func, Function.comp_def,
        models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
        Semiformula.eval_operator, Tarski.Structure.eq_iff_eq, Semiterm.val_bvar, Semiterm.val_rew,
        Rew.subst_fvar, Semiterm.val_fvar, Rew.bShift_bvar, Matrix.cons_val_succ, Rew.bShift_fvar,
        Semiterm.val_operator, Semiterm.Operator.val, Semiterm.val_func,
        LogicalConnective.Prop.arrow_eq, Semiterm.Operator.Mul.term_eq,
        Tarski.Structure.mul_eq_of_lang]
    intro e h₁ h₂ h₃
    rw [← h₃, h₁, h₂]

end Bootstrapping
end EA
end FFL.FirstOrder.Arithmetic
