module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.HFS.CourseOfValues
public import AlphaCentauri.ToMathlib.SetTheory.Ordinal.Notation.Coding

/-!
# Ordinal notations in models of $\mathsf{I}\Sigma_1$

Codes of Cantor normal forms and their fundamental sequences inside a model of $\mathsf{I}\Sigma_1$,
following `ONote.encodeONote` and `ONote.fundamentalSequence`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

/-- The code of $\omega^e \cdot n + a$. -/
noncomputable def oadd (e n a : V) : V := e ∷ ⟪n - 1, a⟫

/-- The exponent of the leading term. -/
noncomputable def exponent (c : V) : V := fstIdx c

/-- The coefficient of the leading term. -/
noncomputable def coefficient (c : V) : V := π₁ (sndIdx c) + 1

/-- The notation after the leading term. -/
noncomputable def tail (c : V) : V := π₂ (sndIdx c)

variable {c e n a : V}

@[simp]
lemma oadd_ne_zero (e n a : V) : oadd e n a ≠ 0 := by simp [oadd]

@[simp]
lemma exponent_oadd (e n a : V) : exponent (oadd e n a) = e := by simp [oadd, exponent]

@[simp]
lemma coefficient_oadd (e a : V) (hn : n ≠ 0) : coefficient (oadd e n a) = n := by
  simp [oadd, coefficient, sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hn))]

@[simp]
lemma tail_oadd (e n a : V) : tail (oadd e n a) = a := by simp [oadd, tail]

lemma exponent_lt (h : c ≠ 0) : exponent c < c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left h
  simp [exponent]

lemma tail_lt (h : c ≠ 0) : tail c < c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left h
  simpa [tail] using lt_of_le_of_lt (pi₂_le_self v) (lt_adjoin' x v)

section definability

def _root_.FFL.FirstOrder.Arithmetic.oaddDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “c e n a. ∃ n', !subDef n' n 1 ∧ ∃ p, !pairDef p n' a ∧ !adjoinDef c e p”

instance oadd_defined : 𝚺ᴬ₁-Function₃ (oadd : V → V → V → V) via oaddDef :=
  .mk fun v ↦ by simp [oaddDef, oadd]

instance oadd_definable : 𝚺ᴬ₁-Function₃ (oadd : V → V → V → V) := oadd_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.exponentDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e c. !fstIdxDef e c”

instance exponent_defined : 𝚺ᴬ₁-Function₁ (exponent : V → V) via exponentDef :=
  .mk fun v ↦ by simp [exponentDef, exponent]

instance exponent_definable : 𝚺ᴬ₁-Function₁ (exponent : V → V) := exponent_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.coefficientDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n c. ∃ p, !sndIdxDef p c ∧ ∃ m, !pi₁Def m p ∧ n = m + 1”

instance coefficient_defined : 𝚺ᴬ₁-Function₁ (coefficient : V → V) via coefficientDef :=
  .mk fun v ↦ by simp [coefficientDef, coefficient]

instance coefficient_definable : 𝚺ᴬ₁-Function₁ (coefficient : V → V) :=
  coefficient_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.tailDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a c. ∃ p, !sndIdxDef p c ∧ !pi₂Def a p”

instance tail_defined : 𝚺ᴬ₁-Function₁ (tail : V → V) via tailDef :=
  .mk fun v ↦ by simp [tailDef, tail]

instance tail_definable : 𝚺ᴬ₁-Function₁ (tail : V → V) := tail_defined.to_definable

end definability

section fundamentalSequence

/-- The code of $\omega^e \cdot (m - 1) + t$. -/
noncomputable def oaddPred (e m t : V) : V := if m = 1 then t else oadd e (m - 1) t

def _root_.FFL.FirstOrder.Arithmetic.oaddPredDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y e m t. (m = 1 ∧ y = t) ∨ (m ≠ 1 ∧ ∃ m', !subDef m' m 1 ∧ !oaddDef y e m' t)”

instance oaddPred_defined : 𝚺ᴬ₁-Function₃ (oaddPred : V → V → V → V) via oaddPredDef :=
  .mk fun v ↦ by
    by_cases h : v 2 = 1 <;> simp [oaddPredDef, oaddPred, h]

/-- The value of `fundamentalSequence x` at `c`, given its values `r` at `tail c` and `s` at
`exponent c`. -/
noncomputable def fundamentalSequenceAux (x c r s : V) : V :=
  if c = 0 then ⟪0, 0⟫
  else if tail c ≠ 0 then ⟪π₁ r, oadd (exponent c) (coefficient c) (π₂ r)⟫
  else if π₁ s = 0 then ⟪1, oaddPred 0 (coefficient c) 0⟫
  else if π₁ s = 1 then ⟪2, oaddPred (exponent c) (coefficient c) (oadd (π₂ s) (x + 1) 0)⟫
  else ⟪2, oaddPred (exponent c) (coefficient c) (oadd (π₂ s) 1 0)⟫

def _root_.FFL.FirstOrder.Arithmetic.fundamentalSequenceAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y x c r s.
    (c = 0 ∧ !pairDef y 0 0) ∨
    (c ≠ 0 ∧ ∃ e, !exponentDef e c ∧ ∃ m, !coefficientDef m c ∧ ∃ a, !tailDef a c ∧
      ∃ k, !pi₁Def k r ∧ ∃ d, !pi₂Def d r ∧ ∃ j, !pi₁Def j s ∧ ∃ b, !pi₂Def b s ∧
      ((a ≠ 0 ∧ ∃ o, !oaddDef o e m d ∧ !pairDef y k o) ∨
       (a = 0 ∧ j = 0 ∧ ∃ o, !oaddPredDef o 0 m 0 ∧ !pairDef y 1 o) ∨
       (a = 0 ∧ j = 1 ∧ ∃ t, !oaddDef t b (x + 1) 0 ∧ ∃ o, !oaddPredDef o e m t ∧ !pairDef y 2 o) ∨
       (a = 0 ∧ j ≠ 0 ∧ j ≠ 1 ∧
         ∃ t, !oaddDef t b 1 0 ∧ ∃ o, !oaddPredDef o e m t ∧ !pairDef y 2 o)))”

instance fundamentalSequenceAux_defined :
    𝚺ᴬ₁-Function₄ (fundamentalSequenceAux : V → V → V → V → V) via fundamentalSequenceAuxDef :=
  .mk fun v ↦ by
    simp only [fundamentalSequenceAuxDef, fundamentalSequenceAux]
    by_cases h₀ : v 2 = 0
    · simp [h₀]
    by_cases ha : tail (v 2) = 0
    · by_cases hj₀ : π₁ (v 4) = 0
      · simp [h₀, ha, hj₀]
      by_cases hj₁ : π₁ (v 4) = 1
      · simp [h₀, ha, hj₁]
      · simp [h₀, ha, hj₀, hj₁]
    · simp [h₀, ha]

def fundamentalSequenceBlueprint : CourseOfValues.Blueprint 1 where
  val := .mkSigma “y T c x. ∃ a, !tailDef a c ∧ ∃ r, !znthDef r T a ∧
    ∃ e, !exponentDef e c ∧ ∃ s, !znthDef s T e ∧ !fundamentalSequenceAuxDef y x c r s”

noncomputable def fundamentalSequenceConstruction :
    CourseOfValues.Construction V fundamentalSequenceBlueprint where
  val v c T := fundamentalSequenceAux (v 0) c (znth T (tail c)) (znth T (exponent c))
  val_defined := .mk fun w ↦ by simp [fundamentalSequenceBlueprint]

/-- The code of the value of `ONote.fundamentalSequence` at `c`, evaluated at `x`: `⟪0, 0⟫` at
zero, `⟪1, d⟫` at the successor of `d`, and `⟪2, d⟫` at a limit whose `x`-th term is `d`. -/
noncomputable def fundamentalSequence (x c : V) : V := fundamentalSequenceConstruction.result ![x] c

lemma fundamentalSequence_eq (x c : V) :
    fundamentalSequence x c =
      fundamentalSequenceAux x c (fundamentalSequence x (tail c))
        (fundamentalSequence x (exponent c)) := by
  let C : CourseOfValues.Construction V fundamentalSequenceBlueprint :=
    fundamentalSequenceConstruction
  change C.result ![x] c = fundamentalSequenceAux x c (C.result ![x] (tail c))
    (C.result ![x] (exponent c))
  rw [C.result_eq]
  change fundamentalSequenceAux x c (znth (C.table ![x] c) (tail c))
    (znth (C.table ![x] c) (exponent c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [fundamentalSequenceAux]
  · rw [C.znth_table (tail_lt hc), C.znth_table (exponent_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.fundamentalSequenceDef : 𝚺ᴬ₁.Semisentence 3 :=
  (fundamentalSequenceBlueprint.resultDef).rew (Rew.subst ![#0, #2, #1])

instance fundamentalSequence_defined :
    𝚺ᴬ₁-Function₂ (fundamentalSequence : V → V → V) via fundamentalSequenceDef :=
  .mk fun v ↦ by
    simp [fundamentalSequenceDef, fundamentalSequence,
      fundamentalSequenceConstruction.result_defined.iff, Matrix.fun_eq_vec_one]

instance fundamentalSequence_definable : 𝚺ᴬ₁-Function₂ (fundamentalSequence : V → V → V) :=
  fundamentalSequence_defined.to_definable

end fundamentalSequence

section quote

noncomputable instance : GödelQuote ONote V := ⟨fun o ↦ (ONote.encodeONote o : V)⟩

lemma quote_def (o : ONote) : (⌜o⌝ : V) = (ONote.encodeONote o : V) := rfl

@[simp]
lemma quote_zero : (⌜(0 : ONote)⌝ : V) = 0 := by
  simp [quote_def, ← ONote.zero_def, ONote.encodeONote]

@[simp]
lemma quote_oadd (e : ONote) (n : ℕ+) (a : ONote) :
    (⌜ONote.oadd e n a⌝ : V) = oadd ⌜e⌝ ((n : ℕ) : V) ⌜a⌝ := by
  obtain ⟨k, hk⟩ : ∃ k, (n : ℕ) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos n.pos).symm⟩
  simp [quote_def, ONote.encodeONote, oadd, adjoin_def, coe_pair_eq_pair_coe, hk]

lemma quote_ne_zero {o : ONote} (h : o ≠ 0) : (⌜o⌝ : V) ≠ 0 := by
  cases o with
  | zero => exact absurd ONote.zero_def h
  | oadd e n a => simp

/-- The code of a value of `ONote.fundamentalSequence`, evaluated at `x`. -/
noncomputable def quoteFundamentalSequence (x : ℕ) : Option ONote ⊕ (ℕ → ONote) → V
  | .inl none => ⟪0, 0⟫
  | .inl (some a) => ⟪1, ⌜a⌝⟫
  | .inr f => ⟪2, ⌜f x⌝⟫

lemma fundamentalSequence_quote (x : ℕ) (o : ONote) :
    fundamentalSequence (x : V) ⌜o⌝ = quoteFundamentalSequence x o.fundamentalSequence := by
  induction o with
  | zero =>
    rw [fundamentalSequence_eq, ONote.zero_def]
    simp [fundamentalSequenceAux, quoteFundamentalSequence, ONote.fundamentalSequence]
  | oadd e n a ihe iha =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k.succPNat := ⟨n.natPred, (PNat.succPNat_natPred n).symm⟩
    rw [fundamentalSequence_eq, quote_oadd, ONote.fundamentalSequence]
    simp only [exponent_oadd, tail_oadd, Nat.succPNat_coe, Nat.cast_succ, ihe, iha,
      Nat.natPred_succPNat]
    rcases ha : a.fundamentalSequence with (⟨_ | a'⟩ | f)
    · obtain rfl : a = 0 := (ONote.fundamentalSequenceProp_inl_none a).mp
        (ha ▸ ONote.fundamentalSequence_has_prop a)
      rcases he : e.fundamentalSequence with (⟨_ | e'⟩ | f) <;> cases k <;>
        simp [fundamentalSequenceAux, quoteFundamentalSequence, oaddPred]
    · have : a ≠ 0 := by rintro rfl; simp [ONote.fundamentalSequence] at ha
      simp [fundamentalSequenceAux, quoteFundamentalSequence, quote_ne_zero this]
    · have : a ≠ 0 := by rintro rfl; simp [ONote.fundamentalSequence] at ha
      simp [fundamentalSequenceAux, quoteFundamentalSequence, quote_ne_zero this]

end quote

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
