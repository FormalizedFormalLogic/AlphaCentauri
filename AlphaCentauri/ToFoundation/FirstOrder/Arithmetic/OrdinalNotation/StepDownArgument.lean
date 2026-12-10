module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.MeshingSum

/-!
# Step-down arguments in models of $\mathsf{I}\Sigma_1$

Codes of the step-down arguments of Freund and their interpretation by step-downs.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace OrdinalNotation

namespace StepDownArgument

variable {c s t m n k k' α β γ : V}

section code

/-- The step-down argument $\mathrm{Fund}(m)$ from `α` to $\{\alpha\}(m)$.
- [Fre15, Definition 2.1] -/
noncomputable def fund (m α : V) : V := 0 ∷ ⟪m, α⟫

/-- The composition $s \ast t$ of the step-down argument `t` followed by `s`.
- [Fre15, Definition 2.1] -/
noncomputable def composition (s t : V) : V := 1 ∷ ⟪s, t⟫

/-- The step-down argument $\alpha + s$.
- [Fre15, Definition 2.1] -/
noncomputable def add (α s : V) : V := 2 ∷ ⟪α, s⟫

/-- The step-down argument $\omega^s$.
- [Fre15, Definition 2.1] -/
noncomputable def omegaPow (s : V) : V := 3 ∷ s

lemma sndIdx_lt (hc : c ≠ 0) : sndIdx c < c := by
  obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left hc
  simp

lemma pi₁_sndIdx_lt (hc : c ≠ 0) : π₁ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₁_le_self _) (sndIdx_lt hc)

lemma pi₂_sndIdx_lt (hc : c ≠ 0) : π₂ (sndIdx c) < c :=
  lt_of_le_of_lt (pi₂_le_self _) (sndIdx_lt hc)

lemma fstIdx_zero : fstIdx (0 : V) = 0 := nonpos_iff_eq_zero.mp (fstIdx_le_self 0)

@[simp]
lemma lt_composition_left (s t : V) : s < composition s t :=
  lt_of_le_of_lt (le_pair_left s t) (lt_adjoin' 1 _)

@[simp]
lemma lt_composition_right (s t : V) : t < composition s t :=
  lt_of_le_of_lt (le_pair_right s t) (lt_adjoin' 1 _)

@[simp]
lemma lt_add (α s : V) : s < add α s := lt_of_le_of_lt (le_pair_right α s) (lt_adjoin' 2 _)

@[simp]
lemma lt_omegaPow (s : V) : s < omegaPow s := lt_adjoin' 3 s

end code

section top

/-- The value of `top c`, given its values `r` at `π₂ (sndIdx c)` and `s` at `sndIdx c`. -/
noncomputable def topAux (c r s : V) : V :=
  if fstIdx c = 0 then π₂ (sndIdx c)
  else if fstIdx c = 1 then r
  else if fstIdx c = 2 then OrdinalNotation.meshingSum (π₁ (sndIdx c)) r
  else oadd s 1 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentTopAuxDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y c r s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((i = 0 ∧ y = a₂) ∨ (i = 1 ∧ y = r) ∨ (i = 2 ∧ !meshingSumDef y a₁ r) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ !oaddDef y s 1 0))”

instance topAux_defined :
    𝚺ᴬ₁-Function₃ (topAux : V → V → V → V) via stepDownArgumentTopAuxDef := .mk fun v ↦ by
  simp only [stepDownArgumentTopAuxDef, topAux]
  by_cases h₀ : fstIdx (v 1) = 0
  · simp [h₀]
  by_cases h₁ : fstIdx (v 1) = 1
  · simp [h₁]
  by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def topBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₂, !pi₂Def a₂ b ∧ ∃ r, !znthDef r T a₂ ∧
    ∃ s, !znthDef s T b ∧ !stepDownArgumentTopAuxDef y c r s”

noncomputable def topConstruction : CourseOfValues.Construction V topBlueprint where
  val _ c T := topAux c (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [topBlueprint]

/-- The ordinal `top s` from which the step-down argument `s` starts.
- [Fre15, Definition 2.1] -/
noncomputable def top (c : V) : V := topConstruction.result ![] c

lemma top_eq (c : V) : top c = topAux c (top (π₂ (sndIdx c))) (top (sndIdx c)) := by
  let C : CourseOfValues.Construction V topBlueprint := topConstruction
  change C.result ![] c = topAux c (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change topAux c (znth (C.table ![] c) (π₂ (sndIdx c))) (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [topAux, fstIdx_zero]
  · rw [C.znth_table (pi₂_sndIdx_lt hc), C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentTopDef : 𝚺ᴬ₁.Semisentence 2 :=
  topBlueprint.resultDef

instance top_defined : 𝚺ᴬ₁-Function₁ (top : V → V) via stepDownArgumentTopDef := .mk fun v ↦ by
  simp [stepDownArgumentTopDef, top, topConstruction.result_defined.iff, Matrix.empty_eq]

instance top_definable : 𝚺ᴬ₁-Function₁ (top : V → V) := top_defined.to_definable

@[simp]
lemma top_fund (m α : V) : top (fund m α) = α := by
  rw [top_eq]
  simp [topAux, fund]

@[simp]
lemma top_composition (s t : V) : top (composition s t) = top t := by
  rw [top_eq]
  simp [topAux, composition]

@[simp]
lemma top_add (α s : V) : top (add α s) = OrdinalNotation.meshingSum α (top s) := by
  rw [top_eq]
  simp [topAux, add]

@[simp]
lemma top_omegaPow (s : V) : top (omegaPow s) = oadd (top s) 1 0 := by
  rw [top_eq]
  simp [topAux, omegaPow]

end top

section bottom

/-- The value of `bottom c`, given its values `r` at `π₁ (sndIdx c)`, `t` at `π₂ (sndIdx c)` and
`s` at `sndIdx c`. -/
noncomputable def bottomAux (c r t s : V) : V :=
  if fstIdx c = 0 then stepDown (π₁ (sndIdx c)) (π₂ (sndIdx c))
  else if fstIdx c = 1 then r
  else if fstIdx c = 2 then OrdinalNotation.meshingSum (π₁ (sndIdx c)) t
  else oadd s 1 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBottomAuxDef : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((i = 0 ∧ !stepDownDef y a₁ a₂) ∨ (i = 1 ∧ y = r) ∨ (i = 2 ∧ !meshingSumDef y a₁ t) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ !oaddDef y s 1 0))”

instance bottomAux_defined :
    𝚺ᴬ₁-Function₄ (bottomAux : V → V → V → V → V) via stepDownArgumentBottomAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentBottomAuxDef, bottomAux]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h₀, stepDown_defined.iff]
    by_cases h₁ : fstIdx (v 1) = 1
    · simp [h₁]
    by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def bottomBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentBottomAuxDef y c r t s”

noncomputable def bottomConstruction : CourseOfValues.Construction V bottomBlueprint where
  val _ c T := bottomAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [bottomBlueprint]

/-- The ordinal `bottom s` at which the step-down argument `s` ends.
- [Fre15, Definition 2.1] -/
noncomputable def bottom (c : V) : V := bottomConstruction.result ![] c

lemma bottom_eq (c : V) : bottom c =
    bottomAux c (bottom (π₁ (sndIdx c))) (bottom (π₂ (sndIdx c))) (bottom (sndIdx c)) := by
  let C : CourseOfValues.Construction V bottomBlueprint := bottomConstruction
  change C.result ![] c = bottomAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change bottomAux c (znth (C.table ![] c) (π₁ (sndIdx c))) (znth (C.table ![] c) (π₂ (sndIdx c)))
    (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [bottomAux, fstIdx_zero]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBottomDef : 𝚺ᴬ₁.Semisentence 2 :=
  bottomBlueprint.resultDef

instance bottom_defined : 𝚺ᴬ₁-Function₁ (bottom : V → V) via stepDownArgumentBottomDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentBottomDef, bottom, bottomConstruction.result_defined.iff,
      Matrix.empty_eq]

instance bottom_definable : 𝚺ᴬ₁-Function₁ (bottom : V → V) := bottom_defined.to_definable

@[simp]
lemma bottom_fund (m α : V) : bottom (fund m α) = stepDown m α := by
  rw [bottom_eq]
  simp [bottomAux, fund]

@[simp]
lemma bottom_composition (s t : V) : bottom (composition s t) = bottom s := by
  rw [bottom_eq]
  simp [bottomAux, composition]

@[simp]
lemma bottom_add (α s : V) : bottom (add α s) = OrdinalNotation.meshingSum α (bottom s) := by
  rw [bottom_eq]
  simp [bottomAux, add]

@[simp]
lemma bottom_omegaPow (s : V) : bottom (omegaPow s) = oadd (bottom s) 1 0 := by
  rw [bottom_eq]
  simp [bottomAux, omegaPow]

end bottom

section base

/-- The value of `base c`, given its values `r` at `π₁ (sndIdx c)`, `t` at `π₂ (sndIdx c)` and
`s` at `sndIdx c`. -/
noncomputable def baseAux (c r t s : V) : V :=
  if fstIdx c = 0 then π₁ (sndIdx c)
  else if fstIdx c = 1 then max r t
  else if fstIdx c = 2 then t
  else s

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBaseAuxDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧
    ((i = 0 ∧ y = a₁) ∨ (i = 1 ∧ ((r ≤ t ∧ y = t) ∨ (t < r ∧ y = r))) ∨ (i = 2 ∧ y = t) ∨
      (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ y = s))”

instance baseAux_defined :
    𝚺ᴬ₁-Function₄ (baseAux : V → V → V → V → V) via stepDownArgumentBaseAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentBaseAuxDef, baseAux]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h₀]
    by_cases h₁ : fstIdx (v 1) = 1
    · rcases le_or_gt (v 2) (v 3) with (h | h)
      · simp [h₁, h, not_lt.mpr h]
      · simp [h₁, h, max_eq_left h.le, not_le.mpr h]
    by_cases h₂ : fstIdx (v 1) = 2 <;> simp [h₀, h₁, h₂]

def baseBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentBaseAuxDef y c r t s”

noncomputable def baseConstruction : CourseOfValues.Construction V baseBlueprint where
  val _ c T := baseAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [baseBlueprint]

/-- The base of the step-down argument `s`: the largest `m` of its subterms $\mathrm{Fund}(m)$.
- [Fre15, Definition 2.1] -/
noncomputable def base (c : V) : V := baseConstruction.result ![] c

lemma base_eq (c : V) :
    base c = baseAux c (base (π₁ (sndIdx c))) (base (π₂ (sndIdx c))) (base (sndIdx c)) := by
  let C : CourseOfValues.Construction V baseBlueprint := baseConstruction
  change C.result ![] c = baseAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change baseAux c (znth (C.table ![] c) (π₁ (sndIdx c))) (znth (C.table ![] c) (π₂ (sndIdx c)))
    (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [baseAux, fstIdx_zero]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentBaseDef : 𝚺ᴬ₁.Semisentence 2 :=
  baseBlueprint.resultDef

instance base_defined : 𝚺ᴬ₁-Function₁ (base : V → V) via stepDownArgumentBaseDef := .mk fun v ↦ by
  simp [stepDownArgumentBaseDef, base, baseConstruction.result_defined.iff, Matrix.empty_eq]

instance base_definable : 𝚺ᴬ₁-Function₁ (base : V → V) := base_defined.to_definable

@[simp]
lemma base_fund (m α : V) : base (fund m α) = m := by
  rw [base_eq]
  simp [baseAux, fund]

@[simp]
lemma base_composition (s t : V) : base (composition s t) = max (base s) (base t) := by
  rw [base_eq]
  simp [baseAux, composition]

@[simp]
lemma base_add (α s : V) : base (add α s) = base s := by
  rw [base_eq]
  simp [baseAux, add]

@[simp]
lemma base_omegaPow (s : V) : base (omegaPow s) = base s := by
  rw [base_eq]
  simp [baseAux, omegaPow]

end base

section wellTyped

/-- The value of `wellTypedIndicator c`, given its values `r` at `π₁ (sndIdx c)`, `t` at
`π₂ (sndIdx c)` and `s` at `sndIdx c`. -/
noncomputable def wellTypedAux (c r t s : V) : V :=
  if c = 0 then 0
  else if fstIdx c = 0 then normalFormIndicator (π₂ (sndIdx c))
  else if fstIdx c = 1 then
    if r = 1 ∧ t = 1 ∧ top (π₁ (sndIdx c)) = bottom (π₂ (sndIdx c)) then 1 else 0
  else if fstIdx c = 2 then
    if t = 1 ∧ normalFormIndicator (π₁ (sndIdx c)) = 1 ∧
      (π₁ (sndIdx c) = 0 ∨ top (π₂ (sndIdx c)) = 0 ∨
        cmp (exponent (top (π₂ (sndIdx c)))) (lastExponent (π₁ (sndIdx c))) = 0 ∨
        exponent (top (π₂ (sndIdx c))) = lastExponent (π₁ (sndIdx c))) then 1 else 0
  else if fstIdx c = 3 then s
  else 0

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentWellTypedAuxDef : 𝚺ᴬ₁.Semisentence 5 :=
  .mkSigma
  “y c r t s. ∃ i, !fstIdxDef i c ∧ ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ((c = 0 ∧ y = 0) ∨
      (c ≠ 0 ∧ i = 0 ∧ !normalFormIndicatorDef y a₂) ∨
      (c ≠ 0 ∧ i = 1 ∧ ∃ u, !stepDownArgumentTopDef u a₁ ∧ ∃ d, !stepDownArgumentBottomDef d a₂ ∧
        ((r = 1 ∧ t = 1 ∧ u = d ∧ y = 1) ∨ (¬(r = 1 ∧ t = 1 ∧ u = d) ∧ y = 0))) ∨
      (c ≠ 0 ∧ i = 2 ∧ ∃ n, !normalFormIndicatorDef n a₁ ∧ ∃ w, !stepDownArgumentTopDef w a₂ ∧
        ∃ e, !exponentDef e w ∧ ∃ l, !lastExponentDef l a₁ ∧ ∃ o, !cmpDef o e l ∧
        ((t = 1 ∧ n = 1 ∧ (a₁ = 0 ∨ w = 0 ∨ o = 0 ∨ e = l) ∧ y = 1) ∨
          (¬(t = 1 ∧ n = 1 ∧ (a₁ = 0 ∨ w = 0 ∨ o = 0 ∨ e = l)) ∧ y = 0))) ∨
      (c ≠ 0 ∧ i = 3 ∧ y = s) ∨
      (c ≠ 0 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ y = 0))”

instance wellTypedAux_defined :
    𝚺ᴬ₁-Function₄ (wellTypedAux : V → V → V → V → V) via stepDownArgumentWellTypedAuxDef :=
  .mk fun v ↦ by
    simp only [stepDownArgumentWellTypedAuxDef, wellTypedAux]
    by_cases h : v 1 = 0
    · simp [h]
    by_cases h₀ : fstIdx (v 1) = 0
    · simp [h, h₀, normalFormIndicator_defined.iff]
    by_cases h₁ : fstIdx (v 1) = 1
    · simp [h, h₁, top_defined.iff, bottom_defined.iff]
      split_ifs with hA <;> grind
    by_cases h₂ : fstIdx (v 1) = 2
    · simp [h, h₂, normalFormIndicator_defined.iff, top_defined.iff, lastExponent_defined.iff,
        cmp_defined.iff]
      split_ifs with hA <;> grind
    by_cases h₃ : fstIdx (v 1) = 3 <;> simp [h, h₀, h₁, h₂, h₃]

def wellTypedBlueprint : CourseOfValues.Blueprint 0 where
  val := .mkSigma “y T c. ∃ b, !sndIdxDef b c ∧ ∃ a₁, !pi₁Def a₁ b ∧ ∃ a₂, !pi₂Def a₂ b ∧
    ∃ r, !znthDef r T a₁ ∧ ∃ t, !znthDef t T a₂ ∧ ∃ s, !znthDef s T b ∧
    !stepDownArgumentWellTypedAuxDef y c r t s”

noncomputable def wellTypedConstruction : CourseOfValues.Construction V wellTypedBlueprint where
  val _ c T :=
    wellTypedAux c (znth T (π₁ (sndIdx c))) (znth T (π₂ (sndIdx c))) (znth T (sndIdx c))
  val_defined := .mk fun w ↦ by simp [wellTypedBlueprint]

/-- `1` if `c` codes a well-typed step-down argument, `0` otherwise. -/
noncomputable def wellTypedIndicator (c : V) : V := wellTypedConstruction.result ![] c

lemma wellTypedIndicator_eq (c : V) : wellTypedIndicator c = wellTypedAux c
    (wellTypedIndicator (π₁ (sndIdx c))) (wellTypedIndicator (π₂ (sndIdx c)))
    (wellTypedIndicator (sndIdx c)) := by
  let C : CourseOfValues.Construction V wellTypedBlueprint := wellTypedConstruction
  change C.result ![] c = wellTypedAux c (C.result ![] (π₁ (sndIdx c)))
    (C.result ![] (π₂ (sndIdx c))) (C.result ![] (sndIdx c))
  rw [C.result_eq]
  change wellTypedAux c (znth (C.table ![] c) (π₁ (sndIdx c)))
    (znth (C.table ![] c) (π₂ (sndIdx c))) (znth (C.table ![] c) (sndIdx c)) = _
  rcases eq_or_ne c 0 with (rfl | hc)
  · simp [wellTypedAux]
  · rw [C.znth_table (pi₁_sndIdx_lt hc), C.znth_table (pi₂_sndIdx_lt hc),
      C.znth_table (sndIdx_lt hc)]

def _root_.FFL.FirstOrder.Arithmetic.stepDownArgumentWellTypedIndicatorDef :
    𝚺ᴬ₁.Semisentence 2 := wellTypedBlueprint.resultDef

instance wellTypedIndicator_defined :
    𝚺ᴬ₁-Function₁ (wellTypedIndicator : V → V) via stepDownArgumentWellTypedIndicatorDef :=
  .mk fun v ↦ by
    simp [stepDownArgumentWellTypedIndicatorDef, wellTypedIndicator,
      wellTypedConstruction.result_defined.iff, Matrix.empty_eq]

instance wellTypedIndicator_definable : 𝚺ᴬ₁-Function₁ (wellTypedIndicator : V → V) :=
  wellTypedIndicator_defined.to_definable

/-- `c` codes a step-down argument whose subterms fit together: the composition $s \ast t$ needs
`t` to end where `s` starts, and $\alpha + s$ needs `α` to mesh with `top s`.
- [Fre15, Definition 2.1] -/
def WellTyped (c : V) : Prop := wellTypedIndicator c = 1

instance wellTyped_definable : 𝚺ᴬ₁-Predicate (WellTyped : V → Prop) := by
  unfold WellTyped
  definability

@[simp]
lemma wellTyped_fund_iff : WellTyped (fund m α) ↔ NF α := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, fund, NF]

@[simp]
lemma wellTyped_composition_iff :
    WellTyped (composition s t) ↔ WellTyped s ∧ WellTyped t ∧ top s = bottom t := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, composition]

@[simp]
lemma wellTyped_add_iff : WellTyped (add α s) ↔ WellTyped s ∧ NF α ∧ Meshes α (top s) := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp only [wellTypedAux, add, NF, Meshes, Lt]
  simp
  tauto

@[simp]
lemma wellTyped_omegaPow_iff : WellTyped (omegaPow s) ↔ WellTyped s := by
  unfold WellTyped
  rw [wellTypedIndicator_eq]
  simp [wellTypedAux, omegaPow]

lemma WellTyped.cases (h : WellTyped c) :
    (∃ m α, c = fund m α) ∨ (∃ s t, c = composition s t) ∨ (∃ α s, c = add α s) ∨
      ∃ s, c = omegaPow s := by
  unfold WellTyped at h
  rw [wellTypedIndicator_eq] at h
  have hc : c ≠ 0 := by
    rintro rfl
    simp [wellTypedAux] at h
  have e : c = fstIdx c ∷ sndIdx c := by
    obtain ⟨x, v, rfl⟩ := (nil_or_adjoin c).resolve_left hc
    simp
  have hi : fstIdx c = 0 ∨ fstIdx c = 1 ∨ fstIdx c = 2 ∨ fstIdx c = 3 := by
    by_contra! hi
    simp [wellTypedAux, hc, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2] at h
  rcases hi with (hi | hi | hi | hi)
  · left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [fund, pair_unpair, ← hi]
  · right
    left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [composition, pair_unpair, ← hi]
  · right
    right
    left
    use π₁ (sndIdx c), π₂ (sndIdx c)
    rwa [add, pair_unpair, ← hi]
  · right
    right
    right
    use sndIdx c
    rwa [omegaPow, ← hi]

end wellTyped

section interpretation

/-- `Shows s α k β` is $s \vdash \alpha \le_k \beta$: the well-typed step-down argument `s` leads
from `β` to `α` and has base at most `k`.
- [Fre15, Definition 2.1] -/
def Shows (s α k β : V) : Prop := WellTyped s ∧ bottom s = α ∧ base s ≤ k ∧ top s = β

instance shows_definable : 𝚺ᴬ₁-Relation₄ (Shows : V → V → V → V → Prop) := by
  unfold Shows
  definability

lemma WellTyped.nf_top (h : WellTyped s) : NF (top s) := by
  induction s using ISigma1.sigma1_order_induction
  · definability
  case ind s ih =>
    rcases h.cases with (⟨m, α, rfl⟩ | ⟨s, t, rfl⟩ | ⟨α, s, rfl⟩ | ⟨s, rfl⟩)
    · simpa using h
    · obtain ⟨-, ht, -⟩ := wellTyped_composition_iff.mp h
      simpa using ih t (by simp) ht
    · obtain ⟨hs, hα, hm⟩ := wellTyped_add_iff.mp h
      simpa using nf_meshingSum hα (ih s (by simp) hs) hm
    · simpa [nf_oadd_iff] using ih s (by simp) (wellTyped_omegaPow_iff.mp h)

/-- A well-typed step-down argument of base at most `n` gives step-downs at `n` from its top to its
bottom. -/
lemma WellTyped.stepsDown (h : WellTyped s) (hn : base s ≤ n) : StepsDown n (top s) (bottom s) := by
  induction s using ISigma1.sigma1_order_induction
  · definability
  case ind s ih =>
    rcases h.cases with (⟨m, α, rfl⟩ | ⟨s, t, rfl⟩ | ⟨α, s, rfl⟩ | ⟨s, rfl⟩)
    · simpa using stepsDown_stepDown_of_le (wellTyped_fund_iff.mp h) (by simpa using hn)
    · obtain ⟨hs, ht, hst⟩ := wellTyped_composition_iff.mp h
      rw [base_composition, max_le_iff] at hn
      have hs' := ih s (by simp) hs hn.1
      rw [hst] at hs'
      simpa using (ih t (by simp) ht hn.2).trans hs'
    · obtain ⟨hs, hα, hm⟩ := wellTyped_add_iff.mp h
      rw [base_add] at hn
      simpa using (ih s (by simp) hs hn).meshingSum hα hs.nf_top hm
    · replace h := wellTyped_omegaPow_iff.mp h
      rw [base_omegaPow] at hn
      simpa using (ih s (by simp) h hn).omega_pow

/-- A step-down argument for $\alpha \le_k \beta$ gives $\beta \searrow_k \alpha$.
- [Fre15, Proposition 3.7] -/
theorem Shows.stepsDown (h : Shows s α k β) : StepsDown k β α := by
  obtain ⟨hs, rfl, hk, rfl⟩ := h
  exact hs.stepsDown hk

/-- [Fre15, Lemma 2.2] -/
lemma Shows.mono (h : Shows s α k β) (hk : k ≤ k') : Shows s α k' β := by
  obtain ⟨hs, hα, hb, hβ⟩ := h
  exact ⟨hs, hα, hb.trans hk, hβ⟩

lemma Shows.nf_top (h : Shows s α k β) : NF β := h.2.2.2 ▸ h.1.nf_top

lemma Shows.nf_bottom (h : Shows s α k β) : NF α := by
  obtain ⟨i, hi⟩ := h.stepsDown
  rw [← hi]
  exact (h.nf_top.stepDownIterate k i).1

/-- The bottom of a step-down argument is at most its top.
- [Fre15, Lemma 2.2] -/
lemma Shows.eq_or_lt (h : Shows s α k β) : α = β ∨ Lt α β := h.stepsDown.eq_or_lt h.nf_top

end interpretation

end StepDownArgument

end OrdinalNotation

end FFL.FirstOrder.Arithmetic
