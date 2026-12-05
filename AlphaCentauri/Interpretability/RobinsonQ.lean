module

public import AlphaCentauri.Interpretability.Restriction
public import AlphaCentauri.Model.Basic
public import AlphaCentauri.Schemata.RobinsonQPlus

/-! # Interpretations in Robinson's arithmetic -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

/-! ## Operations on sets of numbers -/

section

variable {V : Type*} [ORingStructure V]

/-- A set containing `0` and closed under the successor. -/
def IsInductive (I : Set V) : Prop := 0 ∈ I ∧ ∀ x ∈ I, x + 1 ∈ I

/-- A set closed under the predecessor. -/
def IsPredecessorClosed (I : Set V) : Prop := ∀ x, x + 1 ∈ I → x ∈ I

/-- The elements of `I` whose right summands all lie in `I`. -/
def rightSummandCore (I : Set V) : Set V := {x | x ∈ I ∧ ∀ c y, c + y = x → y ∈ I}

/-- The elements of `I` which keep `I` closed when added on the right. -/
def addCore (I : Set V) : Set V := {x | x ∈ I ∧ ∀ y ∈ I, y + x ∈ I}

/-- The elements `y` of `I` such that `c + y ∈ I` implies `c ∈ I`. -/
def subtractCore (I : Set V) : Set V := {y | y ∈ I ∧ ∀ c, c + y ∈ I → c ∈ I}

/-- The elements of `I` which keep `I` closed when multiplied on the right. -/
def mulCore (I : Set V) : Set V := {x | x ∈ I ∧ ∀ y ∈ I, y * x ∈ I}

/-- The elements all of whose predecessors under `<` and itself lie in `I`. -/
def downCore (I : Set V) : Set V := {x | ∀ y, y = x ∨ y < x → y ∈ I}

/-- `mulCore (addCore (downCore I))`.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
def cutClosure (I : Set V) : Set V := mulCore <| addCore <| downCore I

/-- The formula defining `rightSummandCore` of the set defined by `φ`. -/
def rightSummandCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !φ x ∧ ∀ c y, c + y = x → !φ y”

/-- The formula defining `addCore` of the set defined by `φ`. -/
def addCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !φ x ∧ ∀ y, !φ y → !φ (y + x)”

/-- The formula defining `subtractCore` of the set defined by `φ`. -/
def subtractCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “y. !φ y ∧ ∀ c, !φ (c + y) → !φ c”

/-- The formula defining `mulCore` of the set defined by `φ`. -/
def mulCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. !φ x ∧ ∀ y, !φ y → !φ (y * x)”

/-- The formula defining `downCore` of the set defined by `φ`. -/
def downCoreFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “x. ∀ y, y = x ∨ y < x → !φ y”

/-- The formula defining `cutClosure` of the set defined by `φ`. -/
def cutClosureFormula (φ : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  mulCoreFormula <| addCoreFormula <| downCoreFormula φ

variable (φ : ArithmeticSemisentence 1)

@[simp]
lemma setOf_rightSummandCoreFormula :
    {x : V | V ⊧/![x] (rightSummandCoreFormula φ)} = rightSummandCore {x | V ⊧/![x] φ} := by
  ext; simp [rightSummandCoreFormula, rightSummandCore]

@[simp]
lemma setOf_addCoreFormula : {x : V | V ⊧/![x] (addCoreFormula φ)} = addCore {x | V ⊧/![x] φ} := by
  ext; simp [addCoreFormula, addCore]

@[simp]
lemma setOf_subtractCoreFormula :
    {x : V | V ⊧/![x] (subtractCoreFormula φ)} = subtractCore {x | V ⊧/![x] φ} := by
  ext; simp [subtractCoreFormula, subtractCore]

@[simp]
lemma setOf_mulCoreFormula : {x : V | V ⊧/![x] (mulCoreFormula φ)} = mulCore {x | V ⊧/![x] φ} := by
  ext; simp [mulCoreFormula, mulCore]

@[simp]
lemma setOf_downCoreFormula :
    {x : V | V ⊧/![x] (downCoreFormula φ)} = downCore {x | V ⊧/![x] φ} := by
  ext; simp [downCoreFormula, downCore]

@[simp]
lemma setOf_cutClosureFormula :
    {x : V | V ⊧/![x] (cutClosureFormula φ)} = cutClosure {x | V ⊧/![x] φ} := by
  simp [cutClosureFormula, cutClosure]

lemma IsInductive.rightSummandCore [V↓[ℒₒᵣ] ⊧* 𝗤] {I : Set V} (hI : IsInductive I) :
    IsInductive (rightSummandCore I) := by
  constructor
  · constructor
    · exact hI.1
    · intro c y h
      rw [(eq_zero_of_eq_add_zero h).2]
      exact hI.1
  · rintro x ⟨hx, hxs⟩
    constructor
    · exact hI.2 x hx
    · intro c y h
      rcases zero_or_succ y with rfl | ⟨y, rfl⟩
      · exact hI.1
      · rw [Arithmetic.add_succ] at h
        exact hI.2 y (hxs c y (succ_inj h))

end

/-! ## Cuts in $\mathsf{Q}^+$ -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗤⁺] {I : Set V} {x y z : V}

/-- A set closed downward under `<`. -/
def IsDownwardClosed (I : Set V) : Prop := ∀ x y, y < x → x ∈ I → y ∈ I

lemma IsInductive.downCore (hI : IsInductive I) : IsInductive (downCore I) := by
  constructor
  · rintro y (rfl | hy)
    · exact hI.1
    · exact absurd hy not_le_zero
  · intro x hx y hy
    rcases hy with rfl | hy
    · exact hI.2 x (hx x (Or.inl rfl))
    · exact hx y (RobinsonQPlus.eq_or_lt_of_lt_succ hy)

lemma isDownwardClosed_downCore : IsDownwardClosed (downCore I) := by
  intro x z hz hx y hy
  rcases hy with rfl | hy
  · exact hx y (Or.inr hz)
  · exact hx y (Or.inr (RobinsonQPlus.lt_trans hy hz))

lemma IsInductive.addCore (hI : IsInductive I) : IsInductive (addCore I) := by
  constructor
  · apply And.intro <| hI.1
    intro y hy
    simpa using hy
  · rintro x ⟨hx, hxs⟩
    apply And.intro <| hI.2 x hx
    intro y hy
    rw [Arithmetic.add_succ]
    exact hI.2 _ (hxs y hy)

lemma add_mem_addCore (hx : x ∈ addCore I) (hy : y ∈ addCore I) : x + y ∈ addCore I := by
  apply And.intro <| hy.2 x hx.1
  intro z hz
  rw [← RobinsonQPlus.add_assoc]
  exact hy.2 _ (hx.2 z hz)

lemma IsDownwardClosed.addCore (hI : IsDownwardClosed I) : IsDownwardClosed (addCore I) := by
  rintro x z hz ⟨hx, hxs⟩
  apply And.intro <| hI x z hz hx
  intro y hy
  exact hI _ _ (RobinsonQPlus.add_lt_add_left hz y) (hxs y hy)

lemma IsInductive.mulCore (hI : IsInductive I) (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) :
    IsInductive (mulCore I) := by
  constructor
  · apply And.intro <| hI.1
    intro y _
    simpa using hI.1
  · rintro x ⟨hx, hxs⟩
    apply And.intro <| hI.2 x hx
    intro y hy
    rw [Arithmetic.mul_succ]
    exact hadd _ (hxs y hy) _ hy

lemma add_mem_mulCore (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hx : x ∈ mulCore I)
    (hy : y ∈ mulCore I) : x + y ∈ mulCore I := by
  apply And.intro <| hadd _ hx.1 _ hy.1
  intro z hz
  rw [RobinsonQPlus.mul_add]
  exact hadd _ (hx.2 z hz) _ (hy.2 z hz)

lemma mul_mem_mulCore (hx : x ∈ mulCore I) (hy : y ∈ mulCore I) : x * y ∈ mulCore I := by
  apply And.intro <| hy.2 x hx.1
  intro z hz
  rw [← RobinsonQPlus.mul_assoc]
  exact hy.2 _ (hx.2 z hz)

lemma IsDownwardClosed.mulCore (hI : IsDownwardClosed I) : IsDownwardClosed (mulCore I) := by
  rintro x z hz ⟨hx, hxs⟩
  apply And.intro <| hI x z hz hx
  intro y hy
  obtain ⟨c, rfl⟩ := Arithmetic.lt_def.mp hz
  have h := hxs y hy
  rw [RobinsonQPlus.mul_add] at h
  by_cases hc : y * (c + 1) = 0
  · simpa [hc] using h
  · exact hI _ _ (lt_of_not_zero hc) h

/-- The closed cut `cutClosure I` of an inductive set `I`.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
def closedCutOfInductive (I : Set V) (hI : IsInductive I) : ClosedCut V where
  carrier := cutClosure I
  succ_mem {x} hx := (hI.downCore.addCore.mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy).2 x hx
  mem_of_lt {x y} h hy := isDownwardClosed_downCore.addCore.mulCore y x h hy
  zero_mem := (hI.downCore.addCore.mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy).1
  one_mem := by
    have h := hI.downCore.addCore.mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy
    exact zero_add_one (M := V) ▸ h.2 0 h.1
  add_mem := add_mem_mulCore fun _ hx _ hy ↦ add_mem_addCore hx hy
  mul_mem := mul_mem_mulCore

lemma closedCutOfInductive_subset (hI : IsInductive I) : (closedCutOfInductive I hI).carrier ⊆ I :=
  fun x hx ↦ hx.1.1 x (Or.inl rfl)

end

/-! ## $\mathsf{Q}^+$ in $\mathsf{Q}$ -/

namespace RobinsonQPlus

section

variable {V : Type*} [ORingStructure V]

/-- The elements `x` with `0 + x = x`. -/
def zeroAddSet : Set V := {x | 0 + x = x}

/-- The elements `x` with `(y + 1) + x = (y + x) + 1` for every `y`. -/
def succAddSet : Set V := {x | ∀ y, (y + 1) + x = (y + x) + 1}

/-- The elements `z` with `(x + y) + z = x + (y + z)` for all `x` and `y`. -/
def addAssocSet : Set V := {z | ∀ x y, (x + y) + z = x + (y + z)}

/-- The elements commuting with every element of `zeroAddSet ∩ succAddSet`. -/
def addCommSet : Set V := {y | ∀ x ∈ zeroAddSet, x ∈ succAddSet → x + y = y + x}

/-- The elements `z` with `x * (y + z) = x * y + x * z` for every `x ∈ addAssocSet` and every
`y`. -/
def distribSet : Set V := {z | ∀ x ∈ addAssocSet, ∀ y, x * (y + z) = x * y + x * z}

/-- The elements `z` with `(x * y) * z = x * (y * z)` for every `x ∈ addAssocSet` and
`y ∈ distribSet`. -/
def mulAssocSet : Set V := {z | ∀ x ∈ addAssocSet, ∀ y ∈ distribSet, (x * y) * z = x * (y * z)}

/-- The intersection of `zeroAddSet`, `succAddSet`, `addAssocSet`, `addCommSet`, `distribSet` and
`mulAssocSet`. -/
def baseSet : Set V := {x | x ∈ zeroAddSet ∧ x ∈ succAddSet ∧ x ∈ addAssocSet ∧ x ∈ addCommSet ∧
  x ∈ distribSet ∧ x ∈ mulAssocSet}

/-- The elements of `baseSet` all of whose right summands lie in `baseSet` together with their
right summands. -/
def summandClosedSet : Set V := rightSummandCore <| rightSummandCore baseSet

def addClosedSet : Set V := addCore summandClosedSet

def subtractClosedSet : Set V := subtractCore addClosedSet

/-- The domain of the interpretation of $\mathsf{Q}^+$ in $\mathsf{Q}$.
- [HP98, Lemma V.5.8] -/
def domain : Set V := mulCore subtractClosedSet

/-- The formula defining `zeroAddSet`. -/
def zeroAddFormula : ArithmeticSemisentence 1 := “x. 0 + x = x”

/-- The formula defining `succAddSet`. -/
def succAddFormula : ArithmeticSemisentence 1 := “x. ∀ y, (y + 1) + x = (y + x) + 1”

/-- The formula defining `addAssocSet`. -/
def addAssocFormula : ArithmeticSemisentence 1 := “z. ∀ x y, (x + y) + z = x + (y + z)”

/-- The formula defining `addCommSet`. -/
def addCommFormula : ArithmeticSemisentence 1 :=
  “y. ∀ x, !zeroAddFormula x → !succAddFormula x → x + y = y + x”

/-- The formula defining `distribSet`. -/
def distribFormula : ArithmeticSemisentence 1 :=
  “z. ∀ x, !addAssocFormula x → ∀ y, x * (y + z) = x * y + x * z”

/-- The formula defining `mulAssocSet`. -/
def mulAssocFormula : ArithmeticSemisentence 1 :=
  “z. ∀ x, !addAssocFormula x → ∀ y, !distribFormula y → (x * y) * z = x * (y * z)”

/-- The formula defining `baseSet`. -/
def baseFormula : ArithmeticSemisentence 1 :=
  “x. !zeroAddFormula x ∧ !succAddFormula x ∧ !addAssocFormula x ∧ !addCommFormula x ∧
    !distribFormula x ∧ !mulAssocFormula x”

/-- The formula defining `domain`. -/
def domainFormula : ArithmeticSemisentence 1 :=
  mulCoreFormula <| subtractCoreFormula <| addCoreFormula <| rightSummandCoreFormula <|
    rightSummandCoreFormula baseFormula

variable {x : V}

@[simp]
lemma eval_zeroAddFormula : V ⊧/![x] zeroAddFormula ↔ x ∈ zeroAddSet := by
  simp [zeroAddFormula, zeroAddSet]

@[simp]
lemma eval_succAddFormula : V ⊧/![x] succAddFormula ↔ x ∈ succAddSet := by
  simp [succAddFormula, succAddSet]

@[simp]
lemma eval_addAssocFormula : V ⊧/![x] addAssocFormula ↔ x ∈ addAssocSet := by
  simp [addAssocFormula, addAssocSet]

@[simp]
lemma eval_addCommFormula : V ⊧/![x] addCommFormula ↔ x ∈ addCommSet := by
  simp [addCommFormula, addCommSet]

@[simp]
lemma eval_distribFormula : V ⊧/![x] distribFormula ↔ x ∈ distribSet := by
  simp [distribFormula, distribSet]

@[simp]
lemma eval_mulAssocFormula : V ⊧/![x] mulAssocFormula ↔ x ∈ mulAssocSet := by
  simp [mulAssocFormula, mulAssocSet]

@[simp]
lemma eval_domainFormula : V ⊧/![x] domainFormula ↔ x ∈ domain := by
  have h : {x : V | V ⊧/![x] baseFormula} = baseSet := by
    ext
    simp [baseFormula, baseSet]
  have h₁ : {x : V | V ⊧/![x] domainFormula} = domain := by
    simp [domainFormula, domain, subtractClosedSet, addClosedSet, summandClosedSet, h]
  exact Set.ext_iff.mp h₁ x

variable [V↓[ℒₒᵣ] ⊧* 𝗤] {y z : V}

lemma isInductive_zeroAddSet : IsInductive (zeroAddSet : Set V) := by
  constructor
  · exact Arithmetic.add_zero
  · intro x hx
    simp only [zeroAddSet, Set.mem_ofPred_eq, Arithmetic.add_succ] at hx ⊢
    rw [hx]

lemma isPredecessorClosed_zeroAddSet : IsPredecessorClosed (zeroAddSet : Set V) := by
  intro x hx
  simp only [zeroAddSet, Set.mem_ofPred_eq, Arithmetic.add_succ] at hx ⊢
  exact succ_inj hx

lemma isInductive_succAddSet : IsInductive (succAddSet : Set V) := by
  constructor
  · intro y
    simp
  · intro x hx y
    rw [Arithmetic.add_succ, hx, Arithmetic.add_succ]

lemma isPredecessorClosed_succAddSet : IsPredecessorClosed (succAddSet : Set V) := by
  intro x hx y
  have h := hx y
  rw [Arithmetic.add_succ, Arithmetic.add_succ] at h
  exact succ_inj h

lemma isInductive_addAssocSet : IsInductive (addAssocSet : Set V) := by
  constructor
  · intro x y
    simp
  · intro z hz x y
    simp only [Arithmetic.add_succ, hz x y]

lemma isInductive_addCommSet : IsInductive (addCommSet : Set V) := by
  constructor
  · intro x hx _
    simpa using hx.symm
  · intro y hy x hx₁ hx₂
    rw [Arithmetic.add_succ, hy x hx₁ hx₂, hx₂]

lemma isInductive_distribSet : IsInductive (distribSet : Set V) := by
  constructor
  · intro x _ y
    simp
  · intro z hz x hx y
    simp only [Arithmetic.add_succ, Arithmetic.mul_succ, hz x hx y, hx (x * y) (x * z)]

lemma isInductive_mulAssocSet : IsInductive (mulAssocSet : Set V) := by
  constructor
  · intro x _ y _
    simp
  · intro z hz x hx y hy
    simp only [Arithmetic.mul_succ, hz x hx y hy, hy x hx]

lemma isInductive_baseSet : IsInductive (baseSet : Set V) := by
  constructor
  · exact ⟨isInductive_zeroAddSet.1, isInductive_succAddSet.1, isInductive_addAssocSet.1,
      isInductive_addCommSet.1, isInductive_distribSet.1, isInductive_mulAssocSet.1⟩
  · rintro x ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨isInductive_zeroAddSet.2 x h₁, isInductive_succAddSet.2 x h₂,
      isInductive_addAssocSet.2 x h₃, isInductive_addCommSet.2 x h₄,
      isInductive_distribSet.2 x h₅, isInductive_mulAssocSet.2 x h₆⟩

lemma isInductive_summandClosedSet : IsInductive (summandClosedSet : Set V) :=
  isInductive_baseSet.rightSummandCore.rightSummandCore

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mem_summandClosedSet_of_add_mem {c : V} (h : c + y ∈ summandClosedSet) :
    y ∈ summandClosedSet := by
  have hy : y ∈ rightSummandCore baseSet := h.2 c y rfl
  apply And.intro <| hy
  intro d w hw
  have h₁ : (c + d) + w = c + y := by rw [← hw]; exact (hy.2 d w hw).2.2.1 c d
  exact h.2 (c + d) w h₁

lemma isPredecessorClosed_summandClosedSet : IsPredecessorClosed (summandClosedSet : Set V) := by
  intro x hx
  obtain ⟨h₁, h₂, -⟩ := hx.1.1
  have h₃ := isPredecessorClosed_zeroAddSet x h₁
  have h₄ : 1 + x = x + 1 := by
    simpa [show (0 : V) + x = x from h₃] using isPredecessorClosed_succAddSet x h₂ 0
  exact mem_summandClosedSet_of_add_mem (c := 1) (h₄ ▸ hx)

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mem_addAssocSet_of_mem_summandClosedSet (h : x ∈ summandClosedSet) : x ∈ addAssocSet :=
  h.1.1.2.2.1

lemma isInductive_addClosedSet : IsInductive (addClosedSet : Set V) := by
  constructor
  · apply And.intro <| isInductive_summandClosedSet.1
    intro y hy
    simpa using hy
  · rintro x ⟨hx, hxs⟩
    apply And.intro <| isInductive_summandClosedSet.2 x hx
    intro y hy
    rw [Arithmetic.add_succ]
    exact isInductive_summandClosedSet.2 _ (hxs y hy)

lemma isPredecessorClosed_addClosedSet : IsPredecessorClosed (addClosedSet : Set V) := by
  rintro x ⟨hx, hxs⟩
  apply And.intro <| isPredecessorClosed_summandClosedSet x hx
  intro y hy
  apply isPredecessorClosed_summandClosedSet
  rw [← Arithmetic.add_succ]
  exact hxs y hy

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma add_mem_addClosedSet (hx : x ∈ addClosedSet) (hy : y ∈ addClosedSet) :
    x + y ∈ addClosedSet := by
  apply And.intro <| hy.2 x hx.1
  intro z hz
  rw [← mem_addAssocSet_of_mem_summandClosedSet hy.1 z x]
  exact hy.2 _ (hx.2 z hz)

lemma isInductive_subtractClosedSet : IsInductive (subtractClosedSet : Set V) := by
  constructor
  · apply And.intro <| isInductive_addClosedSet.1
    intro c hc
    simpa using hc
  · rintro y ⟨hy, hys⟩
    apply And.intro <| isInductive_addClosedSet.2 y hy
    intro c hc
    rw [Arithmetic.add_succ] at hc
    exact hys c (isPredecessorClosed_addClosedSet _ hc)

lemma isPredecessorClosed_subtractClosedSet :
    IsPredecessorClosed (subtractClosedSet : Set V) := by
  rintro y ⟨hy, hys⟩
  apply And.intro <| isPredecessorClosed_addClosedSet y hy
  intro c hc
  apply hys c
  rw [Arithmetic.add_succ]
  exact isInductive_addClosedSet.2 _ hc

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma add_mem_subtractClosedSet (hx : x ∈ subtractClosedSet) (hy : y ∈ subtractClosedSet) :
    x + y ∈ subtractClosedSet := by
  apply And.intro <| add_mem_addClosedSet hx.1 hy.1
  intro c hc
  rw [← mem_addAssocSet_of_mem_summandClosedSet hy.1.1 c x] at hc
  exact hx.2 c (hy.2 _ hc)

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mem_subtractClosedSet_of_add_mem (h : x + y ∈ subtractClosedSet)
    (hy : y ∈ subtractClosedSet) : x ∈ subtractClosedSet := by
  apply And.intro <| hy.2 x h.1
  intro c hc
  apply h.2 c
  rw [← mem_addAssocSet_of_mem_summandClosedSet hy.1.1 c x]
  exact add_mem_addClosedSet hc hy.1

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mem_baseSet_of_mem_domain (h : x ∈ domain) : x ∈ baseSet := h.1.1.1.1.1

lemma isInductive_domain : IsInductive (domain : Set V) := by
  constructor
  · apply And.intro <| isInductive_subtractClosedSet.1
    intro y _
    simpa using isInductive_subtractClosedSet.1
  · rintro x ⟨hx, hxs⟩
    apply And.intro <| isInductive_subtractClosedSet.2 x hx
    intro y hy
    rw [Arithmetic.mul_succ]
    exact add_mem_subtractClosedSet (hxs y hy) hy

lemma isPredecessorClosed_domain : IsPredecessorClosed (domain : Set V) := by
  rintro x ⟨hx, hxs⟩
  apply And.intro <| isPredecessorClosed_subtractClosedSet x hx
  intro y hy
  apply mem_subtractClosedSet_of_add_mem _ hy
  rw [← Arithmetic.mul_succ]
  exact hxs y hy

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma add_mem_domain (hx : x ∈ domain) (hy : y ∈ domain) : x + y ∈ domain := by
  apply And.intro <| add_mem_subtractClosedSet hx.1 hy.1
  intro z hz
  rw [(mem_baseSet_of_mem_domain hy).2.2.2.2.1 z (mem_addAssocSet_of_mem_summandClosedSet hz.1.1) x]
  exact add_mem_subtractClosedSet (hx.2 z hz) (hy.2 z hz)

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mul_mem_domain (hx : x ∈ domain) (hy : y ∈ domain) : x * y ∈ domain := by
  apply And.intro <| hy.2 x hx.1
  intro z hz
  have hz' := mem_addAssocSet_of_mem_summandClosedSet hz.1.1
  rw [← (mem_baseSet_of_mem_domain hy).2.2.2.2.2 z hz' x (mem_baseSet_of_mem_domain hx).2.2.2.2.1]
  exact hy.2 _ (hx.2 z hz)

omit [V↓[ℒₒᵣ] ⊧* 𝗤] in
lemma mem_domain_of_add_mem (h : x + y ∈ domain) (hy : y ∈ domain) : x ∈ domain := by
  apply And.intro <| mem_subtractClosedSet_of_add_mem h.1 hy.1
  intro z hz
  apply mem_subtractClosedSet_of_add_mem _ (hy.2 z hz)
  rw [← (mem_baseSet_of_mem_domain hy).2.2.2.2.1 z
    (mem_addAssocSet_of_mem_summandClosedSet hz.1.1) x]
  exact h.2 z hz

lemma zero_or_succ_of_mem_domain (hx : x ∈ domain) : x = 0 ∨ ∃ y ∈ domain, x = y + 1 := by
  rcases zero_or_succ x with h | ⟨y, rfl⟩
  · exact Or.inl h
  · apply Or.inr
    use y
    exact ⟨isPredecessorClosed_domain y hx, rfl⟩

lemma lt_iff_of_mem_domain (hx : x ∈ domain) (hy : y ∈ domain) :
    x < y ↔ ∃ c ∈ domain, x + (c + 1) = y := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Arithmetic.lt_def.mp h
    have h₁ : c + 1 ∈ summandClosedSet := mem_summandClosedSet_of_add_mem (c := x) (hc ▸ hy.1.1.1)
    obtain ⟨hA, hC, -⟩ := mem_baseSet_of_mem_domain hx
    have h₂ : (c + 1) + x ∈ domain := by
      rw [← h₁.1.1.2.2.2.1 x hA hC, hc]
      exact hy
    use c
    exact ⟨isPredecessorClosed_domain c (mem_domain_of_add_mem h₂ hx), hc⟩
  · rintro ⟨c, -, hc⟩
    apply Arithmetic.lt_def.mpr
    use c

lemma one_mem_domain : (1 : V) ∈ domain :=
  zero_add_one (M := V) ▸ isInductive_domain.2 0 isInductive_domain.1

instance : ORingStructure (domain : Set V) where
  zero := ⟨0, isInductive_domain.1⟩
  one := ⟨1, one_mem_domain⟩
  add a b := ⟨a + b, add_mem_domain a.2 b.2⟩
  mul a b := ⟨a * b, mul_mem_domain a.2 b.2⟩
  lt a b := a.1 < b.1

@[simp]
lemma val_zero : ((0 : (domain : Set V)) : V) = 0 := rfl

@[simp]
lemma val_one : ((1 : (domain : Set V)) : V) = 1 := rfl

@[simp]
lemma val_add (a b : (domain : Set V)) : ((a + b : (domain : Set V)) : V) = a + b := rfl

@[simp]
lemma val_mul (a b : (domain : Set V)) : ((a * b : (domain : Set V)) : V) = a * b := rfl

instance : (domain : Set V)↓[ℒₒᵣ] ⊧* 𝗤⁺ := models_theory_iff.mpr <| by
  rintro σ (hσ | hσ)
  · rcases hσ
    case equal hσ =>
      have h₁ : (domain : Set V)↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
      exact models_theory_iff.mp h₁ _ hσ
    case succNeZero => simp [models_iff, Subtype.ext_iff]
    case succInj =>
      simpa [models_iff, Subtype.ext_iff] using fun a _ b _ ↦ succ_inj (a := a) (b := b)
    case zeroOrSucc =>
      simpa [models_iff, Subtype.ext_iff] using fun a ha ↦ zero_or_succ_of_mem_domain (x := a) ha
    case addZero => simp [models_iff, Subtype.ext_iff]
    case addSucc =>
      simpa [models_iff, Subtype.ext_iff] using fun a _ b _ ↦ Arithmetic.add_succ a b
    case mulZero => simp [models_iff, Subtype.ext_iff]
    case mulSucc =>
      simpa [models_iff, Subtype.ext_iff] using fun a _ b _ ↦ Arithmetic.mul_succ a b
    case ltDef =>
      simpa [models_iff, Subtype.ext_iff] using fun a ha b hb ↦ lt_iff_of_mem_domain ha hb
  · rcases hσ with rfl | rfl | rfl | rfl
    · simpa [models_iff, Subtype.ext_iff] using fun a _ b _ c hc ↦
        (mem_baseSet_of_mem_domain hc).2.2.1 a b
    · simpa [models_iff, Subtype.ext_iff] using fun a ha b hb ↦
        (mem_baseSet_of_mem_domain hb).2.2.2.1 a (mem_baseSet_of_mem_domain ha).1
          (mem_baseSet_of_mem_domain ha).2.1
    · simpa [models_iff, Subtype.ext_iff] using fun a ha b _ c hc ↦
        (mem_baseSet_of_mem_domain hc).2.2.2.2.1 a (mem_baseSet_of_mem_domain ha).2.2.1 b
    · simpa [models_iff, Subtype.ext_iff] using fun a ha b hb c hc ↦
        (mem_baseSet_of_mem_domain hc).2.2.2.2.2 a (mem_baseSet_of_mem_domain ha).2.2.1 b
          (mem_baseSet_of_mem_domain hb).2.2.2.2.1

/-- The inclusion of `domain` into `V`. -/
def domainEmbedding : (domain : Set V) ↪ₛ[ℒₒᵣ] V where
  toFun := Subtype.val
  func' f v := by cases f <;> rfl
  rel' r _ := by cases r; exacts [congrArg Subtype.val, id]
  toFun_inj := Subtype.val_injective
  rel_inv' r _ := by cases r; exacts [Subtype.ext, id]

@[simp]
lemma domainEmbedding_apply (x : (domain : Set V)) : domainEmbedding x = x.val := rfl

end

/-- $\mathsf{Q}$ interprets $\mathsf{Q}^+$.
- [HP98, Lemma V.5.8] -/
noncomputable abbrev interpretationInQ : 𝗤 ⊳ 𝗤⁺ := restrictInterpretation domainFormula <| by
  intro V _ _
  use (domain : Set V), inferInstance, domainEmbedding
  and_intros
  · intro x
    simp
  · infer_instance

end RobinsonQPlus

namespace PeanoMinus

section

variable {V : Type*} [ORingStructure V]

/-- The elements comparable with every element. -/
def trichotomySet : Set V := {x | ∀ y, x < y ∨ x = y ∨ y < x}

/-- The elements `x` with `¬x < x`. -/
def irreflexiveSet : Set V := {x | ¬x < x}

/-- The elements `x` with `0 * x = 0`. -/
def zeroMulSet : Set V := {x | 0 * x = 0}

/-- The elements `x` with `(y + 1) * x = y * x + x` for every `y`. -/
def succMulSet : Set V := {x | ∀ y, (y + 1) * x = y * x + x}

/-- The elements commuting under multiplication with every element of `zeroMulSet ∩ succMulSet`. -/
def mulCommSet : Set V := {x | ∀ y ∈ zeroMulSet, y ∈ succMulSet → x * y = y * x}

/-- The intersection of `trichotomySet`, `irreflexiveSet`, `zeroMulSet`, `succMulSet` and
`mulCommSet`. -/
def baseSet : Set V := {x | x ∈ trichotomySet ∧ x ∈ irreflexiveSet ∧ x ∈ zeroMulSet ∧
  x ∈ succMulSet ∧ x ∈ mulCommSet}

/-- The formula defining `trichotomySet`. -/
def trichotomyFormula : ArithmeticSemisentence 1 := “x. ∀ y, x < y ∨ x = y ∨ y < x”

/-- The formula defining `irreflexiveSet`. -/
def irreflexiveFormula : ArithmeticSemisentence 1 := “x. ¬x < x”

/-- The formula defining `zeroMulSet`. -/
def zeroMulFormula : ArithmeticSemisentence 1 := “x. 0 * x = 0”

/-- The formula defining `succMulSet`. -/
def succMulFormula : ArithmeticSemisentence 1 := “x. ∀ y, (y + 1) * x = y * x + x”

/-- The formula defining `mulCommSet`. -/
def mulCommFormula : ArithmeticSemisentence 1 :=
  “x. ∀ y, !zeroMulFormula y → !succMulFormula y → x * y = y * x”

/-- The formula defining `baseSet`. -/
def baseFormula : ArithmeticSemisentence 1 :=
  “x. !trichotomyFormula x ∧ !irreflexiveFormula x ∧ !zeroMulFormula x ∧ !succMulFormula x ∧
    !mulCommFormula x”

/-- The formula defining the domain of the interpretation of $\mathsf{PA}^-$ in $\mathsf{Q}^+$. -/
def domainFormula : ArithmeticSemisentence 1 := cutClosureFormula baseFormula

variable {x : V}

@[simp]
lemma eval_trichotomyFormula : V ⊧/![x] trichotomyFormula ↔ x ∈ trichotomySet := by
  simp [trichotomyFormula, trichotomySet]

@[simp]
lemma eval_irreflexiveFormula : V ⊧/![x] irreflexiveFormula ↔ x ∈ irreflexiveSet := by
  simp [irreflexiveFormula, irreflexiveSet]

@[simp]
lemma eval_zeroMulFormula : V ⊧/![x] zeroMulFormula ↔ x ∈ zeroMulSet := by
  simp [zeroMulFormula, zeroMulSet]

@[simp]
lemma eval_succMulFormula : V ⊧/![x] succMulFormula ↔ x ∈ succMulSet := by
  simp [succMulFormula, succMulSet]

@[simp]
lemma eval_mulCommFormula : V ⊧/![x] mulCommFormula ↔ x ∈ mulCommSet := by
  simp [mulCommFormula, mulCommSet]

lemma setOf_domainFormula : {x : V | V ⊧/![x] domainFormula} = cutClosure baseSet := by
  have h : {x : V | V ⊧/![x] baseFormula} = baseSet := by
    ext
    simp [baseFormula, baseSet]
  simp [domainFormula, h]

variable [V↓[ℒₒᵣ] ⊧* 𝗤⁺]

lemma isInductive_trichotomySet : IsInductive (trichotomySet : Set V) := by
  constructor
  · intro y
    rcases zero_or_succ y with rfl | ⟨y, rfl⟩
    · exact Or.inr <| Or.inl rfl
    · exact Or.inl <| RobinsonQPlus.zero_lt_succ y
  · intro x hx y
    rcases hx y with h | rfl | h
    · rcases RobinsonQPlus.succ_eq_or_lt_of_lt h with h | h
      · exact Or.inr <| Or.inl h
      · exact Or.inl h
    · exact Or.inr <| Or.inr <| RobinsonQPlus.lt_succ_self _
    · exact Or.inr <| Or.inr <| RobinsonQPlus.lt_trans h (RobinsonQPlus.lt_succ_self x)

lemma isInductive_irreflexiveSet : IsInductive (irreflexiveSet : Set V) := by
  constructor
  · exact not_le_zero
  · intro x hx h
    apply hx
    obtain ⟨c, hc⟩ := Arithmetic.lt_def.mp h
    rw [Arithmetic.add_succ] at hc
    apply Arithmetic.lt_def.mpr
    use c
    rw [show x + (c + 1) = x + 1 + c by ac_rfl]
    exact succ_inj hc

lemma isInductive_zeroMulSet : IsInductive (zeroMulSet : Set V) := by
  constructor
  · exact Arithmetic.mul_zero 0
  · intro x hx
    simp only [zeroMulSet, Set.mem_ofPred_eq, Arithmetic.mul_succ] at hx ⊢
    simp [hx]

lemma isInductive_succMulSet : IsInductive (succMulSet : Set V) := by
  constructor
  · intro y
    simp
  · intro x hx y
    rw [Arithmetic.mul_succ, hx y, Arithmetic.mul_succ]
    ac_rfl

lemma isInductive_mulCommSet : IsInductive (mulCommSet : Set V) := by
  constructor
  · intro y hy _
    rw [Arithmetic.mul_zero]
    exact hy
  · intro x hx y hy₁ hy₂
    rw [hy₂ x, hx y hy₁ hy₂, Arithmetic.mul_succ]

lemma isInductive_baseSet : IsInductive (baseSet : Set V) := by
  constructor
  · exact ⟨isInductive_trichotomySet.1, isInductive_irreflexiveSet.1, isInductive_zeroMulSet.1,
      isInductive_succMulSet.1, isInductive_mulCommSet.1⟩
  · rintro x ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨isInductive_trichotomySet.2 x h₁, isInductive_irreflexiveSet.2 x h₂,
      isInductive_zeroMulSet.2 x h₃, isInductive_succMulSet.2 x h₄, isInductive_mulCommSet.2 x h₅⟩

/-- The domain of the interpretation of $\mathsf{PA}^-$ in $\mathsf{Q}^+$.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
def domain (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗤⁺] : ClosedCut V :=
  closedCutOfInductive baseSet isInductive_baseSet

lemma eval_domainFormula : V ⊧/![x] domainFormula ↔ x ∈ (domain V).carrier :=
  Set.ext_iff.mp setOf_domainFormula x

lemma mem_baseSet_of_mem_domain (hx : x ∈ (domain V).carrier) : x ∈ baseSet :=
  closedCutOfInductive_subset _ hx

lemma mul_comm_of_mem_domain {y : V} (hx : x ∈ (domain V).carrier)
    (hy : y ∈ (domain V).carrier) : x * y = y * x :=
  (mem_baseSet_of_mem_domain hx).2.2.2.2 y (mem_baseSet_of_mem_domain hy).2.2.1
    (mem_baseSet_of_mem_domain hy).2.2.2.1

lemma exists_succ_mem_domain_of_lt {y : V} (hy : y ∈ (domain V).carrier) (h : x < y) :
    ∃ c, c + 1 ∈ (domain V).carrier ∧ c + 1 < y + 1 ∧ x + (c + 1) = y := by
  obtain ⟨c, hc⟩ := Arithmetic.lt_def.mp h
  have h₁ : c + 1 = y ∨ c + 1 < y := by
    rw [← hc, RobinsonQPlus.add_comm x]
    rcases zero_or_succ x with rfl | ⟨x, rfl⟩
    · exact Or.inl Arithmetic.add_zero.symm
    · exact Or.inr <| lt_of_not_zero (Arithmetic.succ_ne_zero x)
  use c
  rcases h₁ with h₁ | h₁
  · exact ⟨h₁ ▸ hy, h₁ ▸ RobinsonQPlus.lt_succ_self _, hc⟩
  · exact ⟨(domain V).mem_of_lt h₁ hy, RobinsonQPlus.lt_trans h₁ (RobinsonQPlus.lt_succ_self _), hc⟩

lemma exists_add_mem_domain_of_lt {y : V} (hy : y ∈ (domain V).carrier) (h : x < y) :
    ∃ z, ∃ (_ : z ∈ (domain V).carrier), z < y + 1 ∧ x + z = y := by
  obtain ⟨c, hc, h₁, h₂⟩ := exists_succ_mem_domain_of_lt hy h
  use c + 1

lemma mul_lt_mul_of_mem_domain {y z : V} (hx : x ∈ (domain V).carrier)
    (hy : y ∈ (domain V).carrier) (hz : z ∈ (domain V).carrier) (h : x < y) (hz₀ : 0 < z) :
    x * z < y * z := by
  obtain ⟨c, hc, -, rfl⟩ := exists_succ_mem_domain_of_lt hy h
  rcases zero_or_succ z with rfl | ⟨z, rfl⟩
  · exact absurd hz₀ not_le_zero
  have h₁ : (x + (c + 1)) * (z + 1) = x * (z + 1) + (z + 1) * (c + 1) := by
    rw [mul_comm_of_mem_domain hy hz, RobinsonQPlus.mul_add, mul_comm_of_mem_domain hz hx]
  rw [h₁]
  apply lt_of_not_zero
  rw [Arithmetic.mul_succ, Arithmetic.add_succ]
  exact Arithmetic.succ_ne_zero _

instance : (domain V).carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_theory_iff.mpr <| by
  intro σ hσ
  rcases hσ
  case equal hσ =>
    have h₁ : (domain V).carrier↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp h₁ _ hσ
  case addZero => simp [models_iff]
  case mulZero => simp [models_iff]
  case mulOne => simp [models_iff]
  case addAssoc => simpa [models_iff] using fun a _ b _ c _ ↦ RobinsonQPlus.add_assoc a b c
  case addComm => simpa [models_iff] using fun a _ b _ ↦ RobinsonQPlus.add_comm a b
  case mulAssoc => simpa [models_iff] using fun a _ b _ c _ ↦ RobinsonQPlus.mul_assoc a b c
  case distr => simpa [models_iff] using fun a _ b _ c _ ↦ RobinsonQPlus.mul_add a b c
  case mulComm => simpa [models_iff] using fun a ha b hb ↦ mul_comm_of_mem_domain ha hb
  case ltIrrefl => simpa [models_iff] using fun a ha ↦
    show ¬a < a from (mem_baseSet_of_mem_domain ha).2.1
  case ltTrans =>
    simpa [models_iff] using fun a _ b _ c _ ↦ RobinsonQPlus.lt_trans (x := a) (y := b) (z := c)
  case ltTri => simpa [models_iff] using fun a ha b _ ↦ (mem_baseSet_of_mem_domain ha).1 b
  case zeroLe =>
    simpa [models_iff, Tarski.Structure.le_iff_of_eq_of_lt] using fun a _ ↦
      RobinsonQPlus.zero_eq_or_lt (M := V) a
  case zeroLtOne => simp [models_iff]
  case oneLeOfZeroLt =>
    simpa [models_iff, Tarski.Structure.le_iff_of_eq_of_lt] using fun a _ (h : (0 : V) < a) ↦
      zero_add_one (M := V) ▸ RobinsonQPlus.succ_eq_or_lt_of_lt h
  case addLtAdd =>
    simpa [models_iff] using fun a _ b _ c _ (h : a < b) ↦ RobinsonQPlus.add_lt_add_right h c
  case mulLtMul =>
    simpa [models_iff] using fun a ha b hb c hc h hc₀ ↦ mul_lt_mul_of_mem_domain ha hb hc h hc₀
  case addEqOfLt =>
    simpa [models_iff, Semiformula.eval_bexsLTSucc] using fun a _ b hb h ↦
      exists_add_mem_domain_of_lt (x := a) hb h

end

/-- $\mathsf{Q}^+$ interprets $\mathsf{PA}^-$.
- [HP98, Lemma V.5.9, Lemma V.5.10] -/
noncomputable abbrev interpretationInQPlus : 𝗤⁺ ⊳ 𝗣𝗔⁻ := restrictInterpretation domainFormula <| by
  intro V _ _
  use (domain V).carrier, inferInstance, (domain V).endExtension.emb
  and_intros
  · simp [eval_domainFormula]
  · infer_instance

/-- $\mathsf{Q}$ interprets $\mathsf{PA}^-$.
- [HP98, Lemma V.5.8, Lemma V.5.9, Lemma V.5.10] -/
noncomputable abbrev interpretationInQ : 𝗤 ⊳ 𝗣𝗔⁻ :=
  interpretationInQPlus.comp RobinsonQPlus.interpretationInQ

end PeanoMinus

end FFL.FirstOrder.Arithmetic
