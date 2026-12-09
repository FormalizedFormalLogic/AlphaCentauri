module

public import AlphaCentauri.Interpretability.Shortening
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Pairing
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.R0.Cobham

/-!
# Definable cuts in models of $\mathsf{R}_0$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.R0.Visser

open ORingStructure
open scoped FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] {P : V → Prop} {R : V → V → Prop}
  {φ : ArithmeticSemisentence 1} {ψ : ArithmeticSemisentence 2} {a b e i j k m n x y z : V}

section definitions

/-- Cobham's order has the order-theoretic properties of a numeral at `x`. -/
@[mk_iff]
structure IsTame (x : V) : Prop where
  total : ∀ y, x ≤ᶜ y ∨ y ≤ᶜ x
  trans : ∀ y z, z ≤ᶜ y → y ≤ᶜ x → z ≤ᶜ x
  antisymm : ∀ y, x ≤ᶜ y → y ≤ᶜ x → x = y
  zero_le : 0 ≤ᶜ x
  add_one_le : ∀ y, x ≤ᶜ y → x = y ∨ x + 1 ≤ᶜ y
  le_add_one_iff : ∀ y, y ≤ᶜ x + 1 ↔ y ≤ᶜ x ∨ y = x + 1
  not_add_one_le : ¬x + 1 ≤ᶜ x
  add_zero : x + 0 = x
  zero_add : 0 + x = x
  mul_zero : x * 0 = 0
  mul_one : x * 1 = x
  one_mul : 1 * x = x

/-- Cobham's order has the order-theoretic properties of a numeral at `x`. -/
def isTameDef : ArithmeticSemisentence 1 := “x.
  (∀ y, !cobhamLEDef x y ∨ !cobhamLEDef y x) ∧
  (∀ y z, !cobhamLEDef z y → !cobhamLEDef y x → !cobhamLEDef z x) ∧
  (∀ y, !cobhamLEDef x y → !cobhamLEDef y x → x = y) ∧
  !cobhamLEDef 0 x ∧
  (∀ y, !cobhamLEDef x y → x = y ∨ !cobhamLEDef (x + 1) y) ∧
  (∀ y, !cobhamLEDef y (x + 1) ↔ !cobhamLEDef y x ∨ y = x + 1) ∧
  ¬!cobhamLEDef (x + 1) x ∧
  x + 0 = x ∧ 0 + x = x ∧ x * 0 = 0 ∧ x * 1 = x ∧ 1 * x = x”

/-- Addition and multiplication behave at `x`, `y` and `z` as at numerals. -/
@[mk_iff]
structure IsTame₃ (x y z : V) : Prop where
  add_assoc : x + y + z = x + (y + z)
  mul_assoc : x * y * z = x * (y * z)
  mul_add : x * (y + z) = x * y + x * z
  add_le_add_left : y ≤ᶜ z → x + y ≤ᶜ x + z
  mul_le_mul_left : y ≤ᶜ z → x * y ≤ᶜ x * z
  le_add_right : x ≤ᶜ x + y
  mkPair_le_left : y ≤ᶜ z → mkPair y x ≤ᶜ mkPair z x
  mkPair_le_right : y ≤ᶜ z → mkPair x y ≤ᶜ mkPair x z

/-- Addition and multiplication behave at `x`, `y` and `z` as at numerals. -/
def isTame₃Def : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “x y z.
  x + y + z = x + (y + z) ∧ x * y * z = x * (y * z) ∧ x * (y + z) = x * y + x * z ∧
  (!cobhamLEDef y z → !cobhamLEDef (x + y) (x + z)) ∧
  (!cobhamLEDef y z → !cobhamLEDef (x * y) (x * z)) ∧
  !cobhamLEDef x (x + y) ∧
  (!cobhamLEDef y z → !cobhamLEDef (!mkPairTerm y x) (!mkPairTerm z x)) ∧
  (!cobhamLEDef y z → !cobhamLEDef (!mkPairTerm x y) (!mkPairTerm x z))”

/-- The sets `R · i` and `R · j` agree below `m`. -/
def Agree (R : V → V → Prop) (m i j : V) : Prop := ∀ e, e <ᶜ m → (R e i ↔ R e j)

/-- The sets defined by `ψ` with the parameters `i` and `j` agree below `m`. -/
def agreeDef (ψ : ArithmeticSemisentence 2) : ArithmeticSemisentence 3 :=
  “m i j. ∀ e, !cobhamLTDef e m → (!ψ e i ↔ !ψ e j)”

/-- The sets `R · i` and `R · j` first differ at `e`, which belongs to the second one. -/
@[mk_iff]
structure LeftAt (R : V → V → Prop) (e i j : V) : Prop where
  agree : Agree R e i j
  left : ¬R e i
  right : R e j

/--
The sets defined by `ψ` with the parameters `i` and `j` first differ at `e`, which belongs to the
second one.
-/
def leftAtDef (ψ : ArithmeticSemisentence 2) : ArithmeticSemisentence 3 :=
  “e i j. !(agreeDef ψ) e i j ∧ ¬!ψ e i ∧ !ψ e j”

/--
`x` is good for `P` and `R`: below `x` arithmetic is tame, `P` holds, and distinct sets `R · i`
have a first difference.
-/
@[mk_iff]
structure IsGood (P : V → Prop) (R : V → V → Prop) (x : V) : Prop where
  isTame : ∀ y, y ≤ᶜ x → IsTame y
  isTame₃ : ∀ w, w ≤ᶜ x → ∀ y z u, y ≤ᶜ w → z ≤ᶜ w → u ≤ᶜ w → IsTame₃ y z u
  pred : ∀ y, y ≤ᶜ x → P y
  agree_or : ∀ m, m ≤ᶜ x → ∀ i j, Agree R m i j ∨ ∃ e, e <ᶜ m ∧ (LeftAt R e i j ∨ LeftAt R e j i)

/--
`x` is good for `φ` and `ψ`: below `x` arithmetic is tame, `φ` holds, and distinct sets defined
by `ψ` have a first difference.
-/
def isGoodDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 := “x.
  (∀ y, !cobhamLEDef y x → !isTameDef y) ∧
  (∀ w, !cobhamLEDef w x → ∀ y z u, !cobhamLEDef y w → !cobhamLEDef z w → !cobhamLEDef u w →
    !isTame₃Def y z u) ∧
  (∀ y, !cobhamLEDef y x → !φ y) ∧
  ∀ m, !cobhamLEDef m x → ∀ i j, !(agreeDef ψ) m i j ∨
    ∃ e, !cobhamLTDef e m ∧ (!(leftAtDef ψ) e i j ∨ !(leftAtDef ψ) e j i)”

/-- `m` is the greatest good element. -/
def IsGreatestGood (P : V → Prop) (R : V → V → Prop) (m : V) : Prop :=
  IsGood P R m ∧ ∀ x, IsGood P R x → x ≤ᶜ m

/-- `m` is the greatest good element. -/
def isGreatestGoodDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 :=
  “m. !(isGoodDef φ ψ) m ∧ ∀ x, !(isGoodDef φ ψ) x → !cobhamLEDef x m”

/-- Cofinally many sets `R · i` with good `i` agree below `m` with `R · j`. -/
def IsCofinal (P : V → Prop) (R : V → V → Prop) (m j : V) : Prop :=
  ∀ k, IsGood P R k → ∃ i, IsGood P R i ∧ k ≤ᶜ i ∧ Agree R m i j

/--
Cofinally many sets defined by `ψ` with good parameters agree below `m` with the one of parameter
`j`.
-/
def isCofinalDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “m j. ∀ k, !(isGoodDef φ ψ) k → ∃ i, !(isGoodDef φ ψ) i ∧ !cobhamLEDef k i ∧ !(agreeDef ψ) m i j”

/-- `j` is leftmost among the cofinal parameters up to agreement below `m`. -/
@[mk_iff]
structure IsLeftmost (P : V → Prop) (R : V → V → Prop) (m j : V) : Prop where
  isCofinal : IsCofinal P R m j
  not_leftAt : ∀ i, IsCofinal P R m i → ∀ e, e <ᶜ m → ¬LeftAt R e i j

/-- `j` is leftmost among the cofinal parameters up to agreement below `m`. -/
def isLeftmostDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 := “m j.
  !(isCofinalDef φ ψ) m j ∧
    ∀ i, !(isCofinalDef φ ψ) m i → ∀ e, !cobhamLTDef e m → ¬!(leftAtDef ψ) e i j”

/-- `j` is leftmost up to agreement below every `m` up to `n`. -/
def IsPath (P : V → Prop) (R : V → V → Prop) (n j : V) : Prop := ∀ m, m ≤ᶜ n → IsLeftmost P R m j

/-- `j` is leftmost up to agreement below every `m` up to `n`. -/
def isPathDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “n j. ∀ m, !cobhamLEDef m n → !(isLeftmostDef φ ψ) m j”

/-- `e` belongs to the limit of the sets `R · j`. -/
def MemLimit (P : V → Prop) (R : V → V → Prop) (e : V) : Prop := ∃ j, IsPath P R (e + 1) j ∧ R e j

/-- `e` belongs to the limit of the sets defined by `ψ`. -/
def memLimitDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 :=
  “e. ∃ j, !(isPathDef φ ψ) (e + 1) j ∧ !ψ e j”

/-- There is a path of length `n`. -/
def HasPath (P : V → Prop) (R : V → V → Prop) (n : V) : Prop := IsGood P R n ∧ ∃ j, IsPath P R n j

/-- There is a path of length `n`. -/
def hasPathDef (φ : ArithmeticSemisentence 1) (ψ : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 :=
  “n. !(isGoodDef φ ψ) n ∧ ∃ j, !(isPathDef φ ψ) n j”

/-- The lengths of paths, shortened to be closed under addition and multiplication. -/
def pathCut (P : V → Prop) (R : V → V → Prop) : Set V := mulCore <| addCore {n | HasPath P R n}

end definitions

section defined

instance isTame_defined : ℒₒᵣ-predicate[V] IsTame via isTameDef :=
  ⟨fun v ↦ by simp [isTameDef, isTame_iff]⟩

instance isTame_definable : ℒₒᵣ-predicate[V] IsTame := isTame_defined.to_definable

instance isTame₃_defined : 𝚺ᴬ₀-Relation₃[V] IsTame₃ via isTame₃Def := .mk fun v ↦ by
  simp [isTame₃Def, isTame₃_iff]

instance isTame₃_definable : 𝚺ᴬ₀-Relation₃[V] IsTame₃ := isTame₃_defined.to_definable

variable [ℒₒᵣ-predicate[V] P via φ] [ℒₒᵣ-relation[V] R via ψ]

instance agree_defined : ℒₒᵣ-relation₃[V] (Agree R) via agreeDef ψ :=
  ⟨fun v ↦ by simp [agreeDef, Agree]⟩

instance leftAt_defined : ℒₒᵣ-relation₃[V] (LeftAt R) via leftAtDef ψ :=
  ⟨fun v ↦ by simp [leftAtDef, leftAt_iff]⟩

instance isGood_defined : ℒₒᵣ-predicate[V] (IsGood P R) via isGoodDef φ ψ :=
  ⟨fun v ↦ by simp [isGoodDef, isGood_iff]⟩

instance isGreatestGood_defined : ℒₒᵣ-predicate[V] (IsGreatestGood P R) via isGreatestGoodDef φ ψ :=
  ⟨fun v ↦ by simp [isGreatestGoodDef, IsGreatestGood]⟩

instance isCofinal_defined : ℒₒᵣ-relation[V] (IsCofinal P R) via isCofinalDef φ ψ :=
  ⟨fun v ↦ by simp [isCofinalDef, IsCofinal]⟩

instance isLeftmost_defined : ℒₒᵣ-relation[V] (IsLeftmost P R) via isLeftmostDef φ ψ :=
  ⟨fun v ↦ by simp [isLeftmostDef, isLeftmost_iff]⟩

instance isPath_defined : ℒₒᵣ-relation[V] (IsPath P R) via isPathDef φ ψ :=
  ⟨fun v ↦ by simp [isPathDef, IsPath]⟩

instance memLimit_defined : ℒₒᵣ-predicate[V] (MemLimit P R) via memLimitDef φ ψ :=
  ⟨fun v ↦ by simp [memLimitDef, MemLimit]⟩

instance hasPath_defined : ℒₒᵣ-predicate[V] (HasPath P R) via hasPathDef φ ψ :=
  ⟨fun v ↦ by simp [hasPathDef, HasPath]⟩

lemma eval_pathCutFormula_iff (e : Fin 1 → V) :
    Semiformula.Eval e Empty.elim (mulCoreFormula (addCoreFormula (hasPathDef φ ψ))) ↔
      e 0 ∈ pathCut P R := by
  rw [Matrix.fun_eq_vec_one (v := e)]
  have h : {x : V | V ⊧/![x] (hasPathDef φ ψ)} = {n | HasPath P R n} := by
    ext
    simp
  rw [pathCut, ← h, ← setOf_addCoreFormula, ← setOf_mulCoreFormula]
  rfl

end defined

@[grind →]
lemma Agree.symm (h : Agree R m i j) : Agree R m j i := fun e he ↦ (h e he).symm

lemma Agree.trans (h : Agree R m i j) (h' : Agree R m j k) : Agree R m i k :=
  fun e he ↦ (h e he).trans (h' e he)

namespace IsGood

@[grind →]
lemma tame (hx : IsGood P R x) : IsTame x := hx.isTame x <| cobhamLE_refl x

@[grind →]
lemma of_le (hx : IsGood P R x) (h : y ≤ᶜ x) : IsGood P R y where
  isTame z hz := hx.isTame z <| hx.tame.trans y z hz h
  isTame₃ w hw := hx.isTame₃ w <| hx.tame.trans y w hw h
  pred z hz := hx.pred z <| hx.tame.trans y z hz h
  agree_or m hm := hx.agree_or m <| hx.tame.trans y m hm h

lemma exists_le (hx : IsGood P R x) (hy : IsGood P R y) : ∃ z, IsGood P R z ∧ x ≤ᶜ z ∧ y ≤ᶜ z := by
  rcases hx.tame.total y with h | h <;> grind

lemma tame₃ (hx : IsGood P R x) (hy : IsGood P R y) (hz : IsGood P R z) : IsTame₃ x y z := by
  obtain ⟨u, hu, hxu, hyu⟩ := hx.exists_le hy
  obtain ⟨v, hv, huv, hzv⟩ := hu.exists_le hz
  exact hv.isTame₃ v (cobhamLE_refl v) x y z (hv.tame.trans u x hxu huv)
    (hv.tame.trans u y hyu huv) hzv

lemma lt_add_one_iff (hm : IsGood P R m) : e <ᶜ m + 1 ↔ e <ᶜ m ∨ e = m := by
  have := hm.tame.le_add_one_iff e
  have := hm.tame.le_add_one_iff m
  have := hm.tame.not_add_one_le
  grind [CobhamLT]

lemma add_one_le (hm : IsGood P R m) (h : e <ᶜ m) : e + 1 ≤ᶜ m :=
  ((hm.of_le h.1).tame.add_one_le m h.1).resolve_left h.2

end IsGood

lemma Agree.mono (hm : IsGood P R m) (h : n ≤ᶜ m) (hij : Agree R m i j) : Agree R n i j := by
  intro e he
  have := hm.tame.trans n e he.1 h
  have := hm.tame.antisymm n
  exact hij e <| by grind [CobhamLT]

lemma LeftAt.congr_left (he : e <ᶜ n) (h : Agree R n j k) (hn : IsGood P R n)
    (hl : LeftAt R e i j) : LeftAt R e i k :=
  ⟨hl.agree.trans <| h.mono hn he.1, hl.left, (h e he).mp hl.right⟩

lemma IsCofinal.congr (hc : IsCofinal P R n i) (h : Agree R n i j) : IsCofinal P R n j := by
  intro k hk
  obtain ⟨i', hi', hki', ha⟩ := hc k hk
  use i'
  exact ⟨hi', hki', ha.trans h⟩

lemma IsCofinal.mono (hm : IsGood P R m) (h : n ≤ᶜ m) (hc : IsCofinal P R m i) :
    IsCofinal P R n i := by
  intro k hk
  obtain ⟨i', hi', hki', ha⟩ := hc k hk
  use i'
  exact ⟨hi', hki', ha.mono hm h⟩

lemma IsLeftmost.congr (hn : IsGood P R n) (hl : IsLeftmost P R n i) (h : Agree R n i j) :
    IsLeftmost P R n j where
  isCofinal := hl.isCofinal.congr h
  not_leftAt i' hi' e he hL := hl.not_leftAt i' hi' e he <| hL.congr_left he h.symm hn

lemma IsLeftmost.agree (hn : IsGood P R n) (hi : IsLeftmost P R n i) (hj : IsLeftmost P R n j) :
    Agree R n i j := by
  have := hj.not_leftAt i hi.isCofinal
  have := hi.not_leftAt j hj.isCofinal
  grind [hn.agree_or n (cobhamLE_refl n) i j]

lemma IsPath.mono (hm : IsGood P R m) (h : n ≤ᶜ m) (hp : IsPath P R m j) : IsPath P R n j :=
  fun k hk ↦ hp k <| hm.tame.trans n k hk h

@[grind →]
lemma HasPath.of_le (hm : HasPath P R m) (h : n ≤ᶜ m) : HasPath P R n := by
  obtain ⟨hm, j, hj⟩ := hm
  use hm.of_le h, j
  exact hj.mono hm h

lemma isGood_of_mem_pathCut (hx : x ∈ pathCut P R) : IsGood P R x := hx.1.1.1

lemma mem_pathCut_of_le (hx : x ∈ pathCut P R) (h : y ≤ᶜ x) : y ∈ pathCut P R := by
  have add {x y : V} (hx : x ∈ addCore {n | HasPath P R n}) (h : y ≤ᶜ x) :
      y ∈ addCore {n | HasPath P R n} := by
    have hy : HasPath P R y := HasPath.of_le hx.1 h
    use hy
    intro z hz
    exact HasPath.of_le (hx.2 z hz) <| (hz.1.tame₃ hy.1 hx.1.1).add_le_add_left h
  have hy := add hx.1 h
  use hy
  intro z hz
  exact add (hx.2 z hz) <| (hz.1.1.tame₃ hy.1.1 hx.1.1.1).mul_le_mul_left h

lemma add_mem_pathCut (hx : x ∈ pathCut P R) (hy : y ∈ pathCut P R) : x + y ∈ pathCut P R := by
  have add {x y : V} (hx : x ∈ addCore {n | HasPath P R n})
      (hy : y ∈ addCore {n | HasPath P R n}) : x + y ∈ addCore {n | HasPath P R n} := by
    use hy.2 x hx.1
    intro z hz
    rw [← (hz.1.tame₃ hx.1.1 hy.1.1).add_assoc]
    exact hy.2 _ <| hx.2 z hz
  use add hx.1 hy.1
  intro z hz
  rw [(hz.1.1.tame₃ hx.1.1.1 hy.1.1.1).mul_add]
  exact add (hx.2 z hz) (hy.2 z hz)

lemma mul_mem_pathCut (hx : x ∈ pathCut P R) (hy : y ∈ pathCut P R) : x * y ∈ pathCut P R := by
  use hy.2 x hx.1
  intro z hz
  rw [← (hz.1.1.tame₃ hx.1.1.1 hy.1.1.1).mul_assoc]
  exact hy.2 _ <| hx.2 z hz

/-- Below the length of a path, the limit agrees with cofinally many of the sets `R · j`. -/
lemma HasPath.exists_memLimit_iff (hn : HasPath P R n) (hk : IsGood P R k) :
    ∃ j, IsGood P R j ∧ k ≤ᶜ j ∧ ∀ e, e <ᶜ n → (MemLimit P R e ↔ R e j) := by
  obtain ⟨hn, j₀, hj₀⟩ := hn
  obtain ⟨j, hj, hkj, ha⟩ := (hj₀ n <| cobhamLE_refl n).isCofinal k hk
  use j
  and_intros
  · exact hj
  · exact hkj
  intro e he
  rw [ha e he]
  have he' : e + 1 ≤ᶜ n := hn.add_one_le he
  constructor
  · rintro ⟨j₁, hj₁, h⟩
    exact (((hj₁ _ <| cobhamLE_refl _).agree (hn.of_le he') (hj₀ _ he')) e <|
      (hn.of_le he.1).lt_add_one_iff.mpr <| .inr rfl).mp h
  · intro h
    use j₀
    exact ⟨hj₀.mono hn he', h⟩

section noGreatest

variable (hno : ∀ m : V, ¬IsGreatestGood P R m)
include hno

lemma IsGood.add_one (hx : IsGood P R x) : IsGood P R (x + 1) := by
  by_contra hx'
  apply hno x
  apply And.intro hx
  intro y hy
  have := hx.tame.total y
  have := hx.tame.add_one_le y
  grind

lemma HasPath.add_one (hn : HasPath P R n) : HasPath P R (n + 1) := by
  obtain ⟨hn, j, hj⟩ := hn
  have hn' : IsGood P R (n + 1) := hn.add_one hno
  have hle : n ≤ᶜ n + 1 := (hn.tame.le_add_one_iff n).mpr <| .inl <| cobhamLE_refl n
  have hj' : IsLeftmost P R n j := hj n <| cobhamLE_refl n
  have agree {i i' : V} (h : Agree R n i i') (hi : R n i ↔ R n i') : Agree R (n + 1) i i' := by
    intro e he
    rcases hn.lt_add_one_iff.mp he with he | rfl
    · exact h e he
    · exact hi
  have path {i : V} (hi : Agree R n i j) (hc : IsCofinal P R (n + 1) i)
      (hL : ∀ i', IsCofinal P R (n + 1) i' → ¬LeftAt R n i' i) : IsPath P R (n + 1) i := by
    intro m hm
    rcases (hn.tame.le_add_one_iff m).mp hm with hm | rfl
    · exact (hj m hm).congr (hn.of_le hm) <| hi.symm.mono hn hm
    · apply IsLeftmost.mk hc
      intro i' hi' e he h
      rcases hn.lt_add_one_iff.mp he with he | rfl
      · exact hj'.not_leftAt i' (hi'.mono hn' hle) e he <| h.congr_left he hi hn
      · exact hL i' hi' h
  apply And.intro hn'
  by_cases h₀ : ∃ i, Agree R n i j ∧ ¬R n i ∧ IsCofinal P R (n + 1) i
  · obtain ⟨i, hi, hni, hc⟩ := h₀
    use i
    apply path hi hc
    intro i' _ h
    exact hni h.right
  · obtain ⟨k₀, hk₀, h₁⟩ : ∃ k₀, IsGood P R k₀ ∧
        ∀ i, IsGood P R i → k₀ ≤ᶜ i → Agree R n i j → R n i := by
      by_contra! H
      obtain ⟨i, hi, -, hij, hni⟩ := H n hn
      apply h₀
      use i
      apply And.intro hij
      apply And.intro hni
      intro k hk
      obtain ⟨i', hi', hki', hij', hni'⟩ := H k hk
      use i'
      exact ⟨hi', hki', agree (hij'.trans hij.symm) <| by tauto⟩
    obtain ⟨i₀, hi₀, hki₀, hij₀⟩ := hj'.isCofinal k₀ hk₀
    use i₀
    apply path hij₀
    · intro i' hi' h
      exact h₀ ⟨i', h.agree.trans hij₀, h.left, hi'⟩
    · intro k hk
      obtain ⟨k', hk', hkk', hk₀k'⟩ := hk.exists_le hk₀
      obtain ⟨i, hi, hki, hij⟩ := hj'.isCofinal k' hk'
      use i
      exact ⟨hi, hi.tame.trans k' k hkk' hki, agree (hij.trans hij₀.symm) <|
        iff_of_true (h₁ i hi (hi.tame.trans k' k₀ hk₀k' hki) hij) (h₁ i₀ hi₀ hki₀ hij₀)⟩

end noGreatest

variable [V↓[ℒₒᵣ] ⊧* 𝗥₀] (hP : ∀ n : ℕ, P (numeral n))

@[grind .]
lemma isTame_numeral (n : ℕ) : IsTame (numeral n : V) where
  total y := (cobhamLE_numeral_or n).symm
  trans y z hz hy := by grind [eq_numeral_of_cobhamLE_numeral]
  antisymm y hxy hyx := by grind [eq_numeral_of_cobhamLE_numeral]
  zero_le := by simpa using numeral_cobhamLE_numeral_iff (V := V) (k := 0) (n := n)
  add_one_le y hy := by
    have := cobhamLE_numeral_or (x := y) (n + 1)
    grind [eq_numeral_of_cobhamLE_numeral]
  le_add_one_iff y := by grind [eq_numeral_of_cobhamLE_numeral]
  not_add_one_le := by simp
  add_zero := by simpa using numeral_add_numeral (M := V) n 0
  zero_add := by simpa using numeral_add_numeral (M := V) 0 n
  mul_zero := by simpa using numeral_mul_numeral (M := V) n 0
  mul_one := by simpa using numeral_mul_numeral (M := V) n 1
  one_mul := by simpa using numeral_mul_numeral (M := V) 1 n

@[grind .]
lemma isTame₃_numeral (k n m : ℕ) : IsTame₃ (numeral k : V) (numeral n) (numeral m) := by
  constructor <;> simp +contextual [numeral_add_numeral, numeral_mul_numeral, Nat.add_assoc,
    Nat.mul_assoc, Nat.mul_add, Nat.mul_le_mul_left, mkPair_le_mkPair]

include hP in
lemma isGood_numeral (n : ℕ) : IsGood P R (numeral n : V) := by
  have agree_or (n : ℕ) (i j : V) : Agree R (numeral n) i j ∨
      ∃ e, e <ᶜ numeral n ∧ (LeftAt R e i j ∨ LeftAt R e j i) := by
    by_cases h : ∃ k < n, ¬(R (numeral k) i ↔ R (numeral k) j)
    · classical
      right
      obtain ⟨hk, hd⟩ := Nat.find_spec h
      have agree : Agree R (numeral (Nat.find h)) i j := by
        intro e he
        obtain ⟨l, hl, rfl⟩ := cobhamLT_numeral_iff_exists.mp he
        by_contra H
        exact Nat.find_min h hl ⟨hl.trans hk, H⟩
      use numeral (Nat.find h)
      constructor
      · exact cobhamLT_numeral_iff_exists.mpr ⟨_, hk, rfl⟩
      · by_cases hi : R (numeral (Nat.find h)) i
        · right
          exact ⟨agree.symm, by tauto, hi⟩
        · left
          exact ⟨agree, hi, by tauto⟩
    · left
      intro e he
      obtain ⟨k, hk, rfl⟩ := cobhamLT_numeral_iff_exists.mp he
      by_contra H
      exact h ⟨k, hk, H⟩
  constructor
  · intro y hy
    grind [eq_numeral_of_cobhamLE_numeral]
  · intro w hw y z u hy hz hu
    grind [eq_numeral_of_cobhamLE_numeral]
  · intro y hy
    grind [eq_numeral_of_cobhamLE_numeral]
  · intro m hm i j
    grind [eq_numeral_of_cobhamLE_numeral]

variable (hno : ∀ m : V, ¬IsGreatestGood P R m)
include hno hP

lemma numeral_mem_pathCut (n : ℕ) : (numeral n : V) ∈ pathCut P R := by
  have h₀ : HasPath P R (0 : V) := by
    have hlt (e : V) : ¬e <ᶜ 0 := by simpa using cobhamLT_numeral_iff_exists (x := e) (n := 0)
    apply And.intro <| by simpa using isGood_numeral (V := V) (R := R) hP 0
    use 0
    intro m hm
    obtain rfl : m = 0 := by
      simpa using eq_numeral_of_cobhamLE_numeral (n := 0) (x := m) (by simpa using hm)
    constructor
    · intro k hk
      use k
      exact ⟨hk, cobhamLE_refl k, fun e he ↦ absurd he <| hlt e⟩
    · intro _ _ e he
      exact absurd he <| hlt e
  have h₁ : (1 : V) ∈ pathCut P R := by
    have h : (0 : V) + 1 = 1 := by simpa using numeral_add_one_of_R0 (V := V) 0
    have h₁ : (1 : V) ∈ addCore {n | HasPath P R n} := by
      use h ▸ h₀.add_one hno
      intro y hy
      exact hy.add_one hno
    use h₁
    intro y hy
    rwa [hy.1.1.tame.mul_one]
  induction n with
  | zero => simpa using mem_pathCut_of_le h₁ (isGood_of_mem_pathCut h₁).tame.zero_le
  | succ n ih => simpa using add_mem_pathCut ih h₁

lemma mkPair_mem_pathCut (hx : x ∈ pathCut P R) (hy : y ∈ pathCut P R) :
    mkPair x y ∈ pathCut P R := by
  have h := add_mem_pathCut (add_mem_pathCut hx hy) <| by simpa using numeral_mem_pathCut hP hno 1
  exact add_mem_pathCut (mul_mem_pathCut h h) hx

lemma mkPair_le_mkPair_of_mem_pathCut (ha : a ∈ pathCut P R) (hb : b ∈ pathCut P R)
    (hx : x ≤ᶜ a) (hy : y ≤ᶜ b) : mkPair x y ≤ᶜ mkPair a b := by
  have hx' := isGood_of_mem_pathCut <| mem_pathCut_of_le ha hx
  have hy' := isGood_of_mem_pathCut <| mem_pathCut_of_le hb hy
  have ha' := isGood_of_mem_pathCut ha
  exact (isGood_of_mem_pathCut <| mkPair_mem_pathCut hP hno ha hb).tame.trans _ _
    ((hy'.tame₃ hx' ha').mkPair_le_left hx)
    ((ha'.tame₃ hy' <| isGood_of_mem_pathCut hb).mkPair_le_right hy)

end FFL.FirstOrder.Arithmetic.R0.Visser
