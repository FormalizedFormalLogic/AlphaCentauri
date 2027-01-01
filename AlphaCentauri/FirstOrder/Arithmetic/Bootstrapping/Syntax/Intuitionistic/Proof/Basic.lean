module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Functions

/-!
# Coded derivations of `LJ`

Derivations of pure `LJ` on codes inside a model of `𝗜𝚺₁`. A sequent is a finite set `s` of codes
of formulas, the antecedent, together with one code `r`, the succedent; an empty succedent is `^⊥`.
The shift of the free variables is a rule: codes have no renaming of free variables from which it
could be derived.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Sets of formulas -/

section isFormulaSetᵢ

variable (L)

def IsFormulaSetᵢ (s : V) : Prop := ∀ p ∈ s, IsFormulaᵢ L p

noncomputable def isFormulaSetᵢ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “s. ∀ p ∈' s, !(isSemiformulaᵢ L).sigma 0 p”)
  (.mkPi “s. ∀ p ∈' s, !(isSemiformulaᵢ L).pi 0 p”)

variable {L}

namespace IsFormulaSetᵢ

instance defined : 𝚫ᴬ₁-Predicate[V] IsFormulaSetᵢ L via isFormulaSetᵢ L := .mk
  ⟨fun v ↦ by simp [isFormulaSetᵢ], fun v ↦ by simp [isFormulaSetᵢ, IsFormulaSetᵢ]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsFormulaSetᵢ L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsFormulaSetᵢ L :=
  .of_deltaOne definable

@[simp, grind .]
lemma empty : IsFormulaSetᵢ L (∅ : V) := fun p ↦ by simp

@[simp, grind =]
lemma insert_iff {p s : V} :
    IsFormulaSetᵢ L (insert p s) ↔ IsFormulaᵢ L p ∧ IsFormulaSetᵢ L s := by
  simp [IsFormulaSetᵢ]

@[simp, grind =]
lemma singleton {p : V} : IsFormulaSetᵢ L ({p} : V) ↔ IsFormulaᵢ L p := by
  simp [IsFormulaSetᵢ]

end IsFormulaSetᵢ

end isFormulaSetᵢ

/-! ### Shift of a set of formulas -/

section setShiftᵢ

variable (L)

lemma setShiftᵢ_existsUnique (s : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x ∈ s, y = shiftᵢ L x :=
  sigma₁_replacement (by definability) s

noncomputable def setShiftᵢ (s : V) : V := Classical.choose! (setShiftᵢ_existsUnique L s)

noncomputable def setShiftᵢGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “t s. (∀ y ∈' t, ∃ x ∈' s, !(shiftᵢGraph L) y x) ∧ (∀ x ∈' s, ∃ y, !(shiftᵢGraph L) y x ∧ y ∈ t)”

variable {L}

@[simp, grind =]
lemma mem_setShiftᵢ_iff {s y : V} : y ∈ setShiftᵢ L s ↔ ∃ x ∈ s, y = shiftᵢ L x :=
  Classical.choose!_spec (setShiftᵢ_existsUnique L s) y

@[simp, grind =]
lemma IsFormulaSetᵢ.setShiftᵢ_iff {s : V} :
    IsFormulaSetᵢ L (setShiftᵢ L s) ↔ IsFormulaSetᵢ L s := by
  simp [IsFormulaSetᵢ]

@[simp, grind =]
lemma setShiftᵢ_insert {x s : V} :
    setShiftᵢ L (insert x s) = insert (shiftᵢ L x) (setShiftᵢ L s) := mem_ext <| by simp

@[grind =]
lemma setShiftᵢ_union {s t : V} :
    setShiftᵢ L (s ∪ t) = setShiftᵢ L s ∪ setShiftᵢ L t := mem_ext <| by
  simp [or_and_right, exists_or]

private lemma setShiftᵢ_graph (t s : V) :
    t = setShiftᵢ L s ↔ (∀ y ∈ t, ∃ x ∈ s, y = shiftᵢ L x) ∧ (∀ x ∈ s, shiftᵢ L x ∈ t) := by
  constructor
  · rintro rfl
    exact ⟨fun _ ↦ mem_setShiftᵢ_iff.mp, fun x hx ↦ mem_setShiftᵢ_iff.mpr ⟨x, hx, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro y
    rw [mem_setShiftᵢ_iff]
    constructor
    · exact h₁ y
    · rintro ⟨x, hx, rfl⟩
      exact h₂ x hx

instance setShiftᵢ.defined : 𝚺ᴬ₁-Function₁[V] setShiftᵢ L via setShiftᵢGraph L :=
  .mk fun v ↦ by simp [setShiftᵢGraph, setShiftᵢ_graph]

instance setShiftᵢ.definable : 𝚺ᴬ₁-Function₁[V] setShiftᵢ L := setShiftᵢ.defined.to_definable

@[grind =]
lemma setShiftᵢ_eq_self {s : V} (h : ∀ x ∈ s, shiftᵢ L x = x) : setShiftᵢ L s = s := by
  apply mem_ext
  intro y
  rw [mem_setShiftᵢ_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [h x hx]
  · exact fun hy ↦ ⟨y, hy, (h y hy).symm⟩

end setShiftᵢ

/-! ### Nodes of derivations -/

section derivationNodeᵢ

noncomputable def derivationNodeᵢ (c p q d₁ d₂ : V) : V := ⟪c, p, q, d₁, d₂⟫ + 1

def derivationNodeᵢGraph : 𝚺ᴬ₀.Semisentence 6 :=
  .mkSigma “y c p q d₁ d₂. ∃ y' < y, !pair₅Def y' c p q d₁ d₂ ∧ y = y' + 1”

instance derivationNodeᵢ.defined :
    𝚺ᴬ₀-Function₅ (derivationNodeᵢ : V → V → V → V → V → V) via derivationNodeᵢGraph :=
  .mk fun v ↦ by simp_all [derivationNodeᵢGraph, derivationNodeᵢ]

variable (c p q d₁ d₂ : V)

@[simp, grind =]
lemma fstIdx_derivationNodeᵢ : fstIdx (derivationNodeᵢ c p q d₁ d₂) = c := by
  simp [fstIdx, derivationNodeᵢ]

@[simp, grind .]
lemma conclusion_lt_derivationNodeᵢ : c < derivationNodeᵢ c p q d₁ d₂ :=
  le_iff_lt_succ.mp <| le_pair_left _ _

@[simp, grind .]
lemma p_lt_derivationNodeᵢ : p < derivationNodeᵢ c p q d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_pair_left _ _) <| le_pair_right _ _

@[simp, grind .]
lemma q_lt_derivationNodeᵢ : q < derivationNodeᵢ c p q d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <| le_pair_right _ _

@[simp, grind .]
lemma d₁_lt_derivationNodeᵢ : d₁ < derivationNodeᵢ c p q d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _

@[simp, grind .]
lemma d₂_lt_derivationNodeᵢ : d₂ < derivationNodeᵢ c p q d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _

end derivationNodeᵢ

/-! ### Rules -/

variable (L) in
/-- One rule of `LJ` on codes: `Stepᵢ L D s r p q d₁ d₂` says that the sequent with antecedent `s`
and succedent `r` follows, with principal data `p`, `q`, from the sequents that `d₁` and `d₂` derive
according to `D`. -/
inductive Stepᵢ (D : V → V → V → Prop) (s r : V) : V → V → V → V → Prop
  | initial {p q d₁ d₂} : r ∈ s → Stepᵢ D s r p q d₁ d₂
  | falsum {p q d₁ d₂} : ^⊥ ∈ s → Stepᵢ D s r p q d₁ d₂
  | weakening {t q d₁ d₂} : t ⊆ s → D d₁ t r → Stepᵢ D s r t q d₁ d₂
  | shift {t q d₁ d₂} : s = setShiftᵢ L t → r = shiftᵢ L q → D d₁ t q → Stepᵢ D s r t q d₁ d₂
  | cut {p q d₁ d₂} : D d₁ s p → D d₂ (insert p s) r → Stepᵢ D s r p q d₁ d₂
  | andRight {p q d₁ d₂} : r = p ^⋏ q → D d₁ s p → D d₂ s q → Stepᵢ D s r p q d₁ d₂
  | andLeft {p q d₁ d₂} : p ^⋏ q ∈ s → D d₁ (insert p (insert q s)) r → Stepᵢ D s r p q d₁ d₂
  | orRight₁ {p q d₁ d₂} : r = p ^⋎ q → D d₁ s p → Stepᵢ D s r p q d₁ d₂
  | orRight₂ {p q d₁ d₂} : r = p ^⋎ q → D d₁ s q → Stepᵢ D s r p q d₁ d₂
  | orLeft {p q d₁ d₂} : p ^⋎ q ∈ s → D d₁ (insert p s) r → D d₂ (insert q s) r →
      Stepᵢ D s r p q d₁ d₂
  | impRight {p q d₁ d₂} : r = p ^🡒 q → D d₁ (insert p s) q → Stepᵢ D s r p q d₁ d₂
  | impLeft {p q d₁ d₂} : p ^🡒 q ∈ s → D d₁ s p → D d₂ (insert q s) r → Stepᵢ D s r p q d₁ d₂
  | allRight {p q d₁ d₂} : r = ^∀ p → D d₁ (setShiftᵢ L s) (freeᵢ L p) → Stepᵢ D s r p q d₁ d₂
  | allLeft {p t d₁ d₂} : ^∀ p ∈ s → IsTerm L t → D d₁ (insert (substs1ᵢ L t p) s) r →
      Stepᵢ D s r p t d₁ d₂
  | exsRight {p t d₁ d₂} : r = ^∃ p → IsTerm L t → D d₁ s (substs1ᵢ L t p) →
      Stepᵢ D s r p t d₁ d₂
  | exsLeft {p q d₁ d₂} : ^∃ p ∈ s →
      D d₁ (insert (freeᵢ L p) (setShiftᵢ L s)) (shiftᵢ L r) → Stepᵢ D s r p q d₁ d₂

lemma Stepᵢ.mono {D D' : V → V → V → Prop} {s r p q d₁ d₂ : V} (h₁ : ∀ s r, D d₁ s r → D' d₁ s r)
    (h₂ : ∀ s r, D d₂ s r → D' d₂ s r) (h : Stepᵢ L D s r p q d₁ d₂) :
    Stepᵢ L D' s r p q d₁ d₂ := by
  cases h with
  | initial h => exact .initial h
  | falsum h => exact .falsum h
  | weakening h hd => exact .weakening h (h₁ _ _ hd)
  | shift e e' hd => exact .shift e e' (h₁ _ _ hd)
  | cut hd hd' => exact .cut (h₁ _ _ hd) (h₂ _ _ hd')
  | andRight h hd hd' => exact .andRight h (h₁ _ _ hd) (h₂ _ _ hd')
  | andLeft h hd => exact .andLeft h (h₁ _ _ hd)
  | orRight₁ h hd => exact .orRight₁ h (h₁ _ _ hd)
  | orRight₂ h hd => exact .orRight₂ h (h₁ _ _ hd)
  | orLeft h hd hd' => exact .orLeft h (h₁ _ _ hd) (h₂ _ _ hd')
  | impRight h hd => exact .impRight h (h₁ _ _ hd)
  | impLeft h hd hd' => exact .impLeft h (h₁ _ _ hd) (h₂ _ _ hd')
  | allRight h hd => exact .allRight h (h₁ _ _ hd)
  | allLeft h ht hd => exact .allLeft h ht (h₁ _ _ hd)
  | exsRight h ht hd => exact .exsRight h ht (h₁ _ _ hd)
  | exsLeft h hd => exact .exsLeft h (h₁ _ _ hd)

private lemma stepᵢ_iff {D : V → V → V → Prop} {s r p q d₁ d₂ : V} :
    Stepᵢ L D s r p q d₁ d₂ ↔
      r ∈ s ∨
      ^⊥ ∈ s ∨
      (p ⊆ s ∧ D d₁ p r) ∨
      (s = setShiftᵢ L p ∧ r = shiftᵢ L q ∧ D d₁ p q) ∨
      (D d₁ s p ∧ D d₂ (insert p s) r) ∨
      (r = p ^⋏ q ∧ D d₁ s p ∧ D d₂ s q) ∨
      (p ^⋏ q ∈ s ∧ D d₁ (insert p (insert q s)) r) ∨
      (r = p ^⋎ q ∧ D d₁ s p) ∨
      (r = p ^⋎ q ∧ D d₁ s q) ∨
      (p ^⋎ q ∈ s ∧ D d₁ (insert p s) r ∧ D d₂ (insert q s) r) ∨
      (r = p ^🡒 q ∧ D d₁ (insert p s) q) ∨
      (p ^🡒 q ∈ s ∧ D d₁ s p ∧ D d₂ (insert q s) r) ∨
      (r = ^∀ p ∧ D d₁ (setShiftᵢ L s) (freeᵢ L p)) ∨
      (^∀ p ∈ s ∧ IsTerm L q ∧ D d₁ (insert (substs1ᵢ L q p) s) r) ∨
      (r = ^∃ p ∧ IsTerm L q ∧ D d₁ s (substs1ᵢ L q p)) ∨
      (^∃ p ∈ s ∧ D d₁ (insert (freeᵢ L p) (setShiftᵢ L s)) (shiftᵢ L r)) := by
  constructor
  · rintro (_ | _) <;> simp [*]
  · rintro (h | h | ⟨h, hd⟩ | ⟨e, e', hd⟩ | ⟨hd, hd'⟩ | ⟨h, hd, hd'⟩ | ⟨h, hd⟩ | ⟨h, hd⟩ | ⟨h, hd⟩ |
      ⟨h, hd, hd'⟩ | ⟨h, hd⟩ | ⟨h, hd, hd'⟩ | ⟨h, hd⟩ | ⟨h, ht, hd⟩ | ⟨h, ht, hd⟩ | ⟨h, hd⟩)
    · exact .initial h
    · exact .falsum h
    · exact .weakening h hd
    · exact .shift e e' hd
    · exact .cut hd hd'
    · exact .andRight h hd hd'
    · exact .andLeft h hd
    · exact .orRight₁ h hd
    · exact .orRight₂ h hd
    · exact .orLeft h hd hd'
    · exact .impRight h hd
    · exact .impLeft h hd hd'
    · exact .allRight h hd
    · exact .allLeft h ht hd
    · exact .exsRight h ht hd
    · exact .exsLeft h hd

/-! ### Derivations -/

namespace Derivationᵢ

variable (L)

def Phi (C : Set V) (d : V) : Prop :=
  ∃ s r p q d₁ d₂, d = derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ ∧ IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r ∧
    Stepᵢ L (fun d s r ↦ fstIdx d = ⟪s, r⟫ ∧ d ∈ C) s r p q d₁ d₂

def premiseDef : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “C d s r. ∃ c <⁺ d, !fstIdxDef c d ∧ !pairDef c s r ∧ d ∈ C”

instance premise_defined :
    𝚺ᴬ₀.Defined (fun v : Fin 4 → V ↦ fstIdx (v 1) = ⟪v 2, v 3⟫ ∧ v 1 ∈ v 0) premiseDef :=
  .mk fun v ↦ by simp [premiseDef]

private lemma phi_iff (C d : V) :
    Phi L {x | x ∈ C} d ↔
    ∃ s < d, ∃ r < d, ∃ p < d, ∃ q < d, ∃ d₁ < d, ∃ d₂ < d,
      d = derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ ∧ IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r ∧
      Stepᵢ L (fun d s r ↦ fstIdx d = ⟪s, r⟫ ∧ d ∈ C) s r p q d₁ d₂ := by
  constructor
  · rintro ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩
    have hc := conclusion_lt_derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂
    exact ⟨s, lt_of_le_of_lt (le_pair_left _ _) hc, r, lt_of_le_of_lt (le_pair_right _ _) hc,
      p, by simp, q, by simp, d₁, by simp, d₂, by simp, rfl, hs, hr, h⟩
  · rintro ⟨s, _, r, _, p, _, q, _, d₁, _, d₂, _, h⟩
    exact ⟨s, r, p, q, d₁, d₂, h⟩

private lemma lt_and_eq_derivationNodeᵢ (c d p q d₁ d₂ : V) :
    (c < d ∧ d = derivationNodeᵢ c p q d₁ d₂) ↔ d = derivationNodeᵢ c p q d₁ d₂ :=
  and_iff_right_of_imp fun h ↦ h ▸ conclusion_lt_derivationNodeᵢ c p q d₁ d₂

noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “d C.
    ∃ s < d, ∃ r < d, ∃ p < d, ∃ q < d, ∃ d₁ < d, ∃ d₂ < d,
    (∃ c < d, !pairDef c s r ∧ !derivationNodeᵢGraph d c p q d₁ d₂) ∧
    !(isFormulaSetᵢ L).sigma s ∧ !(isSemiformulaᵢ L).sigma 0 r ∧
    ( r ∈ s ∨
      (∃ f, !qqFalsumDef f ∧ f ∈ s) ∨
      (!bitSubsetDef p s ∧ !premiseDef C d₁ p r) ∨
      (!(setShiftᵢGraph L) s p ∧ !(shiftᵢGraph L) r q ∧ !premiseDef C d₁ p q) ∨
      (!premiseDef C d₁ s p ∧ ∃ sp, !insertDef sp p s ∧ !premiseDef C d₂ sp r) ∨
      (!qqAndDef r p q ∧ !premiseDef C d₁ s p ∧ !premiseDef C d₂ s q) ∨
      ((∃ a, !qqAndDef a p q ∧ a ∈ s) ∧
        ∃ sq, !insertDef sq q s ∧ ∃ spq, !insertDef spq p sq ∧ !premiseDef C d₁ spq r) ∨
      (!qqOrDef r p q ∧ !premiseDef C d₁ s p) ∨
      (!qqOrDef r p q ∧ !premiseDef C d₁ s q) ∨
      ((∃ a, !qqOrDef a p q ∧ a ∈ s) ∧ (∃ sp, !insertDef sp p s ∧ !premiseDef C d₁ sp r) ∧
        (∃ sq, !insertDef sq q s ∧ !premiseDef C d₂ sq r)) ∨
      (!qqImpDef r p q ∧ ∃ sp, !insertDef sp p s ∧ !premiseDef C d₁ sp q) ∨
      ((∃ a, !qqImpDef a p q ∧ a ∈ s) ∧ !premiseDef C d₁ s p ∧
        ∃ sq, !insertDef sq q s ∧ !premiseDef C d₂ sq r) ∨
      (!qqAllDef r p ∧ ∃ ss, !(setShiftᵢGraph L) ss s ∧
        ∃ fp, !(freeᵢGraph L) fp p ∧ !premiseDef C d₁ ss fp) ∨
      ((∃ a, !qqAllDef a p ∧ a ∈ s) ∧ !(isSemiterm L).sigma 0 q ∧
        ∃ pt, !(substs1ᵢGraph L) pt q p ∧ ∃ sp, !insertDef sp pt s ∧ !premiseDef C d₁ sp r) ∨
      (!qqExsDef r p ∧ !(isSemiterm L).sigma 0 q ∧
        ∃ pt, !(substs1ᵢGraph L) pt q p ∧ !premiseDef C d₁ s pt) ∨
      ((∃ a, !qqExsDef a p ∧ a ∈ s) ∧
        ∃ fp, !(freeᵢGraph L) fp p ∧ ∃ ss, !(setShiftᵢGraph L) ss s ∧
        ∃ sf, !insertDef sf fp ss ∧ ∃ sr, !(shiftᵢGraph L) sr r ∧ !premiseDef C d₁ sf sr) )”)
  (.mkPi “d C.
    ∃ s < d, ∃ r < d, ∃ p < d, ∃ q < d, ∃ d₁ < d, ∃ d₂ < d,
    (∃ c < d, !pairDef c s r ∧ !derivationNodeᵢGraph d c p q d₁ d₂) ∧
    !(isFormulaSetᵢ L).pi s ∧ !(isSemiformulaᵢ L).pi 0 r ∧
    ( r ∈ s ∨
      (∀ f, !qqFalsumDef f → f ∈ s) ∨
      (!bitSubsetDef p s ∧ !premiseDef C d₁ p r) ∨
      ((∀ ss, !(setShiftᵢGraph L) ss p → s = ss) ∧ (∀ sr, !(shiftᵢGraph L) sr q → r = sr) ∧
        !premiseDef C d₁ p q) ∨
      (!premiseDef C d₁ s p ∧ ∀ sp, !insertDef sp p s → !premiseDef C d₂ sp r) ∨
      (!qqAndDef r p q ∧ !premiseDef C d₁ s p ∧ !premiseDef C d₂ s q) ∨
      ((∀ a, !qqAndDef a p q → a ∈ s) ∧
        ∀ sq, !insertDef sq q s → ∀ spq, !insertDef spq p sq → !premiseDef C d₁ spq r) ∨
      (!qqOrDef r p q ∧ !premiseDef C d₁ s p) ∨
      (!qqOrDef r p q ∧ !premiseDef C d₁ s q) ∨
      ((∀ a, !qqOrDef a p q → a ∈ s) ∧ (∀ sp, !insertDef sp p s → !premiseDef C d₁ sp r) ∧
        (∀ sq, !insertDef sq q s → !premiseDef C d₂ sq r)) ∨
      (!qqImpDef r p q ∧ ∀ sp, !insertDef sp p s → !premiseDef C d₁ sp q) ∨
      ((∀ a, !qqImpDef a p q → a ∈ s) ∧ !premiseDef C d₁ s p ∧
        ∀ sq, !insertDef sq q s → !premiseDef C d₂ sq r) ∨
      (!qqAllDef r p ∧ ∀ ss, !(setShiftᵢGraph L) ss s →
        ∀ fp, !(freeᵢGraph L) fp p → !premiseDef C d₁ ss fp) ∨
      ((∀ a, !qqAllDef a p → a ∈ s) ∧ !(isSemiterm L).pi 0 q ∧
        ∀ pt, !(substs1ᵢGraph L) pt q p → ∀ sp, !insertDef sp pt s → !premiseDef C d₁ sp r) ∨
      (!qqExsDef r p ∧ !(isSemiterm L).pi 0 q ∧
        ∀ pt, !(substs1ᵢGraph L) pt q p → !premiseDef C d₁ s pt) ∨
      ((∀ a, !qqExsDef a p → a ∈ s) ∧
        ∀ fp, !(freeᵢGraph L) fp p → ∀ ss, !(setShiftᵢGraph L) ss s →
        ∀ sf, !insertDef sf fp ss → ∀ sr, !(shiftᵢGraph L) sr r → !premiseDef C d₁ sf sr) )”)⟩

lemma Phi_definable :
    𝚫ᴬ₁.Defined (fun v : Fin 2 → V ↦ Phi L {x | x ∈ v 1} (v 0)) (blueprint L).core := .mk <| by
  constructor
  · intro v
    simp [blueprint]
  · intro v
    simp [phi_iff, stepᵢ_iff, lt_and_eq_derivationNodeᵢ, blueprint]

def construction : Fixpoint.Construction V (blueprint L) where
  Φ := fun _ ↦ Phi L
  defined := Phi_definable _
  monotone := by
    rintro C C' hC _ d ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩
    exact ⟨s, r, p, q, d₁, d₂, rfl, hs, hr,
      h.mono (fun _ _ hd ↦ ⟨hd.1, hC hd.2⟩) (fun _ _ hd ↦ ⟨hd.1, hC hd.2⟩)⟩

instance : (construction L).StrongFinite V where
  strong_finite := by
    rintro C _ d ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩
    exact ⟨s, r, p, q, d₁, d₂, rfl, hs, hr,
      h.mono (fun _ _ hd ↦ ⟨hd.1, hd.2, by simp⟩) (fun _ _ hd ↦ ⟨hd.1, hd.2, by simp⟩)⟩

end Derivationᵢ

open Derivationᵢ

variable (L)

def Derivationᵢ : V → Prop := (construction L).Fixpoint ![]

noncomputable def derivationᵢ : 𝚫ᴬ₁.Semisentence 1 := (blueprint L).fixpointDefΔ₁

def DerivationOfᵢ (d s r : V) : Prop := fstIdx d = ⟪s, r⟫ ∧ Derivationᵢ L d

noncomputable def derivationOfᵢ : 𝚫ᴬ₁.Semisentence 3 := .mkDelta
  (.mkSigma “d s r. (∃ c <⁺ d, !fstIdxDef c d ∧ !pairDef c s r) ∧ !(derivationᵢ L).sigma d”)
  (.mkPi “d s r. (∃ c <⁺ d, !fstIdxDef c d ∧ !pairDef c s r) ∧ !(derivationᵢ L).pi d”)

def Derivableᵢ (s r : V) : Prop := ∃ d, DerivationOfᵢ L d s r

noncomputable def derivableᵢ : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s r. ∃ d, !(derivationOfᵢ L).sigma d s r”

variable {L}

instance Derivationᵢ.defined : 𝚫ᴬ₁-Predicate[V] Derivationᵢ L via derivationᵢ L :=
  (construction L).fixpoint_definedΔ₁

instance Derivationᵢ.definable : 𝚫ᴬ₁-Predicate[V] Derivationᵢ L := Derivationᵢ.defined.to_definable

instance Derivationᵢ.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] Derivationᵢ L :=
  Derivationᵢ.definable.of_deltaOne

instance DerivationOfᵢ.defined : 𝚫ᴬ₁-Relation₃[V] DerivationOfᵢ L via derivationOfᵢ L := .mk
  ⟨fun v ↦ by simp [derivationOfᵢ], by
    intro v
    have h : ⟪v 1, v 2⟫ ≤ v 0 ∧ ⟪v 1, v 2⟫ = fstIdx (v 0) ↔ fstIdx (v 0) = ⟪v 1, v 2⟫ :=
      ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ fstIdx_le_self _, h.symm⟩⟩
    simp [derivationOfᵢ, DerivationOfᵢ, h]⟩

instance DerivationOfᵢ.definable : 𝚫ᴬ₁-Relation₃[V] DerivationOfᵢ L :=
  DerivationOfᵢ.defined.to_definable

instance Derivableᵢ.defined : 𝚺ᴬ₁-Relation[V] Derivableᵢ L via derivableᵢ L :=
  .mk fun v ↦ by simp [derivableᵢ, Derivableᵢ]

instance Derivableᵢ.definable : 𝚺ᴬ₁-Relation[V] Derivableᵢ L := Derivableᵢ.defined.to_definable

/-- instance for definability tactic -/
instance Derivableᵢ.definable' : 𝚺ᴬ_[0 + 1]-Relation[V] Derivableᵢ L := Derivableᵢ.definable

@[grind =]
lemma derivationOfᵢ_iff {d s r : V} :
    DerivationOfᵢ L d s r ↔ ∃ p q d₁ d₂, d = derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ ∧
      IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r ∧ Stepᵢ L (DerivationOfᵢ L) s r p q d₁ d₂ := by
  have case : Derivationᵢ L d ↔ Phi L {x | Derivationᵢ L x} d := (construction L).case
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨s', r', p, q, d₁, d₂, rfl, hs, hr, h⟩ := case.mp hd
    obtain ⟨rfl, rfl⟩ : s' = s ∧ r' = r := by simpa using hc
    exact ⟨p, q, d₁, d₂, rfl, hs, hr, h⟩
  · rintro ⟨p, q, d₁, d₂, rfl, hs, hr, h⟩
    exact ⟨by simp, case.mpr ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩⟩

namespace Derivableᵢ

variable {s t r p q u : V}

/-- Induction on coded derivations. -/
lemma induction {Γ : Polarity} {P : V → V → Prop} (hP : Γᴬ_[1]-Relation P)
    (H : ∀ s r p q d₁ d₂, IsFormulaSetᵢ L s → IsFormulaᵢ L r →
      Stepᵢ L (fun _ s r ↦ Derivableᵢ L s r ∧ P s r) s r p q d₁ d₂ → P s r)
    (h : Derivableᵢ L s r) : P s r := by
  have key : ∀ d, Derivationᵢ L d → P (π₁ (fstIdx d)) (π₂ (fstIdx d)) := by
    apply (construction L).induction (Γ := Γ) (v := ![])
      (P := fun d ↦ P (π₁ (fstIdx d)) (π₂ (fstIdx d)))
    · definability
    · rintro C hC _ ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩
      have premise (d s r : V) (hd : fstIdx d = ⟪s, r⟫ ∧ d ∈ C) : Derivableᵢ L s r ∧ P s r :=
        ⟨⟨d, hd.1, (hC d hd.2).1⟩, by simpa [hd.1] using (hC d hd.2).2⟩
      simpa using H s r p q d₁ d₂ hs hr <| h.mono (premise d₁) (premise d₂)
  obtain ⟨d, e, hd⟩ := h
  simpa [e] using key d hd

@[grind →]
lemma isFormulaSetᵢ (h : Derivableᵢ L s r) : IsFormulaSetᵢ L s := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨_, _, _, _, _, hs, _⟩ := derivationOfᵢ_iff.mp hd
  exact hs

@[grind →]
lemma isFormulaᵢ (h : Derivableᵢ L s r) : IsFormulaᵢ L r := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := derivationOfᵢ_iff.mp hd
  exact hr

private lemma of_step {d₁ d₂ : V} (hs : IsFormulaSetᵢ L s) (hr : IsFormulaᵢ L r)
    (h : Stepᵢ L (DerivationOfᵢ L) s r p q d₁ d₂) : Derivableᵢ L s r :=
  ⟨_, derivationOfᵢ_iff.mpr ⟨p, q, d₁, d₂, rfl, hs, hr, h⟩⟩

@[grind .]
lemma initial (hs : IsFormulaSetᵢ L s) (h : r ∈ s) : Derivableᵢ L s r :=
  of_step (p := 0) (q := 0) (d₁ := 0) (d₂ := 0) hs (hs r h) (.initial h)

@[grind .]
lemma falsum (hs : IsFormulaSetᵢ L s) (hr : IsFormulaᵢ L r) (h : ^⊥ ∈ s) : Derivableᵢ L s r :=
  of_step (p := 0) (q := 0) (d₁ := 0) (d₂ := 0) hs hr (.falsum h)

@[grind →]
lemma weakening (hs : IsFormulaSetᵢ L s) (h : t ⊆ s) (hd : Derivableᵢ L t r) :
    Derivableᵢ L s r := by
  have hr := hd.isFormulaᵢ
  obtain ⟨d, hd⟩ := hd
  exact of_step (q := 0) (d₂ := 0) hs hr (.weakening h hd)

@[grind →]
lemma shift (hd : Derivableᵢ L s r) : Derivableᵢ L (setShiftᵢ L s) (shiftᵢ L r) := by
  have hs : IsFormulaSetᵢ L (setShiftᵢ L s) := IsFormulaSetᵢ.setShiftᵢ_iff.mpr hd.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (shiftᵢ L r) := hd.isFormulaᵢ.shift
  obtain ⟨d, hd⟩ := hd
  exact of_step (d₂ := 0) hs hr (.shift rfl rfl hd)

@[grind →]
lemma cut (h₁ : Derivableᵢ L s p) (h₂ : Derivableᵢ L (insert p s) r) : Derivableᵢ L s r := by
  have hs := h₁.isFormulaSetᵢ
  have hr := h₂.isFormulaᵢ
  obtain ⟨d₁, h₁⟩ := h₁
  obtain ⟨d₂, h₂⟩ := h₂
  exact of_step (q := 0) hs hr (.cut h₁ h₂)

/-- If every formula in `s` is derivable from finitely many formulas satisfying `P`, then so is
every formula derivable from `s`. -/
lemma cut_all {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hs : ∀ x ∈ s, ∃ u, (∀ y ∈ u, P y) ∧ Derivableᵢ L u x) (h : Derivableᵢ L s r) :
    ∃ u, (∀ y ∈ u, P y) ∧ Derivableᵢ L u r := by
  have key : ∀ t ⊆ s, ∃ u, (∀ y ∈ u, P y ∨ (y ∈ s ∧ y ∉ t)) ∧ Derivableᵢ L u r := by
    intro t
    induction t using insert_induction_sigmaOne with
    | hP => definability
    | hempty => exact fun _ ↦ ⟨s, by simp +contextual, h⟩
    | hinsert a t _ ih =>
      intro ht
      obtain ⟨u, hu, d⟩ := ih fun x hx ↦ ht (by simp [hx])
      obtain ⟨v, hv, d'⟩ := hs a (ht (by simp))
      have hf : IsFormulaSetᵢ L (v ∪ bitRemove a u) := by
        intro x hx
        rcases mem_cup_iff.mp hx with hx | hx
        · exact d'.isFormulaSetᵢ x hx
        · exact d.isFormulaSetᵢ x (mem_bitRemove_iff.mp hx).2
      use v ∪ bitRemove a u
      and_intros
      · intro x hx
        rcases mem_cup_iff.mp hx with hx | hx
        · exact .inl <| hv x hx
        · obtain ⟨hne, hx⟩ := mem_bitRemove_iff.mp hx
          simpa [hne] using hu x hx
      · apply cut (p := a)
        · exact .weakening hf (fun x hx ↦ mem_cup_iff.mpr <| .inl hx) d'
        · apply weakening (by simp [hf, d'.isFormulaᵢ]) _ d
          intro x hx
          simp only [mem_bitInsert_iff, mem_cup_iff, mem_bitRemove_iff]
          tauto
  obtain ⟨u, hu, d⟩ := key s (by rfl)
  exact ⟨u, fun x hx ↦ (hu x hx).resolve_right (by simp), d⟩

@[grind .]
lemma andRight (h₁ : Derivableᵢ L s p) (h₂ : Derivableᵢ L s q) : Derivableᵢ L s (p ^⋏ q) := by
  have hs := h₁.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (p ^⋏ q) := by simp [h₁.isFormulaᵢ, h₂.isFormulaᵢ]
  obtain ⟨d₁, h₁⟩ := h₁
  obtain ⟨d₂, h₂⟩ := h₂
  exact of_step hs hr (.andRight rfl h₁ h₂)

@[grind →]
lemma andLeft (h : p ^⋏ q ∈ s) (hd : Derivableᵢ L (insert p (insert q s)) r) :
    Derivableᵢ L s r := by
  have hs : IsFormulaSetᵢ L s := by
    have := hd.isFormulaSetᵢ
    simp_all
  have hr := hd.isFormulaᵢ
  obtain ⟨d, hd⟩ := hd
  exact of_step (d₂ := 0) hs hr (.andLeft h hd)

@[grind .]
lemma orRight₁ (hq : IsFormulaᵢ L q) (h : Derivableᵢ L s p) : Derivableᵢ L s (p ^⋎ q) := by
  have hs := h.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (p ^⋎ q) := by simp [h.isFormulaᵢ, hq]
  obtain ⟨d, h⟩ := h
  exact of_step (d₂ := 0) hs hr (.orRight₁ rfl h)

@[grind .]
lemma orRight₂ (hp : IsFormulaᵢ L p) (h : Derivableᵢ L s q) : Derivableᵢ L s (p ^⋎ q) := by
  have hs := h.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (p ^⋎ q) := by simp [h.isFormulaᵢ, hp]
  obtain ⟨d, h⟩ := h
  exact of_step (d₂ := 0) hs hr (.orRight₂ rfl h)

@[grind →]
lemma orLeft (h : p ^⋎ q ∈ s) (h₁ : Derivableᵢ L (insert p s) r)
    (h₂ : Derivableᵢ L (insert q s) r) : Derivableᵢ L s r := by
  have hs : IsFormulaSetᵢ L s := by
    have := h₁.isFormulaSetᵢ
    simp_all
  have hr := h₁.isFormulaᵢ
  obtain ⟨d₁, h₁⟩ := h₁
  obtain ⟨d₂, h₂⟩ := h₂
  exact of_step hs hr (.orLeft h h₁ h₂)

@[grind →]
lemma orElim (h : Derivableᵢ L s (p ^⋎ q)) (h₁ : Derivableᵢ L (insert p s) r)
    (h₂ : Derivableᵢ L (insert q s) r) : Derivableᵢ L s r := by
  have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using h.isFormulaᵢ
  have hs := h.isFormulaSetᵢ
  apply h.cut
  apply orLeft (p := p) (q := q) (by simp)
  · exact .weakening (by simp [hpq, hs]) (insert_subset_insert_of_subset _ (by simp)) h₁
  · exact .weakening (by simp [hpq, hs]) (insert_subset_insert_of_subset _ (by simp)) h₂

@[grind .]
lemma impRight (h : Derivableᵢ L (insert p s) q) : Derivableᵢ L s (p ^🡒 q) := by
  have hps : IsFormulaᵢ L p ∧ IsFormulaSetᵢ L s := by simpa using h.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (p ^🡒 q) := by simp [hps.1, h.isFormulaᵢ]
  obtain ⟨d, h⟩ := h
  exact of_step (d₂ := 0) hps.2 hr (.impRight rfl h)

@[grind →]
lemma impLeft (h : p ^🡒 q ∈ s) (h₁ : Derivableᵢ L s p) (h₂ : Derivableᵢ L (insert q s) r) :
    Derivableᵢ L s r := by
  have hs := h₁.isFormulaSetᵢ
  have hr := h₂.isFormulaᵢ
  obtain ⟨d₁, h₁⟩ := h₁
  obtain ⟨d₂, h₂⟩ := h₂
  exact of_step hs hr (.impLeft h h₁ h₂)

@[grind .]
lemma allRight (hp : IsSemiformulaᵢ L 1 p) (h : Derivableᵢ L (setShiftᵢ L s) (freeᵢ L p)) :
    Derivableᵢ L s (^∀ p) := by
  have hs : IsFormulaSetᵢ L s := IsFormulaSetᵢ.setShiftᵢ_iff.mp h.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (^∀ p) := by simpa using hp
  obtain ⟨d, h⟩ := h
  exact of_step (q := 0) (d₂ := 0) hs hr (.allRight rfl h)

@[grind →]
lemma allLeft (h : ^∀ p ∈ s) (ht : IsTerm L u)
    (hd : Derivableᵢ L (insert (substs1ᵢ L u p) s) r) : Derivableᵢ L s r := by
  have hs : IsFormulaSetᵢ L s := by
    have := hd.isFormulaSetᵢ
    simp_all
  have hr := hd.isFormulaᵢ
  obtain ⟨d, hd⟩ := hd
  exact of_step (d₂ := 0) hs hr (.allLeft h ht hd)

@[grind .]
lemma exsRight (hp : IsSemiformulaᵢ L 1 p) (ht : IsTerm L u)
    (h : Derivableᵢ L s (substs1ᵢ L u p)) : Derivableᵢ L s (^∃ p) := by
  have hs := h.isFormulaSetᵢ
  have hr : IsFormulaᵢ L (^∃ p) := by simpa using hp
  obtain ⟨d, h⟩ := h
  exact of_step (d₂ := 0) hs hr (.exsRight rfl ht h)

@[grind →]
lemma exsLeft (h : ^∃ p ∈ s)
    (hd : Derivableᵢ L (insert (freeᵢ L p) (setShiftᵢ L s)) (shiftᵢ L r)) : Derivableᵢ L s r := by
  have hs : IsFormulaSetᵢ L s := by
    have := hd.isFormulaSetᵢ
    simp_all
  have hr : IsFormulaᵢ L r := IsSemiformulaᵢ.shift_iff.mp hd.isFormulaᵢ
  obtain ⟨d, hd⟩ := hd
  exact of_step (q := 0) (d₂ := 0) hs hr (.exsLeft h hd)

@[grind →]
lemma negLeft (h : p ^🡒 ^⊥ ∈ s) (hp : Derivableᵢ L s p) : Derivableᵢ L s ^⊥ :=
  have hs : IsFormulaSetᵢ L (insert ^⊥ s) := by simp [hp.isFormulaSetᵢ]
  impLeft h hp (initial hs (by simp))

@[grind .]
lemma specialize (h : Derivableᵢ L s (^∀ p)) (ht : IsTerm L u) :
    Derivableᵢ L s (substs1ᵢ L u p) := by
  have hp : IsSemiformulaᵢ L 1 p := by simpa using h.isFormulaᵢ
  have hf : IsFormulaSetᵢ L (insert (substs1ᵢ L u p) (insert (^∀ p) s)) := by
    simp [IsSemiformulaᵢ.substs1 ht hp, hp, h.isFormulaSetᵢ]
  exact h.cut <| .allLeft (p := p) (by simp) ht (.initial hf (by simp))

/-- Instantiating a shifted quantifier with `&0` undoes the shift. -/
lemma free_of_mem (hs : IsFormulaSetᵢ L s) (h : ^∀ (shiftᵢ L p) ∈ s) :
    Derivableᵢ L s (freeᵢ L p) :=
  (initial hs h).specialize (by simp)

@[grind →]
lemma mp (h₁ : Derivableᵢ L s (p ^🡒 q)) (h₂ : Derivableᵢ L s p) : Derivableᵢ L s q := by
  have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using h₁.isFormulaᵢ
  have hs : IsFormulaSetᵢ L (insert (p ^🡒 q) s) := by
    simp [hpq.1, hpq.2, h₁.isFormulaSetᵢ]
  apply cut h₁
  apply impLeft (p := p) (q := q) (by simp)
  · exact weakening hs (fun _ h ↦ by simp [h]) h₂
  · exact initial (by simp [hpq.2, hpq.1, h₁.isFormulaSetᵢ]) (by simp)

end Derivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
