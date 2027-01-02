module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Good
public import Mathlib.Data.Fintype.List

/-!
# Unravelling into a good model

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Kripke

open Model Model.World

namespace Model

variable {κ α : Type*}

namespace unravelling

variable {K : Model κ α} {x₀ : K.World}

/-- The last world of the path `l` from `x₀`. A path lists its steps, the last one first. -/
@[simp, grind]
def tip (x₀ : K.World) : List (Bool × κ) → K.World
  | []          => x₀
  | (_, y) :: _ => y

/-- Every step `(true, y)` of `l` goes along `⊏` to `y`, and every step `(false, y)` along the
strict part of `≼`. -/
@[grind]
def IsPath (x₀ : K.World) : List (Bool × κ) → Prop
  | []              => True
  | (true, y) :: l  => tip x₀ l ⊏ y ∧ IsPath x₀ l
  | (false, y) :: l => (tip x₀ l ≼ y ∧ ¬IRel (M := K) y (tip x₀ l)) ∧ IsPath x₀ l

/-- The paths from `x₀`. -/
abbrev World (K : Model κ α) (x₀ : K.World) : Type _ := {l : List (Bool × κ) // IsPath x₀ l}

lemma IsPath.of_suffix {l l' : List (Bool × κ)} (h : l <:+ l') (hl' : IsPath x₀ l') :
    IsPath x₀ l := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact hl'
  | cons p t ih => rcases p with ⟨_ | _, y⟩ <;> exact ih hl'.2

lemma tip_iRel_tip {t l : List (Bool × κ)} (ht : ∀ p ∈ t, p.1 = false) (h : IsPath x₀ (t ++ l)) :
    tip x₀ l ≼ tip x₀ (t ++ l) := by
  induction t with
  | nil => exact K.iRel_refl _
  | cons p t ih =>
    rcases p with ⟨_ | _, y⟩
    · exact K.iRel_trans (ih (by grind) h.2) h.1.1
    · simp at ht

end unravelling

open unravelling

/-- The unravelling of `K` from `x₀`, whose worlds are the paths from `x₀`. `l ≼ l'` if `l'` extends
`l` by steps along `≼` only, and `l ⊏ l'` if `l'` is a proper extension of `l` with its last step
along `⊏`. -/
def unravelling (K : Model κ α) (x₀ : K.World) : Model (unravelling.World K x₀) α where
  IRel' x y := ∃ t, (∀ p ∈ t, p.1 = false) ∧ t ++ x.val = y.val
  MRel' x y := ∃ z l, y.val = (true, z) :: l ∧ x.val <:+ l
  Val' x a := K (tip x₀ x.val) a
  iRel_refl x := ⟨[], by simp⟩
  iRel_trans := by
    rintro x y z ⟨t, ht, hxy⟩ ⟨t', ht', hyz⟩
    exact ⟨t' ++ t, by grind, by grind⟩
  val_persistent := by
    rintro x ⟨_, hy⟩ a ⟨t, ht, rfl⟩ h
    exact K.val_persistent (tip_iRel_tip ht hy) h
  mRel_of_iRel_mRel := by
    rintro x y z ⟨t, -, hxy⟩ ⟨w, l, hz, hyl⟩
    exact ⟨w, l, hz, (hxy ▸ List.suffix_append t x.val).trans hyl⟩

namespace unravelling

variable {K : Model κ α} {x₀ : K.World} {x y : (K.unravelling x₀).World} {A : Formula α}

@[simp, grind =]
lemma reaches_iff_suffix : x ◀ y ↔ x.val <:+ y.val := by
  constructor
  · intro h
    rcases reaches_iff.mp h with ⟨t, -, h⟩ | ⟨z, ⟨w, l, hz, hl⟩, t, -, h⟩
    · exact ⟨t, h⟩
    · exact h ▸ (hz ▸ hl.trans (List.suffix_cons _ _)).trans (List.suffix_append t z.val)
  · obtain ⟨_, hy⟩ := y
    rintro ⟨t, rfl⟩
    induction t with
    | nil => exact reaches_refl x
    | cons p t ih =>
      have hl : IsPath x₀ (t ++ x.val) := hy.of_suffix <| List.suffix_cons _ _
      rcases p with ⟨_ | _, z⟩
      · obtain ⟨w, hxw, Rw⟩ := ih hl
        exact ⟨w, hxw, (K.unravelling x₀).iRel_trans Rw ⟨[(false, z)], by simp⟩⟩
      · exact reaches_of_mRel ⟨z, t ++ x.val, rfl, List.suffix_append _ _⟩

@[simp, grind .]
lemma isRoot_nil : IsRoot (K := K.unravelling x₀) ⟨[], trivial⟩ :=
  fun _ ↦ reaches_iff_suffix.mpr List.nil_suffix

@[grind →]
lemma tip_iRel (h : x ≼ y) : tip x₀ x.val ≼ tip x₀ y.val := by
  obtain ⟨_, hy⟩ := y
  obtain ⟨t, ht, rfl⟩ := h
  exact tip_iRel_tip ht hy

section

variable [IsTrans _ K.MRel]

lemma tip_reaches {l l' : List (Bool × κ)} (h : l <:+ l') (hl' : IsPath x₀ l') :
    tip x₀ l ◀ tip x₀ l' := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact reaches_refl _
  | cons p t ih =>
    rcases p with ⟨_ | _, y⟩
    · exact _root_.trans (ih hl'.2) <| reaches_of_iRel hl'.1.1
    · exact _root_.trans (ih hl'.2) <| reaches_of_mRel hl'.1

@[grind →]
lemma tip_mRel (h : x ⊏ y) : tip x₀ x.val ⊏ tip x₀ y.val := by
  obtain ⟨_, hy⟩ := y
  obtain ⟨z, l, rfl, hl⟩ := h
  exact mRel_of_reaches_mRel (tip_reaches hl hy.2) hy.1

/-- - [Moj22] -/
@[simp, grind =]
theorem forces_iff : x ⊩ A ↔ tip x₀ x.val ⊩ A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h y Rxy hA
      by_cases Ryx : IRel (M := K) y (tip x₀ x.val)
      · exact (ihB.mp <| h x (Model.iRel_refl _ x) <| ihA.mpr <| hA.mono Ryx).mono Rxy
      · exact ihB.mp <| h ⟨(false, y) :: x.val, ⟨Rxy, Ryx⟩, x.prop⟩ ⟨[(false, y)], by simp⟩ <|
          ihA.mpr hA
    · exact fun h y Rxy hA ↦ ihB.mpr <| h _ (tip_iRel Rxy) <| ihA.mp hA
  | box A ih =>
    constructor
    · exact fun h y Rxy ↦ ih.mp <|
        h ⟨(true, y) :: x.val, Rxy, x.prop⟩ ⟨y, x.val, rfl, List.suffix_rfl⟩
    · exact fun h y Rxy ↦ ih.mpr <| h _ (tip_mRel Rxy)

lemma val_persistent_of_mRel {a : α} (ha : ∀ {x y : K.World}, x ⊏ y → K x a → K y a) (h : x ⊏ y) :
    K.unravelling x₀ x a → K.unravelling x₀ y a :=
  ha (tip_mRel h)

end

/-- No world occurs twice on a path, since none reaches an earlier one. -/
@[grind →]
lemma IsPath.nodup [IsTrans _ K.MRel] [Std.Irrefl K.MRel] {l : List (Bool × κ)}
    (hl : IsPath x₀ l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    have hl' : IsPath x₀ l := hl.of_suffix <| List.suffix_cons _ _
    apply (ih hl').cons
    intro hp
    obtain ⟨t, l', rfl⟩ := List.append_of_mem hp
    have h : Reaches (M := K) p.2 (tip x₀ (t ++ p :: l')) :=
      tip_reaches (l := p :: l') (List.suffix_append _ _) hl'
    rcases p with ⟨_ | _, y⟩
    · rcases reaches_iff.mp h with h | ⟨z, Ryz, Rz⟩
      · exact hl.1.2 h
      · exact not_reaches_of_mRel Ryz <| reaches_of_iRel <| K.iRel_trans Rz hl.1.1
    · exact not_reaches_of_mRel hl.1 h

/-- - [Moj22] -/
instance [K.IsFiniteGL] : (K.unravelling x₀).IsGood where
  trans := by
    rintro x y z ⟨_, l, hy, hxl⟩ ⟨w, l', hz, hyl'⟩
    exact ⟨w, l', hz, (hxl.trans <| List.suffix_cons _ _).trans (hy ▸ hyl')⟩
  irrefl := by
    rintro x ⟨_, l, hx, hl⟩
    have := hl.length_le
    grind
  finite := by
    classical
    have := Fintype.ofFinite κ
    exact Finite.of_injective _ <|
      Subtype.map_injective (q := List.Nodup) (fun _ ↦ IsPath.nodup) Function.injective_id
  antisymm := by
    rintro x y ⟨t, -, h⟩ ⟨t', -, h'⟩
    exact Subtype.ext <|
      List.IsSuffix.eq_of_length_le ⟨t, h⟩ (List.IsSuffix.length_le ⟨t', h'⟩)
  exists_isRoot := ⟨_, isRoot_nil⟩
  iRel_total := by
    have h : ∀ {t t' l l' : List (Bool × κ)}, (∀ p ∈ t', p.1 = false) → t ++ l = t' ++ l' →
        l' <:+ l → ∃ t, (∀ p ∈ t, p.1 = false) ∧ t ++ l' = l := by
      rintro t t' _ l' ht' h ⟨s, rfl⟩
      rw [← List.append_assoc, List.append_left_inj] at h
      exact ⟨s, fun p hp ↦ ht' p <| h ▸ List.mem_append_right t hp, rfl⟩
    rintro x y z ⟨t, ht, hy⟩ ⟨t', ht', hz⟩
    rcases List.suffix_or_suffix_of_suffix ⟨t, hy⟩ ⟨t', hz⟩ with hyz | hzy
    · exact .inl <| h ht (hz.trans hy.symm) hyz
    · exact .inr <| h ht' (hy.trans hz.symm) hzy
  reaches_total_of_mRel := by
    rintro x y z ⟨_, l, hx, hy⟩ ⟨_, l', hx', hz⟩
    obtain rfl : l = l' := by grind
    exact (List.suffix_or_suffix_of_suffix hy hz).imp reaches_iff_suffix.mpr reaches_iff_suffix.mpr
  eq_of_mRel_of_iRel := by
    rintro x y z ⟨_, l, hx, -⟩ ⟨_ | ⟨p, t⟩, ht, hz⟩
    · exact Subtype.ext hz
    · grind

end unravelling

end Model

end FFL.IntuitionisticProvabilityLogic.Kripke

end
