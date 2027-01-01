module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic
public import Mathlib.Data.Fintype.List

/-!
# Perfect Kripke models

Perfect Kripke models, neat Kripke models, finite trees, and the unravelling of a finite perfect
model along `≼`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Kripke

open Model Model.World

namespace Model

variable {κ κ' α : Type*} {K : Model κ α} {x y : K.World} {A : Formula α}

/-- `x ⊏ y ≼ z` implies `x ⊏ z`. -/
class IsBrilliant (K : Model κ α) : Prop where
  mRel_of_mRel_iRel {x y z : K.World} : x ⊏ y → y ≼ z → x ⊏ z

/-- A perfect model: brilliant, with `⊏` conversely well-founded and contained in `≼`.

- [AM18]
-/
class IsPerfect (K : Model κ α) : Prop extends
    K.IsBrilliant, IsConverseWellFounded K.World K.MRel where
  iRel_of_mRel {x y : K.World} : x ⊏ y → x ≼ y

/-- If `x ⊏ z`, every world between `x` and `z` is seen by `x` or sees `z`.

- [AM18]
-/
class IsNeat (K : Model κ α) : Prop where
  mRel_or_mRel {x y z : K.World} : x ⊏ z → x ≼ y → y ≼ z → x ⊏ y ∨ y ⊏ z

/-- `≼` is the order of a finite rooted tree. -/
class IsFiniteTree (K : Model κ α) : Prop extends Std.Antisymm K.IRel where
  [finite : Finite K.World]
  exists_root : ∃ r : K.World, ∀ x : K.World, r ≼ x
  iRel_total {x y z : K.World} : y ≼ x → z ≼ x → y ≼ z ∨ z ≼ y

attribute [grind →] IsBrilliant.mRel_of_mRel_iRel IsPerfect.iRel_of_mRel IsNeat.mRel_or_mRel
  IsFiniteTree.iRel_total

instance [K.IsFiniteTree] : Finite K.World := IsFiniteTree.finite

instance [K.IsPerfect] : K.IsGL where
  trans _ _ _ Rxy Ryz := K.mRel_of_iRel_mRel (IsPerfect.iRel_of_mRel Rxy) Ryz

instance (v : α → Prop) : (pointModel v).IsPerfect where
  mRel_of_mRel_iRel := False.elim
  cwf := ⟨fun _ ↦ ⟨_, fun _ ↦ False.elim⟩⟩
  iRel_of_mRel := False.elim

lemma wellFounded_iRel_ne [Finite K.World] [Std.Antisymm K.IRel] :
    WellFounded fun y x : K.World ↦ x ≼ y ∧ x ≠ y := by
  have : IsTrans K.World fun y x ↦ x ≼ y ∧ x ≠ y := by
    constructor
    rintro z y x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    use K.iRel_trans h₃ h₁
    rintro rfl
    exact h₄ <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₃ h₁
  have : Std.Irrefl fun y x : K.World ↦ x ≼ y ∧ x ≠ y := ⟨fun _ h ↦ h.2 rfl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-! ### The root -/

section root

variable [K.IsFiniteTree]

/-- The `≼`-least world. -/
noncomputable def root (K : Model κ α) [K.IsFiniteTree] : K.World :=
  (IsFiniteTree.exists_root (K := K)).choose

@[simp, grind .]
lemma root_iRel (x : K.World) : K.root ≼ x := (IsFiniteTree.exists_root (K := K)).choose_spec x

lemma eq_root_iff : x = K.root ↔ ∀ y : K.World, x ≼ y := by
  constructor
  · rintro rfl
    exact root_iRel
  · exact fun h ↦ Std.Antisymm.antisymm (r := K.IRel) _ _ (h _) (root_iRel x)

lemma forces_root_iff : K.root ⊩ A ↔ K ⊧ A :=
  ⟨fun h x ↦ h.mono (root_iRel x), fun h ↦ h _⟩

end root

/-! ### Pullback -/

section comap

variable {f : κ' → κ}

lemma IsPerfect.comap [K.IsPerfect] : (K.comap f).IsPerfect where
  mRel_of_mRel_iRel := IsBrilliant.mRel_of_mRel_iRel (K := K)
  cwf := InvImage.wf f (IsConverseWellFounded.cwf (rel := K.MRel))
  iRel_of_mRel := IsPerfect.iRel_of_mRel (K := K)

lemma IsNeat.comap [K.IsNeat] : (K.comap f).IsNeat := ⟨IsNeat.mRel_or_mRel (K := K)⟩

lemma IsFiniteTree.comap [K.IsFiniteTree] {e : κ' ≃ κ} : (K.comap e).IsFiniteTree where
  finite := Finite.of_equiv _ e.symm
  antisymm _ _ h₁ h₂ := e.injective <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₁ h₂
  exists_root := by
    use e.symm K.root
    intro x
    rw [comap_iRel, e.apply_symm_apply]
    exact root_iRel _
  iRel_total := IsFiniteTree.iRel_total (K := K)

end comap

/-! ### Adding a root -/

/-- The model with a new world `none`, which forces no atom and is below and sees all the worlds of
`K`.

- [AM18]
-/
def extendRoot (K : Model κ α) : Model (Option K.World) α where
  IRel'
    | none, _ => True
    | some _, none => False
    | some x, some y => x ≼ y
  MRel'
    | _, none => False
    | none, some _ => True
    | some x, some y => x ⊏ y
  Val'
    | none, _ => False
    | some x, a => K x a
  iRel_refl := by rintro (_ | x) <;> simp [K.iRel_refl]
  iRel_trans := by
    rintro (_ | x) (_ | y) (_ | z) <;> first | tauto | exact K.iRel_trans
  val_persistent := by
    rintro (_ | x) (_ | y) a <;> first | tauto | exact K.val_persistent
  mRel_of_iRel_mRel := by
    rintro (_ | x) (_ | y) (_ | z) <;> first | tauto | exact K.mRel_of_iRel_mRel

namespace extendRoot

@[simp, grind .]
lemma none_iRel (x : K.extendRoot.World) : IRel (M := K.extendRoot) none x := trivial

@[simp, grind .]
lemma not_some_iRel_none : ¬IRel (M := K.extendRoot) (some x) none := id

@[simp, grind =]
lemma some_iRel_some : IRel (M := K.extendRoot) (some x) (some y) ↔ x ≼ y := Iff.rfl

@[simp, grind .]
lemma none_mRel_some : MRel (M := K.extendRoot) none (some x) := trivial

@[simp, grind .]
lemma not_mRel_none (x : K.extendRoot.World) : ¬MRel (M := K.extendRoot) x none := by
  rcases x with _ | x <;> exact id

@[simp, grind =]
lemma some_mRel_some : MRel (M := K.extendRoot) (some x) (some y) ↔ x ⊏ y := Iff.rfl

@[simp, grind .]
lemma not_val_none (a : α) : ¬K.extendRoot none a := id

@[simp, grind =]
lemma forces_some : some x ⊩[K.extendRoot] A ↔ x ⊩ A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => simp [forces_imp, Option.forall, ihA, ihB]
  | box A ih => simp [forces_box, Option.forall, ih]

instance [K.IsPerfect] : K.extendRoot.IsPerfect where
  mRel_of_mRel_iRel := by
    have h {x y z : K.World} : x ⊏ y → y ≼ z → x ⊏ z := IsBrilliant.mRel_of_mRel_iRel
    rintro (_ | x) (_ | y) (_ | z) <;> grind
  cwf := by
    have h (x : K.World) : Acc (flip (MRel (M := K.extendRoot))) (some x) := by
      induction x using (IsConverseWellFounded.cwf (rel := K.MRel)).induction with
      | h x ih =>
        constructor
        rintro (_ | y) h
        · exact (not_mRel_none _ h).elim
        · exact ih y h
    constructor
    rintro (_ | x)
    · constructor
      rintro (_ | y) h'
      · exact (not_mRel_none _ h').elim
      · exact h y
    · exact h x
  iRel_of_mRel := by
    rintro (_ | x) (_ | y) <;> grind

instance [K.IsNeat] : K.extendRoot.IsNeat where
  mRel_or_mRel := by
    rintro (_ | x) (_ | y) (_ | z) <;> grind

instance [K.IsFiniteTree] : K.extendRoot.IsFiniteTree where
  finite := inferInstanceAs (Finite (Option K.World))
  antisymm
    | none, none, _, _ => rfl
    | some _, some _, h₁, h₂ => congrArg some <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₁ h₂
  exists_root := ⟨none, none_iRel⟩
  iRel_total := by
    rintro (_ | x) (_ | y) (_ | z) <;> grind

@[simp, grind =]
lemma root_eq [K.IsFiniteTree] : K.extendRoot.root = none := (eq_root_iff.mpr none_iRel).symm

end extendRoot

/-! ### Unravelling along `≼` -/

variable {x₀ : K.World}

/-- The strictly `≼`-increasing sequences of worlds from `x₀`, listed from the last world back
to `x₀`. -/
abbrev iRelUnravelling.World (K : Model κ α) (x₀ : K.World) : Type _ :=
  {l : List K.World // [x₀] <:+ l ∧ l.Pairwise fun y x ↦ x ≼ y ∧ ¬y ≼ x}

/-- The last world of the sequence. -/
def iRelUnravelling.tip (x : iRelUnravelling.World K x₀) : K.World :=
  x.val.head fun h ↦ by simpa [h] using x.prop.1

lemma iRelUnravelling.tip_iRel_tip {x y : iRelUnravelling.World K x₀} (h : x.val <:+ y.val) :
    tip x ≼ tip y := by
  obtain ⟨_ | ⟨a, l⟩, hx, _⟩ := x
  · simp at hx
  obtain ⟨_ | ⟨b, l'⟩, hy, h'⟩ := y
  · simp at hy
  rcases List.suffix_cons_iff.mp h with h | h
  · obtain ⟨rfl, -⟩ := List.cons_eq_cons.mp h
    exact K.iRel_refl _
  · exact (List.rel_of_pairwise_cons h' <| h.subset List.mem_cons_self).1

open iRelUnravelling

/-- The unravelling of `K` from `x₀` along `≼`. Its worlds are the strictly `≼`-increasing sequences
from `x₀`, ordered by `x ≼ y` if `x` is an initial segment of `y`, and `x ⊏ y` if moreover some step
of `y` beyond `x` goes along `⊏`.

- [AM18]
-/
def iRelUnravelling (K : Model κ α) (x₀ : K.World) : Model (iRelUnravelling.World K x₀) α where
  IRel' x y := x.val <:+ y.val
  MRel' x y := ∃ (z w : K.World) (l : List K.World),
    z ⊏ w ∧ x.val <:+ z :: l ∧ w :: z :: l <:+ y.val
  Val' x a := K (tip x) a
  iRel_refl _ := List.suffix_rfl
  iRel_trans := List.IsSuffix.trans
  val_persistent h := K.val_persistent <| tip_iRel_tip h
  mRel_of_iRel_mRel := by
    rintro x y z h ⟨w, v, l, Rwv, hy, hz⟩
    exact ⟨w, v, l, Rwv, h.trans hy, hz⟩

namespace iRelUnravelling

instance [Finite K.World] : (K.iRelUnravelling x₀).IsFiniteTree where
  finite := by
    classical
    have := Fintype.ofFinite K.World
    have h : ∀ l : List K.World,
        [x₀] <:+ l ∧ l.Pairwise (fun y x ↦ x ≼ y ∧ ¬y ≼ x) → l.Nodup := by
      intro l hl
      apply hl.2.imp
      rintro a _ h rfl
      exact h.2 h.1
    exact Finite.of_injective _ <| Subtype.map_injective h Function.injective_id
  antisymm _ _ h₁ h₂ := Subtype.ext <| h₁.eq_of_length_le h₂.length_le
  exists_root := ⟨⟨[x₀], List.suffix_rfl, List.pairwise_singleton _ _⟩, fun x ↦ x.prop.1⟩
  iRel_total := List.suffix_or_suffix_of_suffix

@[simp, grind =]
lemma root_val [Finite K.World] : (K.iRelUnravelling x₀).root.val = [x₀] :=
  (root_iRel (K := K.iRelUnravelling x₀)
    ⟨[x₀], List.suffix_rfl, List.pairwise_singleton _ _⟩).eq_of_length_le
    (K.iRelUnravelling x₀).root.prop.1.length_le

instance : (K.iRelUnravelling x₀).IsNeat where
  mRel_or_mRel := by
    rintro x y z ⟨w, v, l, Rwv, hx, hz⟩ hxy hyz
    rcases List.suffix_or_suffix_of_suffix hyz hz with h | h
    · rcases List.suffix_cons_iff.mp h with h | h
      · exact .inl ⟨w, v, l, Rwv, hx, h ▸ List.suffix_rfl⟩
      · exact .inr ⟨w, v, l, Rwv, h, hz⟩
    · exact .inl ⟨w, v, l, Rwv, hx, h⟩

variable {x y : (K.iRelUnravelling x₀).World}

@[grind =] lemma iRel_iff : x ≼ y ↔ x.val <:+ y.val := Iff.rfl

@[grind =]
lemma mRel_iff :
    x ⊏ y ↔ ∃ (z w : K.World) (l : List K.World),
      z ⊏ w ∧ x.val <:+ z :: l ∧ w :: z :: l <:+ y.val := Iff.rfl

@[grind →]
lemma tip_mRel_tip [K.IsBrilliant] (h : x ⊏ y) : tip x ⊏ tip y := by
  obtain ⟨w, v, l, Rwv, hx, hy⟩ := h
  have h₁ : (v :: w :: l).Pairwise fun y x ↦ x ≼ y ∧ ¬y ≼ x := y.prop.2.sublist hy.sublist
  have h₂ : [x₀] <:+ w :: l := x.prop.1.trans hx
  have h₃ : tip x ≼ w := tip_iRel_tip (y := ⟨w :: l, h₂, h₁.of_cons⟩) hx
  have h₄ : v ≼ tip y :=
    tip_iRel_tip (x := ⟨v :: w :: l, h₂.trans <| List.suffix_cons _ _, h₁⟩) hy
  exact IsBrilliant.mRel_of_mRel_iRel (K.mRel_of_iRel_mRel h₃ Rwv) h₄

instance [K.IsPerfect] : (K.iRelUnravelling x₀).IsPerfect where
  mRel_of_mRel_iRel := by
    rintro x y z ⟨w, v, l, Rwv, hx, hy⟩ h
    exact ⟨w, v, l, Rwv, hx, hy.trans h⟩
  cwf := Subrelation.wf (fun h ↦ tip_mRel_tip h) <|
    InvImage.wf tip (IsConverseWellFounded.cwf (rel := K.MRel))
  iRel_of_mRel := by
    rintro x y ⟨w, v, l, -, hx, hy⟩
    exact (hx.trans <| List.suffix_cons _ _).trans hy

/-- Every strict `≼`-successor of the last world extends the sequence. -/
lemma exists_tip_eq {y : K.World} (h₁ : tip x ≼ y) (h₂ : ¬y ≼ tip x) :
    ∃ z : (K.iRelUnravelling x₀).World, tip z = y ∧ z.val = y :: x.val := by
  obtain ⟨_ | ⟨a, l⟩, hx, hl⟩ := x
  · simp at hx
  have h : ∀ b ∈ a :: l, b ≼ y ∧ ¬y ≼ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨h₁, h₂⟩
    · obtain ⟨hba, -⟩ := List.rel_of_pairwise_cons hl hb
      exact ⟨K.iRel_trans hba h₁, fun h ↦ h₂ <| K.iRel_trans h hba⟩
  exact ⟨⟨y :: a :: l, hx.trans <| List.suffix_cons _ _, .cons h hl⟩, rfl, rfl⟩

/-- - [AM18] -/
@[simp, grind =]
theorem forces_iff_tip [K.IsPerfect] : x ⊩ A ↔ tip x ⊩ A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB =>
    constructor
    · intro h y Rxy hA
      by_cases Ryx : y ≼ tip x
      · exact (ihB.mp <| h x (Model.iRel_refl _ x) <| ihA.mpr <| hA.mono Ryx).mono Rxy
      · obtain ⟨z, rfl, hz⟩ := exists_tip_eq Rxy Ryx
        exact ihB.mp <| h z (iRel_iff.mpr <| hz ▸ List.suffix_cons _ _) <| ihA.mpr hA
    · exact fun h y Rxy hA ↦ ihB.mpr <| h _ (tip_iRel_tip Rxy) <| ihA.mp hA
  | box A ih =>
    constructor
    · intro h y Rxy
      have Ryx : ¬y ≼ tip x := fun Ryx ↦
        (ConverseWellFounded.irrefl (r := K.MRel)).irrefl y <| K.mRel_of_iRel_mRel Ryx Rxy
      obtain ⟨z, rfl, hz⟩ := exists_tip_eq (IsPerfect.iRel_of_mRel Rxy) Ryx
      obtain ⟨_ | ⟨a, l⟩, hx, _⟩ := x
      · simp at hx
      · exact ih.mp <| h z ⟨a, tip z, l, Rxy, List.suffix_rfl, hz ▸ List.suffix_rfl⟩
    · exact fun h y Rxy ↦ ih.mpr <| h _ (tip_mRel_tip Rxy)

@[simp, grind =]
lemma tip_root [Finite K.World] : tip (K.iRelUnravelling x₀).root = x₀ := by
  simp [tip]

end iRelUnravelling

end Model

end FFL.IntuitionisticProvabilityLogic.Kripke

end
