module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Basic
public import Mathlib.Data.Fintype.Order

/-!
# Good Kripke models

Good Kripke models are finite trees with two kinds of edges.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.Kripke

open Model Model.World

namespace Model

variable {κ α : Type*} {K : Model κ α} {x y z : K.World}

/-! ### Immediate predecessors -/

@[grind →]
lemma not_reaches_of_mRel [IsTrans _ K.MRel] [Std.Irrefl K.MRel] (h : x ⊏ y) : ¬y ◀ x :=
  fun h' ↦ Std.Irrefl.irrefl y <| mRel_of_reaches_mRel h' h

instance [IsTrans _ K.MRel] [Std.Irrefl K.MRel] [Std.Antisymm K.IRel] :
    Std.Antisymm (Reaches (M := K)) where
  antisymm x y h₁ h₂ := by
    rcases reaches_iff.mp h₁ with Rxy | ⟨z, Rxz, Rzy⟩
    · rcases reaches_iff.mp h₂ with Ryx | ⟨z, Ryz, Rzx⟩
      · exact Std.Antisymm.antisymm _ _ Rxy Ryx
      · exact (not_reaches_of_mRel Ryz <| reaches_of_iRel <| K.iRel_trans Rzx Rxy).elim
    · exact (not_reaches_of_mRel Rxz <| _root_.trans (reaches_of_iRel Rzy) h₂).elim

@[grind →]
lemma IsImmediatePredecessor.eq [IsTrans _ K.MRel] [Std.Irrefl K.MRel] [Std.Antisymm K.IRel]
    (hy : IsImmediatePredecessor y x) (hz : IsImmediatePredecessor z x) : y = z :=
  Std.Antisymm.antisymm (r := Reaches) _ _ (hz.reaches hy.mRel) (hy.reaches hz.mRel)

lemma exists_isImmediatePredecessor [Finite K.World] [IsTrans _ K.MRel]
    (h : ∀ {y z : K.World}, y ⊏ x → z ⊏ x → y ◀ z ∨ z ◀ y) (hx : IsAccessible x) :
    ∃ y, IsImmediatePredecessor y x := by
  have : Nonempty {y : K.World // y ⊏ x} := nonempty_subtype.mpr hx
  have hD : Directed Reaches (Subtype.val : {y : K.World // y ⊏ x} → K.World) := by
    intro y z
    rcases h y.prop z.prop with h | h
    · exact ⟨z, h, reaches_refl _⟩
    · exact ⟨y, reaches_refl _, h⟩
  obtain ⟨y, hy⟩ := hD.finite_le id
  exact ⟨y, y.prop, fun {z} Rzx ↦ hy ⟨z, Rzx⟩⟩

/-! ### Good models -/

/-- `x` reaches every world. -/
def IsRoot (x : K.World) : Prop := ∀ y : K.World, x ◀ y

/-- A good model: a finite rooted model with `≼` antisymmetric and `⊏` transitive and irreflexive,
in which the worlds `≼`-below a world are linearly ordered by `≼`, those that see it are linearly
ordered by `◀`, and a world seen by another one has nothing `≼`-below it but itself.

- [Moj22]
-/
class IsGood (K : Model κ α) : Prop extends K.IsFiniteGL, Std.Antisymm K.IRel where
  exists_isRoot : ∃ x : K.World, IsRoot x
  iRel_total {x y z : K.World} : y ≼ x → z ≼ x → y ≼ z ∨ z ≼ y
  reaches_total_of_mRel {x y z : K.World} : y ⊏ x → z ⊏ x → y ◀ z ∨ z ◀ y
  eq_of_mRel_of_iRel {x y z : K.World} : y ⊏ x → z ≼ x → z = x

attribute [grind →] IsGood.iRel_total IsGood.reaches_total_of_mRel IsGood.eq_of_mRel_of_iRel

namespace IsGood

variable [K.IsGood]

@[grind →]
lemma eq_of_isAccessible_of_iRel (hx : IsAccessible x) (h : y ≼ x) : y = x :=
  eq_of_mRel_of_iRel hx.choose_spec h

@[grind →]
lemma reaches_total (h₁ : y ◀ x) (h₂ : z ◀ x) : y ◀ z ∨ z ◀ y := by
  obtain ⟨y', hyy', Ry'x⟩ := h₁
  obtain ⟨z', hzz', Rz'x⟩ := h₂
  wlog Ry'z' : y' ≼ z' generalizing y z y' z'
  · exact (this z' hzz' Rz'x y' hyy' Ry'x ((iRel_total Ry'x Rz'x).resolve_left Ry'z')).symm
  rcases hzz' with _ | Rzz'
  · exact .inl ⟨y', hyy', Ry'z'⟩
  · obtain rfl := eq_of_mRel_of_iRel Rzz' Ry'z'
    rcases hyy' with _ | Ryy'
    · exact .inr <| reaches_of_mRel Rzz'
    · exact reaches_total_of_mRel Ryy' Rzz'

lemma mRel_iff : x ⊏ y ↔ x ◀ y ∧ x ≠ y ∧ IsAccessible y := by
  constructor
  · intro h
    exact ⟨reaches_of_mRel h, fun e ↦ Std.Irrefl.irrefl (r := K.MRel) y (e ▸ h), x, h⟩
  · rintro ⟨⟨z, hxz, Rzy⟩, hxy, hy⟩
    obtain rfl := eq_of_isAccessible_of_iRel hy Rzy
    exact (Relation.reflGen_iff _ _ _ |>.mp hxz).resolve_left hxy.symm

lemma iRel_iff :
    x ≼ y ↔ x ◀ y ∧ ∀ z : K.World, IsAccessible z → x ◀ z → z ◀ y → z = x := by
  constructor
  · intro Rxy
    use reaches_of_iRel Rxy
    rintro z hz Rxz ⟨w, hzw, Rwy⟩
    rcases iRel_total Rxy Rwy with Rxw | Rwx
    · rcases hzw with _ | Rzw
      · exact (eq_of_isAccessible_of_iRel hz Rxw).symm
      · obtain rfl := eq_of_mRel_of_iRel Rzw Rxw
        exact (not_reaches_of_mRel Rzw Rxz).elim
    · exact Std.Antisymm.antisymm (r := Reaches) _ _ ⟨w, hzw, Rwx⟩ Rxz
  · rintro ⟨h, hz⟩
    rcases reaches_iff.mp h with Rxy | ⟨z, Rxz, Rzy⟩
    · exact Rxy
    · rwa [← hz z ⟨x, Rxz⟩ (reaches_of_mRel Rxz) (reaches_of_iRel Rzy)]

end IsGood

/-- Two relations `I` and `R` are those of a good model iff reachability is the order of a finite
rooted tree, and determines `I` and `R` together with the set of accessible worlds.

- [Moj22]
-/
theorem exists_isGood_iff {I R : κ → κ → Prop} :
    (∃ K : Model κ α, K.IsGood ∧ K.IRel' = I ∧ K.MRel' = R) ↔
      letI T := Relation.Comp (Relation.ReflGen R) I
      Finite κ ∧ IsPartialOrder κ T ∧ (∃ x, ∀ y, T x y) ∧
        (∀ x y z, T y x → T z x → T y z ∨ T z y) ∧
        (∀ x y, R x y ↔ T x y ∧ x ≠ y ∧ ∃ z, R z y) ∧
        ∀ x y, I x y ↔ T x y ∧ ∀ z, (∃ w, R w z) → T x z → T z y → z = x := by
  constructor
  · rintro ⟨K, hK, rfl, rfl⟩
    have h : Std.Antisymm (Reaches (M := K)) := inferInstance
    exact ⟨IsFiniteGL.finite (M := K),
      { refl := reaches_refl (M := K)
        trans := IsTrans.trans (r := Reaches (M := K))
        antisymm := h.antisymm },
      IsGood.exists_isRoot (K := K),
      fun _ _ _ ↦ IsGood.reaches_total (K := K), fun _ _ ↦ IsGood.mRel_iff (K := K),
      fun _ _ ↦ IsGood.iRel_iff (K := K)⟩
  · rintro ⟨hfin, hT, ⟨r, hr⟩, htotal, hR, hI⟩
    set T := Relation.Comp (Relation.ReflGen R) I
    have hTR : ∀ {x y z}, T x y → R y z → R x z := by
      intro x y z Txy Ryz
      obtain ⟨Tyz, hyz, hz⟩ := (hR y z).mp Ryz
      apply (hR x z).mpr
      use hT.trans _ _ _ Txy Tyz
      use fun e ↦ hyz <| hT.antisymm _ _ Tyz (e ▸ Txy)
    have hIT : ∀ {x y}, I x y → T x y := fun h ↦ ((hI _ _).mp h).1
    have hRT : ∀ {x y}, R x y → T x y := fun h ↦ ((hR _ _).mp h).1
    let K : Model κ α := {
      IRel' := I
      MRel' := R
      Val' _ _ := False
      iRel_refl x := (hI x x).mpr
        ⟨hT.refl x, fun z _ Txz Tzx ↦ hT.antisymm _ _ Tzx Txz⟩
      iRel_trans {x y z} Ixy Iyz := by
        apply (hI x z).mpr
        use hT.trans _ _ _ (hIT Ixy) (hIT Iyz)
        intro w hw Txw Twz
        rcases htotal z w y Twz (hIT Iyz) with Twy | Tyw
        · exact ((hI x y).mp Ixy).2 w hw Txw Twy
        · obtain rfl := ((hI y z).mp Iyz).2 w hw Tyw Twz
          exact ((hI x w).mp Ixy).2 w hw Txw (hT.refl w)
      val_persistent _ h := h
      mRel_of_iRel_mRel Ixy Ryz := hTR (hIT Ixy) Ryz }
    have hK : K.IsGood := {
      trans _ _ _ Rxy Ryz := hTR (hRT Rxy) Ryz
      irrefl x Rxx := ((hR x x).mp Rxx).2.1 rfl
      antisymm _ _ Ixy Iyx := hT.antisymm _ _ (hIT Ixy) (hIT Iyx)
      exists_isRoot := ⟨r, hr⟩
      iRel_total {x y z} Iyx Izx := by
        have h : ∀ {y z}, I y x → T z x → T y z → I y z := fun {y z} Iyx Tzx Tyz ↦ (hI y z).mpr
          ⟨Tyz, fun w hw Tyw Twz ↦ ((hI y x).mp Iyx).2 w hw Tyw (hT.trans _ _ _ Twz Tzx)⟩
        exact (htotal x y z (hIT Iyx) (hIT Izx)).imp (h Iyx (hIT Izx)) (h Izx (hIT Iyx))
      reaches_total_of_mRel Ryx Rzx := htotal _ _ _ (hRT Ryx) (hRT Rzx)
      eq_of_mRel_of_iRel {x y z} Ryx Izx :=
        (((hI z x).mp Izx).2 x ⟨y, Ryx⟩ (hIT Izx) (hT.refl x)).symm }
    exact ⟨K, hK, rfl, rfl⟩

/-! ### Generated submodels -/

/-- The restriction of `K` to a set of worlds. -/
def restrict (K : Model κ α) (X : Set K.World) : Model X α where
  IRel' x y := x.val ≼ y.val
  MRel' x y := x.val ⊏ y.val
  Val' x a := K x.val a
  iRel_refl x := K.iRel_refl x.val
  iRel_trans := K.iRel_trans
  val_persistent := K.val_persistent
  mRel_of_iRel_mRel := K.mRel_of_iRel_mRel

/-- At a world that reaches only worlds in `X`, forcing in the restriction to `X` is that of the
model. -/
lemma forces_restrict [IsTrans _ K.MRel] {X : Set K.World} {A : Formula α}
    {y : (K.restrict X).World} (hy : ∀ z, y.val ◀ z → z ∈ X) : y ⊩ A ↔ y.val ⊩ A := by
  have h₁ {y z : K.World} (hy : ∀ w, y ◀ w → w ∈ X) (Ryz : y ◀ z) : ∀ w, z ◀ w → w ∈ X :=
    fun w Rzw ↦ hy w <| _root_.trans Ryz Rzw
  induction A generalizing y with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr (ihA hy) (ihB hy)
  | or A B ihA ihB => exact or_congr (ihA hy) (ihB hy)
  | imp A B ihA ihB =>
    constructor
    · intro h z Ryz hA
      have hz := h₁ hy <| reaches_of_iRel Ryz
      exact (ihB hz).mp <| h ⟨z, hz z <| reaches_refl z⟩ Ryz <| (ihA hz).mpr hA
    · intro h z Ryz hA
      have hz := h₁ hy <| reaches_of_iRel Ryz
      exact (ihB hz).mpr <| h z Ryz <| (ihA hz).mp hA
  | box A ih =>
    constructor
    · intro h z Ryz
      have hz := h₁ hy <| reaches_of_mRel Ryz
      exact (ih hz).mp <| h ⟨z, hz z <| reaches_refl z⟩ Ryz
    · exact fun h z Ryz ↦ (ih <| h₁ hy <| reaches_of_mRel Ryz).mpr <| h z Ryz

section restrict

variable {X : Set K.World}

/-- In a restriction to a set of worlds closed under `⊏`, reachability is that of the model. -/
lemma reaches_restrict (hX : ∀ {y z : K.World}, y ∈ X → y ⊏ z → z ∈ X)
    {y z : (K.restrict X).World} : y ◀ z ↔ y.val ◀ z.val := by
  constructor
  · intro h
    rcases reaches_iff.mp h with h | ⟨w, Ryw, Rwz⟩
    · exact reaches_of_iRel h
    · exact reaches_iff.mpr <| .inr ⟨w, Ryw, Rwz⟩
  · intro h
    rcases reaches_iff.mp h with h | ⟨w, Ryw, Rwz⟩
    · exact reaches_of_iRel h
    · exact reaches_iff.mpr <| .inr ⟨⟨w, hX y.prop Ryw⟩, Ryw, Rwz⟩

lemma isGood_restrict [K.IsGood] (hX : ∀ {y z : K.World}, y ∈ X → y ⊏ z → z ∈ X)
    (hr : ∃ x ∈ X, ∀ y ∈ X, x ◀ y) : (K.restrict X).IsGood where
  trans _ _ _ h₁ h₂ := IsTrans.trans (r := K.MRel) _ _ _ h₁ h₂
  irrefl y := Std.Irrefl.irrefl (r := K.MRel) y.val
  finite := Subtype.finite
  antisymm _ _ h₁ h₂ := Subtype.ext <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₁ h₂
  exists_isRoot :=
    have ⟨x, hx, h⟩ := hr
    ⟨⟨x, hx⟩, fun y ↦ (reaches_restrict hX).mpr <| h y y.prop⟩
  iRel_total := IsGood.iRel_total (K := K)
  reaches_total_of_mRel h₁ h₂ := by
    simpa [reaches_restrict hX] using IsGood.reaches_total_of_mRel (K := K) h₁ h₂
  eq_of_mRel_of_iRel h₁ h₂ := Subtype.ext <| IsGood.eq_of_mRel_of_iRel (K := K) h₁ h₂

end restrict

/-- The submodel of `K` generated by `x`. -/
abbrev cone (K : Model κ α) (x : K.World) : Model {y | x ◀ y} α := K.restrict {y | x ◀ y}

section cone

variable [IsTrans _ K.MRel] {A : Formula α}

@[simp, grind =]
lemma reaches_cone {y z : (K.cone x).World} : y ◀ z ↔ y.val ◀ z.val :=
  reaches_restrict fun hy h ↦ _root_.trans hy (reaches_of_mRel h)

@[simp, grind .]
lemma isRoot_cone : IsRoot (K := K.cone x) ⟨x, reaches_refl x⟩ := fun y ↦ reaches_cone.mpr y.prop

@[simp, grind =]
lemma forces_cone {y : (K.cone x).World} : y ⊩ A ↔ y.val ⊩ A :=
  forces_restrict fun _ ↦ _root_.trans y.prop

end cone

instance [K.IsGood] : (K.cone x).IsGood :=
  isGood_restrict (fun hy h ↦ _root_.trans hy (reaches_of_mRel h))
    ⟨x, reaches_refl x, fun _ hy ↦ hy⟩

end Model

/-! ### Strong forcing -/

namespace Model.World

variable {κ α : Type*} {K : Model κ α} {x y : K.World} {A : Formula α}

/-- `A` is forced at every world reachable from `x` by `⊏`, `x` included. -/
def StronglyForces (K : Model κ α) (x : K.World) (A : Formula α) : Prop :=
  ∀ y : K.World, Relation.ReflTransGen K.MRel x y → y ⊩ A

/-- For some `y ⊏ x`, `A` is forced at every world reachable from `y` by `⊏` in at least one
step. -/
def PlusForces (K : Model κ α) (x : K.World) (A : Formula α) : Prop :=
  ∃ y : K.World, y ⊏ x ∧ ∀ z : K.World, Relation.TransGen K.MRel y z → z ⊩ A

scoped notation:55 x:56 " ⊩* " A:56 => StronglyForces _ x A

scoped notation:55 x:56 " ⊩⁺ " A:56 => PlusForces _ x A

@[grind →]
lemma StronglyForces.forces (h : x ⊩* A) : x ⊩ A := h x .refl

@[grind →]
lemma PlusForces.stronglyForces (h : x ⊩⁺ A) : x ⊩* A := by
  obtain ⟨y, Ryx, h⟩ := h
  exact fun z Rxz ↦ h z <| .head' Ryx Rxz

@[grind =]
lemma forces_box_iff_plusForces [IsTrans _ K.MRel] : x ⊩ □A ↔ ∀ y, x ⊏ y → y ⊩⁺ A := by
  constructor
  · intro h y Rxy
    use x, Rxy
    rwa [Relation.transGen_eq_self]
  · exact fun h y Rxy ↦ (h y Rxy).stronglyForces.forces

lemma plusForces_iff_of_isImmediatePredecessor [IsTrans _ K.MRel]
    (h : IsImmediatePredecessor y x) : x ⊩⁺ A ↔ y ⊩ □A := by
  constructor
  · rintro ⟨w, Rwx, hw⟩ z Ryz
    exact hw z <| .single <| mRel_of_reaches_mRel (h.reaches Rwx) Ryz
  · exact fun hy ↦ forces_box_iff_plusForces.mp hy x h.mRel

end Model.World

end FFL.IntuitionisticProvabilityLogic.Kripke

end
