module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Good
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum

/-!
# Submodels and extensions of good Kripke models

Intuitionistic submodels of a Kripke model, the disjoint union of Kripke models with a new root, and
classes of models closed under these operations.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

namespace Kripke

open Model Model.World

namespace Model

/-! ### Atoms that persist along `⊏` -/

section AscendingOn

variable {κ α : Type*} {K : Model κ α} {P : Set α} {X : Set K.World}

/-- The atoms in `P` persist along `⊏`. For the set of all atoms, such a model is called atomic
ascending.

- [Moj22] -/
def AscendingOn (K : Model κ α) (P : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ P → ∀ ⦃x y : K.World⦄, x ⊏ y → K x a → K y a

lemma ascendingOn_iff_models : K.AscendingOn P ↔ ∀ a ∈ P, K ⊧ Formula.atom a 🡒 □(Formula.atom a) :=
  ⟨fun hK _ ha _ _ _ hy _ Ryz ↦ hK ha Ryz hy,
    fun h a ha x y Rxy hx ↦ h a ha x x (K.iRel_refl x) hx y Rxy⟩

lemma AscendingOn.restrict (hK : K.AscendingOn P) : (K.restrict X).AscendingOn P :=
  fun _ ha _ _ Rxy ↦ hK ha Rxy

end AscendingOn

/-! ### Roots -/

lemma IsRoot.eq_of_reaches {κ α : Type*} {K : Model κ α} [IsTrans _ K.MRel] [Std.Irrefl K.MRel]
    [Std.Antisymm K.IRel] {x y : K.World} (hx : IsRoot x) (h : y ◀ x) : y = x :=
  Std.Antisymm.antisymm (r := Reaches) _ _ h (hx y)

/-! ### Substitution -/

instance {κ α β : Type*} {K : Model κ α} {s : Formula.Substitution β α} [K.IsGood] :
    (K.subst s).IsGood where
  trans := IsTrans.trans (r := K.MRel)
  irrefl := Std.Irrefl.irrefl (r := K.MRel)
  finite := IsFiniteGL.finite (M := K)
  antisymm := Std.Antisymm.antisymm (r := K.IRel)
  exists_isRoot := IsGood.exists_isRoot (K := K)
  iRel_total := IsGood.iRel_total (K := K)
  reaches_total_of_mRel := IsGood.reaches_total_of_mRel (K := K)
  eq_of_mRel_of_iRel := IsGood.eq_of_mRel_of_iRel (K := K)

/-! ### Intuitionistic submodels -/

section Restrict

variable {κ α : Type*} {K : Model κ α} {X : Set K.World}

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

/-- `x`, the worlds reached from `x` with a step along `⊏`, and the worlds reached from some world
in `X`. -/
def submodelWorlds (K : Model κ α) (x : K.World) (X : Set K.World) : Set K.World :=
  {z | z = x ∨ (∃ y, x ⊏ y ∧ y ≼ z) ∨ ∃ y ∈ X, y ◀ z}

/-- The restriction `K[x, X]` of `K` to `K.submodelWorlds x X`, where all worlds in `X` are
`≼`-above `x`.

- [Moj22] -/
abbrev intuitionisticSubmodel (K : Model κ α) (x : K.World) (X : Set K.World) :
    Model (K.submodelWorlds x X) α := K.restrict (K.submodelWorlds x X)

variable {x y z : K.World}

@[simp, grind =]
lemma mem_submodelWorlds :
    z ∈ K.submodelWorlds x X ↔ z = x ∨ (∃ y, x ⊏ y ∧ y ≼ z) ∨ ∃ y ∈ X, y ◀ z := Iff.rfl

@[simp]
lemma submodelWorlds_singleton : K.submodelWorlds x {x} = {z | x ◀ z} := by
  ext z
  grind

lemma mem_submodelWorlds_of_mRel [IsTrans _ K.MRel] (hX : ∀ y ∈ X, x ≼ y)
    (hy : y ∈ K.submodelWorlds x X) (h : y ⊏ z) : z ∈ K.submodelWorlds x X := by
  rcases hy with rfl | ⟨w, Rxw, Rwy⟩ | ⟨w, hw, Rwy⟩
  · exact .inr <| .inl ⟨z, h, K.iRel_refl z⟩
  · exact .inr <| .inl ⟨z, _root_.trans Rxw (K.mRel_of_iRel_mRel Rwy h), K.iRel_refl z⟩
  · exact .inr <| .inr ⟨w, hw, reaches_of_mRel <| mRel_of_reaches_mRel Rwy h⟩

lemma mem_submodelWorlds_of_mRel_reaches [IsTrans _ K.MRel] (hy : y ∈ K.submodelWorlds x X)
    (h₁ : y ⊏ z) {w : K.World} (h₂ : z ◀ w) : w ∈ K.submodelWorlds x X := by
  obtain ⟨u, hzu, Ruw⟩ := h₂
  have Ryu : y ⊏ u := hzu.casesOn h₁ (_root_.trans h₁)
  rcases hy with rfl | ⟨v, Rxv, Rvy⟩ | ⟨v, hv, Rvy⟩
  · exact .inr <| .inl ⟨u, Ryu, Ruw⟩
  · exact .inr <| .inl ⟨u, _root_.trans Rxv <| K.mRel_of_iRel_mRel Rvy Ryu, Ruw⟩
  · exact .inr <| .inr ⟨v, hv, reaches_iff.mpr <| .inr ⟨u, mRel_of_reaches_mRel Rvy Ryu, Ruw⟩⟩

lemma forces_intuitionisticSubmodel_of_mem [IsTrans _ K.MRel] {A : Formula α} (hy : y ∈ X) :
    ⟨y, .inr <| .inr ⟨y, hy, reaches_refl y⟩⟩ ⊩[K.intuitionisticSubmodel x X] A ↔ y ⊩ A :=
  forces_restrict (X := K.submodelWorlds x X) fun _ Ryz ↦ .inr <| .inr ⟨y, hy, Ryz⟩

/-- In a good model, the worlds of `K[x, X]` strictly `≼`-above `x` are `≼`-above a world in `X`. -/
lemma eq_or_exists_iRel_of_mem_submodelWorlds [K.IsGood] (hX : ∀ y ∈ X, x ≼ y)
    (hz : z ∈ K.submodelWorlds x X) (h : x ≼ z) : z = x ∨ ∃ y ∈ X, y ≼ z := by
  have h₁ {u : K.World} (Rxu : x ⊏ u) (Ruz : u ≼ z) : False := by
    obtain rfl := (IsGood.iRel_iff.mp h).2 u ⟨x, Rxu⟩ (reaches_of_mRel Rxu) (reaches_of_iRel Ruz)
    exact Std.Irrefl.irrefl u Rxu
  rcases hz with rfl | ⟨u, Rxu, Ruz⟩ | ⟨y, hy, Ryz⟩
  · exact .inl rfl
  · exact (h₁ Rxu Ruz).elim
  · rcases reaches_iff.mp Ryz with Ryz | ⟨u, Ryu, Ruz⟩
    · exact .inr ⟨y, hy, Ryz⟩
    · exact (h₁ (K.mRel_of_iRel_mRel (hX y hy) Ryu) Ruz).elim

@[grind =>]
lemma reaches_intuitionisticSubmodel [IsTrans _ K.MRel] (hX : ∀ y ∈ X, x ≼ y)
    {y z : (K.intuitionisticSubmodel x X).World} : y ◀ z ↔ y.val ◀ z.val :=
  reaches_restrict (mem_submodelWorlds_of_mRel hX)

lemma isRoot_intuitionisticSubmodel [IsTrans _ K.MRel] (hX : ∀ y ∈ X, x ≼ y) :
    IsRoot (K := K.intuitionisticSubmodel x X) ⟨x, .inl rfl⟩ := by
  rintro ⟨y, hy⟩
  apply (reaches_intuitionisticSubmodel hX).mpr
  rcases hy with rfl | ⟨w, Rxw, Rwy⟩ | ⟨w, hw, Rwy⟩
  · exact reaches_refl y
  · exact reaches_iff.mpr <| .inr ⟨w, Rxw, Rwy⟩
  · exact _root_.trans (reaches_of_iRel <| hX w hw) Rwy

/-- - [Moj22] -/
theorem isGood_intuitionisticSubmodel [K.IsGood] (hX : ∀ y ∈ X, x ≼ y) :
    (K.intuitionisticSubmodel x X).IsGood :=
  isGood_restrict (mem_submodelWorlds_of_mRel hX) ⟨x, .inl rfl, fun y hy ↦
    (reaches_intuitionisticSubmodel hX).mp <| isRoot_intuitionisticSubmodel hX ⟨y, hy⟩⟩

end Restrict

/-! ### Extensions by a root -/

section RootedSum

variable {α ι ι' : Type*} {κ : ι → Type*} {κ' : ι' → Type*}

/-- `≼` in `Model.rootedSum`. -/
inductive rootedSum.IRel (K : ∀ i, Model (κ i) α) (r : ∀ i, (K i).World)
    (K' : ∀ j, Model (κ' j) α) :
    Option ((Σ i, κ i) ⊕ Σ j, κ' j) → Option ((Σ i, κ i) ⊕ Σ j, κ' j) → Prop
  | root : IRel K r K' none none
  | rootLeft {i} {x : (K i).World} : r i ≼ x → IRel K r K' none (some (.inl ⟨i, x⟩))
  | left {i} {x y : (K i).World} : x ≼ y → IRel K r K' (some (.inl ⟨i, x⟩)) (some (.inl ⟨i, y⟩))
  | right {j} {x y : (K' j).World} : x ≼ y → IRel K r K' (some (.inr ⟨j, x⟩)) (some (.inr ⟨j, y⟩))

/-- `⊏` in `Model.rootedSum`. -/
inductive rootedSum.MRel (K : ∀ i, Model (κ i) α) (r : ∀ i, (K i).World)
    (K' : ∀ j, Model (κ' j) α) (r' : ∀ j, (K' j).World) :
    Option ((Σ i, κ i) ⊕ Σ j, κ' j) → Option ((Σ i, κ i) ⊕ Σ j, κ' j) → Prop
  | rootLeft {i} {x : (K i).World} : r i ⊏ x → MRel K r K' r' none (some (.inl ⟨i, x⟩))
  | rootRight {j} {x : (K' j).World} :
    Relation.ReflGen (K' j).MRel (r' j) x → MRel K r K' r' none (some (.inr ⟨j, x⟩))
  | left {i} {x y : (K i).World} : x ⊏ y → MRel K r K' r' (some (.inl ⟨i, x⟩)) (some (.inl ⟨i, y⟩))
  | right {j} {x y : (K' j).World} :
    x ⊏ y → MRel K r K' r' (some (.inr ⟨j, x⟩)) (some (.inr ⟨j, y⟩))

/-- The disjoint union of the models `K i` and `K' j` with a new root `none`, at which the atoms in
`v` hold. The root is `≼`-below what is `≼`-above some `r i`, and it sees what some `r i` sees,
every `r' j`, and what some `r' j` sees.

For `v` empty this is the model `∑({K i}, {K' j})` of [Moj22], and its variants are the models for
the other `v`. -/
def rootedSum (K : ∀ i, Model (κ i) α) (r : ∀ i, (K i).World) (K' : ∀ j, Model (κ' j) α)
    (r' : ∀ j, (K' j).World) (v : Set α) (hv : ∀ a ∈ v, ∀ i, K i (r i) a) :
    Model (Option ((Σ i, κ i) ⊕ Σ j, κ' j)) α where
  IRel' := rootedSum.IRel K r K'
  MRel' := rootedSum.MRel K r K' r'
  Val'
    | none, a => a ∈ v
    | some (.inl ⟨i, x⟩), a => K i x a
    | some (.inr ⟨j, x⟩), a => K' j x a
  iRel_refl
    | none => .root
    | some (.inl ⟨i, x⟩) => .left <| (K i).iRel_refl x
    | some (.inr ⟨j, x⟩) => .right <| (K' j).iRel_refl x
  iRel_trans h₁ h₂ := by
    cases h₁ with
    | root => exact h₂
    | rootLeft h₁ => cases h₂ with | left h₂ => exact .rootLeft <| (K _).iRel_trans h₁ h₂
    | left h₁ => cases h₂ with | left h₂ => exact .left <| (K _).iRel_trans h₁ h₂
    | right h₁ => cases h₂ with | right h₂ => exact .right <| (K' _).iRel_trans h₁ h₂
  val_persistent h ha := by
    cases h with
    | root => exact ha
    | rootLeft h => exact (K _).val_persistent h <| hv _ ha _
    | left h => exact (K _).val_persistent h ha
    | right h => exact (K' _).val_persistent h ha
  mRel_of_iRel_mRel h₁ h₂ := by
    cases h₁ with
    | root => exact h₂
    | rootLeft h₁ => cases h₂ with | left h₂ => exact .rootLeft <| (K _).mRel_of_iRel_mRel h₁ h₂
    | left h₁ => cases h₂ with | left h₂ => exact .left <| (K _).mRel_of_iRel_mRel h₁ h₂
    | right h₁ => cases h₂ with | right h₂ => exact .right <| (K' _).mRel_of_iRel_mRel h₁ h₂

namespace rootedSum

variable {K : ∀ i, Model (κ i) α} {r : ∀ i, (K i).World} {K' : ∀ j, Model (κ' j) α}
  {r' : ∀ j, (K' j).World} {v : Set α} {hv : ∀ a ∈ v, ∀ i, K i (r i) a}

/-- The world `x` of `K i` in the sum. -/
abbrev inl (i : ι) (x : (K i).World) : (rootedSum K r K' r' v hv).World := some (.inl ⟨i, x⟩)

/-- The world `x` of `K' j` in the sum. -/
abbrev inr (j : ι') (x : (K' j).World) : (rootedSum K r K' r' v hv).World := some (.inr ⟨j, x⟩)

/-- The root of the sum. -/
abbrev root : (rootedSum K r K' r' v hv).World := none

variable {i : ι} {j : ι'} {x y : (K i).World} {x' y' : (K' j).World} {a : α} {A : Formula α}
  {z : (rootedSum K r K' r' v hv).World}

@[simp, grind =]
lemma val_root : rootedSum K r K' r' v hv root a ↔ a ∈ v := Iff.rfl

@[simp, grind =]
lemma val_inl : rootedSum K r K' r' v hv (inl i x) a ↔ K i x a := Iff.rfl

@[simp, grind =]
lemma val_inr : rootedSum K r K' r' v hv (inr j x') a ↔ K' j x' a := Iff.rfl

lemma iRel_root_iff :
    (root : (rootedSum K r K' r' v hv).World) ≼ z ↔ z = root ∨ ∃ i x, r i ≼ x ∧ z = inl i x := by
  constructor
  · rintro (_ | h)
    · exact .inl rfl
    · exact .inr ⟨_, _, h, rfl⟩
  · rintro (rfl | ⟨i, x, h, rfl⟩)
    · exact rootedSum.IRel.root
    · exact rootedSum.IRel.rootLeft h

lemma mRel_root_iff :
    (root : (rootedSum K r K' r' v hv).World) ⊏ z ↔
      (∃ i x, r i ⊏ x ∧ z = inl i x) ∨ ∃ j x, (x = r' j ∨ r' j ⊏ x) ∧ z = inr j x := by
  constructor
  · rintro (h | h)
    · exact .inl ⟨_, _, h, rfl⟩
    · exact .inr ⟨_, _, (Relation.reflGen_iff _ _ _).mp h, rfl⟩
  · rintro (⟨i, x, h, rfl⟩ | ⟨j, x, h, rfl⟩)
    · exact rootedSum.MRel.rootLeft h
    · exact rootedSum.MRel.rootRight <| (Relation.reflGen_iff _ _ _).mpr h

lemma inl_iRel_iff :
    (inl i x : (rootedSum K r K' r' v hv).World) ≼ z ↔ ∃ y, x ≼ y ∧ z = inl i y := by
  constructor
  · rintro (_ | _ | h)
    exact ⟨_, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact rootedSum.IRel.left h

lemma inl_mRel_iff :
    (inl i x : (rootedSum K r K' r' v hv).World) ⊏ z ↔ ∃ y, x ⊏ y ∧ z = inl i y := by
  constructor
  · rintro (_ | _ | h)
    exact ⟨_, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact rootedSum.MRel.left h

lemma inr_iRel_iff :
    (inr j x' : (rootedSum K r K' r' v hv).World) ≼ z ↔ ∃ y, x' ≼ y ∧ z = inr j y := by
  constructor
  · rintro (_ | _ | _ | h)
    exact ⟨_, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact rootedSum.IRel.right h

lemma inr_mRel_iff :
    (inr j x' : (rootedSum K r K' r' v hv).World) ⊏ z ↔ ∃ y, x' ⊏ y ∧ z = inr j y := by
  constructor
  · rintro (_ | _ | _ | h)
    exact ⟨_, h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact rootedSum.MRel.right h

/-! #### Reachability and forcing -/

@[simp, grind .]
lemma isRoot_root (hr : ∀ i, IsRoot (r i)) (hr' : ∀ j, IsRoot (r' j)) :
    IsRoot (root : (rootedSum K r K' r' v hv).World) := by
  rintro (_ | ⟨i, x⟩ | ⟨j, x⟩)
  · exact reaches_refl _
  · rcases reaches_iff.mp <| hr i x with h | ⟨y, h, h'⟩
    · exact reaches_of_iRel <| rootedSum.IRel.rootLeft h
    · exact reaches_iff.mpr <| .inr ⟨inl i y, rootedSum.MRel.rootLeft h, rootedSum.IRel.left h'⟩
  · obtain ⟨y, h, h'⟩ := hr' j x
    exact reaches_iff.mpr <| .inr ⟨inr j y, rootedSum.MRel.rootRight h, rootedSum.IRel.right h'⟩

lemma reaches_inl (h : x ◀ y) : (inl i x : (rootedSum K r K' r' v hv).World) ◀ inl i y := by
  rcases reaches_iff.mp h with h | ⟨z, h, h'⟩
  · exact reaches_of_iRel <| rootedSum.IRel.left h
  · exact reaches_iff.mpr <| .inr ⟨inl i z, rootedSum.MRel.left h, rootedSum.IRel.left h'⟩

lemma reaches_inr (h : x' ◀ y') : (inr j x' : (rootedSum K r K' r' v hv).World) ◀ inr j y' := by
  rcases reaches_iff.mp h with h | ⟨z, h, h'⟩
  · exact reaches_of_iRel <| rootedSum.IRel.right h
  · exact reaches_iff.mpr <| .inr ⟨inr j z, rootedSum.MRel.right h, rootedSum.IRel.right h'⟩

@[simp, grind =]
lemma forces_inl : inl i x ⊩[rootedSum K r K' r' v hv] A ↔ x ⊩ A := by
  induction A generalizing x with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => simp [forces_imp, inl_iRel_iff, ← ihA, ← ihB]
  | box A ih => simp [forces_box, inl_mRel_iff, ← ih]

@[simp, grind =]
lemma forces_inr : inr j x' ⊩[rootedSum K r K' r' v hv] A ↔ x' ⊩ A := by
  induction A generalizing x' with
  | atom | falsum => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B ihA ihB => simp [forces_imp, inr_iRel_iff, ← ihA, ← ihB]
  | box A ih => simp [forces_box, inr_mRel_iff, ← ih]

/-! #### Goodness -/

/-- - [Moj22] -/
theorem isGood [Finite ι] [Finite ι'] [∀ i, (K i).IsGood] [∀ j, (K' j).IsGood]
    (hr : ∀ i, IsRoot (r i)) (hr' : ∀ j, IsRoot (r' j)) : (rootedSum K r K' r' v hv).IsGood where
  trans := by
    rintro _ _ _ (h₁ | h₁ | h₁ | h₁) (_ | _ | h₂ | h₂)
    · exact .rootLeft <| _root_.trans h₁ h₂
    · rcases h₁ with _ | h₁
      · exact .rootRight <| .single h₂
      · exact .rootRight <| .single <| _root_.trans h₁ h₂
    · exact .left <| _root_.trans h₁ h₂
    · exact .right <| _root_.trans h₁ h₂
  irrefl := by
    rintro _ (_ | _ | h | h)
    · exact Std.Irrefl.irrefl _ h
    · exact Std.Irrefl.irrefl _ h
  finite :=
    have (i : ι) : Finite (κ i) := IsFiniteGL.finite (M := K i)
    have (j : ι') : Finite (κ' j) := IsFiniteGL.finite (M := K' j)
    inferInstanceAs <| Finite (Option ((Σ i, κ i) ⊕ Σ j, κ' j))
  antisymm := by
    rintro _ _ (_ | _ | h₁ | h₁) (_ | _ | h₂ | h₂)
    · rfl
    · rw [Std.Antisymm.antisymm _ _ h₁ h₂]
    · rw [Std.Antisymm.antisymm _ _ h₁ h₂]
  exists_isRoot := ⟨root, isRoot_root hr hr'⟩
  iRel_total := by
    rintro _ _ _ (_ | h₁ | h₁ | h₁) (_ | h₂ | h₂ | h₂)
    · exact .inl .root
    · exact .inl .root
    · rcases IsGood.iRel_total h₁ h₂ with h | h
      · exact .inl <| .rootLeft h
      · exact .inl <| .rootLeft <| (hr _).eq_of_reaches (reaches_of_iRel h) ▸ Model.iRel_refl _ _
    · rcases IsGood.iRel_total h₁ h₂ with h | h
      · exact .inr <| .rootLeft <| (hr _).eq_of_reaches (reaches_of_iRel h) ▸ Model.iRel_refl _ _
      · exact .inr <| .rootLeft h
    · exact (IsGood.iRel_total h₁ h₂).imp .left .left
    · exact (IsGood.iRel_total h₁ h₂).imp .right .right
  reaches_total_of_mRel := by
    rintro _ _ _ (_ | _ | h₁ | h₁) h₂
    · exact .inl <| isRoot_root hr hr' _
    · exact .inl <| isRoot_root hr hr' _
    · rcases h₂ with _ | _ | h₂
      · exact .inr <| isRoot_root hr hr' _
      · exact (IsGood.reaches_total_of_mRel h₁ h₂).imp reaches_inl reaches_inl
    · rcases h₂ with _ | _ | _ | h₂
      · exact .inr <| isRoot_root hr hr' _
      · exact (IsGood.reaches_total_of_mRel h₁ h₂).imp reaches_inr reaches_inr
  eq_of_mRel_of_iRel := by
    rintro _ _ _ (h₁ | h₁ | h₁ | h₁) (_ | h₂ | h₂ | h₂)
    · exact (Std.Irrefl.irrefl _ <| IsGood.eq_of_mRel_of_iRel h₁ h₂ ▸ h₁).elim
    · rw [IsGood.eq_of_mRel_of_iRel h₁ h₂]
    · rcases h₁ with _ | h₁
      · rw [(hr' _).eq_of_reaches <| reaches_of_iRel h₂]
      · rw [IsGood.eq_of_mRel_of_iRel h₁ h₂]
    · obtain rfl := IsGood.eq_of_mRel_of_iRel h₁ h₂
      exact (not_reaches_of_mRel h₁ <| hr _ _).elim
    · rw [IsGood.eq_of_mRel_of_iRel h₁ h₂]
    · rw [IsGood.eq_of_mRel_of_iRel h₁ h₂]

lemma ascendingOn {P : Set α} (hK : ∀ i, (K i).AscendingOn P) (hK' : ∀ j, (K' j).AscendingOn P)
    (h : ∀ a ∈ v, a ∈ P → ∀ z, rootedSum K r K' r' v hv z a) :
    (rootedSum K r K' r' v hv).AscendingOn P := by
  rintro a ha _ _ (_ | _ | h₁ | h₁) hx
  · exact h a hx ha _
  · exact h a hx ha _
  · exact hK _ ha h₁ hx
  · exact hK' _ ha h₁ hx

end rootedSum

end RootedSum

end Model

/-! ### Classes of models -/

/-- A class of Kripke models whose worlds are in `Type w`. -/
abbrev ModelClass.{w, u} (α : Type u) := ∀ ⦃κ : Type w⦄, Model κ α → Prop

namespace ModelClass

universe w

variable {α : Type*} {P : Set α}

/-- `𝓜` is closed under intuitionistic submodels.

- [Moj22] -/
def HasIntuitionisticSubmodelProperty (𝓜 : ModelClass.{w} α) : Prop :=
  ∀ ⦃κ⦄ {K : Model κ α}, 𝓜 K → ∀ {x : K.World} {X : Set K.World}, (∀ y ∈ X, x ≼ y) →
    𝓜 (K.intuitionisticSubmodel x X)

/-- `𝓜` contains the extension of two finite families of rooted models in `𝓜` by a new root, if
all atoms that hold at the new root hold everywhere. The families are indexed in `Type`, so that the
worlds of the extension are in `Type w` again.

- [Moj22] -/
def HasExtensionProperty (𝓜 : ModelClass.{w} α) : Prop :=
  ∀ ⦃ι ι' : Type⦄ [Finite ι] [Finite ι'] {κ : ι → Type w} {κ' : ι' → Type w}
    {K : ∀ i, Model (κ i) α} {r : ∀ i, (K i).World} {K' : ∀ j, Model (κ' j) α}
    {r' : ∀ j, (K' j).World} {v : Set α},
    (∀ i, 𝓜 (K i)) → (∀ i, IsRoot (r i)) → (∀ j, 𝓜 (K' j)) → (∀ j, IsRoot (r' j)) →
    (h : ∀ a ∈ v, ∀ i x, K i x a) → (∀ a ∈ v, ∀ j x, K' j x a) →
    𝓜 (rootedSum K r K' r' v fun a ha i ↦ h a ha i (r i))

lemma HasIntuitionisticSubmodelProperty.cone {𝓜 : ModelClass.{w} α}
    (h𝓜 : 𝓜.HasIntuitionisticSubmodelProperty) {κ : Type w} {K : Model κ α} (hK : 𝓜 K)
    (x : K.World) : 𝓜 (K.cone x) := by
  have h := h𝓜 hK (x := x) (X := {x}) (by simpa using K.iRel_refl x)
  rw [intuitionisticSubmodel, submodelWorlds_singleton] at h
  exact h

/-- The good models in which the atoms in `P` persist along `⊏`.

- [Moj22] -/
def good (P : Set α) : ModelClass.{w} α := fun _ K ↦ K.IsGood ∧ K.AscendingOn P

/-- - [Moj22] -/
theorem good_hasIntuitionisticSubmodelProperty :
    (good.{w} P).HasIntuitionisticSubmodelProperty := by
  rintro κ K ⟨_, hK⟩ x X hX
  exact ⟨isGood_intuitionisticSubmodel hX, hK.restrict⟩

/-- - [Moj22] -/
theorem good_hasExtensionProperty : (good.{w} P).HasExtensionProperty := by
  intro ι ι' _ _ κ κ' K r K' r' v hK hr hK' hr' h h'
  have (i : ι) : (K i).IsGood := (hK i).1
  have (j : ι') : (K' j).IsGood := (hK' j).1
  use rootedSum.isGood hr hr'
  apply rootedSum.ascendingOn (fun i ↦ (hK i).2) (fun j ↦ (hK' j).2)
  rintro a ha _ (_ | ⟨i, x⟩ | ⟨j, x⟩)
  · exact ha
  · exact h a ha i x
  · exact h' a ha j x

end ModelClass

end Kripke

/-! ### Logics of classes of models -/

namespace Logic

open Kripke Kripke.Model Kripke.Model.World

universe w

variable {α : Type*} {L : Logic α} {𝓜 : ModelClass.{w} α} {A B : Formula α}

/-- `L` is sound and complete for `𝓜`. -/
def IsCharacterizedBy (L : Logic α) (𝓜 : ModelClass.{w} α) : Prop :=
  ∀ A, L ⊢ A ↔ ∀ ⦃κ⦄ (K : Model κ α), 𝓜 K → K ⊧ A

namespace IsCharacterizedBy

variable (hL : L.IsCharacterizedBy 𝓜)

include hL

lemma mdp (h₁ : L ⊢ A 🡒 B) (h₂ : L ⊢ A) : L ⊢ B :=
  (hL B).mpr fun _ K hK x ↦ (hL _).mp h₁ K hK x x (K.iRel_refl x) <| (hL A).mp h₂ K hK x

lemma nec (h : L ⊢ A) : L ⊢ □A := (hL _).mpr fun _ K hK _ y _ ↦ (hL A).mp h K hK y

lemma box_mono (h : L ⊢ A 🡒 B) : L ⊢ □A 🡒 □B :=
  (hL _).mpr fun _ K hK _ _ _ hA y Ryz ↦ (hL _).mp h K hK y y (K.iRel_refl y) (hA y Ryz)

/-- A logic characterized by a class of models contains intuitionistic logic. -/
theorem int : Entailment.Int L :=
  have h {A} (h : normalOf ∅ ⊢ A) : L ⊢ A := (hL A).mpr fun _ _ _ ↦ normalOf.sound (by simp) h
  { mdp := hL.mdp
    verum := h normalOf.verum
    neg_equiv := h Entailment.neg_equiv
    implyK := h normalOf.implyK
    implyS := h normalOf.implyS
    and₁ := h normalOf.andElimL
    and₂ := h normalOf.andElimR
    and₃ := h normalOf.andIntro
    or₁ := h normalOf.orIntroL
    or₂ := h normalOf.orIntroR
    or₃ := h normalOf.orElim
    efq := h normalOf.efq }

end IsCharacterizedBy

end Logic

end FFL.IntuitionisticProvabilityLogic

end
