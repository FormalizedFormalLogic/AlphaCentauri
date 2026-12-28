module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.Kripke.Basic
public import AlphaCentauri.Propositional.Kripke.Leaves
public import Foundation.FirstOrder.Arithmetic.R0.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Kripke models of `𝗛𝗔` with models of `𝗣𝗔` at the leaves

Given a preorder `R` on `P` and a model `M x` of `𝗣𝗔` for each `x : P`, the Kripke structure
`Kripke.Structure.ofLeaves R M` on `P` with leaves added has `M x` at the leaf of `x` and the
standard numbers at `x`, and it is a model of `𝗛𝗔`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic ORingStructure
open Propositional.Kripke (WithLeaves)
open Propositional.Kripke.WithLeaves
open scoped FFL.FirstOrder.KripkeStructure

section

variable {P : Type*} [Nonempty P] (R : P → P → Prop) [Std.Refl R] [IsTrans P R] (M : P → Type*)
  [∀ x, ORingStructure (M x)] [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗥₀]

/-- The Kripke structure on `P` with leaves added. At the leaf of `x` the formulas are read in
`M x`; the domain of `world x` consists of the tuples of numerals. A relation holds at a world if it
holds in `M y` for every leaf `leaf y` accessible from the world. -/
abbrev Kripke.Structure.ofLeaves : Kripke.Structure ℒₒᵣ where
  World := WithLeaves P
  Rel' := WithLeaves.Rel R
  rel_refl := Std.Refl.refl
  rel_trans := IsTrans.trans _ _ _
  Carrier := ∀ x, M x
  Domain
    | .world _ => Set.range fun (n : ℕ) (x : P) ↦ (numeral n : M x)
    | .leaf _ => Set.univ
  domain_nonempty
    | .world _ => ⟨_, 0, rfl⟩
    | .leaf _ => ⟨fun _ ↦ 0, trivial⟩
  domain_monotone {x y} h := by
    cases x <;> cases y
    case world.world => exact subset_rfl
    case world.leaf => exact Set.subset_univ _
    case leaf.world => exact (not_rel_leaf_world h).elim
    case leaf.leaf => exact subset_rfl
  str z :=
    { func := fun _ f v x ↦ (inferInstance : Tarski.Structure ℒₒᵣ (M x)).func f fun i ↦ v i x
      rel := fun _ r v ↦ ∀ y, WithLeaves.Rel R z (WithLeaves.leaf y) →
        (inferInstance : Tarski.Structure ℒₒᵣ (M y)).rel r fun i ↦ v i y }
  func_mem z k f v hv := by
    cases z with
    | leaf => trivial
    | world =>
      choose n hn using hv
      let t : ArithmeticSemiterm Empty k := .func f fun i ↦ #i
      use t.val n Empty.elim
      funext y
      have e : (fun i ↦ v i y) = numeral ∘ n := funext fun i ↦ (congrFun (hn i) y).symm
      have h := val_numeral (M := M y) n Empty.elim t
      rw [Subsingleton.elim (numeral ∘ Empty.elim : Empty → M y) Empty.elim] at h
      simpa [t, Semiterm.val_func, e, Function.comp_def] using h.symm
  func_eq _ _ _ _ _ := rfl
  rel_monotone h _ _ _ hR y hy := hR y (IsTrans.trans _ _ _ h hy)

namespace Kripke.Structure.ofLeaves

variable {R M} {ξ : Type*} {n : ℕ} {x : P}

@[simp]
lemma val_apply (z : (ofLeaves R M).World) (bv : Fin n → (ofLeaves R M).Carrier)
    (fv : ξ → (ofLeaves R M).Carrier) (t : ArithmeticSemiterm ξ n) (x : P) :
    (ofLeaves R M).val z bv fv t x = t.val (M := M x) (fun i ↦ bv i x) (fun i ↦ fv i x) := by
  induction t with
  | bvar => rfl
  | fvar => rfl
  | func f v ih => exact congrArg _ (funext ih)

@[simp, grind =]
lemma forces_leaf_iff {φ : Semiformulaᵢ ℒₒᵣ ξ n} {bv : Fin n → (ofLeaves R M).Carrier}
    {fv : ξ → (ofLeaves R M).Carrier} :
    WithLeaves.leaf x ⊩[ofLeaves R M][bv|fv] φ ↔
      φᶜ.Eval (M := M x) (fun i ↦ bv i x) (fun i ↦ fv i x) := by
  have : ∀ y, Nonempty (M y) := fun _ ↦ ⟨0⟩
  have hle : ∀ z, (ofLeaves R M).Rel (WithLeaves.leaf x) z ↔ z = WithLeaves.leaf x := by
    rintro (y | y)
    · exact iff_of_false (not_rel_leaf_world (R := R) (x := x) (y := y)) (by simp)
    · exact (rel_leaf_leaf (R := R)).trans <| by simp [eq_comm]
  have hcons := fun {m} ↦ Matrix.comp_vecCons' (n := m) fun c : (ofLeaves R M).Carrier ↦ c x
  induction φ using Semiformulaᵢ.rec' with
  | hRel r t =>
    rw [Forces.rel, Semiformulaᵢ.toClassical_rel, Semiformula.eval_rel]
    have e : (fun i ↦ (ofLeaves R M).val (WithLeaves.leaf x) bv fv (t i) x) =
        Semiterm.val (M := M x) (fun i ↦ bv i x) (fun i ↦ fv i x) ∘ t :=
      funext fun i ↦ val_apply _ _ _ _ _
    rw [← e]
    constructor
    · intro h
      exact h x rfl
    · intro h y hy
      obtain rfl : x = y := hy
      exact h
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp [hle, ihφ, ihψ]
  | hAll φ ih =>
    rw [Forces.all, Semiformulaᵢ.toClassical_all, Semiformula.eval_all]
    constructor
    · intro h a
      obtain ⟨c, rfl⟩ := Function.surjective_eval (β := M) x a
      simpa [ih, hcons] using h (WithLeaves.leaf x) ((hle _).mpr rfl) c trivial
    · intro h z hz c _
      obtain rfl := (hle z).mp hz
      simpa [ih, hcons] using h (c x)
  | hExs φ ih =>
    rw [Forces.ex, Semiformulaᵢ.toClassical_exs, Semiformula.eval_ex]
    constructor
    · rintro ⟨c, _, h⟩
      exact ⟨c x, by simpa [ih, hcons] using h⟩
    · rintro ⟨a, h⟩
      obtain ⟨c, rfl⟩ := Function.surjective_eval (β := M) x a
      exact ⟨c, trivial, by simpa [ih, hcons] using h⟩

lemma forces_not_not_iff_forall_leaf {φ : Semiformulaᵢ ℒₒᵣ ξ n}
    {bv : Fin n → (ofLeaves R M).Carrier} {fv : ξ → (ofLeaves R M).Carrier}
    {z : (ofLeaves R M).World} :
    z ⊩[ofLeaves R M][bv|fv] (∼∼φ) ↔ ∀ x, WithLeaves.Rel R z (WithLeaves.leaf x) →
      WithLeaves.leaf x ⊩[ofLeaves R M][bv|fv] φ := by
  have hle : ∀ x w, (ofLeaves R M).Rel (WithLeaves.leaf x) w → w = WithLeaves.leaf x := by
    rintro x (y | y) h
    · exact (not_rel_leaf_world (R := R) (x := x) (y := y) h).elim
    · rw [(rel_leaf_leaf (R := R)).mp h]
  rw [Forces.not]
  constructor
  · intro h x hx
    by_contra hφ
    apply h _ hx
    apply Forces.not.mpr
    intro w hw
    rwa [hle x w hw]
  · intro h w hw hφ
    obtain ⟨x, hx⟩ : ∃ x, WithLeaves.Rel R w (WithLeaves.leaf x) := by
      cases w with
      | world x => exact ⟨x, Std.Refl.refl x⟩
      | leaf x => exact ⟨x, rfl⟩
    exact Forces.not.mp hφ _ hx <| h x <| IsTrans.trans _ _ _ hw hx

@[simp]
lemma val_numeral_assignment (z : (ofLeaves R M).World) (b : Fin n → ℕ) (f : ξ → ℕ)
    (t : ArithmeticSemiterm ξ n) :
    (ofLeaves R M).val z (fun i _ ↦ numeral (b i)) (fun j _ ↦ numeral (f j)) t =
      fun _ ↦ numeral (t.val b f) :=
  funext fun y ↦ (val_apply _ _ _ _ _).trans (val_numeral (M := M y) b f t)

omit [Nonempty P] [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗥₀] in
private lemma cons_numeral {m} (a : ℕ) (b : Fin m → ℕ) :
    ((fun _ ↦ numeral a) :> fun i _ ↦ numeral (b i) : Fin (m + 1) → ∀ x, M x) =
      fun i _ ↦ numeral ((a :> b) i) :=
  (Matrix.comp_vecCons' (fun (k : ℕ) (x : P) ↦ (numeral k : M x)) a b).symm

lemma forces_world_iff_of_isCoherent {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.IsCoherent)
    {b : Fin n → ℕ} {f : ξ → ℕ} :
    WithLeaves.world x ⊩[ofLeaves R M][fun i _ ↦ numeral (b i)|fun j _ ↦ numeral (f j)] φ ↔
      φᶜ.Eval (M := ℕ) b f := by
  induction hφ with
  | falsum => simp
  | verum => exact iff_of_true Forces.verum (by simp)
  | rel r t =>
    have h : ∀ y, (inferInstance : Tarski.Structure ℒₒᵣ (M y)).rel r
        (fun i ↦ numeral ((t i).val b f)) ↔
        (inferInstance : Tarski.Structure ℒₒᵣ ℕ).rel r fun i ↦ (t i).val b f := by
      intro y
      simpa [Semiformula.eval_rel, Function.comp_def] using
        R0.models_iff_of_Sigma0 (M := M y) (σ := .rel r fun i ↦ #i) (by simp)
          (bv := fun i ↦ (t i).val b f)
    simp only [Forces.rel, val_numeral_assignment, Semiformulaᵢ.toClassical_rel,
      Semiformula.eval_rel, Function.comp_def]
    constructor
    · intro hR
      exact (h x).mp (hR x (Std.Refl.refl x))
    · intro hR y _
      exact (h y).mpr hR
  | and _ _ ihφ ihψ => simp [ihφ, ihψ]
  | or _ _ ihφ ihψ => simp [ihφ, ihψ]
  | exs _ ih =>
    rw [Forces.ex, Semiformulaᵢ.toClassical_exs, Semiformula.eval_ex]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, h⟩
      rw [cons_numeral] at h
      exact ⟨a, ih.mp h⟩
    · rintro ⟨a, h⟩
      use fun _ ↦ numeral a, ⟨a, rfl⟩
      rw [cons_numeral]
      exact ih.mpr h

lemma forces_world_iff_of_isCoherentImplication {φ : Semiformulaᵢ ℒₒᵣ ξ n}
    (hφ : φ.IsCoherentImplication) {b : Fin n → ℕ} {f : ξ → ℕ} :
    WithLeaves.world x ⊩[ofLeaves R M][fun i _ ↦ numeral (b i)|fun j _ ↦ numeral (f j)] φ ↔
      φᶜ.Eval (M := ℕ) b f ∧ ∀ y, R x y →
        WithLeaves.leaf y ⊩[ofLeaves R M][fun i _ ↦ numeral (b i)|fun j _ ↦ numeral (f j)] φ := by
  constructor
  · intro h
    constructor
    · induction hφ with
      | of_isCoherent hφ => exact (forces_world_iff_of_isCoherent hφ).mp h
      | and _ _ ihφ ihψ =>
        rw [Semiformulaᵢ.toClassical_and, LogicalConnective.HomClass.map_and]
        exact ⟨ihφ h.1, ihψ h.2⟩
      | imply hφ _ ih =>
        apply Semiformula.eval_toClassical_imp.mpr
        intro h'
        exact ih <| h _ ((ofLeaves R M).rel_refl _) <| (forces_world_iff_of_isCoherent hφ).mpr h'
      | all _ ih =>
        rw [Semiformulaᵢ.toClassical_all, Semiformula.eval_all]
        intro a
        apply ih
        rw [← cons_numeral]
        exact h _ ((ofLeaves R M).rel_refl _) _ ⟨a, rfl⟩
    · intro y hy
      exact Forces.monotone (K := ofLeaves R M) (x := WithLeaves.world x)
        (fun i ↦ ⟨_, rfl⟩) (fun j ↦ ⟨_, rfl⟩) h hy
  rintro ⟨hℕ, hleaf⟩
  induction hφ generalizing x with
  | of_isCoherent h => exact (forces_world_iff_of_isCoherent h).mpr hℕ
  | and _ _ ihφ ihψ =>
    rw [Semiformulaᵢ.toClassical_and, LogicalConnective.HomClass.map_and] at hℕ
    exact ⟨ihφ hℕ.1 fun y hy ↦ (hleaf y hy).1, ihψ hℕ.2 fun y hy ↦ (hleaf y hy).2⟩
  | imply hφ _ ih =>
    intro z hz h
    cases z with
    | leaf y => exact hleaf y hz _ ((ofLeaves R M).rel_refl _) h
    | world x' =>
      apply ih (Semiformula.eval_toClassical_imp.mp hℕ <|
        (forces_world_iff_of_isCoherent hφ).mp h)
      intro y hy
      exact hleaf y (IsTrans.trans _ _ _ hz hy) _ ((ofLeaves R M).rel_refl _) <|
        Forces.monotone (K := ofLeaves R M) (x := WithLeaves.world x')
          (fun i ↦ ⟨_, rfl⟩) (fun j ↦ ⟨_, rfl⟩) h hy
  | all _ ih =>
    rw [Semiformulaᵢ.toClassical_all, Semiformula.eval_all] at hℕ
    intro z hz c hc
    cases z with
    | leaf y => exact hleaf y hz _ ((ofLeaves R M).rel_refl _) c hc
    | world x' =>
      obtain ⟨a, rfl⟩ := hc
      rw [cons_numeral]
      apply ih (hℕ a)
      intro y hy
      rw [← cons_numeral]
      exact hleaf y (IsTrans.trans _ _ _ hz hy) _ ((ofLeaves R M).rel_refl _) _ trivial

private lemma forces_leaf_succIndᵢ [(M x)↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True]
    (φ : Semiformulaᵢ ℒₒᵣ ℕ 1) (fv : ℕ → (ofLeaves R M).Carrier) :
    WithLeaves.leaf x ⊩[ofLeaves R M][![]|fv] (succIndᵢ φ) := by
  apply forces_leaf_iff.mpr
  have h := InductionScheme.succ_induction (V := M x) (C := fun _ ↦ True)
    (P := fun a ↦ φᶜ.Eval ![a] fun i ↦ fv i x) ⟨_, φᶜ, trivial, fun _ ↦ Iff.rfl⟩
  simpa [succIndᵢ_eq, Matrix.empty_eq, Semiformula.eval_substs, Matrix.constant_eq_singleton]
    using fun h0 hs ↦ h h0 hs

end Kripke.Structure.ofLeaves

end

namespace Arithmetic

open Kripke.Structure Kripke.Structure.ofLeaves

variable {P : Type*} [Nonempty P] {R : P → P → Prop} [Std.Refl R] [IsTrans P R] {M : P → Type*}
  [∀ x, ORingStructure (M x)]

lemma IntuitionisticPeanoMinus.models_ofLeaves [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    Kripke.Structure.ofLeaves R M ⊧* 𝗶𝗣𝗔⁻ := by
  have : ∀ y, Nonempty (M y) := fun _ ↦ ⟨0⟩
  have hleaf : ∀ σ ∈ 𝗶𝗣𝗔⁻, ∀ y : P,
      WithLeaves.leaf y ⊩[Kripke.Structure.ofLeaves R M] σ := by
    intro σ hσ y
    apply forces_leaf_iff.mpr
    have h := Theoryᵢ.models_toClassical_iff.mp
      (PeanoMinus.models_iff_toClassical (M := M y).mp inferInstance) σ hσ
    simpa [Matrix.empty_eq, Empty.eq_elim] using h
  constructor
  intro σ hσ z
  cases z with
  | leaf y => exact hleaf σ hσ y
  | world x =>
    have e : (![] : Fin 0 → ∀ y, M y) = fun i _ ↦ numeral (![] i) := funext fun i ↦ i.elim0
    have e' : (Empty.elim : Empty → ∀ y, M y) = fun j _ ↦ numeral (Empty.elim j : ℕ) :=
      funext fun j ↦ j.elim
    have hℕ := Theoryᵢ.models_toClassical_iff.mp
      (PeanoMinus.models_iff_toClassical (M := ℕ).mp inferInstance) σ hσ
    change WithLeaves.world x ⊩[Kripke.Structure.ofLeaves R M] σ
    rw [show (![] : Fin 0 → (Kripke.Structure.ofLeaves R M).Carrier) = _ from e,
      show (Empty.elim : Empty → (Kripke.Structure.ofLeaves R M).Carrier) = _ from e']
    apply (forces_world_iff_of_isCoherentImplication
      (IntuitionisticPeanoMinus.isCoherentImplication σ hσ)).mpr
    constructor
    · simpa [Matrix.empty_eq, Empty.eq_elim] using hℕ
    · intro y _
      rw [← e, ← e']
      exact hleaf σ hσ y

namespace HeytingArithmetic

/-- The Kripke structure with models of `𝗣𝗔` at the leaves and the standard numbers elsewhere is a
model of `𝗛𝗔`.

- [Tro73] -/
theorem models_ofLeaves [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    Kripke.Structure.ofLeaves R M ⊧* 𝗛𝗔 := by
  have : ∀ y, (M y)↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True := fun y ↦
    (inferInstance : (M y)↓[ℒₒᵣ] ⊧* 𝗣𝗔).of_subset Set.subset_union_right
  constructor
  rintro σ (hσ | ⟨φ, -, rfl⟩)
  · exact (IntuitionisticPeanoMinus.models_ofLeaves (R := R) (M := M)).models_set hσ
  apply Kripke.Structure.models_univCl
  intro x fv hfv
  rw [succIndᵢ_eq]
  intro y hy h z hz a ha
  have hfvy : ∀ i, fv i ∈ (Kripke.Structure.ofLeaves R M).Domain y :=
    fun i ↦ (Kripke.Structure.ofLeaves R M).domain_monotone hy (hfv i)
  have hfvz : ∀ i, fv i ∈ (Kripke.Structure.ofLeaves R M).Domain z :=
    fun i ↦ (Kripke.Structure.ofLeaves R M).domain_monotone hz (hfvy i)
  have hz' := Forces.monotone (fun i ↦ i.elim0) hfvy h hz
  cases z with
  | leaf z =>
    have h' := forces_leaf_succIndᵢ (M := M) (x := z) φ fv
    rw [succIndᵢ_eq] at h'
    exact h' _ ((Kripke.Structure.ofLeaves R M).rel_refl _) hz' _
      ((Kripke.Structure.ofLeaves R M).rel_refl _) a ha
  | world z =>
    obtain ⟨n, rfl⟩ := ha
    choose f hf using hfvz
    obtain rfl : fv = fun j _ ↦ numeral (f j) := funext fun j ↦ (hf j).symm
    have e : (![] : Fin 0 → (Kripke.Structure.ofLeaves R M).Carrier) =
        fun i _ ↦ numeral (![] i) := funext fun i ↦ i.elim0
    have hmem : ∀ m : ℕ,
        (fun _ ↦ numeral m) ∈ (Kripke.Structure.ofLeaves R M).Domain (WithLeaves.world z) :=
      fun m ↦ ⟨m, rfl⟩
    induction n with
    | zero =>
      have h0 := (Forces.subst₁ (stable_of_mem (fun i ↦ i.elim0) (fun j ↦ hmem (f j)) _)).mp hz'.1
      rw [e, val_numeral_assignment] at h0
      simpa [Matrix.empty_eq] using h0
    | succ n ih =>
      have hs := hz'.2 _ ((Kripke.Structure.ofLeaves R M).rel_refl _) _ (hmem n) _
        ((Kripke.Structure.ofLeaves R M).rel_refl _) ih
      have hn : (![fun _ ↦ numeral n] : Fin 1 → (Kripke.Structure.ofLeaves R M).Carrier) =
          fun i _ ↦ numeral (![n] i) := by
        funext i
        simp
      have hn' : ∀ i, (![fun _ ↦ numeral n] : Fin 1 → (Kripke.Structure.ofLeaves R M).Carrier) i ∈
          (Kripke.Structure.ofLeaves R M).Domain (WithLeaves.world z) := by
        simp
      have h1 := (Forces.subst₁ (stable_of_mem hn' (fun j ↦ hmem (f j)) _)).mp hs
      rw [hn, val_numeral_assignment] at h1
      simpa [Matrix.empty_eq] using h1

end HeytingArithmetic

end Arithmetic

end FFL.FirstOrder
