module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Kripke.Definable
public import AlphaCentauri.FirstOrder.Kripke.DirectedSystem
public import AlphaCentauri.ToMathlib.Order.SuccPred.Tree
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.PeanoMinus

/-!
# Kripke models of `𝗛𝗔` on finite trees of definable models of `𝗣𝗔`

Models `M x` of `𝗣𝗔` on a finite tree, each definable in its immediate predecessor, are the
structures of the worlds of a Kripke model of `𝗛𝗔`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

/-! ## Systems of definable models of `𝗣𝗔` -/

section

variable {P : Type*} [PartialOrder P] {M : P → Type*} [∀ x, ORingStructure (M x)]
  [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔] {ι : ∀ x y, x ≤ y → M y → M x} [InverseSystem (ι · · ·)]
  (hι : ∀ x y h, DefinableNaming ℒₒᵣ ℒₒᵣ (ι x y h))

private lemma definable_comp_embedding {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z) :
    ∃ Q : (Fin 2 → M x) → Prop, (ℒₒᵣ).Definable Q ∧
      ∀ c a, Q ![c, ι x y hxy a] ↔ c = ι x z (hxy.trans hyz) ((hι y z hyz).embedding a) := by
  obtain ⟨Q, hQ, hQ'⟩ := (hι x y hxy).exists_definable_graph (hι y z hyz).definable_embedding
  use Q, hQ
  intro c a
  have h := hQ' c ![a]
  have h₁ := InverseSystem.map_map (f := (ι · · ·)) hxy hyz ((hι y z hyz).embedding a)
  simpa [← h₁] using h

/-- The definable embeddings between the models of an inverse system of definable structures form a
directed system. -/
lemma directedSystem_embedding :
    DirectedSystem M fun x y h ↦ (hι x y h).embedding.toHom where
  map_self x a := by
    have h : ι x x le_rfl = id := funext fun b ↦ InverseSystem.map_self (f := (ι · · ·)) b
    apply ((hι x x le_rfl).eq_embedding (e := ⟨id, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩) _ a).symm
    rw [h]
    exact .projection (0 : Fin 1)
  map_map z y x hxy hyz a := by
    apply (hι x z (hxy.trans hyz)).eq_embedding (e := ⟨fun a ↦ (hι y z hyz).embedding
      ((hι x y hxy).embedding a), fun f v ↦ by
        rw [Tarski.Structure.HomClass.map_func, Tarski.Structure.HomClass.map_func]
        rfl,
      fun R v h ↦ Tarski.Structure.HomClass.map_rel (hι y z hyz).embedding R _ <|
        Tarski.Structure.HomClass.map_rel (hι x y hxy).embedding R v h⟩)
    obtain ⟨Q, hQ, hQ'⟩ := definable_comp_embedding hι hxy hyz
    apply (hQ.substitution
      (f := ![fun v ↦ v 0, fun v ↦ (ι x y hxy ∘ (hι x y hxy).embedding) (v 1)]) <|
        Fin.forall_fin_two.mpr ⟨.projection (0 : Fin 2), Language.DefinableFunction₁.comp
          (hF := (hι x y hxy).definable_embedding) (.projection (1 : Fin 2))⟩).of_iff
    intro v
    apply (hQ' _ _).symm.trans
    exact iff_of_eq <| congrArg Q <| funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

variable [Nonempty P]

/-- The Kripke structure on `P` with the structure `M x` at the world `x` and with the definable
embeddings `M x → M y` for `x ≤ y`, where `M y` is definable in `M x`. -/
noncomputable abbrev _root_.FFL.FirstOrder.Kripke.Structure.ofInverseSystem :
    Kripke.Structure ℒₒᵣ :=
  have := directedSystem_embedding hι
  ofDirectedSystem fun x y h ↦ (hι x y h).embedding.toHom

variable [Finite P]

/-- The worlds after `x` form a Kripke structure definable in `M x`. -/
private noncomputable def definableNaming (x : P) :
    ((ofInverseSystem hι).restrict x).DefinableNaming ℒₒᵣ (M x) :=
  have := directedSystem_embedding hι
  let e := fun x y h ↦ (hι x y h).embedding.toHom
  let ν : P → M x := fun y ↦ ((Countable.exists_injective_nat P).choose y : ℕ)
  have hν : Function.Injective ν :=
    Nat.cast_injective.comp (Countable.exists_injective_nat P).choose_spec
  have hν' {k : ℕ} (i : Fin k) (y : P) : (ℒₒᵣ).Definable fun w : Fin k → M x ↦ w i = ν y := by
    definability
  { world y := ν y.val
    world_injective := hν.comp Subtype.val_injective
    elem y c := ι x y.val y.property (c y.val)
    elem_eq_iff {y a b} ha hb := by
      apply (hι x y.val y.property).injective.eq_iff.trans
      exact (ofDirectedSystem.rel_iff (e := e) (x := y.val) Language.Eq.eq (v := ![a, b])
        (Fin.cases ha <| Fin.cases hb finZeroElim)).symm
    definable_world := by
      apply (Language.Definable.fintype_exs fun y : {y // x ≤ y} ↦ hν' 0 y).of_iff
      exact fun v ↦ exists_congr fun y ↦ eq_comm
    definable_order := by
      use fun a b ↦ ∃ y : {p : {y // x ≤ y} × {y // x ≤ y} // p.1 ≤ p.2},
        a = ν y.val.1 ∧ b = ν y.val.2
      constructor
      · exact Language.Definable.fintype_exs fun y ↦ (hν' 0 _).and (hν' 1 _)
      · intro y z
        constructor
        · rintro ⟨⟨⟨y', z'⟩, h⟩, h₁, h₂⟩
          obtain rfl := Subtype.ext (hν h₁)
          obtain rfl := Subtype.ext (hν h₂)
          exact h
        · exact fun h ↦ ⟨⟨(y, z), h⟩, rfl, rfl⟩
    definable_domain := by
      use fun c b ↦ ∃ y : {y // x ≤ y}, b = ν y ∧ c ∈ Set.range (ι x y y.property)
      constructor
      · exact Language.Definable.fintype_exs fun y ↦
          (hν' 1 _).and <| (hι x y y.property).range.retraction ![0]
      · intro y c
        constructor
        · rintro ⟨y', h₁, a, rfl⟩
          obtain rfl := Subtype.ext (hν h₁)
          obtain ⟨b, hb, rfl⟩ := ofDirectedSystem.exists_mem_domain (e := e) a
          exact ⟨b, hb, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨y, rfl, Set.mem_range_self _⟩
    definable_transition := by
      choose Q hQ hQ' using fun y : {p : {y // x ≤ y} × {y // x ≤ y} // p.1 ≤ p.2} ↦
        definable_comp_embedding hι y.val.1.property y.property
      use fun c a b d ↦ ∃ y, a = ν y.val.1 ∧ b = ν y.val.2 ∧ Q y ![c, d]
      constructor
      · apply Language.Definable.fintype_exs fun y ↦ (hν' 1 _).and <| (hν' 2 _).and _
        intro y
        exact ((hQ y).retraction ![0, 3]).of_iff fun w ↦ iff_of_eq <| congrArg (Q y) <|
          funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      · intro y z hy a ha c
        have h₁ := ha z.val hy
        constructor
        · rintro ⟨⟨⟨y', z'⟩, h⟩, h₂, h₃, h₄⟩
          obtain rfl := Subtype.ext (hν h₂)
          obtain rfl := Subtype.ext (hν h₃)
          exact ((hQ' _ _ _).mp h₄).trans <| congrArg _ h₁.symm
        · intro h
          exact ⟨⟨(y, z), hy⟩, rfl, rfl, (hQ' _ _ _).mpr <| h.trans <| congrArg _ h₁⟩
    definable_func {k} f := by
      choose Q hQ hQ' using fun y : {y // x ≤ y} ↦ (hι x y y.property).func f
      use fun w ↦ ∃ y : {y // x ≤ y}, w 1 = ν y ∧ Q y (w 0 :> (w ·.succ.succ))
      constructor
      · apply Language.Definable.fintype_exs fun y ↦ (hν' 1 _).and _
        intro y
        apply ((hQ y).retraction (0 :> (·.succ.succ))).of_iff
        exact fun w ↦ iff_of_eq <| congrArg (Q y) <| (Matrix.comp_vecCons' w _ _).symm
      · intro y v hv c
        constructor
        · rintro ⟨y', h₁, h₂⟩
          obtain rfl := Subtype.ext (hν h₁)
          exact (hQ' y c fun i ↦ v i y.val).mp h₂
        · intro h
          exact ⟨y, rfl, (hQ' y c fun i ↦ v i y.val).mpr h⟩
    definable_rel {k} R := by
      choose Q hQ hQ' using fun y : {y // x ≤ y} ↦ (hι x y y.property).rel R
      use fun w ↦ ∃ y : {y // x ≤ y}, w 0 = ν y ∧ Q y (w ·.succ)
      constructor
      · exact Language.Definable.fintype_exs fun y ↦ (hν' 0 _).and <| (hQ y).retraction _
      · intro y v hv
        apply Iff.trans _ (ofDirectedSystem.rel_iff (e := e) (x := y.val) R hv).symm
        constructor
        · rintro ⟨y', h₁, h₂⟩
          obtain rfl := Subtype.ext (hν h₁)
          exact (hQ' y fun i ↦ v i y.val).mp h₂
        · intro h
          exact ⟨y, rfl, (hQ' y fun i ↦ v i y.val).mpr h⟩ }

lemma IntuitionisticPeanoMinus.models_ofInverseSystem : ofInverseSystem hι ⊧* 𝗶𝗣𝗔⁻ := by
  have := directedSystem_embedding hι
  constructor
  intro σ hσ
  apply ofDirectedSystem.models_of_isCoherentImplication
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ)
  intro x
  exact Theoryᵢ.models_toClassical_iff.mp (PeanoMinus.models_iff_toClassical.mp inferInstance) σ hσ

/-- Let `P` be a finite partial order and let the models `M x` of `𝗣𝗔` form an inverse system in
which `M y` is definable in `M x` for `x ≤ y`. Then the Kripke structure on `P` with the structures
`M x` and the definable embeddings is a model of `𝗛𝗔`.

- [Tro73] -/
theorem HeytingArithmetic.models_ofInverseSystem : ofInverseSystem hι ⊧* 𝗛𝗔 := by
  have := directedSystem_embedding hι
  apply (models_iff_forces_induction (IntuitionisticPeanoMinus.models_ofInverseSystem hι)).mpr
  intro x φ fv hfv h₀ hs a ha
  have h₁ : ∀ a, ι x x le_rfl a = a := InverseSystem.map_self (f := (ι · · ·)) (i := x)
  let r : ((ofInverseSystem hι).restrict x).World := ⟨x, le_rfl⟩
  apply forces_restrict_iff (y := r).mp
  apply forces_of_forces_zero_of_forces_succ (definableNaming hι x) (x := r)
    restrict_root _ _ _ hfv (forces_restrict_iff.mpr h₀) (forces_restrict_iff.mpr hs) a ha
  · intro m
    obtain ⟨c, hc, h₂⟩ := ofDirectedSystem.exists_mem_domain
      (e := fun x y h ↦ (hι x y h).embedding.toHom) m
    exact ⟨c, hc, (h₁ _).trans h₂⟩
  · exact h₁ _
  · intro b hb
    exact (h₁ _).trans <| congrArg (· + 1) (h₁ _).symm

end

/-! ## Trees of definable models of `𝗣𝗔` -/

section

variable {P : Type*} [PartialOrder P] [PredOrder P] [Finite P] {M : P → Type*}
  [∀ x, ORingStructure (M x)] {ι : ∀ x y, x ⋖ y → M y → M x}
  (hι : ∀ x y h, DefinableNaming ℒₒᵣ ℒₒᵣ (ι x y h))
include hι

lemma definableNaming_ofCovBy (x y : P) (h : x ≤ y) :
    DefinableNaming ℒₒᵣ ℒₒᵣ (InverseSystem.ofCovBy ι x y h) := by
  induction y using WellFoundedLT.induction with | _ y ih
  rcases h.eq_or_lt with rfl | h₁
  · rw [show InverseSystem.ofCovBy ι x x h = id from funext <| InverseSystem.ofCovBy_self ι x]
    exact .refl _ _
  · have h₂ := Order.pred_covBy_of_not_isMin h₁.not_isMin
    have h₃ := Order.le_pred_of_lt h₁
    rw [show InverseSystem.ofCovBy ι x y h = InverseSystem.ofCovBy ι x _ h₃ ∘ ι _ y h₂ from
      funext <| InverseSystem.ofCovBy_of_covBy ι h₃ h₂]
    exact (ih _ h₂.lt h₃).comp (hι _ _ h₂)

/-- Let `P` be a finite tree and `M x` models of `𝗣𝗔` such that `M y` is definable in `M x` for
every immediate successor `y` of `x`. Then the Kripke structure on `P` with the structures `M x` and
the definable embeddings is a model of `𝗛𝗔`.

- [Tro73] -/
theorem HeytingArithmetic.models_ofInverseSystem_ofCovBy [Nonempty P]
    [∀ x, (M x)↓[ℒₒᵣ] ⊧* 𝗣𝗔] : ofInverseSystem (definableNaming_ofCovBy hι) ⊧* 𝗛𝗔 :=
  models_ofInverseSystem _

end

universe u

/-- Let `P` be a finite rooted tree and `T x` extensions of `𝗣𝗔` such that `T x` interprets `T y`
for every immediate successor `y` of `x`. Every model `M` of the theory at the root is, up to
isomorphism, the structure at the root of a Kripke model of `𝗛𝗔` on `P` whose structure at `x` is a
model of `T x`.

- [Tro73] -/
theorem HeytingArithmetic.exists_models_of_interpretable {P : Type*} [PartialOrder P] [OrderBot P]
    [PredOrder P] [Finite P] {T : P → ArithmeticTheory} [∀ x, 𝗣𝗔 ⪯ T x]
    (hT : ∀ x y, x ⋖ y → T x ⊳ T y) (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T ⊥] :
    ∃ (N : P → Type u) (_ : ∀ x, ORingStructure (N x)) (e : ∀ x y, x ≤ y → N x →ₛ[ℒₒᵣ] N y)
      (_ : DirectedSystem N (e · · ·)), Nonempty (M ≃ₛ[ℒₒᵣ] N ⊥) ∧
        (∀ x, (N x)↓[ℒₒᵣ] ⊧* T x) ∧ ofDirectedSystem e ⊧* 𝗛𝗔 := by
  obtain ⟨g, hg, hg', h⟩ := exists_forall_covBy (β := Σ N : Type u, ORingStructure N)
    (C := fun x N ↦ let _ := N.2; N.1↓[ℒₒᵣ] ⊧* T x)
    (R := fun _ _ N N' ↦ let _ := N.2; let _ := N'.2
      ∃ ι : N'.1 → N.1, DefinableNaming ℒₒᵣ ℒₒᵣ ι)
    (b := ⟨M, inferInstance⟩) (by assumption) <| by
      rintro x y hxy ⟨N, _⟩ (hN : N↓[ℒₒᵣ] ⊧* T x)
      obtain ⟨π⟩ := hT x y hxy
      obtain ⟨o, ho⟩ := exists_standardModel_eq (DirectTranslation.Model.struc π.trln N)
      have h₁ := π.model_models_theory hN
      have h₂ := DefinableNaming.model (M := N) π.trln
      rw [ho] at h₁ h₂
      exact ⟨⟨_, o⟩, h₁, _, h₂⟩
  let _ : ∀ x, ORingStructure (g x).1 := fun x ↦ (g x).2
  have : ∀ x, (g x).1↓[ℒₒᵣ] ⊧* 𝗣𝗔 := fun x ↦ models_of_subtheory (hg' x)
  choose ι hι using h
  have h₁ : ∀ N : Σ N : Type u, ORingStructure N, N = ⟨M, inferInstance⟩ →
      let _ := N.2
      Nonempty (M ≃ₛ[ℒₒᵣ] N.1) := by
    rintro _ rfl
    exact ⟨⟨⟨⟨id, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩, Function.injective_id, fun _ _ h ↦ h⟩,
      Function.bijective_id⟩⟩
  exact ⟨fun x ↦ (g x).1, inferInstance, _, directedSystem_embedding (definableNaming_ofCovBy hι),
    h₁ _ hg, hg', models_ofInverseSystem_ofCovBy hι⟩

end FFL.FirstOrder.Arithmetic
