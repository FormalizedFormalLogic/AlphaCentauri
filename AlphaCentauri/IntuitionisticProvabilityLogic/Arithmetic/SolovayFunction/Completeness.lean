module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.DepthReflection
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Kripke
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Kripke.Consistency
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.SolovayFunction
public import AlphaCentauri.IntuitionisticProvabilityLogic.TNNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGLC.Completeness

/-!
# Arithmetical completeness of `𝐢𝐆𝐋𝐂` for `TNNIL□` formulas

A perfect Kripke model on a finite rooted tree is simulated, for finitely many `TNNIL□` formulas, by
a Kripke model of `𝗛𝗔` under a `𝚺ᴬ₁`-realization. Hence every `TNNIL□` formula that `𝐢𝐆𝐋𝐂` does not
prove has a `𝚺ᴬ₁`-realization under which `𝗛𝗔` does not prove it.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.HeytingArithmetic Kripke Kripke.Model
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

namespace SolovayFunction

universe u

section

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree] [DecidableEq α] {Γ : FormulaFinset α}
  {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x y : K.World}

@[simp, grind =]
lemma walk_natCast (n : ℕ) : walk K Γ (n : V) = walk K Γ n := by
  have h := DefinedFunction.shigmaOne_absolute_func V (walk_defined (V := ℕ) K Γ)
    (walk_defined (V := V) K Γ) ![n]
  exact (by simpa using h : walk K Γ n = walk K Γ (n : V)).symm

private lemma provable_not_depthDerivableᵢ_of_models {σ π : ArithmeticSentence} (n : ℕ)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V↓[ℒₒᵣ] ⊧* 𝗣𝗔 → V↓[ℒₒᵣ] ⊧ σ →
      ∀ m : ℕ, ¬DepthDerivableᵢ (m : V) {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼πⁱ⌝) :
    insert σ 𝗣𝗔 ⊢ ∼(depthDerivableᵢ.val ⇜ ![↑n, ‘0’, ⌜∼πⁱ⌝]) := by
  have : 𝗣𝗔 ⪯ insert σ 𝗣𝗔 := WeakerThan.ofSubset (Set.subset_insert _ _)
  have : 𝗘𝗤 ℒₒᵣ ⪯ insert σ 𝗣𝗔 := (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔).trans inferInstance
  apply complete (insert σ 𝗣𝗔) _
  intro (V : Type) _ hV
  obtain ⟨hσ, hV⟩ := Semantics.ModelsSet.insert_iff.mp hV
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
  suffices ¬DepthDerivableᵢ (n : V) ∅ ⌜∼πⁱ⌝ by
    simpa [FirstOrder.models_iff, Semiformula.eval_substs, Matrix.comp_vecCons', emptyset_def,
      Matrix.constant_eq_singleton] using this
  intro h'
  exact h V hV hσ (max n 1) <|
    (DepthDerivableᵢ.singleton_quote_verum_iff (by simp)).mpr <| h'.mono (by simp)

lemma not_depthDerivableᵢ_of_iRel [K.IsPerfect] (h₀ : ∀ n : ℕ, walk K Γ n = K.root)
    (hV : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) (hx : V↓[ℒₒᵣ] ⊧ world K Γ x) (hxy : x ≼ y) (hy : K.root ⊏ y) (n : ℕ) :
    ¬DepthDerivableᵢ (n : V) {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ y)ⁱ⌝ := by
  intro h
  have hL : IsLimit Γ V x := (models_limit_iff K Γ).mp (Semantics.And.models_and.mp hx).1
  by_cases h₁ : x ⊏ y
  · exact hL.not_depthDerivableᵢ h₁ n h
  obtain ⟨l, hl⟩ := hL
  obtain ⟨d, hd⟩ := exists_forall_worldRank_le h
  obtain ⟨m, hm, ht⟩ := exists_isTag (l + d + n) 2 y
  have hlm : l ≤ m := le_trans (le_trans le_self_add le_self_add) hm
  have hdm : d ≤ m + 1 := (le_trans (le_trans le_add_self le_self_add) hm).trans le_self_add
  have hnm : (n : V) ≤ m := le_trans le_add_self hm
  have h₂ : worldRank K Γ y (m + 1) ≤ n := hd _ hdm
  by_cases h₃ : worldRank K Γ y (m + 1) < worldRank K Γ x (m + 1)
  · obtain ⟨i, hi⟩ := eq_nat_of_le_nat h₂
    have h₄ : MovesTo Γ m y := .inr ⟨ht, (hl m hlm).symm ▸ hxy, (hl m hlm).symm ▸ h₁,
      (hl m hlm).symm ▸ h₃, h₂.trans hnm, by rwa [hi, walk_natCast, h₀]⟩
    have h₅ := walk_succ_of_movesTo h₄
    rw [hl _ (hlm.trans le_self_add)] at h₅
    exact (h₅ ▸ h₃).false
  · have h₄ : worldRank K Γ x (m + 1) ≤ n := (not_lt.mp h₃).trans h₂
    have h₅ := (depthDerivableᵢ_worldRank (h₄.trans <| hnm.trans le_self_add)).mono h₄
    have h₆ := models_toClassical_of_depthDerivableᵢ hV h₅ (by simp)
    exact Semantics.Bot.models_falsum _ <|
      Semantics.Imp.models_imply.mp h₆ <| models_toClassical_toIntuitionistic.mpr hx

end

section

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree] [K.IsPerfect] [DecidableEq α]
  {Γ : FormulaFinset α} {V : Type*} [ORingStructure V] (hV : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) {x : K.World}
  (hx : V↓[ℒₒᵣ] ⊧ world K Γ x) {A : Formula α}

include hV hx

omit [K.IsPerfect] in
lemma models_interpret_of_forces (hA : A ∈ Γ.subfmls) (hm : A.ImpModalized)
    (h : World.Forces K x A) :
    V↓[ℒₒᵣ] ⊧ (A.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability)ᶜ := by
  have h₁ := models_toClassical_of_provable (provable_world_imp_interpret hA hm h) hV
  exact Semantics.Imp.models_imply.mp h₁ <| models_toClassical_toIntuitionistic.mpr hx

lemma val_of_models_realization {a : α} (h : V↓[ℒₒᵣ] ⊧ ((realization K Γ).val a)ᶜ) : K x a := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hV
  obtain ⟨y, hy, n, rfl⟩ : ∃ y : K.World, K y a ∧ ∃ n : V, walk K Γ n = y := by
    simpa [FirstOrder.models_iff, realizationOf] using h
  obtain ⟨m, hm⟩ := (models_limit_iff K Γ).mp (Semantics.And.models_and.mp hx).1
  have h₁ := walk_iRel_walk (Γ := Γ) (K := K) (le_max_left n m)
  rw [hm _ (le_max_right n m)] at h₁
  exact K.val_persistent h₁ hy

end

section

variable {κ : Type u} {α : Type*} {K₀ : Model κ α} [K₀.IsPerfect] [K₀.IsFiniteTree] [DecidableEq α]
  {Γ : FormulaFinset α}
  (h₁ : ∀ {x : K₀.extendRoot.World} {B : Formula α}, B ∈ Γ.subfmls → B.IsTNNIL →
    ¬World.Forces K₀.extendRoot x (□B) →
      𝗛𝗔 ⊢ (limit K₀.extendRoot Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability
        (B.interpret (realization K₀.extendRoot Γ).toRealization 𝗛𝗔.standardProvability))

include h₁ in
private lemma forces_iff_forces_interpret {M : Kripke.Structure ℒₒᵣ} (e : K₀.IRel ≃r M.Rel)
    {N : K₀.World → Type*} [∀ x, ORingStructure (N x)] (hN : ∀ x, (N x)↓[ℒₒᵣ] ⊧* 𝗣𝗔)
    (hw : ∀ x, (N x)↓[ℒₒᵣ] ⊧ world K₀.extendRoot Γ (some x))
    (hM : ∀ x (σ : ArithmeticSentence), ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ →
      (e x ⊩[M] σⁱ ↔ (N x)↓[ℒₒᵣ] ⊧ σ))
    {A : Formula α} (hA : A ∈ Γ.subfmls) (hT : A.IsTNNILBox) {x : K₀.World} :
    World.Forces K₀ x A ↔ e x ⊩[M]
      A.interpret (realization K₀.extendRoot Γ).toRealization 𝗛𝗔.standardProvability := by
  have h₂ {x : K₀.World} {A : Formula α} (hm : A.ImpModalized) : e x ⊩[M]
      A.interpret (realization K₀.extendRoot Γ).toRealization 𝗛𝗔.standardProvability ↔
      (N x)↓[ℒₒᵣ] ⊧
        (A.interpret (realization K₀.extendRoot Γ).toRealization 𝗛𝗔.standardProvability)ᶜ := by
    obtain ⟨σ, hσ, h⟩ :=
      Formula.exists_sigma1_interpret_eq (T := 𝗛𝗔) (realization K₀.extendRoot Γ) hm
    rw [h, hM x σ hσ, models_toClassical_toIntuitionistic]
  induction A generalizing x with
  | atom a =>
    rw [h₂ (A := .atom a) trivial]
    constructor
    · intro h
      exact models_interpret_of_forces (hN x) (hw x) hA trivial <| extendRoot.forces_some.mpr h
    · exact val_of_models_realization (hN x) (hw x)
  | falsum => exact Iff.rfl
  | and A B ihA ihB =>
    exact and_congr (ihA (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_left) hT.1)
      (ihB (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_right) hT.2)
  | or A B ihA ihB =>
    exact or_congr (ihA (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_left) hT.1)
      (ihB (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_right) hT.2)
  | imp A B ihA ihB =>
    replace ihA {y} := @ihA (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_imp_left)
      hT.1 y
    replace ihB {y} := @ihB (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_imp_right)
      hT.2 y
    apply Iff.trans _ e.surjective.forall.symm
    exact forall_congr' fun y ↦ imp_congr e.map_rel_iff.symm <| imp_congr ihA ihB
  | box B =>
    rw [h₂ (A := □B) trivial]
    constructor
    · intro h
      exact models_interpret_of_forces (hN x) (hw x) hA trivial <| extendRoot.forces_some.mpr h
    · intro h
      by_contra hB
      have h₃ := models_toClassical_of_provable
        (h₁ (x := some x) (FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_box) hT
          (mt extendRoot.forces_some.mp hB)) (hN x)
      exact Semantics.Bot.models_falsum _ <| Semantics.Imp.models_imply.mp
        (Semantics.Imp.models_imply.mp h₃ <| models_toClassical_toIntuitionistic.mpr
          (Semantics.And.models_and.mp (hw x)).1) h

variable (h₂ : ∀ n : ℕ, walk K₀.extendRoot Γ n = K₀.extendRoot.root)

include h₁ h₂ in
/-- Let `K₀` be a perfect model on a finite rooted tree and `Γ` a finite set of `TNNIL□` formulas.
Under some `𝚺ᴬ₁`-realization, a Kripke model of `𝗛𝗔` with the worlds and the order of `K₀` forces
the same formulas of `Γ` as `K₀`, provided that in the model `K₀.extendRoot` the sentence
`limit K₀.extendRoot Γ x` refutes the interpretations of the boxed formulas not forced at `x`, and
that the Solovay function is constant on the standard numbers.

- [AM18] -/
theorem exists_models_forall_forces_iff_forces_interpret (hΓ : ∀ A ∈ Γ, A.IsTNNILBox) :
    ∃ (f : Sigma1Realization α) (K₁ : Kripke.Structure.{u, u} ℒₒᵣ) (e : K₀.IRel ≃r K₁.Rel),
      K₁ ⊧* 𝗛𝗔 ∧ ∀ A ∈ Γ, ∀ x : K₀.World,
        World.Forces K₀ x A ↔ e x ⊩[K₁] A.interpret f.toRealization 𝗛𝗔.standardProvability := by
  let _ : PartialOrder K₀.extendRoot.World :=
    { le := K₀.extendRoot.IRel
      le_refl := K₀.extendRoot.iRel_refl
      le_trans := fun _ _ _ ↦ K₀.extendRoot.iRel_trans
      le_antisymm := Std.Antisymm.antisymm (r := K₀.extendRoot.IRel) }
  let _ : OrderBot K₀.extendRoot.World :=
    { bot := none
      bot_le := extendRoot.none_iRel }
  let _ : PredOrder K₀.extendRoot.World :=
    .ofFiniteTree (IsFiniteTree.iRel_total (K := K₀.extendRoot))
  let θ : K₀.extendRoot.World → ArithmeticSentence
    | none => limit K₀.extendRoot Γ none
    | some x => world K₀.extendRoot Γ (some x)
  have hθ : ∀ x y, x ⋖ y → ∀ n : ℕ,
      insert (θ x) 𝗣𝗔 ⊢ ∼(depthDerivableᵢ.val ⇜ ![↑n, ‘0’, ⌜∼(θ y)ⁱ⌝]) := by
    rintro x (_ | y) hxy n
    · exact (hxy.lt.not_ge <| extendRoot.none_iRel x).elim
    apply provable_not_depthDerivableᵢ_of_models
    intro V _ _ hV hx
    rcases x with _ | x
    · intro m
      exact ((models_limit_iff _ _).mp hx).not_depthDerivableᵢ extendRoot.none_mRel_some m
    · exact not_depthDerivableᵢ_of_iRel h₂ hV hx hxy.le (by simp)
  have h₃ : ℕ↓[ℒₒᵣ] ⊧ θ ⊥ :=
    (models_limit_iff _ _).mpr ⟨0, fun n _ ↦ (h₂ n).trans extendRoot.root_eq⟩
  have : ℕ↓[ℒₒᵣ] ⊧* insert (θ ⊥) 𝗣𝗔 :=
    Semantics.ModelsSet.insert_iff.mpr ⟨h₃, inferInstance⟩
  obtain ⟨N, _, e, _, -, hN, hM⟩ := exists_models_of_provable_not_depthDerivableᵢ hθ ℕ
  let K₁ := (Kripke.Structure.ofDirectedSystem e).restrict (some K₀.root)
  let e₁ : K₀.IRel ≃r K₁.Rel :=
    { toFun x := ⟨some x, root_iRel (K := K₀) x⟩
      invFun
        | ⟨some x, _⟩ => x
      left_inv _ := rfl
      right_inv
        | ⟨some _, _⟩ => rfl
      map_rel_iff' := Iff.rfl }
  have hN' (x : K₀.World) : (N (some x))↓[ℒₒᵣ] ⊧ world K₀.extendRoot Γ (some x) ∧
      (N (some x))↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
    Semantics.ModelsSet.insert_iff.mp <| hN (some x)
  use realization K₀.extendRoot Γ, K₁, e₁, Kripke.Structure.models_restrict hM _
  intro A hA x
  apply forces_iff_forces_interpret h₁ e₁ (N := fun x ↦ N (some x)) (fun x ↦ (hN' x).2)
    (fun x ↦ (hN' x).1) _ (FormulaFinset.subset_subfmls hA) (hΓ A hA)
  intro x σ hσ
  exact Kripke.Structure.forces_restrict_iff.trans <|
    forces_ofDirectedSystem_sigma1_iff hM (hN' x).2 hσ

end

end SolovayFunction

open SolovayFunction

/-- A `TNNIL□` formula that `𝐢𝐆𝐋𝐂` does not prove has a `𝚺ᴬ₁`-realization under which `𝗛𝗔` does not
prove it, provided that the two facts on the Solovay function assumed in
`exists_models_forall_forces_iff_forces_interpret` hold for the models on finite rooted trees.

- [AM18] -/
theorem Logic.iGLC.exists_sigma1Realization_unprovable_interpret {α : Type*} [DecidableEq α]
    (h₁ : ∀ {n : ℕ} (K₀ : Model (Fin n) α) [K₀.IsPerfect] [K₀.IsNeat] [K₀.IsFiniteTree]
      {Γ : FormulaFinset α}, (∀ A ∈ Γ, A.IsTNNILBox) → ∀ {x : K₀.extendRoot.World} {B : Formula α},
        B ∈ Γ.subfmls → B.IsTNNIL → ¬World.Forces K₀.extendRoot x (□B) →
          𝗛𝗔 ⊢ (limit K₀.extendRoot Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability
            (B.interpret (realization K₀.extendRoot Γ).toRealization 𝗛𝗔.standardProvability))
    (h₂ : ∀ {n : ℕ} (K₀ : Model (Fin n) α) [K₀.IsPerfect] [K₀.IsNeat] [K₀.IsFiniteTree]
      {Γ : FormulaFinset α}, (∀ A ∈ Γ, A.IsTNNILBox) →
        ∀ m : ℕ, walk K₀.extendRoot Γ m = K₀.extendRoot.root)
    {A : Formula α} (hA : A.IsTNNILBox) (h : 𝐢𝐆𝐋𝐂 ⊬ A) :
    ∃ f : Sigma1Realization α, 𝗛𝗔 ⊬ A.interpret f.toRealization 𝗛𝗔.standardProvability := by
  obtain ⟨n, K₀, _, _, _, hK₀⟩ := exists_fin_root_not_forces h
  have hΓ : ∀ B ∈ ({A} : FormulaFinset α), B.IsTNNILBox := by simpa using hA
  obtain ⟨f, K₁, e, hK₁, hf⟩ :=
    exists_models_forall_forces_iff_forces_interpret (h₁ K₀ hΓ) (h₂ K₀ hΓ) hΓ
  use f
  by_contra h'
  exact hK₀ <| (hf A (by simp) _).mpr <| K₁.sound_theory h' hK₁ _

end FFL.IntuitionisticProvabilityLogic

end
