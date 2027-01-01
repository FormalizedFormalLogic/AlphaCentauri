module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Slash
public import AlphaCentauri.FirstOrder.Kripke.Represents
public import AlphaCentauri.FirstOrder.Kripke.Soundness

@[expose] public section
/-!
# Gluing of Kripke models of `𝗛𝗔`

Given Kripke models `K i` with roots `r i`, the Kripke structure `Kripke.Structure.glue K r hr` puts
a new root below the disjoint sum of the `K i`. The domain of the new root consists of the values of
the closed terms, and an atomic sentence is forced there if it is true in `ℕ` and forced at every
`r i`. It is a model of `𝗛𝗔` if all the `K i` are.

The type containing the domains is `ℕ × ∀ i, (K i).Carrier`: an element of the domain of a world of
`K i` is one whose `i`-th component is in the domain of that world of `K i`.

- [Tro73]
-/

namespace FFL.FirstOrder

open Arithmetic
open scoped FFL.FirstOrder.KripkeStructure

namespace Kripke.Structure

variable {ι : Type*} (K : ι → Kripke.Structure ℒₒᵣ) (r : ∀ i, (K i).World)

/-- The element of the gluing named by a closed term. -/
def glueValue (t : ClosedSemiterm ℒₒᵣ 0) : ℕ × ∀ i, (K i).Carrier :=
  (t.val (M := ℕ) ![] Empty.elim, fun i ↦ (K i).val (r i) ![] Empty.elim t)

/-- The order of the gluing: the new root `none` is below every world, and the worlds of the `K i`
are ordered as in `K i`. -/
inductive GlueRel : Option (Σ i, (K i).World) → Option (Σ i, (K i).World) → Prop
  | root (z) : GlueRel none z
  | lift {i} {x y : (K i).World} : x ≼ y → GlueRel (some ⟨i, x⟩) (some ⟨i, y⟩)

lemma GlueRel.refl : ∀ z, GlueRel K z z
  | none => .root _
  | some ⟨i, x⟩ => .lift ((K i).rel_refl x)

lemma GlueRel.trans {a b c : Option (Σ i, (K i).World)} (hab : GlueRel K a b)
    (hbc : GlueRel K b c) : GlueRel K a c := by
  cases hab with
  | root => exact .root _
  | lift h =>
    cases hbc with
    | lift h' => exact .lift ((K _).rel_trans h h')

open Classical in
/-- The gluing of the Kripke structures `K i` at their roots `r i`: a new root below the disjoint
sum of the `K i`. The source asks at the new root only for truth in `ℕ`, and not that the atomic
sentence is forced at every `r i`; for models of `𝗶𝗣𝗔⁻` this is the same, by
`IntuitionisticPeanoMinus.represents_glue_none`.

- [Tro73] -/
noncomputable def glue (hr : ∀ i x, r i ≼ x) : Kripke.Structure ℒₒᵣ where
  World := Option (Σ i, (K i).World)
  Rel' := GlueRel K
  rel_refl := GlueRel.refl K
  rel_trans := GlueRel.trans K
  Carrier := ℕ × ∀ i, (K i).Carrier
  Domain
    | none => Set.range (glueValue K r)
    | some ⟨i, x⟩ => {c | c.2 i ∈ (K i).Domain x}
  domain_nonempty
    | none => ⟨_, ‘0’, rfl⟩
    | some ⟨i, x⟩ => ⟨glueValue K r ‘0’,
        (K i).domain_monotone (hr i x) (val_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) _)⟩
  domain_monotone {a b} h := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · exact subset_rfl
      rintro _ ⟨t, rfl⟩
      exact (K i).domain_monotone (hr i x) (val_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) t)
    | lift h => exact fun _ hc ↦ (K _).domain_monotone h hc
  str
    | none =>
      { func := fun _ f a ↦ ((inferInstance : Tarski.Structure ℒₒᵣ ℕ).func f fun j ↦ (a j).1,
          fun i ↦ ((K i).str (r i)).func f fun j ↦ (a j).2 i)
        rel := fun _ R a ↦ (inferInstance : Tarski.Structure ℒₒᵣ ℕ).rel R (fun j ↦ (a j).1) ∧
          ∀ i, ((K i).str (r i)).rel R fun j ↦ (a j).2 i }
    | some ⟨i, x⟩ =>
      { func := fun _ f a ↦ ((inferInstance : Tarski.Structure ℒₒᵣ ℕ).func f fun j ↦ (a j).1,
          Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (a j).2 k) i
            (((K i).str x).func f fun j ↦ (a j).2 i))
        rel := fun _ R a ↦ ((K i).str x).rel R fun j ↦ (a j).2 i }
  func_mem z k f a ha := by
    rcases z with _ | ⟨i, x⟩
    · choose t ht using ha
      obtain rfl : a = fun j ↦ glueValue K r (t j) := funext fun j ↦ (ht j).symm
      exact ⟨.func f t, rfl⟩
    · change Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (a j).2 k) i
        (((K i).str x).func f fun j ↦ (a j).2 i) i ∈ (K i).Domain x
      rw [Function.update_self]
      exact (K i).func_mem x f ha
  func_eq {a b} h k f c hc := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · rfl
      apply Prod.ext
      · rfl
      funext k
      change Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (c j).2 k) i
        (((K i).str x).func f fun j ↦ (c j).2 i) k = ((K k).str (r k)).func f fun j ↦ (c j).2 k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        apply (K k).func_eq (hr k x) f
        intro j
        obtain ⟨t, ht⟩ := hc j
        rw [← ht]
        exact val_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) t
      · rw [Function.update_of_ne hk]
    | lift h =>
      exact Prod.ext rfl (congrArg (Function.update _ _) ((K _).func_eq h f hc))
  rel_monotone {a b} h k R c hc := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · exact hc
      exact (K i).rel_monotone (hr i x) R (hc.2 i)
    | lift h => exact (K _).rel_monotone h R hc

namespace glue

variable {K r} {hr : ∀ i x, r i ≼ x} {ξ : Type*} {n : ℕ} {i : ι}

@[simp]
lemma val_apply (x : (K i).World) (bv : Fin n → (glue K r hr).Carrier)
    (fv : ξ → (glue K r hr).Carrier) (t : ArithmeticSemiterm ξ n) :
    ((glue K r hr).val (some ⟨i, x⟩) bv fv t).2 i =
      (K i).val x (fun j ↦ (bv j).2 i) (fun j ↦ (fv j).2 i) t := by
  classical
  induction t with
  | bvar => rfl
  | fvar => rfl
  | @func k f v ih =>
    change Function.update
      (fun m ↦ ((K m).str (r m)).func f fun j ↦ ((glue K r hr).val (some ⟨i, x⟩) bv fv (v j)).2 m)
      i (((K i).str x).func f fun j ↦ ((glue K r hr).val (some ⟨i, x⟩) bv fv (v j)).2 i) i = _
    rw [Function.update_self]
    exact congrArg (((K i).str x).func f) (funext ih)

private lemma exists_mem (x : (K i).World) {c : (K i).Carrier} (hc : c ∈ (K i).Domain x) :
    ∃ d ∈ (glue K r hr).Domain (some ⟨i, x⟩), d.2 i = c := by
  classical
  have e : Function.update (glueValue K r ‘0’).2 i c i = c := Function.update_self ..
  use (0, Function.update (glueValue K r ‘0’).2 i c)
  and_intros
  · change Function.update (glueValue K r ‘0’).2 i c i ∈ (K i).Domain x
    rwa [e]
  · exact e

lemma forces_some {x : (K i).World} {bv : Fin n → (glue K r hr).Carrier}
    {fv : ξ → (glue K r hr).Carrier} {φ : Semiformulaᵢ ℒₒᵣ ξ n} :
    (some ⟨i, x⟩ : (glue K r hr).World) ⊩[glue K r hr][bv|fv] φ ↔
      x ⊩[K i][fun j ↦ (bv j).2 i|fun j ↦ (fv j).2 i] φ := by
  have hcons : ∀ {m} (c : (glue K r hr).Carrier) (b : Fin m → (glue K r hr).Carrier),
      (fun j ↦ ((c :> b) j).2 i) = c.2 i :> fun j ↦ (b j).2 i :=
    fun c b ↦ Matrix.comp_vecCons' (fun d : (glue K r hr).Carrier ↦ d.2 i) c b
  have hle : ∀ (x : (K i).World) (P : (glue K r hr).World → Prop),
      (∀ z, (glue K r hr).Rel (some ⟨i, x⟩) z → P z) ↔ ∀ y, x ≼ y → P (some ⟨i, y⟩) := by
    intro x P
    constructor
    · intro h y hy
      exact h _ (.lift hy)
    · intro h z hz
      cases hz with
      | lift hz => exact h _ hz
  induction φ using Semiformulaᵢ.rec' generalizing x with
  | hRel R t =>
    have e : (fun j ↦ ((glue K r hr).val (some ⟨i, x⟩) bv fv (t j)).2 i) =
        fun j ↦ (K i).val x (fun j ↦ (bv j).2 i) (fun j ↦ (fv j).2 i) (t j) :=
      funext fun j ↦ val_apply x bv fv (t j)
    exact iff_of_eq <| congrArg (((K i).str x).rel R) e
  | hFalsum => exact iff_of_false Forces.falsum Forces.falsum
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    exact (hle x _).trans <| forall₂_congr fun y _ ↦ imp_congr ihφ ihψ
  | hAll φ ih =>
    apply (hle x fun z ↦ ∀ d ∈ (glue K r hr).Domain z, z ⊩[glue K r hr][d :> bv|fv] φ).trans
    apply forall₂_congr
    intro y _
    constructor
    · intro h c hc
      obtain ⟨d, hd, rfl⟩ := exists_mem (hr := hr) y hc
      rw [← hcons]
      exact ih.mp (h d hd)
    · intro h d hd
      apply ih.mpr
      rw [hcons]
      exact h _ hd
  | hExs φ ih =>
    constructor
    · rintro ⟨d, hd, h⟩
      use d.2 i, hd
      rw [← hcons]
      exact ih.mp h
    · rintro ⟨c, hc, h⟩
      obtain ⟨d, hd, rfl⟩ := exists_mem (hr := hr) x hc
      use d, hd
      apply ih.mpr
      rwa [hcons]

/-- A world of `K i` forces a sentence in the gluing if and only if it forces it in `K i`. -/
@[simp, grind =]
lemma forces_some_iff {x : (K i).World} {σ : Sentenceᵢ ℒₒᵣ} :
    (some ⟨i, x⟩ : (glue K r hr).World) ⊩[glue K r hr] σ ↔ x ⊩[K i] σ := by
  apply forces_some.trans
  apply iff_of_eq
  congr 1
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

lemma val_root (u : Fin n → ClosedSemiterm ℒₒᵣ 0) (s : ξ → ClosedSemiterm ℒₒᵣ 0)
    (t : ArithmeticSemiterm ξ n) :
    (glue K r hr).val none (glueValue K r ∘ u) (glueValue K r ∘ s) t =
      glueValue K r (Rew.bind u s t) := by
  induction t with
  | bvar j => rfl
  | fvar j => rfl
  | func f v ih =>
    rw [Rew.func]
    exact (congrArg (((glue K r hr).str none).func f) (funext ih)).trans rfl

lemma val_root_closed (t : ClosedSemiterm ℒₒᵣ 0) :
    (glue K r hr).val none ![] Empty.elim t = glueValue K r t := by
  induction t with
  | bvar j => exact j.elim0
  | fvar j => exact j.elim
  | func f v ih => exact congrArg (((glue K r hr).str none).func f) (funext ih)

end glue

end Kripke.Structure

namespace Arithmetic

open Kripke.Structure Kripke.Structure.glue

private lemma iPeanoMinus_provable_subst_imply {ξ : Type*} (φ : Semiformulaᵢ ℒₒᵣ ξ 1)
    (s : ξ → ClosedSemiterm ℒₒᵣ 0) {m t : ClosedSemiterm ℒₒᵣ 0}
    (hmt : m.val (M := ℕ) ![] Empty.elim = t.val (M := ℕ) ![] Empty.elim) :
    𝗶𝗣𝗔⁻ ⊢ (Rew.bind ![m] s ▹ φ) 🡒 (Rew.bind ![t] s ▹ φ) := by
  have e (u : ClosedSemiterm ℒₒᵣ 0) :
      Rew.bind ![m, u] s ▹ ((Rew.bind ![#0] (&·) ▹ φ) 🡒 (Rew.bind ![#1] (&·) ▹ φ)) =
        (Rew.bind ![m] s ▹ φ) 🡒 (Rew.bind ![u] s ▹ φ) := by
    have e₀ : (Rew.bind ![m, u] s).comp (Rew.bind ![#0] (&·)) = Rew.bind ![m] s := by
      ext x
      · cases Fin.fin_one_eq_zero x
        simp [Rew.comp_app]
      · simp [Rew.comp_app]
    have e₁ : (Rew.bind ![m, u] s).comp (Rew.bind ![#1] (&·)) = Rew.bind ![u] s := by
      ext x
      · cases Fin.fin_one_eq_zero x
        simp [Rew.comp_app]
      · simp [Rew.comp_app]
    simp [← TransitiveRewriting.comp_app, e₀, e₁]
  rw [← e]
  apply (Theoryᵢ.provable_rew_iff_of_val_eq (T := 𝗶𝗣𝗔⁻) subset_rfl (τ₁ := Rew.bind ![m, m] s)
    (Fin.forall_fin_two.mpr ⟨by simp, by simpa using hmt⟩) (fun _ ↦ by simp) _).mp
  rw [e]
  exact Entailment.C_id

variable {ι : Type*} {K : ι → Kripke.Structure ℒₒᵣ} {r : ∀ i, (K i).World} {hr : ∀ i x, r i ≼ x}

/-- The new root of a gluing of models of `𝗶𝗣𝗔⁻` represents `ℕ`: an atomic sentence is forced there
if and only if it is true in `ℕ`. -/
lemma IntuitionisticPeanoMinus.represents_glue_none (hK : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻) :
    (glue K r hr).Represents none (glueValue K r)
      (fun t : ClosedSemiterm ℒₒᵣ 0 ↦ t.val (M := ℕ) ![] Empty.elim) where
  surjective n := ⟨↑n, by simp⟩
  domain_eq := rfl
  func f c := ⟨.func f c, rfl, rfl⟩
  rel R c := by
    constructor
    · exact And.left
    intro h
    use h
    intro i
    have : 𝗶𝗣𝗔⁻ ⊢ (.rel R c : Sentenceᵢ ℒₒᵣ) := by
      apply IntuitionisticPeanoMinus.provable_of_open_of_models (by simp)
      simpa [models_iff, Semiformula.eval_rel, Function.comp_def] using h
    exact (K i).sound_theory this (hK i) (r i)

section

variable (hK : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻)
include hK

lemma IntuitionisticPeanoMinus.models_glue : glue K r hr ⊧* 𝗶𝗣𝗔⁻ := by
  constructor
  intro σ hσ z
  have hsome : ∀ i x, (some ⟨i, x⟩ : (glue K r hr).World) ⊩[glue K r hr] σ :=
    fun i x ↦ forces_some_iff.mpr <| (hK i).models_set hσ x
  rcases z with _ | ⟨i, x⟩
  swap
  · exact hsome i x
  have e : (![] : Fin 0 → (glue K r hr).Carrier) = glueValue K r ∘ ![] :=
    funext fun j ↦ j.elim0
  have e' : (Empty.elim : Empty → (glue K r hr).Carrier) = glueValue K r ∘ Empty.elim :=
    funext fun j ↦ j.elim
  have hℕ := Theoryᵢ.models_toClassical_iff.mp
    (PeanoMinus.models_iff_toClassical (M := ℕ).mp inferInstance) σ hσ
  rw [e, e']
  apply (Represents.forces_iff_eval_and_forall (K := glue K r hr) (P := (· = none))
    (by rintro _ rfl; exact represents_glue_none hK) rfl
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ)).mpr
  constructor
  · simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using hℕ
  rintro (_ | ⟨i, x⟩) _ hy
  · exact (hy rfl).elim
  convert hsome i x using 2

private lemma forces_root_of_val_eq {ξ : Type*} {φ : Semiformulaᵢ ℒₒᵣ ξ 1}
    {s : ξ → ClosedSemiterm ℒₒᵣ 0} {m t : ClosedSemiterm ℒₒᵣ 0}
    (hmt : m.val (M := ℕ) ![] Empty.elim = t.val (M := ℕ) ![] Empty.elim)
    (h : (none : (glue K r hr).World) ⊩[glue K r hr][![glueValue K r m]|glueValue K r ∘ s] φ) :
    (none : (glue K r hr).World) ⊩[glue K r hr][![glueValue K r t]|glueValue K r ∘ s] φ := by
  have key (u : ClosedSemiterm ℒₒᵣ 0) :
      (none : (glue K r hr).World) ⊩[glue K r hr] (Rew.bind ![u] s ▹ φ) ↔
        (none : (glue K r hr).World) ⊩[glue K r hr][![glueValue K r u]|glueValue K r ∘ s] φ := by
    have hstable : ∀ v : ClosedSemiterm ℒₒᵣ 0,
        (glue K r hr).Stable none ![] Empty.elim v :=
      fun v ↦ stable_of_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) v
    apply (Forces.rew (K := glue K r hr) (ω := Rew.bind ![u] s)
      (fun j ↦ Fin.cases (by simpa using hstable u) (fun j ↦ j.elim0) j)
      fun j ↦ by simpa using hstable (s j)).trans
    apply iff_of_eq
    congr 1
    · funext j
      cases Fin.fin_one_eq_zero j
      simpa using val_root_closed u
    · funext x
      simpa [Function.comp] using val_root_closed (s x)
  exact (key t).mp <| (glue K r hr).sound_theory
    (iPeanoMinus_provable_subst_imply φ s hmt) (IntuitionisticPeanoMinus.models_glue hK) none
    none ((glue K r hr).rel_refl _) ((key m).mpr h)

/-- The new root of the gluing forces `∃¹ φ` if and only if it forces `φ` at some numeral.

- [Tro73] -/
theorem IntuitionisticPeanoMinus.forces_glue_none_exs_iff {φ : Semisentenceᵢ ℒₒᵣ 1} :
    (none : (glue K r hr).World) ⊩[glue K r hr] (∃¹ φ) ↔
      ∃ n : ℕ, (none : (glue K r hr).World) ⊩[glue K r hr] (φ/[↑n]) := by
  have hsubst (n : ℕ) : (none : (glue K r hr).World) ⊩[glue K r hr] (φ/[↑n]) ↔
      (none : (glue K r hr).World) ⊩[glue K r hr][![glueValue K r ↑n]|Empty.elim] φ := by
    apply (Forces.subst₁ (stable_of_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) _)).trans
    exact iff_of_eq <| congrArg (fun c ↦ (none : (glue K r hr).World)
      ⊩[glue K r hr][![c]|Empty.elim] φ) (val_root_closed _)
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, h⟩
    use t.val (M := ℕ) ![] Empty.elim
    have e : (Empty.elim : Empty → (glue K r hr).Carrier) = glueValue K r ∘ Empty.elim :=
      funext fun j ↦ j.elim
    rw [hsubst, e]
    apply forces_root_of_val_eq hK (m := t) (by simp)
    exact (congrArg (fun fv ↦ (none : (glue K r hr).World)
      ⊩[glue K r hr][![glueValue K r t]|fv] φ) e).mp h
  · rintro ⟨n, h⟩
    exact ⟨_, ⟨↑n, rfl⟩, (hsubst n).mp h⟩

end

/-- The gluing of Kripke models of `𝗶𝗣𝗔⁻` with an induction scheme is a model of the same theory.

- [Tro73] -/
theorem models_glue {D} (hK : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D) :
    glue K r hr ⊧* 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D := by
  have hK' : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻ := fun i ↦ (hK i).of_subset Set.subset_union_left
  constructor
  rintro σ (hσ | ⟨φ, hφ, rfl⟩)
  · exact (IntuitionisticPeanoMinus.models_glue hK').models_set hσ
  apply Kripke.Structure.models_univCl
  intro z fv hfv
  have hsome : ∀ (i) (x : (K i).World) (fv : ℕ → (glue K r hr).Carrier),
      (∀ j, fv j ∈ (glue K r hr).Domain (some ⟨i, x⟩)) →
      (some ⟨i, x⟩ : (glue K r hr).World) ⊩[glue K r hr][![]|fv] (succIndᵢ φ) := by
    intro i x fv hfv
    apply forces_some.mpr
    rw [Matrix.empty_eq fun j : Fin 0 ↦ ((![] : Fin 0 → (glue K r hr).Carrier) j).2 i]
    exact Forces.of_univCl ((hK i).models_set (Or.inr ⟨φ, hφ, rfl⟩)) x hfv
  rcases z with _ | ⟨i, x⟩
  swap
  · exact hsome i x fv hfv
  rw [succIndᵢ_eq]
  intro y _ h w hw a ha
  rcases w with _ | ⟨i, x⟩
  swap
  · have hfvx : ∀ j, fv j ∈ (glue K r hr).Domain (some ⟨i, x⟩) :=
      fun j ↦ (glue K r hr).domain_monotone (.root _) (hfv j)
    have h' := hsome i x fv hfvx
    rw [succIndᵢ_eq] at h'
    exact h' _ ((glue K r hr).rel_refl _)
      (h.monotone (fun j ↦ j.elim0) (fun j ↦ (glue K r hr).domain_monotone (.root _) (hfv j)) hw)
      _ ((glue K r hr).rel_refl _) a ha
  obtain rfl : y = none := by
    cases hw
    rfl
  choose s hs using hfv
  obtain rfl : fv = glueValue K r ∘ s := funext fun j ↦ (hs j).symm
  obtain ⟨t, rfl⟩ := ha
  have hmem : ∀ u, glueValue K r u ∈ (glue K r hr).Domain none := fun u ↦ ⟨u, rfl⟩
  have hfv : ∀ j, (glueValue K r ∘ s) j ∈ (glue K r hr).Domain none := fun j ↦ hmem (s j)
  have hnum : ∀ n : ℕ, (none : (glue K r hr).World)
      ⊩[glue K r hr][![glueValue K r ↑n]|glueValue K r ∘ s] φ := by
    intro n
    induction n with
    | zero =>
      have h0 := (Forces.subst₁ (stable_of_mem (fun j ↦ j.elim0) hfv _)).mp h.1
      have e : (glue K r hr).val none ![] (glueValue K r ∘ s) ↑(0 : ℕ) =
          glueValue K r ↑(0 : ℕ) := by
        simpa [Matrix.empty_eq] using val_root (hr := hr) ![] s ↑(0 : ℕ)
      exact (congrArg (fun c ↦ (none : (glue K r hr).World)
        ⊩[glue K r hr][![c]|glueValue K r ∘ s] φ) e).mp h0
    | succ n ih =>
      have hn : ∀ j, (![glueValue K r ↑n] : Fin 1 → (glue K r hr).Carrier) j ∈
          (glue K r hr).Domain none :=
        Fin.forall_fin_one.mpr (hmem _)
      have hs := h.2 _ ((glue K r hr).rel_refl _) _ (hmem ↑n) _ ((glue K r hr).rel_refl _) ih
      have h1 := (Forces.subst₁ (stable_of_mem hn hfv _)).mp hs
      have e : (glue K r hr).val none ![glueValue K r ↑n] (glueValue K r ∘ s) ‘#0 + 1’ =
          glueValue K r ‘!!(↑n : ClosedSemiterm ℒₒᵣ 0) + 1’ := by
        have e₁ : (![glueValue K r ↑n] : Fin 1 → (glue K r hr).Carrier) =
            glueValue K r ∘ ![↑n] :=
          funext <| Fin.forall_fin_one.mpr rfl
        rw [e₁]
        exact (val_root (hr := hr) ![↑n] s ‘#0 + 1’).trans <| congrArg _ <| by simp
      exact forces_root_of_val_eq hK' (by simp) <| (congrArg (fun c ↦ (none : (glue K r hr).World)
        ⊩[glue K r hr][![c]|glueValue K r ∘ s] φ) e).mp h1
  exact forces_root_of_val_eq hK' (by simp) (hnum (t.val (M := ℕ) ![] Empty.elim))

namespace HeytingArithmetic

/-- The gluing of Kripke models of `𝗛𝗔` is a model of `𝗛𝗔`.

- [Tro73] -/
theorem models_glue (hK : ∀ i, K i ⊧* 𝗛𝗔) : glue K r hr ⊧* 𝗛𝗔 := Arithmetic.models_glue hK

end HeytingArithmetic

end Arithmetic

end FFL.FirstOrder
