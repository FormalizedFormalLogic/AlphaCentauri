module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Slash
public import AlphaCentauri.FirstOrder.Kripke.Gluing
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

/-- The gluing of the Kripke structures `K i` at their roots `r i`: a new root below the disjoint
sum of the `K i`. The source asks at the new root only for truth in `ℕ`, and not that the atomic
sentence is forced at every `r i`; for models of `𝗶𝗣𝗔⁻` this is the same, by
`IntuitionisticPeanoMinus.represents_glue_none`.

- [Tro73] -/
noncomputable abbrev glue (hr : ∀ i x, r i ≼ x) : Kripke.Structure ℒₒᵣ :=
  glueOver hr {
    carrier := Set.range (glueValue K r)
    nonempty := ⟨_, ‘0’, rfl⟩
    mem_domain := by
      rintro _ ⟨t, rfl⟩ i
      exact val_mem (fun j ↦ j.elim0) (fun j ↦ j.elim) t
    func_mem f v hv := by
      choose t ht using hv
      obtain rfl : v = fun j ↦ glueValue K r (t j) := funext fun j ↦ (ht j).symm
      exact ⟨.func f t, rfl⟩ }

namespace glue

variable {K r} {hr : ∀ i x, r i ≼ x} {ξ : Type*} {n : ℕ}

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

open Kripke.Structure Kripke.Structure.glue Kripke.Structure.glueOver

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
  intro σ hσ
  exact models_of_isCoherentImplication (represents_glue_none hK)
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ)
    (Theoryᵢ.models_toClassical_iff.mp
      (PeanoMinus.models_iff_toClassical (M := ℕ).mp inferInstance) σ hσ)
    fun i ↦ (hK i).models_set hσ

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
