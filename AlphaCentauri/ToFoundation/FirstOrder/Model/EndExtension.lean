module

public import AlphaCentauri.ToFoundation.FirstOrder.Model.Elementary
public import AlphaCentauri.ToFoundation.FirstOrder.Axiomatizability
public import AlphaCentauri.ToFoundation.FirstOrder.ConstantExtension
public import AlphaCentauri.ToFoundation.FirstOrder.Hierarchy
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness
public import Foundation.Vorspiel.Computability
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.DirectedInverseSystem

/-!
# End extensions
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure

universe u v w

variable {L : Language} {ℬ : Bounding L} {M : Type u} {N : Type v} {K : Type w}
  [Tarski.Structure L M] [Tarski.Structure L N] [Tarski.Structure L K] {T : Theory L}

/-! ## End extensions -/

section

/-- An end extension of `M` to `N` for `ℬ`: an embedding of `M` into `N` whose image is an initial
segment for every bounding operator of `ℬ`.
- [Kay91, Definition 2.6]
- [HP98, Definition IV.1.3(2)] -/
structure EndExtension (ℬ : Bounding L) (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] where
  emb : M ↪ₛ[L] N
  isInitial : ℬ.IsInitial emb

/-- A proper end extension: an end extension which is not surjective.
- [HP98, Definition IV.1.14] -/
structure ProperEndExtension (ℬ : Bounding L) (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] extends EndExtension ℬ M N where
  not_surjective : ¬Function.Surjective emb

@[inherit_doc]
notation:50 M " ⊆ₑ[" ℬ "] " N => EndExtension ℬ M N

@[inherit_doc]
notation:50 M " ⊂ₑ[" ℬ "] " N => ProperEndExtension ℬ M N

instance : CoeFun (M ⊆ₑ[ℬ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

instance : CoeFun (M ⊂ₑ[ℬ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

namespace EndExtension

variable (e : M ⊆ₑ[ℬ] N)

instance : ℬ.IsInitial e.emb := e.isInitial

lemma emb_injective : Function.Injective e.emb := EmbeddingClass.map_inj e.emb

@[grind =]
lemma emb_eq_emb {x y : M} : e x = e y ↔ x = y := e.emb_injective.eq_iff

variable (ℬ M) in
/-- The identity end extension. -/
@[refl]
protected def refl : M ⊆ₑ[ℬ] M where
  emb := .refl L M
  isInitial := {
    operator_iff _ _ _ := Iff.rfl
    initial _ _ b _ := ⟨b, rfl⟩
  }

@[simp]
lemma refl_apply (x : M) : EndExtension.refl ℬ M x = x := rfl

/-- The composition of end extensions. -/
@[trans]
protected def trans (e₁ : M ⊆ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) : M ⊆ₑ[ℬ] K where
  emb := e₁.emb.trans e₂.emb
  isInitial := {
    operator_iff hR a b :=
      (e₁.isInitial.operator_iff hR a b).trans (e₂.isInitial.operator_iff hR _ _)
    initial hR a c h := by
      obtain ⟨d, rfl⟩ := e₂.isInitial.initial hR (e₁ a) c h
      obtain ⟨x, rfl⟩ := e₁.isInitial.initial hR a d ((e₂.isInitial.operator_iff hR _ _).mpr h)
      use x
      rfl
  }

@[simp]
lemma trans_apply (e₁ : M ⊆ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) (x : M) : e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

/-- An end extension is a `𝚺ᴬ₀`-elementary substructure.
- [Kay91, Theorem 2.7]
- [HP98, Fact IV.1.3(4)] -/
def toElementarySubstructureOn : M ≼ₑ[L; fun {_} φ ↦ ℬ.Closure φ] N where
  emb := e.emb
  isElementary hφ v f := (Bounding.bounded_absolute e.emb hφ v f).symm

include e in
/-- A theory all of whose members are `𝚷ᴬ₁` sentences holds in `M` as soon as it holds in an end
extension of `M`.
- [HP98, Remark IV.1.18, Remark IV.1.21(2)] -/
lemma models_of_Pi1 [Nonempty M] [Nonempty N] (hT : ∀ σ ∈ T, ℬ.Hierarchy 𝚷 1 σ)
    [N↓[L] ⊧* T] : M↓[L] ⊧* T := by
  apply models_theory_iff.mpr
  intro σ hσ
  have h := models_theory_iff.mp (inferInstance : N↓[L] ⊧* T) σ hσ
  replace h := models_iff.mp h
  apply models_iff.mpr
  exact Bounding.pi_one_downward e.emb (hT σ hσ) ![] Empty.elim <|
    Eval.of_eq h (funext (·.elim0)) (funext (·.elim))

include e in
/-- A `𝚷ᴬ₁`-axiomatizable theory holds in `M` as soon as it holds in an end extension of `M`.
- [HP98, Remark IV.1.18, Remark IV.1.21(2)] -/
lemma models_of_Pi1Axiomatizable [Nonempty M] [Nonempty N]
    (hT : Axiomatizable (ℬ.Hierarchy 𝚷 1) T) [N↓[L] ⊧* T] : M↓[L] ⊧* T := by
  obtain ⟨U, hU, hTU⟩ := hT
  have : U ⪯ T := hTU.symm.le
  have : T ⪯ U := hTU.le
  have : N↓[L] ⊧* U := models_of_subtheory ‹N↓[L] ⊧* T›
  exact models_of_subtheory (e.models_of_Pi1 hU)

end EndExtension

namespace ProperEndExtension

/-- A proper end extension followed by an end extension is proper. -/
protected def transLeft (e₁ : M ⊂ₑ[ℬ] N) (e₂ : N ⊆ₑ[ℬ] K) : M ⊂ₑ[ℬ] K where
  toEndExtension := e₁.toEndExtension.trans e₂
  not_surjective h := e₁.not_surjective <| by
    intro y
    obtain ⟨x, hx⟩ := h (e₂ y)
    use x, e₂.emb_injective hx

/-- The composition of proper end extensions. -/
@[trans]
protected def trans (e₁ : M ⊂ₑ[ℬ] N) (e₂ : N ⊂ₑ[ℬ] K) : M ⊂ₑ[ℬ] K :=
  e₁.transLeft e₂.toEndExtension

end ProperEndExtension

end

end FFL.FirstOrder
