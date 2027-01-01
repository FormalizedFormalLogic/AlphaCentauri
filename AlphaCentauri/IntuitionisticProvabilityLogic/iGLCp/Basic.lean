module

public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Parameters

/-!
# Completeness axioms for parameters

The logics `𝐢𝐊𝟒` and `𝐢𝐆𝐋` with the axioms `#a 🡒 □#a` for the parameters `a`, the conservativity of
the latter over `𝐢𝐆𝐋`, and their closure under substitutions for variables.
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, and `#a 🡒 □#a` for the
parameters `a`.

- [Moj22], under the name `iK4` -/
abbrev Logic.iK4Cp {ν π : Type*} : Logic (ν ⊕ π) :=
  normalOf ({□A 🡒 □□A | A} ∪ {atom (.inr a) 🡒 □atom (.inr a) | a})

notation "𝐢𝐊𝟒𝐂𝐩" => Logic.iK4Cp

/-- The normal intuitionistic modal logic with the axioms `□A 🡒 □□A`, `□(□A 🡒 A) 🡒 □A`, and
`#a 🡒 □#a` for the parameters `a`.

- [Moj22], under the name `iGL` -/
abbrev Logic.iGLCp {ν π : Type*} : Logic (ν ⊕ π) :=
  normalOf ({□A 🡒 □□A | A} ∪ {□(□A 🡒 A) 🡒 □A | A} ∪ {atom (.inr a) 🡒 □atom (.inr a) | a})

notation "𝐢𝐆𝐋𝐂𝐩" => Logic.iGLCp

variable {ν π : Type*} {A : Formula (ν ⊕ π)} {a : π} {θ : VarSubstitution ν π}

namespace Logic.iK4Cp

open normalOf

@[simp, grind .]
lemma axiom4 : (𝐢𝐊𝟒𝐂𝐩 : Logic (ν ⊕ π)) ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .]
lemma axiomCPp : (𝐢𝐊𝟒𝐂𝐩 : Logic (ν ⊕ π)) ⊢ atom (.inr a) 🡒 □(atom (.inr a)) := axm (by simp)

/-- - [Moj22] -/
theorem outerClosedAxiomatizable : (𝐢𝐊𝟒𝐂𝐩 : Logic (ν ⊕ π)).OuterClosedAxiomatizable := by
  apply normalOf.outerClosedAxiomatizable
  rintro _ (⟨B, rfl⟩ | ⟨a, rfl⟩) <;> simp

lemma substVar (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐊𝟒𝐂𝐩 ⊢ A.substVar θ := by
  apply normalOf.subst _ h
  rintro _ (⟨B, rfl⟩ | ⟨a, rfl⟩) <;> simp

lemma substInner (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐊𝟒𝐂𝐩 ⊢ A.substInner θ :=
  outerClosedAxiomatizable.substInner (fun _ h ↦ substVar h θ) h

lemma substOuter (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐊𝟒𝐂𝐩 ⊢ A.substOuter θ :=
  outerClosedAxiomatizable.substOuter h θ

end Logic.iK4Cp

namespace Logic.iGLCp

open normalOf

@[simp, grind .]
lemma axiom4 : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) ⊢ □A 🡒 □□A := axm (by simp)

@[simp, grind .]
lemma axiomL : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) ⊢ □(□A 🡒 A) 🡒 □A := axm (by simp)

@[simp, grind .]
lemma axiomCPp : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) ⊢ atom (.inr a) 🡒 □(atom (.inr a)) := axm (by simp)

@[grind →]
lemma of_iGL (h : 𝐢𝐆𝐋 ⊢ A) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A := of_subset Set.subset_union_left h

@[grind →]
lemma of_iK4Cp (h : 𝐢𝐊𝟒𝐂𝐩 ⊢ A) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A := of_subset (by grind) h

/-- Without parameters `𝐢𝐆𝐋𝐂𝐩` is `𝐢𝐆𝐋`. -/
@[simp]
lemma eq_iGL [IsEmpty π] : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) = 𝐢𝐆𝐋 := by simp [iGLCp, iGL]

/-- `𝐢𝐆𝐋𝐂𝐩` is conservative over `𝐢𝐆𝐋`.

- [Moj22] -/
@[simp, grind =]
theorem provable_ofVar_iff {A : Formula ν} : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)) ⊢ A.ofVar ↔ 𝐢𝐆𝐋 ⊢ A := by
  constructor
  · intro h
    have h₁ : (𝐢𝐆𝐋 : Logic ν) ⊢ (A.ofVar : Formula (ν ⊕ π))⟦Sum.elim atom fun _ ↦ ⊤⟧ := by
      apply normalOf.subst _ h
      rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) <;> simp
    simpa [ofVar, subst_subst] using h₁
  · intro h
    apply normalOf.subst _ h
    rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) <;> simp

/-- - [Moj22] -/
theorem outerClosedAxiomatizable : (𝐢𝐆𝐋𝐂𝐩 : Logic (ν ⊕ π)).OuterClosedAxiomatizable := by
  apply normalOf.outerClosedAxiomatizable
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) <;> simp

lemma substVar (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A.substVar θ := by
  apply normalOf.subst _ h
  rintro _ ((⟨B, rfl⟩ | ⟨B, rfl⟩) | ⟨a, rfl⟩) <;> simp

lemma substInner (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A.substInner θ :=
  outerClosedAxiomatizable.substInner (fun _ h ↦ substVar h θ) h

lemma substOuter (h : 𝐢𝐆𝐋𝐂𝐩 ⊢ A) (θ : VarSubstitution ν π) : 𝐢𝐆𝐋𝐂𝐩 ⊢ A.substOuter θ :=
  outerClosedAxiomatizable.substOuter h θ

end Logic.iGLCp

end FFL.IntuitionisticProvabilityLogic

end
