module

public import AlphaCentauri.Propositional.Formula.Atoms
public import AlphaCentauri.Propositional.Formula.NNIL
public import AlphaCentauri.Propositional.Kripke.Completeness
public import Foundation.Meta.IntProver

/-!
# Relative projectivity in intuitionistic propositional logic

In formulas over `ν ⊕ π` the atoms from `ν` are variables and those from `π` are parameters. A
formula is projective relative to a set of formulas in the parameters if a substitution for its
variables, which is the identity under the formula, makes it equivalent to one of them.

- [Moj25v3]
- [MP24v2]
-/

@[expose] public section

namespace FFL.Propositional

open Entailment

variable {α ν π : Type*}

namespace Formula

/-- A formula in the parameters as a formula in variables and parameters. -/
abbrev ofParam (E : Formula π) : Formula (ν ⊕ π) := E⟦fun a ↦ #(.inr a)⟧

/-- The substitution `s` projects `A` to `E`: it fixes the parameters, is the identity under `A`,
and makes `A` equivalent to `E`.

- [Moj25v3]
- [MP24v2] -/
structure ProjectsTo (A : Formula (ν ⊕ π)) (s : Substitution (ν ⊕ π) (ν ⊕ π)) (E : Formula π) :
    Prop where
  param (a : π) : s (.inr a) = #(.inr a)
  var (p : ν) : 𝐈𝐧𝐭 ⊢ A 🡒 (#(.inl p) 🡘 s (.inl p))
  subst : 𝐈𝐧𝐭 ⊢ A⟦s⟧ 🡘 E.ofParam

/-- `A` is projective relative to the set `X` of formulas in the parameters.

- [Moj25v3]
- [MP24v2] -/
def ProjectiveIn (X : Set (Formula π)) (A : Formula (ν ⊕ π)) : Prop :=
  ∃ s, ∃ E ∈ X, A.ProjectsTo s E

/-- `A` is projective: some unifier of `A` is the identity under `A`. All atoms are variables here.

- [Moj25v3] -/
def Projective (A : Formula α) : Prop :=
  ∃ s : Substitution α α, 𝐈𝐧𝐭 ⊢ A⟦s⟧ ∧ ∀ a, 𝐈𝐧𝐭 ⊢ A 🡒 (#a 🡘 s a)

lemma ProjectiveIn.mono {X Y : Set (Formula π)} {A : Formula (ν ⊕ π)} (h : A.ProjectiveIn X)
    (hXY : X ⊆ Y) : A.ProjectiveIn Y := by
  obtain ⟨s, E, hE, hs⟩ := h
  exact ⟨s, E, hXY hE, hs⟩

@[simp, grind =]
lemma provable_ofParam_iff {E : Formula π} :
    𝐈𝐧𝐭 ⊢ (E.ofParam : Formula (ν ⊕ π)) ↔ 𝐈𝐧𝐭 ⊢ E := by
  constructor
  · intro h
    have h₁ := Logic.Int.provable_subst (s := Sum.elim (fun _ ↦ ⊥) Substitution.id) h
    rw [← subst_comp] at h₁
    exact (subst_id (φ := E)) ▸ h₁
  · exact Logic.Int.provable_subst

namespace ProjectsTo

variable {A B : Formula (ν ⊕ π)} {s t : Substitution (ν ⊕ π) (ν ⊕ π)} {E F : Formula π}

lemma ofParam_subst (h : A.ProjectsTo s E) (F : Formula π) : F.ofParam⟦s⟧ = F.ofParam := by
  rw [← subst_comp]
  exact subst_congr fun a _ ↦ h.param a

lemma provable_atom (h : A.ProjectsTo s E) : ∀ a, 𝐈𝐧𝐭 ⊢ A 🡒 (#a 🡘 s a) := by
  rintro (p | a)
  · exact h.var p
  · rw [h.param]
    exact C_of_conseq E_id

lemma provable_imp_iff_subst (h : A.ProjectsTo s E) (B : Formula (ν ⊕ π)) :
    𝐈𝐧𝐭 ⊢ A 🡒 (B 🡘 B⟦s⟧) :=
  Logic.Int.provable_imp_iff_subst h.provable_atom

/-- What `A` implies is what its projection implies after the substitution.

- [Moj25v3] -/
theorem provable_imp_iff (h : A.ProjectsTo s E) :
    𝐈𝐧𝐭 ⊢ A 🡒 B ↔ 𝐈𝐧𝐭 ⊢ E.ofParam 🡒 B⟦s⟧ := by
  classical
  have h₁ := h.subst
  constructor
  · intro hAB
    have h₂ := Logic.Int.provable_subst (s := s) hAB
    rw [subst_imp] at h₂
    int_prover [h₁, h₂]
  · intro hEB
    have h₂ := h.provable_imp_iff_subst A
    have h₃ := h.provable_imp_iff_subst B
    have h₄ : 𝐈𝐧𝐭 ⊢ A 🡒 E.ofParam := by int_prover [h₁, h₂]
    have h₅ := C_trans h₄ hEB
    int_prover [h₃, h₅]

/-- The projection of `A` is the least upper bound of `A` among the formulas in the parameters.

- [Moj25v3]
- [MP24v2] -/
theorem provable_imp_ofParam_iff (h : A.ProjectsTo s E) :
    𝐈𝐧𝐭 ⊢ A 🡒 F.ofParam ↔ 𝐈𝐧𝐭 ⊢ E 🡒 F := by
  rw [h.provable_imp_iff, h.ofParam_subst, ← subst_imp, provable_ofParam_iff]

lemma provable_imp_ofParam (h : A.ProjectsTo s E) : 𝐈𝐧𝐭 ⊢ A 🡒 E.ofParam :=
  h.provable_imp_ofParam_iff.mpr (by simp)

/-- The projection of `A` is unique up to equivalence.

- [MP24v2] -/
theorem unique (hs : A.ProjectsTo s E) (ht : A.ProjectsTo t F) : 𝐈𝐧𝐭 ⊢ E 🡘 F :=
  E_intro (hs.provable_imp_ofParam_iff.mp ht.provable_imp_ofParam)
    (ht.provable_imp_ofParam_iff.mp hs.provable_imp_ofParam)

/-- The substitution and the projection can be chosen so that only atoms of `A` occur in them, and
the substitution is the identity on the variables which do not occur in `A`. -/
theorem exists_atoms_mem (h : A.ProjectsTo s E) :
    ∃ t F, A.ProjectsTo t F ∧ 𝐈𝐧𝐭 ⊢ E 🡘 F ∧ (∀ a ∈ F.atoms, .inr a ∈ A.atoms) ∧
      (∀ p, .inl p ∈ A.atoms → ∀ a ∈ (t (.inl p)).atoms, a ∈ A.atoms) ∧
        (∀ p, .inl p ∉ A.atoms → t (.inl p) = #(.inl p)) ∧ (E.IsNNIL → F.IsNNIL) := by
  classical
  let r : Substitution (ν ⊕ π) (ν ⊕ π) := fun a ↦ if a ∈ A.atoms then #a else ⊥
  let t : Substitution (ν ⊕ π) (ν ⊕ π) := fun a ↦ if a ∈ A.atoms then (s a)⟦r⟧ else #a
  let F := E⟦fun a ↦ if .inr a ∈ A.atoms then #a else ⊥⟧
  have hrA : A⟦r⟧ = A := (subst_congr fun a ha ↦ by simp [r, ha]).trans subst_id
  have hr (B : Formula (ν ⊕ π)) : ∀ a ∈ (B⟦r⟧).atoms, a ∈ A.atoms := by
    simp only [atoms_subst, Multiset.mem_bind, r]
    rintro a ⟨b, -, hb⟩
    split at hb <;> simp_all
  have h₁ : A.ProjectsTo t F := by
    constructor
    · intro a
      by_cases ha : .inr a ∈ A.atoms <;> simp [t, r, ha, h.param]
    · intro p
      by_cases hp : .inl p ∈ A.atoms
      · simpa [hrA, t, r, hp] using Logic.Int.provable_subst (s := r) (h.var p)
      · simpa [t, hp] using C_of_conseq E_id
    · have h₂ := Logic.Int.provable_subst (s := r) h.subst
      have h₃ : A⟦s⟧⟦r⟧ = A⟦t⟧ := by
        rw [← subst_comp]
        exact subst_congr fun a ha ↦ by simp [t, ha, Substitution.comp]
      have h₄ : E.ofParam⟦r⟧ = (F.ofParam : Formula (ν ⊕ π)) := by
        rw [← subst_comp]
        apply Eq.trans (subst_congr _) subst_comp
        intro a _
        by_cases ha : .inr a ∈ A.atoms <;> simp [Substitution.comp, r, ha]
      rwa [subst_iff, h₃, h₄] at h₂
  use t, F
  and_intros
  · exact h₁
  · exact h.unique h₁
  · simp only [F, atoms_subst, Multiset.mem_bind]
    rintro a ⟨b, -, hb⟩
    split at hb <;> simp_all
  · intro p hp
    simpa [t, hp] using hr _
  · intro p hp
    simp [t, hp]
  · intro hE
    apply hE.subst
    intro a
    split <;> simp

end ProjectsTo

/-- For a formula without parameters, projectivity is projectivity relative to `⊤`. -/
lemma projective_iff_projectiveIn_top {A : Formula α} :
    A.Projective ↔ (A⟦fun a ↦ #(.inl a)⟧ : Formula (α ⊕ π)).ProjectiveIn {⊤} := by
  let q : Substitution (α ⊕ π) α := Sum.elim atom fun _ ↦ ⊥
  constructor
  · rintro ⟨s, hs, h⟩
    use Sum.elim (fun a ↦ (s a)⟦fun a ↦ #(.inl a)⟧) fun a ↦ #(.inr a), ⊤, rfl
    constructor
    · exact fun _ ↦ rfl
    · exact fun p ↦ Logic.Int.provable_subst (h p)
    · rw [← subst_comp]
      have h₁ : 𝐈𝐧𝐭 ⊢ (A⟦s⟧⟦fun a ↦ #(.inl a)⟧ : Formula (α ⊕ π)) := Logic.Int.provable_subst hs
      rw [← subst_comp] at h₁
      exact E_intro (by simp) (C_of_conseq h₁)
  · rintro ⟨s, _, rfl, h⟩
    have h₁ : A⟦fun a ↦ #(.inl a)⟧⟦q⟧ = A := by
      rw [← subst_comp]
      exact subst_id
    have h₂ : A⟦fun a ↦ (s (.inl a))⟦q⟧⟧ = A⟦fun a ↦ #(.inl a)⟧⟦s⟧⟦q⟧ := by
      rw [← subst_comp, ← subst_comp]
      rfl
    use fun a ↦ (s (.inl a))⟦q⟧
    constructor
    · rw [h₂]
      exact Logic.Int.provable_subst (K_right h.subst ⨀ Entailment.verum)
    · intro a
      have h₃ := Logic.Int.provable_subst (s := q) (h.var a)
      rwa [subst_imp, h₁] at h₃

/-! ### Relative admissibility -/

/-- For every substitution `θ` for the variables and every `C` in `X`, `C 🡒 θ(B)` is provable if
`C 🡒 θ(A)` is.

- [Moj25v3] -/
def AdmissibleIn (X : Set (Formula π)) (A B : Formula (ν ⊕ π)) : Prop :=
  ∀ θ : ν → Formula (ν ⊕ π), ∀ C ∈ X,
    𝐈𝐧𝐭 ⊢ C.ofParam 🡒 A⟦Sum.elim θ fun a ↦ #(.inr a)⟧ →
      𝐈𝐧𝐭 ⊢ C.ofParam 🡒 B⟦Sum.elim θ fun a ↦ #(.inr a)⟧

lemma AdmissibleIn.mono {X Y : Set (Formula π)} {A B : Formula (ν ⊕ π)} (h : AdmissibleIn Y A B)
    (hXY : X ⊆ Y) : AdmissibleIn X A B := fun θ C hC ↦ h θ C (hXY hC)

end Formula

end FFL.Propositional

end
