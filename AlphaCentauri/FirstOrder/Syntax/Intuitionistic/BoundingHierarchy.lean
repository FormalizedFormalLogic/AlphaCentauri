module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Rew
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.ToClassical
public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy

@[expose] public section
/-!
# Hierarchies of intuitionistic formulas over a bounding

`ℬ.PrenexHierarchy Γ s` is the `s`th level of the `Γ` side of the hierarchy of prenex formulas
whose matrix has only quantifiers bounded by a relation in `ℬ`. Quantifiers of the same kind may
be repeated.

- [FK21]
-/

namespace FFL.FirstOrder

/-- A set of binary relation symbols used to bound quantifiers. -/
structure Boundingᵢ (L : Language) where
  set : Set (L.Rel 2)

namespace Boundingᵢ

variable {L : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ s : ℕ} {Γ : Polarity}

def lt (L : Language) [L.LT] : Boundingᵢ L := ⟨{Language.LT.lt}⟩

@[inherit_doc]
notation "ℬᵢ[<, " L "]" => lt L

/-- The formulas all of whose quantifiers are bounded by a relation in `ℬ`. -/
inductive Closure (ℬ : Boundingᵢ L) : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | falsum {n : ℕ} : ℬ.Closure (⊥ : Semiformulaᵢ L ξ n)
  | rel {n k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : ℬ.Closure (.rel r v)
  | and {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure φ → ℬ.Closure ψ → ℬ.Closure (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure φ → ℬ.Closure ψ → ℬ.Closure (φ ⋎ ψ)
  | imp {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure φ → ℬ.Closure ψ → ℬ.Closure (φ 🡒 ψ)
  | ball {n : ℕ} {R : L.Rel 2} (t : Semiterm L ξ n) {φ : Semiformulaᵢ L ξ (n + 1)} :
    R ∈ ℬ.set → ℬ.Closure φ → ℬ.Closure (∀¹[.rel R ![#0, Rew.bShift t]] φ)
  | bexs {n : ℕ} {R : L.Rel 2} (t : Semiterm L ξ n) {φ : Semiformulaᵢ L ξ (n + 1)} :
    R ∈ ℬ.set → ℬ.Closure φ → ℬ.Closure (∃¹[.rel R ![#0, Rew.bShift t]] φ)

inductive PrenexHierarchy (ℬ : Boundingᵢ L) :
    Polarity → ℕ → {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | zero (Γ : Polarity) {n : ℕ} {φ : Semiformulaᵢ L ξ n} :
    ℬ.Closure φ → ℬ.PrenexHierarchy Γ 0 φ
  | sigma {s n : ℕ} {φ : Semiformulaᵢ L ξ (n + 1)} :
    ℬ.PrenexHierarchy 𝚷 s φ → ℬ.PrenexHierarchy 𝚺 (s + 1) (∃¹ φ)
  | pi {s n : ℕ} {φ : Semiformulaᵢ L ξ (n + 1)} :
    ℬ.PrenexHierarchy 𝚺 s φ → ℬ.PrenexHierarchy 𝚷 (s + 1) (∀¹ φ)
  | exs {s n : ℕ} {φ : Semiformulaᵢ L ξ (n + 1)} :
    ℬ.PrenexHierarchy 𝚺 (s + 1) φ → ℬ.PrenexHierarchy 𝚺 (s + 1) (∃¹ φ)
  | all {s n : ℕ} {φ : Semiformulaᵢ L ξ (n + 1)} :
    ℬ.PrenexHierarchy 𝚷 (s + 1) φ → ℬ.PrenexHierarchy 𝚷 (s + 1) (∀¹ φ)

variable {ℬ : Boundingᵢ L}

namespace Closure

attribute [simp, grind .] falsum rel

@[simp, grind =]
lemma and_iff {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure (φ ⋏ ψ) ↔ ℬ.Closure φ ∧ ℬ.Closure ψ :=
  ⟨fun | .and h₁ h₂ => ⟨h₁, h₂⟩, fun h ↦ .and h.1 h.2⟩

@[simp, grind =]
lemma or_iff {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure (φ ⋎ ψ) ↔ ℬ.Closure φ ∧ ℬ.Closure ψ :=
  ⟨fun | .or h₁ h₂ => ⟨h₁, h₂⟩, fun h ↦ .or h.1 h.2⟩

@[simp, grind =]
lemma imp_iff {φ ψ : Semiformulaᵢ L ξ n} : ℬ.Closure (φ 🡒 ψ) ↔ ℬ.Closure φ ∧ ℬ.Closure ψ :=
  ⟨fun | .imp h₁ h₂ => ⟨h₁, h₂⟩, fun h ↦ .imp h.1 h.2⟩

@[simp, grind .]
lemma verum : ℬ.Closure (⊤ : Semiformulaᵢ L ξ n) := .imp .falsum .falsum

@[simp, grind =]
lemma neg_iff {φ : Semiformulaᵢ L ξ n} : ℬ.Closure (∼φ) ↔ ℬ.Closure φ := by
  simp [Semiformulaᵢ.neg_def]

@[grind <=]
lemma rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) {φ : Semiformulaᵢ L ξ₁ n₁} (h : ℬ.Closure φ) :
    ℬ.Closure (ω ▹ φ) := by
  induction h generalizing n₂ with
  | ball t hR _ ih =>
    simpa [FirstOrder.ball, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
      using ball (ω t) hR (ih ω.q)
  | bexs t hR _ ih =>
    simpa [FirstOrder.bexs, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
      using bexs (ω t) hR (ih ω.q)
  | _ => simp [Semiformulaᵢ.rew_rel, *]

private lemma rel_preimage {ω : Rew L ξ₁ n₁ ξ₂ n₂} {R : L.Rel 2} {t : Semiterm L ξ₂ n₂}
    {χ : Semiformulaᵢ L ξ₁ (n₁ + 1)} (h : ω.q ▹ χ = .rel R ![#0, Rew.bShift t]) :
    ∃ u, χ = .rel R ![#0, Rew.bShift u] := by
  obtain ⟨v, h₂, rfl⟩ := Semiformulaᵢ.eq_rel_iff.mp h
  have h₀ : v 0 = #0 := (Rew.q_eq_zero_iff (ω := ω)).mp (by simpa using congrFun h₂ 0)
  have h₁ : ω.q (v 1) = Rew.bShift t := by simpa using congrFun h₂ 1
  obtain ⟨u, hu⟩ := Rew.positive_iff.mp <|
    (Rew.q_positive_iff (ω := ω)).mp (h₁ ▸ Rew.bShift_positive t)
  exact ⟨u, by rw [Matrix.fun_eq_vec_two v, h₀, hu]⟩

@[simp, grind =]
lemma rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformulaᵢ L ξ₁ n₁} :
    ℬ.Closure (ω ▹ φ) ↔ ℬ.Closure φ := by
  constructor
  · intro h
    generalize eq : ω ▹ φ = ψ at h
    induction h generalizing n₁ with
    | falsum => cases φ using Semiformulaᵢ.cases' <;> simp_all [Semiformulaᵢ.rew_rel]
    | rel r v =>
      obtain ⟨v, -, rfl⟩ := Semiformulaᵢ.eq_rel_iff.mp eq
      exact .rel r v
    | and _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := Semiformulaᵢ.eq_and_iff.mp eq
      exact .and (ih₁ h₁) (ih₂ h₂)
    | or _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := Semiformulaᵢ.eq_or_iff.mp eq
      exact .or (ih₁ h₁) (ih₂ h₂)
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, φ₂, h₁, h₂, rfl⟩ := Semiformulaᵢ.eq_imp_iff.mp eq
      exact .imp (ih₁ h₁) (ih₂ h₂)
    | ball t hR _ ih =>
      obtain ⟨_, h, rfl⟩ := Semiformulaᵢ.eq_all_iff.mp eq
      obtain ⟨_, φ, h₁, h₂, rfl⟩ := Semiformulaᵢ.eq_imp_iff.mp h
      obtain ⟨u, rfl⟩ := rel_preimage h₁
      exact .ball u hR (ih h₂)
    | bexs t hR _ ih =>
      obtain ⟨_, h, rfl⟩ := Semiformulaᵢ.eq_exs_iff.mp eq
      obtain ⟨_, φ, h₁, h₂, rfl⟩ := Semiformulaᵢ.eq_and_iff.mp h
      obtain ⟨u, rfl⟩ := rel_preimage h₁
      exact .bexs u hR (ih h₂)
  · exact rew ω

lemma toClassical [L.LT] {φ : Semiformulaᵢ L ξ n} (h : ℬᵢ[<, L].Closure φ) :
    ℬ[<, L].Closure φᶜ := by
  induction h with
  | ball t hR _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [FirstOrder.ball, Semiformula.Operator.lt_def]
      using Bounding.Closure.ball (ℬ := ℬ[<, L]) rfl (Rew.bShift_positive t) ih
  | bexs t hR _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [FirstOrder.bexs, Semiformula.Operator.lt_def]
      using Bounding.Closure.bexs (ℬ := ℬ[<, L]) rfl (Rew.bShift_positive t) ih
  | _ => simp [Semiformula.imp_eq, *]

end Closure

namespace PrenexHierarchy

@[simp, grind =]
lemma zero_iff {φ : Semiformulaᵢ L ξ n} : ℬ.PrenexHierarchy Γ 0 φ ↔ ℬ.Closure φ :=
  ⟨fun | .zero _ h => h, .zero Γ⟩

lemma sigma_succ_iff {φ : Semiformulaᵢ L ξ n} : ℬ.PrenexHierarchy 𝚺 (s + 1) φ ↔
    ∃ ψ, (ℬ.PrenexHierarchy 𝚷 s ψ ∨ ℬ.PrenexHierarchy 𝚺 (s + 1) ψ) ∧ φ = ∃¹ ψ := by
  constructor
  · rintro (_ | h | _ | h)
    · exact ⟨_, .inl h, rfl⟩
    · exact ⟨_, .inr h, rfl⟩
  · rintro ⟨_, h | h, rfl⟩
    · exact .sigma h
    · exact .exs h

lemma pi_succ_iff {φ : Semiformulaᵢ L ξ n} : ℬ.PrenexHierarchy 𝚷 (s + 1) φ ↔
    ∃ ψ, (ℬ.PrenexHierarchy 𝚺 s ψ ∨ ℬ.PrenexHierarchy 𝚷 (s + 1) ψ) ∧ φ = ∀¹ ψ := by
  constructor
  · rintro (_ | _ | h | _ | h)
    · exact ⟨_, .inl h, rfl⟩
    · exact ⟨_, .inr h, rfl⟩
  · rintro ⟨_, h | h, rfl⟩
    · exact .pi h
    · exact .all h

@[grind <=]
lemma rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) {φ : Semiformulaᵢ L ξ₁ n₁} (h : ℬ.PrenexHierarchy Γ s φ) :
    ℬ.PrenexHierarchy Γ s (ω ▹ φ) := by
  induction h generalizing n₂ with
  | zero Γ h => exact .zero Γ (h.rew ω)
  | sigma _ ih => simpa using .sigma (ih ω.q)
  | pi _ ih => simpa using .pi (ih ω.q)
  | exs _ ih => simpa using .exs (ih ω.q)
  | all _ ih => simpa using .all (ih ω.q)

@[simp, grind =]
lemma rew_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformulaᵢ L ξ₁ n₁} :
    ℬ.PrenexHierarchy Γ s (ω ▹ φ) ↔ ℬ.PrenexHierarchy Γ s φ := by
  constructor
  · intro h
    generalize eq : ω ▹ φ = ψ at h
    induction h generalizing n₁ with
    | zero Γ h => exact .zero Γ (Closure.rew_iff.mp (eq ▸ h))
    | sigma _ ih =>
      obtain ⟨φ, h, rfl⟩ := Semiformulaᵢ.eq_exs_iff.mp eq
      exact .sigma (ih h)
    | pi _ ih =>
      obtain ⟨φ, h, rfl⟩ := Semiformulaᵢ.eq_all_iff.mp eq
      exact .pi (ih h)
    | exs _ ih =>
      obtain ⟨φ, h, rfl⟩ := Semiformulaᵢ.eq_exs_iff.mp eq
      exact .exs (ih h)
    | all _ ih =>
      obtain ⟨φ, h, rfl⟩ := Semiformulaᵢ.eq_all_iff.mp eq
      exact .all (ih h)
  · exact rew ω

lemma toClassical [L.LT] {φ : Semiformulaᵢ L ξ n} (h : ℬᵢ[<, L].PrenexHierarchy Γ s φ) :
    ℬ[<, L].Hierarchy Γ s φᶜ := by
  induction h with
  | zero Γ h => exact .bounded _ _ _ h.toClassical
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih

end PrenexHierarchy

end Boundingᵢ

end FFL.FirstOrder
