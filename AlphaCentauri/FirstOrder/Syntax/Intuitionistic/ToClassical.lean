module

public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import Foundation.FirstOrder.LJ.Basic
public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew
public import Foundation.FirstOrder.Syntax.Classical.BoundingHierarchy

@[expose] public section
/-!
# Classical reading of intuitionistic formulas

`φᶜ` reads an intuitionistic formula `φ` as a classical one. A formula is coherent when
it is built from atomic formulas, `⊥` and `⊤` by `⋏`, `⋎` and `∃`; `φ.HasCoherentAntecedents` says
that the antecedent of every implication in `φ` is coherent. `φ.IsCoherentImplication` says that
`φ` is built from coherent formulas by `⋏`, `∀` and implications with coherent antecedents.
-/

namespace FFL.FirstOrder

variable {L : Language} {ξ : Type*}

namespace Semiformulaᵢ

/-- The classical reading `φᶜ` of an intuitionistic formula `φ`, with `🡒` read as classical
implication. -/
def toClassical : {n : ℕ} → Semiformulaᵢ L ξ n → Semiformula L ξ n
  | _, .falsum => ⊥
  | _, .rel r v => .rel r v
  | _, .and φ ψ => φ.toClassical ⋏ ψ.toClassical
  | _, .or φ ψ => φ.toClassical ⋎ ψ.toClassical
  | _, .imp φ ψ => φ.toClassical 🡒 ψ.toClassical
  | _, .all φ => ∀¹ φ.toClassical
  | _, .exs φ => ∃¹ φ.toClassical

@[inherit_doc]
scoped[FFL.FirstOrder] postfix:max "ᶜ" => Semiformulaᵢ.toClassical

section toClassical

variable {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n}

@[simp, grind =]
lemma toClassical_falsum : (⊥ : Semiformulaᵢ L ξ n)ᶜ = ⊥ := rfl

@[simp, grind =]
lemma toClassical_rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel r v)ᶜ = .rel r v := rfl

@[simp, grind =]
lemma toClassical_and : (φ ⋏ ψ)ᶜ = φᶜ ⋏ ψᶜ := rfl

@[simp, grind =]
lemma toClassical_or : (φ ⋎ ψ)ᶜ = φᶜ ⋎ ψᶜ := rfl

@[simp, grind =]
lemma toClassical_imp : (φ 🡒 ψ)ᶜ = φᶜ 🡒 ψᶜ := rfl

@[simp, grind =]
lemma toClassical_verum : (⊤ : Semiformulaᵢ L ξ n)ᶜ = ⊥ 🡒 ⊥ := rfl

@[simp, grind =]
lemma toClassical_neg : (∼φ)ᶜ = φᶜ 🡒 ⊥ := rfl

@[simp, grind =]
lemma toClassical_iff : (φ 🡘 ψ)ᶜ = φᶜ 🡘 ψᶜ := rfl

@[simp, grind =]
lemma toClassical_all (φ : Semiformulaᵢ L ξ (n + 1)) : (∀¹ φ)ᶜ = ∀¹ φᶜ :=
  rfl

@[simp, grind =]
lemma toClassical_exs (φ : Semiformulaᵢ L ξ (n + 1)) : (∃¹ φ)ᶜ = ∃¹ φᶜ :=
  rfl

lemma toClassical_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂)
    (φ : Semiformulaᵢ L ξ₁ n₁) : (ω ▹ φ)ᶜ = ω ▹ φᶜ := by
  induction φ using rec' generalizing n₂ <;>
    simp [rew_rel, Function.comp_def, *]

@[simp, grind =]
lemma toClassical_allClosure (φ : Semiformulaᵢ L ξ n) : (∀¹* φ)ᶜ = ∀¹* φᶜ := by
  induction n with
  | zero => simp
  | succ n ih => simp [allClosure_succ, ih]

@[simp, grind =]
lemma toClassical_subst {k : ℕ} (φ : Semiformulaᵢ L ξ k) (w : Fin k → Semiterm L ξ n) :
    (φ ⇜ w)ᶜ = φᶜ ⇜ w := toClassical_rew _ _

@[simp, grind =]
lemma toClassical_free (φ : Semipropositionᵢ L (n + 1)) :
    (Rewriting.free φ)ᶜ = Rewriting.free φᶜ := toClassical_rew _ _

@[simp, grind =]
lemma toClassical_shift (φ : Semipropositionᵢ L n) :
    (Rewriting.shift φ)ᶜ = Rewriting.shift φᶜ := toClassical_rew _ _

@[simp, grind =]
lemma toClassical_emb (φ : Semisentenceᵢ L n) :
    (Rewriting.emb φ : Semipropositionᵢ L n)ᶜ = Rewriting.emb φᶜ :=
  toClassical_rew _ _

@[simp, grind =]
lemma open_toClassical : φᶜ.Open ↔ φ.Open := by
  induction φ using rec' <;> simp [*]

end toClassical

/-- A formula built from atomic formulas, `⊥` and `⊤` by `⋏`, `⋎` and `∃`. -/
inductive IsCoherent : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | falsum : IsCoherent ⊥
  | verum : IsCoherent ⊤
  | rel {n k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : IsCoherent (rel r v)
  | and {φ ψ} : IsCoherent φ → IsCoherent ψ → IsCoherent (φ ⋏ ψ)
  | or {φ ψ} : IsCoherent φ → IsCoherent ψ → IsCoherent (φ ⋎ ψ)
  | exs {φ} : IsCoherent φ → IsCoherent (∃¹ φ)

/-- The antecedent of every implication is coherent. -/
inductive HasCoherentAntecedents : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | falsum : HasCoherentAntecedents ⊥
  | rel {n k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) : HasCoherentAntecedents (rel r v)
  | and {φ ψ} : HasCoherentAntecedents φ → HasCoherentAntecedents ψ →
      HasCoherentAntecedents (φ ⋏ ψ)
  | or {φ ψ} : HasCoherentAntecedents φ → HasCoherentAntecedents ψ →
      HasCoherentAntecedents (φ ⋎ ψ)
  | imply {φ ψ} : IsCoherent φ → HasCoherentAntecedents ψ → HasCoherentAntecedents (φ 🡒 ψ)
  | all {φ} : HasCoherentAntecedents φ → HasCoherentAntecedents (∀¹ φ)
  | exs {φ} : HasCoherentAntecedents φ → HasCoherentAntecedents (∃¹ φ)

/-- A formula built from coherent formulas by `⋏`, `∀` and implications with coherent
antecedents. -/
inductive IsCoherentImplication : {n : ℕ} → Semiformulaᵢ L ξ n → Prop
  | of_isCoherent {φ} : IsCoherent φ → IsCoherentImplication φ
  | and {φ ψ} : IsCoherentImplication φ → IsCoherentImplication ψ → IsCoherentImplication (φ ⋏ ψ)
  | imply {φ ψ} : IsCoherent φ → IsCoherentImplication ψ → IsCoherentImplication (φ 🡒 ψ)
  | all {φ} : IsCoherentImplication φ → IsCoherentImplication (∀¹ φ)

attribute [simp, grind .] IsCoherent.falsum IsCoherent.verum IsCoherent.rel
  HasCoherentAntecedents.falsum HasCoherentAntecedents.rel

namespace IsCoherent

variable {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n}

@[simp, grind =]
lemma and_iff : (φ ⋏ ψ).IsCoherent ↔ φ.IsCoherent ∧ ψ.IsCoherent :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .and hφ hψ⟩

@[simp, grind =]
lemma or_iff : (φ ⋎ ψ).IsCoherent ↔ φ.IsCoherent ∧ ψ.IsCoherent :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .or hφ hψ⟩

@[simp, grind =]
lemma exs_iff {φ : Semiformulaᵢ L ξ (n + 1)} : (∃¹ φ).IsCoherent ↔ φ.IsCoherent :=
  ⟨by rintro ⟨⟩; simp_all, .exs⟩

@[simp, grind .]
lemma not_all {φ : Semiformulaᵢ L ξ (n + 1)} : ¬(∀¹ φ).IsCoherent := by rintro ⟨⟩

@[simp, grind ←]
lemma conj {k : ℕ} {v : Fin k → Semiformulaᵢ L ξ n} (h : ∀ i, (v i).IsCoherent) :
    (Matrix.conj v).IsCoherent := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (h 0) (ih fun i ↦ h i.succ)

@[grind →]
lemma eq_verum_of_imp (h : (φ 🡒 ψ).IsCoherent) : φ = ⊥ ∧ ψ = ⊥ := by
  rcases h with ⟨⟩ | ⟨⟩; exact ⟨rfl, rfl⟩

@[simp, grind =]
lemma rew_iff {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {φ : Semiformulaᵢ L ξ₁ n₁} : (ω ▹ φ).IsCoherent ↔ φ.IsCoherent := by
  induction φ using rec' generalizing n₂ with
  | hImp φ ψ =>
    constructor
    · intro h
      obtain ⟨hφ, hψ⟩ := eq_verum_of_imp (φ := ω ▹ φ) (ψ := ω ▹ ψ) h
      cases φ using cases' <;> cases ψ using cases' <;>
        first | exact .verum | simp [rew_rel] at hφ hψ
    · intro h
      obtain ⟨rfl, rfl⟩ := eq_verum_of_imp h
      exact .verum
  | _ => simp [rew_rel, *]

lemma exists_toIntuitionistic_eq (ℬ : Bounding L) (hφ : φ.IsCoherent) :
    ∃ ψ : Semiformula L ξ n, ℬ.Hierarchy 𝚺 1 ψ ∧ ψⁱ = φ := by
  induction hφ with
  | falsum => exact ⟨⊥, by simp⟩
  | verum => exact ⟨⊤, by simp⟩
  | rel r v => exact ⟨.rel r v, by simp⟩
  | and _ _ ihφ ihψ =>
    obtain ⟨φ, hφ, rfl⟩ := ihφ
    obtain ⟨ψ, hψ, rfl⟩ := ihψ
    exact ⟨φ ⋏ ψ, by simp [hφ, hψ]⟩
  | or _ _ ihφ ihψ =>
    obtain ⟨φ, hφ, rfl⟩ := ihφ
    obtain ⟨ψ, hψ, rfl⟩ := ihψ
    exact ⟨φ ⋎ ψ, by simp [hφ, hψ]⟩
  | exs _ ih =>
    obtain ⟨φ, hφ, rfl⟩ := ih
    exact ⟨∃¹ φ, hφ.exs, by simp⟩

end IsCoherent

namespace HasCoherentAntecedents

variable {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n}

@[simp, grind =]
lemma and_iff :
    (φ ⋏ ψ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents ∧ ψ.HasCoherentAntecedents :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .and hφ hψ⟩

@[simp, grind =]
lemma or_iff :
    (φ ⋎ ψ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents ∧ ψ.HasCoherentAntecedents :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .or hφ hψ⟩

@[simp, grind =]
lemma imp_iff :
    (φ 🡒 ψ).HasCoherentAntecedents ↔ φ.IsCoherent ∧ ψ.HasCoherentAntecedents :=
  ⟨by rintro ⟨⟩; simp_all, by rintro ⟨hφ, hψ⟩; exact .imply hφ hψ⟩

@[simp, grind =]
lemma all_iff {φ : Semiformulaᵢ L ξ (n + 1)} :
    (∀¹ φ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents :=
  ⟨by rintro ⟨⟩; simp_all, .all⟩

@[simp, grind =]
lemma exs_iff {φ : Semiformulaᵢ L ξ (n + 1)} :
    (∃¹ φ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents :=
  ⟨by rintro ⟨⟩; simp_all, .exs⟩

@[simp, grind =]
lemma rew_iff {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {φ : Semiformulaᵢ L ξ₁ n₁} : (ω ▹ φ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents := by
  induction φ using rec' generalizing n₂ <;> simp [rew_rel, *]

@[simp, grind =]
lemma allClosure_iff {k : ℕ} {φ : Semiformulaᵢ L ξ k} :
    (∀¹* φ).HasCoherentAntecedents ↔ φ.HasCoherentAntecedents := by
  induction k with
  | zero => simp
  | succ k ih => simp [allClosure_succ, ih]

end HasCoherentAntecedents

@[grind →]
lemma IsCoherent.hasCoherentAntecedents {n : ℕ} {φ : Semiformulaᵢ L ξ n} (h : φ.IsCoherent) :
    φ.HasCoherentAntecedents := by
  induction h with
  | verum => exact .imply .falsum .falsum
  | _ => simp [*]

@[grind →]
lemma IsCoherentImplication.hasCoherentAntecedents {n : ℕ} {φ : Semiformulaᵢ L ξ n}
    (h : φ.IsCoherentImplication) : φ.HasCoherentAntecedents := by
  induction h with
  | of_isCoherent h => exact h.hasCoherentAntecedents
  | _ => simp [*]

namespace IsCoherentImplication

variable {n : ℕ} {φ ψ : Semiformulaᵢ L ξ n}

@[simp, grind .]
lemma falsum : (⊥ : Semiformulaᵢ L ξ n).IsCoherentImplication := .of_isCoherent .falsum

@[simp, grind .]
lemma verum : (⊤ : Semiformulaᵢ L ξ n).IsCoherentImplication := .of_isCoherent .verum

@[simp, grind .]
lemma rel {k : ℕ} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel r v).IsCoherentImplication := .of_isCoherent (.rel r v)

@[simp, grind =]
lemma and_iff :
    (φ ⋏ ψ).IsCoherentImplication ↔ φ.IsCoherentImplication ∧ ψ.IsCoherentImplication :=
  ⟨by
    rintro (h | _)
    · obtain ⟨hφ, hψ⟩ := IsCoherent.and_iff.mp h
      exact ⟨.of_isCoherent hφ, .of_isCoherent hψ⟩
    · exact ⟨‹_›, ‹_›⟩,
  fun ⟨hφ, hψ⟩ ↦ .and hφ hψ⟩

@[simp, grind =]
lemma or_iff : (φ ⋎ ψ).IsCoherentImplication ↔ φ.IsCoherent ∧ ψ.IsCoherent :=
  ⟨fun | .of_isCoherent h => IsCoherent.or_iff.mp h,
  fun ⟨hφ, hψ⟩ ↦ .of_isCoherent <| .or hφ hψ⟩

@[simp, grind =]
lemma imp_iff :
    (φ 🡒 ψ).IsCoherentImplication ↔ φ.IsCoherent ∧ ψ.IsCoherentImplication :=
  ⟨by
    rintro (h | _)
    · obtain ⟨rfl, rfl⟩ := IsCoherent.eq_verum_of_imp h
      exact ⟨.falsum, falsum⟩
    · exact ⟨‹_›, ‹_›⟩,
  fun ⟨hφ, hψ⟩ ↦ .imply hφ hψ⟩

@[simp, grind =]
lemma all_iff {φ : Semiformulaᵢ L ξ (n + 1)} :
    (∀¹ φ).IsCoherentImplication ↔ φ.IsCoherentImplication :=
  ⟨by
    rintro (h | _)
    · exact (IsCoherent.not_all h).elim
    · assumption,
  .all⟩

@[simp, grind =]
lemma exs_iff {φ : Semiformulaᵢ L ξ (n + 1)} : (∃¹ φ).IsCoherentImplication ↔ φ.IsCoherent :=
  ⟨fun | .of_isCoherent h => IsCoherent.exs_iff.mp h, fun h ↦ .of_isCoherent <| .exs h⟩

@[simp, grind =]
lemma allClosure_iff {k : ℕ} {φ : Semiformulaᵢ L ξ k} :
    (∀¹* φ).IsCoherentImplication ↔ φ.IsCoherentImplication := by
  induction k with
  | zero => simp
  | succ k ih => simp [allClosure_succ, ih]

end IsCoherentImplication

end Semiformulaᵢ

@[simp, grind .]
lemma Semiformula.hasCoherentAntecedents_toIntuitionistic {n : ℕ} (φ : Semiformula L ξ n) :
    φⁱ.HasCoherentAntecedents := by
  induction φ using Semiformula.rec' with
  | hverum => exact Semiformulaᵢ.IsCoherent.verum.hasCoherentAntecedents
  | _ => simp [Semiformulaᵢ.neg_def, *]

/-- The theory of the classical readings of the axioms of `T`. -/
def Theoryᵢ.toClassical (T : Theoryᵢ L) : Theory L := Semiformulaᵢ.toClassical '' T

end FFL.FirstOrder
