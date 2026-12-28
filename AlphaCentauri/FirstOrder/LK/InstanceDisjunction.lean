module

public import AlphaCentauri.FirstOrder.LK.Instantiation
public import AlphaCentauri.FirstOrder.LK.Skolemization
public import Foundation.FirstOrder.LK.Hauptsatz

/-!
# Disjunctions of instances of existential formulas

An existential sentence with an open matrix is provable in first-order logic if and only if a finite
disjunction of instances of its matrix is a propositional tautology. A sentence reduces to such a
one by Skolemizing its negation.

- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder

open Language Semiformula Tarski

variable {L : Language} {n : ℕ}

namespace LK.Derivation

variable {Γ Δ : LK.Sequent L}

/-- The existential closure of a formula is derivable from finitely many of its instances. -/
def exsClosureMany (φ : Semiproposition L n) : (Γ : LK.Sequent L) →
    (l : List (Fin n → SyntacticTerm L)) →
      ⊢ᴸᴷ¹ Γ + (l.map (φ ⇜ ·) : Multiset (Proposition L)) → ⊢ᴸᴷ¹ Γ + ⦃∃¹* φ⦄
  | _, [], d => (d.cast (by simp)).weakening
  | Γ, t :: l, d =>
    contraction <| (exsClosureMany φ (Γ + ⦃∃¹* φ⦄) l <|
      (exsClosure (Γ := Γ + (l.map (φ ⇜ ·) : Multiset (Proposition L))) φ t <|
        d.cast (by simp [← Multiset.cons_coe, ← Multiset.add_atom_eq_cons, add_assoc])).cast).cast

/-- `ψ` turns into a formula of `I` whenever its leading existential quantifiers are instantiated by
terms. -/
private inductive InstancesIn (I : Set (Proposition L)) : Proposition L → Prop
  | of_mem {ψ : Proposition L} : ψ ∈ I → InstancesIn I ψ
  | exs {ψ : Semiproposition L 1} : (∀ t, InstancesIn I (ψ/[t])) → InstancesIn I (∃¹ ψ)

private lemma InstancesIn.exsClosure {I : Set (Proposition L)} {n : ℕ} {ψ : Semiproposition L n}
    (h : ∀ t : Fin n → SyntacticTerm L, InstancesIn I (ψ ⇜ t)) : InstancesIn I (∃¹* ψ) := by
  induction n with
  | zero => simpa using h ![]
  | succ n ih =>
    apply ih
    intro t
    suffices ∀ s, InstancesIn I (((Rew.subst t).q ▹ ψ)/[s]) by simpa using exs this
    intro s
    exact Rew.subst_q_app t s ψ ▸ h _

private lemma InstancesIn.mem_of_open {I : Set (Proposition L)} {ψ : Proposition L}
    (h : InstancesIn I ψ) (hψ : ψ.Open) : ψ ∈ I := by
  cases h with
  | of_mem h => exact h
  | exs => simp at hψ

private lemma InstancesIn.open_of_ne_exs {I : Set (Proposition L)} (hI : ∀ χ ∈ I, χ.Open)
    {ψ : Proposition L} (h : ψ.Open ∨ InstancesIn I ψ) (hψ : ∀ θ, ψ ≠ ∃¹ θ) : ψ.Open := by
  rcases h with h | h | h
  · exact h
  · exact hI _ h
  · exact absurd rfl <| hψ _

private lemma exists_add_of_forall_or {P : Proposition L → Prop}
    (h : ∀ χ ∈ Δ, P χ ∨ χ ∈ Γ) (d : ⊢ᴸᴷ¹ Δ) :
    ∃ Δ' : LK.Sequent L, (∀ χ ∈ Δ', P χ) ∧ Nonempty (⊢ᴸᴷ¹ Δ' + Γ) := by
  classical
  use Δ.filter (· ∉ Γ)
  and_intros
  · grind [Multiset.mem_filter]
  · exact ⟨d.contra default fun χ hχ ↦ by
      by_cases e : χ ∈ Γ <;> simp [e, hχ]⟩

private lemma exists_of_isCutFree {I : Set (Proposition L)} (hI : ∀ χ ∈ I, χ.Open) :
    {Γ : LK.Sequent L} → (d : ⊢ᴸᴷ¹ Γ) → d.IsCutFree → (∀ ψ ∈ Γ, ψ.Open ∨ InstancesIn I ψ) →
      ∃ Δ : LK.Sequent L, (∀ χ ∈ Δ, χ.Open ∧ (χ ∈ Γ ∨ χ ∈ I)) ∧ Nonempty (⊢ᴸᴷ¹ Δ)
  | _, identity r v, _, _ => ⟨_, by simp, ⟨identity r v⟩⟩
  | _, verum, _, _ => ⟨_, by simp, ⟨verum⟩⟩
  | _, cut dp dn, h, _ => absurd h <| IsCutFree.not_cut dp dn
  | _, contraction d, h, hΓ => by
    obtain ⟨Δ, hΔ, hd⟩ := exists_of_isCutFree hI d (by simpa using h) (by simp_all)
    exact ⟨Δ, by simp_all, hd⟩
  | _, weakening d, h, hΓ => by
    obtain ⟨Δ, hΔ, hd⟩ := exists_of_isCutFree hI d (by simpa using h) (by simp_all)
    exact ⟨Δ, by grind, hd⟩
  | _, or (Γ := Γ) (φ := φ) (ψ := ψ) d, h, hΓ => by
    have ho : φ.Open ∧ ψ.Open := by
      simpa using InstancesIn.open_of_ne_exs hI (hΓ (φ ⋎ ψ) (by simp)) (by simp)
    obtain ⟨Δ, hΔ, ⟨d⟩⟩ := exists_of_isCutFree hI d (by simpa using h) (by grind)
    obtain ⟨Δ', hΔ', ⟨d⟩⟩ := exists_add_of_forall_or (Γ := ⦃φ, ψ⦄)
      (P := fun χ ↦ χ.Open ∧ (χ ∈ Γ ∨ χ ∈ I)) (by grind) d
    exact ⟨Δ' + ⦃φ ⋎ ψ⦄, by grind [open_or], ⟨d.or⟩⟩
  | _, and (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂, h, hΓ => by
    classical
    have ho : φ.Open ∧ ψ.Open := by
      simpa using InstancesIn.open_of_ne_exs hI (hΓ (φ ⋏ ψ) (by simp)) (by simp)
    rw [isCutFree_and_iff] at h
    obtain ⟨Δ₁, h₁, ⟨d₁⟩⟩ := exists_of_isCutFree hI d₁ h.1 (by grind)
    obtain ⟨Δ₂, h₂, ⟨d₂⟩⟩ := exists_of_isCutFree hI d₂ h.2 (by grind)
    obtain ⟨Δ₁', h₁', ⟨d₁⟩⟩ := exists_add_of_forall_or (Γ := ⦃φ⦄)
      (P := fun χ ↦ χ.Open ∧ (χ ∈ Γ ∨ χ ∈ I)) (by grind) d₁
    obtain ⟨Δ₂', h₂', ⟨d₂⟩⟩ := exists_add_of_forall_or (Γ := ⦃ψ⦄)
      (P := fun χ ↦ χ.Open ∧ (χ ∈ Γ ∨ χ ∈ I)) (by grind) d₂
    exact ⟨Δ₁' + Δ₂' + ⦃φ ⋏ ψ⦄, by grind [open_and], ⟨tensor default default d₁ d₂⟩⟩
  | _, all (φ := φ) d, _, hΓ => by
    simpa using InstancesIn.open_of_ne_exs hI (hΓ (∀¹ φ) (by simp)) (by simp)
  | _, exs (Γ := Γ) (φ := φ) (t := t) d, h, hΓ => by
    have hφ : InstancesIn I (φ/[t]) := by
      rcases hΓ (∃¹ φ) (by simp) with h | h | h
      · simp at h
      · simpa using hI _ h
      · exact h t
    obtain ⟨Δ, hΔ, hd⟩ := exists_of_isCutFree hI d (by simpa using h) (by grind)
    exact ⟨Δ, by grind [InstancesIn.mem_of_open], hd⟩

end LK.Derivation

/-! ## Existential sentences -/

private lemma emb_exsClosure : {n : ℕ} → (φ : Semisentence L n) →
    (Rewriting.emb (∃¹* φ) : Proposition L) = ∃¹* (φ : Semiproposition L n)
  | 0, _ => rfl
  | _ + 1, φ => by simp [exsClosure_succ, emb_exsClosure (∃¹ φ)]

/-- An existential sentence with an open matrix is provable if and only if finitely many instances
of its matrix are derivable as a sequent. -/
theorem provable_exsClosure_iff_of_open {φ : Semisentence L n} (hφ : φ.Open) :
    (∅ : Theory L) ⊢ ∃¹* φ ↔ ∃ l : List (Fin n → SyntacticTerm L),
      Nonempty (⊢ᴸᴷ¹ (l.map ((φ : Semiproposition L n) ⇜ ·) : Multiset (Proposition L))) := by
  rw [Theory.Proof.empty_provable_iff_eprovable, LK.Proof.provable_def, emb_exsClosure]
  constructor
  · classical
    rintro ⟨d⟩
    obtain ⟨d, hd⟩ := LK.Derivation.Canonical.hauptsatz d
    let I : Set (Proposition L) := Set.range ((φ : Semiproposition L n) ⇜ ·)
    have hI : LK.Derivation.InstancesIn I (∃¹* (φ : Semiproposition L n)) :=
      .exsClosure fun t ↦ .of_mem ⟨t, rfl⟩
    obtain ⟨Δ, hΔ, ⟨d⟩⟩ := LK.Derivation.exists_of_isCutFree (I := I) (by simpa [I] using hφ) d hd
      (by simp [hI])
    have : ∀ χ ∈ Δ, ∃ t, (φ : Semiproposition L n) ⇜ t = χ := by
      intro χ hχ
      grind [LK.Derivation.InstancesIn.mem_of_open]
    choose! g hg using this
    have : Δ.map (fun χ ↦ (φ : Semiproposition L n) ⇜ g χ) = Δ := by
      simpa using Multiset.map_congr rfl hg
    exact ⟨Δ.toList.map g, ⟨d.cast (by simp [← Multiset.map_coe, Function.comp_def, this])⟩⟩
  · rintro ⟨l, ⟨d⟩⟩
    exact ⟨(LK.Derivation.exsClosureMany φ 0 l (d.cast (by simp))).cast (by simp)⟩

/-- The structure on the terms in which function symbols are interpreted by themselves, and `ν`
gives the truth values of the atomic formulas. -/
abbrev Tarski.Structure.ofAtoms (ν : ∀ k, L.Rel k → (Fin k → SyntacticTerm L) → Prop) :
    Structure L (SyntacticTerm L) where
  func _ f v := .func f v
  rel k r v := ν k r v

/-- For a sequent of open formulas: its disjunction is a tautology of propositional logic, that is,
true under every assignment `ν` of truth values to the atomic formulas. -/
def LK.Sequent.IsTautology (Γ : LK.Sequent L) : Prop :=
  ∀ ν, ∃ φ ∈ Γ, φ.Evalf (s := .ofAtoms ν) (&·)

section

variable {M : Type*} [s : Structure L M] {ξ : Type*} (f : ℕ → M) {e : Fin n → SyntacticTerm L}
  {ε : ξ → SyntacticTerm L}

private lemma val_val_ofAtoms {ν} (t : Semiterm L ξ n) :
    (t.val (s := .ofAtoms ν) e ε).val ![] f =
      t.val (Semiterm.val ![] f ∘ e) (Semiterm.val ![] f ∘ ε) := by
  induction t with
  | bvar | fvar => rfl
  | func g _ ih => exact congrArg (s.func g) <| funext ih

private lemma eval_ofAtoms {φ : Semiformula L ξ n} (h : φ.Open) :
    φ.Eval (s := .ofAtoms fun _ r v ↦ s.rel r (Semiterm.val ![] f ∘ v)) e ε ↔
      φ.Eval (Semiterm.val ![] f ∘ e) (Semiterm.val ![] f ∘ ε) := by
  induction φ using rec' with
  | hrel r v => exact iff_of_eq <| congrArg (s.rel r) <| funext fun i ↦ val_val_ofAtoms f (v i)
  | hnrel r v =>
    exact not_congr <| iff_of_eq <| congrArg (s.rel r) <| funext fun i ↦ val_val_ofAtoms f (v i)
  | _ => simp_all

end

/-- An existential sentence with an open matrix is provable if and only if some finite disjunction
of instances of its matrix is a tautology. -/
theorem provable_exsClosure_iff_isTautology {φ : Semisentence L n} (hφ : φ.Open) :
    (∅ : Theory L) ⊢ ∃¹* φ ↔ ∃ l : List (Fin n → SyntacticTerm L),
      LK.Sequent.IsTautology
        (l.map ((φ : Semiproposition L n) ⇜ ·) : Multiset (Proposition L)) := by
  constructor
  · intro h
    obtain ⟨l, ⟨d⟩⟩ := (provable_exsClosure_iff_of_open hφ).mp h
    exact ⟨l, fun ν ↦ d.sound (s := .ofAtoms ν) _⟩
  · rintro ⟨l, h⟩
    apply Theory.Proof.complete.{_, 0}
    apply consequence_iff.mpr
    intro M _ s _
    let f : ℕ → M := fun _ ↦ Classical.arbitrary M
    obtain ⟨_, hψ, h⟩ := h fun _ r v ↦ s.rel r (Semiterm.val ![] f ∘ v)
    obtain ⟨t, -, rfl⟩ := by simpa using hψ
    have : ∃ e : Fin n → M, φ.Evalb e :=
      ⟨_, by simpa using (eval_ofAtoms f (by simpa using hφ)).mp h⟩
    simpa [models_iff] using this

/-! ## Arbitrary sentences -/

namespace Semiformula

/-- The matrix of the Herbrand normal form of `σ`. -/
def herbrandMatrix (σ : Sentence L) : (m : ℕ) × Semisentence (L.add L.skolemFunction₁) m :=
  ⟨_, ∼((∼σ).prenex.skolemMatrix (m := 0) ![]).2⟩

/-- The Herbrand normal form of `σ`: the existential closure of the negated matrix of the Skolem
normal form of `∼σ`. -/
def herbrandize (σ : Sentence L) : Sentence (L.add L.skolemFunction₁) :=
  ∃¹* σ.herbrandMatrix.2

lemma open_herbrandMatrix (σ : Sentence L) : σ.herbrandMatrix.2.Open :=
  open_neg.mpr <| open_skolemMatrix (isPrenex_prenex _) _

@[simp]
lemma neg_herbrandize (σ : Sentence L) : ∼σ.herbrandize = (∼σ).skolemize := by
  simp [skolemize, herbrandize, herbrandMatrix]

end Semiformula

variable {σ : Sentence L}

/-- The Herbrand normal form of a sentence is provable if and only if the sentence is. -/
theorem provable_herbrandize_iff :
    (∅ : Theory (L.add L.skolemFunction₁)) ⊢ σ.herbrandize ↔ (∅ : Theory L) ⊢ σ := by
  have h {K : Language} (τ : Sentence K) :
      (∅ : Theory K) ⊢ τ ↔ (insert (∼τ) ∅ : Theory K) ⊢ ⊥ :=
    Entailment.provable_iff_inconsistent_adjoin.trans Entailment.inconsistent_iff_provable_bot
  rw [h, h, ← Theory.provable_skolemize_iff (T := insert (∼σ) ∅)]
  simp [Theory.skolemize]

/-- A sentence is provable if and only if some finite disjunction of instances of the matrix of its
Herbrand normal form is a tautology. -/
theorem provable_iff_isTautology : (∅ : Theory L) ⊢ σ ↔
    ∃ l : List (Fin σ.herbrandMatrix.1 → SyntacticTerm (L.add L.skolemFunction₁)),
      LK.Sequent.IsTautology (l.map ((σ.herbrandMatrix.2 : Semiproposition _ _) ⇜ ·) :
        Multiset (Proposition (L.add L.skolemFunction₁))) :=
  provable_herbrandize_iff.symm.trans <| provable_exsClosure_iff_isTautology σ.open_herbrandMatrix

/-- Herbrand's theorem. -/
alias herbrand := provable_iff_isTautology

end FFL.FirstOrder
