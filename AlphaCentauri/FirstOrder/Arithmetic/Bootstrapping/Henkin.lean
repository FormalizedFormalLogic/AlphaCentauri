module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Substitution
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Arithmetic.HFS.Vec
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Henkin completion inside `𝗣𝗔`

## References

- [Lin97, Theorem 6.4]
- [HP98, Theorem I.4.25]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bounding

variable {V : Type*} [ORingStructure V]

section PairingAssignment

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b b' s s₁ s₂ x x' pr : V}

def ppair (x b : V) : V := (x + b) * (x + b) + b + 1

lemma ppair_lt_ppair (h : x + b < x' + b') : ppair x b < ppair x' b' := by
  have h1 : x + b + 1 ≤ x' + b' := lt_iff_succ_le.mp h
  have h2 : (x + b + 1) * (x + b + 1) ≤ (x' + b') * (x' + b') := mul_self_le_mul_self (by simp) h1
  unfold ppair
  have : b ≤ x + b := le_add_self
  have h3 : (x + b) * (x + b) + b + 1 ≤ (x + b + 1) * (x + b + 1) := by
    calc (x + b) * (x + b) + b + 1 ≤ (x + b) * (x + b) + (x + b) + 1 := by gcongr
      _ ≤ _ := by
        have : (x + b + 1) * (x + b + 1) = (x + b) * (x + b) + (x + b) + (x + b + 1) := by grind
        rw [this]; gcongr; exact le_add_self
  have : (x' + b') * (x' + b') < (x' + b') * (x' + b') + b' + 1 := by
    rw [add_assoc]; exact lt_add_of_pos_right _ (by simp)
  exact lt_of_le_of_lt (h3.trans h2) this

@[simp]
lemma ppair_inj : ppair x b = ppair x' b' ↔ x = x' ∧ b = b' := by
  constructor
  · intro h
    rcases lt_trichotomy (x + b) (x' + b') with hl | he | hg
    · exact absurd h (ppair_lt_ppair hl).ne
    · obtain rfl : b = b' := by simpa [ppair, he] using h
      exact ⟨by simpa using he, rfl⟩
    · exact absurd h (ppair_lt_ppair hg).ne'
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
lemma lt_ppair_right (x b : V) : b < ppair x b := by
  unfold ppair
  exact lt_succ_iff_le.mpr le_add_self

@[simp]
lemma lt_ppair_left (x b : V) : x < ppair x b := by
  unfold ppair
  rcases eq_zero_or_pos (x + b) with (h | h)
  · have : x = 0 := (add_eq_zero_iff_of_nonneg zero_le zero_le |>.mp h).1
    simp [this]
  · have h1 : x + b ≤ (x + b) * (x + b) := le_mul_of_one_le_left zero_le (pos_iff_one_le.mp h)
    have h2 : x ≤ x + b := le_self_add
    exact lt_succ_iff_le.mpr (le_add_right (h2.trans h1))

@[simp]
lemma ppair_ne_zero (x b : V) : ppair x b ≠ 0 := by simp [ppair]

def _root_.FFL.FirstOrder.Arithmetic.ppairDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “y x b. y = (x + b) * (x + b) + b + 1”

instance ppair_defined : 𝚺ᴬ₀-Function₂ (ppair : V → V → V) via ppairDef := .mk fun v ↦ by
  simp [ppairDef, ppair]

instance ppair_definable : 𝚺ᴬ₀-Function₂ (ppair : V → V → V) := ppair_defined.to_definable

instance ppair_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (ppair : V → V → V) := ppair_definable.of_zero

def IsPPair (a : V) : Prop := ∃ x ≤ a, ∃ b ≤ a, a = ppair x b

lemma isPPair_ppair (x b : V) : IsPPair (ppair x b) :=
  ⟨x, (lt_ppair_left x b).le, b, (lt_ppair_right x b).le, rfl⟩

lemma isPPair_iff : IsPPair a ↔ ∃ x b, a = ppair x b :=
  ⟨fun ⟨x, _, b, _, h⟩ ↦ ⟨x, b, h⟩, fun ⟨x, b, h⟩ ↦ h ▸ isPPair_ppair x b⟩

def _root_.FFL.FirstOrder.Arithmetic.isPPairDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma “a. ∃ x <⁺ a, ∃ b <⁺ a, !ppairDef a x b”

instance isPPair_defined : 𝚺ᴬ₀-Predicate (IsPPair : V → Prop) via isPPairDef := .mk fun v ↦ by
  simp [isPPairDef, IsPPair]

instance isPPair_definable : 𝚺ᴬ₀-Predicate (IsPPair : V → Prop) := isPPair_defined.to_definable

instance isPPair_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Predicate (IsPPair : V → Prop) := isPPair_definable.of_zero

namespace Dec

def Phi (C : Set V) (pr : V) : Prop :=
  (∃ a, pr = ⟪a, 0⟫ ∧ ¬IsPPair a) ∨ (∃ x b s, pr = ⟪ppair x b, x ∷ s⟫ ∧ ⟪b, s⟫ ∈ C)

private lemma phi_iff (C pr : V) :
    Phi {x | x ∈ C} pr ↔
    (∃ a ≤ pr, pr = ⟪a, 0⟫ ∧ ¬IsPPair a) ∨
    (∃ x ≤ pr, ∃ b ≤ pr, ∃ s ≤ pr, ∃ pb ≤ pr, pb = ppair x b ∧ ∃ xs ≤ pr, xs = x ∷ s ∧
      pr = ⟪pb, xs⟫ ∧ ∃ bs < C, bs = ⟪b, s⟫ ∧ bs ∈ C) := by
  constructor
  · rintro (⟨a, rfl, h⟩ | ⟨x, b, s, rfl, hC⟩)
    · left; use a; simp [h]
    · have hpb : ppair x b ≤ ⟪ppair x b, x ∷ s⟫ := le_pair_left _ _
      have hxs : x ∷ s ≤ ⟪ppair x b, x ∷ s⟫ := le_pair_right _ _
      right
      exact ⟨x, (lt_ppair_left x b).le.trans hpb, b, (lt_ppair_right x b).le.trans hpb,
        s, (lt_adjoin' x s).le.trans hxs, ppair x b, hpb, rfl, x ∷ s, hxs, rfl, rfl,
        _, lt_of_mem hC, rfl, hC⟩
  · rintro (⟨a, _, rfl, h⟩ | ⟨x, _, b, _, s, _, pb, _, rfl, xs, _, rfl, rfl, bs, _, rfl, hC⟩)
    · left; use a
    · right; use x, b, s; exact ⟨rfl, hC⟩

def blueprint : Fixpoint.Blueprint 0 where
  core := .ofZero
    (.mkSigma “pr C.
    (∃ a <⁺ pr, !pairDef pr a 0 ∧ ¬!isPPairDef a) ∨
    (∃ x <⁺ pr, ∃ b <⁺ pr, ∃ s <⁺ pr, ∃ pb <⁺ pr, !ppairDef pb x b ∧ ∃ xs <⁺ pr, !adjoinDef xs x s ∧
      !pairDef pr pb xs ∧ ∃ bs < C, !pairDef bs b s ∧ bs ∈ C)”
    (by simp))
    _

def construction : Fixpoint.Construction V blueprint where
  Φ := fun _ ↦ Phi
  defined := .of_zero <| .mk fun v ↦ by simp [phi_iff]
  monotone := by
    rintro C C' hC _ x (h | ⟨x, b, s, rfl, h⟩)
    · left; exact h
    · right; use x, b, s; exact ⟨rfl, hC h⟩

instance : construction.Finite V where
  finite := by
    rintro C v pr (h | ⟨x, b, s, rfl, h⟩)
    · use 0; exact .inl h
    · use ⟪b, s⟫ + 1; exact .inr ⟨x, b, s, rfl, h, by simp⟩

def Graph : V → Prop := construction.Fixpoint ![]

def graphDef : 𝚺ᴬ₁.Semisentence 1 := blueprint.fixpointDef

instance graph_defined : 𝚺ᴬ₁-Predicate (Graph : V → Prop) via graphDef :=
  construction.fixpoint_defined

instance graph_definable : 𝚺ᴬ₁-Predicate (Graph : V → Prop) := graph_defined.to_definable

lemma graph_case :
    Graph pr ↔
    (∃ a, pr = ⟪a, 0⟫ ∧ ¬IsPPair a) ∨ (∃ x b s, pr = ⟪ppair x b, x ∷ s⟫ ∧ Graph ⟪b, s⟫) :=
  construction.case

lemma graph_of_not_isPPair (h : ¬IsPPair a) : Graph ⟪a, s⟫ ↔ s = 0 := by
  constructor
  · intro hg
    rcases graph_case.mp hg with (⟨a', h', _⟩ | ⟨x, b, s', h', _⟩)
    · simpa using (show a = a' ∧ s = 0 by simpa using h').2
    · exact absurd ((show a = ppair x b ∧ s = x ∷ s' by simpa using h').1 ▸ isPPair_ppair x b) h
  · rintro rfl; exact graph_case.mpr <| Or.inl ⟨a, rfl, h⟩

lemma graph_ppair : Graph ⟪ppair x b, s⟫ ↔ ∃ s', s = x ∷ s' ∧ Graph ⟪b, s'⟫ := by
  constructor
  · intro hg
    rcases graph_case.mp hg with (⟨a, h, hn⟩ | ⟨x', b', s', h, hs⟩)
    · exact absurd ((show ppair x b = a ∧ s = 0 by simpa using h).1 ▸ isPPair_ppair x b) hn
    · rcases show ppair x b = ppair x' b' ∧ s = x' ∷ s' by simpa using h with ⟨h1, rfl⟩
      rcases ppair_inj.mp h1 with ⟨rfl, rfl⟩
      use s'
  · rintro ⟨s', rfl, hs⟩
    exact graph_case.mpr <| .inr ⟨x, b, s', rfl, hs⟩

lemma graph_exists (a : V) : ∃ s, Graph ⟪a, s⟫ := by
  induction a using ISigma1.sigma1_order_induction
  · definability
  case ind a ih =>
    by_cases ha : IsPPair a
    · rcases isPPair_iff.mp ha with ⟨x, b, rfl⟩
      rcases ih b (lt_ppair_right x b) with ⟨s, hs⟩
      use x ∷ s
      exact graph_ppair.mpr ⟨s, rfl, hs⟩
    · use 0
      exact (graph_of_not_isPPair ha).mpr rfl

lemma graph_unique : Graph ⟪a, s₁⟫ → Graph ⟪a, s₂⟫ → s₁ = s₂ := by
  induction a using ISigma1.pi1_order_induction generalizing s₁ s₂
  · definability
  case ind a ih =>
    intro h₁ h₂
    by_cases ha : IsPPair a
    · rcases isPPair_iff.mp ha with ⟨x, b, rfl⟩
      rcases graph_ppair.mp h₁ with ⟨t₁, rfl, ht₁⟩
      rcases graph_ppair.mp h₂ with ⟨t₂, rfl, ht₂⟩
      rw [ih b (lt_ppair_right x b) ht₁ ht₂]
    · rw [(graph_of_not_isPPair ha).mp h₁, (graph_of_not_isPPair ha).mp h₂]

lemma graph_existsUnique (a : V) : ∃! s, Graph ⟪a, s⟫ := by
  rcases graph_exists a with ⟨s, hs⟩
  exact ExistsUnique.intro s hs (fun t ht ↦ graph_unique ht hs)

end Dec

open Dec

noncomputable def dec (a : V) : V := Classical.choose! (graph_existsUnique a)

lemma dec_graph (a : V) : Graph ⟪a, dec a⟫ := Classical.choose!_spec (graph_existsUnique a)

lemma dec_eq_of_graph (h : Graph ⟪a, s⟫) : dec a = s :=
  graph_unique (dec_graph a) h

@[simp]
lemma dec_ppair (x b : V) : dec (ppair x b) = x ∷ dec b :=
  dec_eq_of_graph (graph_ppair.mpr ⟨dec b, rfl, dec_graph b⟩)

lemma dec_of_not_isPPair (h : ¬IsPPair a) : dec a = 0 :=
  dec_eq_of_graph ((graph_of_not_isPPair h).mpr rfl)

@[simp]
lemma dec_zero : dec (0 : V) = 0 :=
  dec_of_not_isPPair fun h ↦ by
    rcases isPPair_iff.mp h with ⟨x, b, h⟩
    exact ppair_ne_zero x b h.symm

def _root_.FFL.FirstOrder.Arithmetic.decGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “y a. ∃ pr, !pairDef pr a y ∧ !Dec.graphDef pr”

instance dec_defined : 𝚺ᴬ₁-Function₁ (dec : V → V) via decGraph := .mk fun v ↦ by
  suffices Graph ⟪v 1, v 0⟫ ↔ v 0 = dec (v 1) by simpa [decGraph] using this
  constructor
  · intro h
    exact (dec_eq_of_graph h).symm
  · intro h
    rw [h]
    exact dec_graph _

instance dec_definable : 𝚺ᴬ₁-Function₁ (dec : V → V) := dec_defined.to_definable

instance dec_definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Function₁ (dec : V → V) :=
  dec_definable.of_sigmaOne

namespace HenkinFvarVec

def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y = 0”
  succ := .mkSigma
    “y ih k s. ∃ d, !decGraph d s ∧ ∃ a, !nthDef a d k ∧ ∃ f, !qqFvarDef f a ∧ !concatDef y ih f”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦ concat ih (^&((dec (x 0)).[k]))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end HenkinFvarVec

/-- The vector `^&s₀, …, ^&s_{n-1}` of the free variables listed by the first `n` entries of the
list decoded from `s`. -/
noncomputable def henkinFvarVec (n s : V) : V := HenkinFvarVec.construction.result ![s] n

def henkinFvarVecGraph : 𝚺ᴬ₁.Semisentence 3 := HenkinFvarVec.blueprint.resultDef

instance henkinFvarVec.defined :
    𝚺ᴬ₁-Function₂ (henkinFvarVec : V → V → V) via henkinFvarVecGraph := .mk fun v ↦ by
  simp [HenkinFvarVec.construction.result_defined_iff, henkinFvarVecGraph]; rfl

instance henkinFvarVec.definable : 𝚺ᴬ₁-Function₂ (henkinFvarVec : V → V → V) :=
  henkinFvarVec.defined.to_definable

@[simp]
lemma henkinFvarVec_zero (s : V) : henkinFvarVec 0 s = 0 := by
  simp [henkinFvarVec, HenkinFvarVec.construction]

lemma henkinFvarVec_succ (n s : V) :
    henkinFvarVec (n + 1) s = concat (henkinFvarVec n s) (^&((dec s).[n])) := by
  simp [henkinFvarVec, HenkinFvarVec.construction]

@[simp]
lemma len_henkinFvarVec (n s : V) : len (henkinFvarVec n s) = n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [henkinFvarVec_succ, ih]

lemma nth_henkinFvarVec (n s : V) : ∀ i < n, (henkinFvarVec n s).[i] = ^&((dec s).[i]) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hlt | rfl
    · rw [henkinFvarVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih i hlt
    · rw [henkinFvarVec_succ, concat_nth_len' _ _ (by simp)]

lemma henkinFvarVec_ppair (n a s : V) :
    henkinFvarVec (n + 1) (ppair a s) = ^&a ∷ henkinFvarVec n s := by
  apply nth_ext' (n + 1) (by simp) (by simp)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [nth_henkinFvarVec _ _ 0 hi]
  · rw [nth_henkinFvarVec _ _ _ hi, nth_adjoin_succ,
      nth_henkinFvarVec _ _ _ (by simpa using hi), dec_ppair, nth_adjoin_succ]

lemma isSemitermVec_henkinFvarVec (L : Language) [L.Encodable] [L.LORDefinable] (n s : V) :
    IsSemitermVec L n 0 (henkinFvarVec n s) :=
  IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ by simp [nth_henkinFvarVec _ _ _ hi]⟩

end PairingAssignment

section HenkinCompletion

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

section formula

variable (L : Language) [L.Encodable] [L.LORDefinable]

open Classical in
/-- The formula with code `n`, and `⊤` if `n` is not the code of a formula. -/
noncomputable def formulaOfCode (n : V) : V := if IsFormula L n then n else ^⊤

open Classical in
/-- The Henkin formula `∃x α → α(^&u)` of the code `n = ⌜∃x α⌝` with the free variable `^&u` as
its witness, and `⊤` if `n` is not the code of an existential formula. -/
noncomputable def henkinFormula (n u : V) : V :=
  if IsFormula L n ∧ ∃ p < n, n = ^∃ p then imp L n (substs1 L ^&u (π₂ (n - 1))) else ^⊤

/-- The graph of `formulaOfCode L`. -/
noncomputable def formulaOfCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y n. (!(isSemiformula L).sigma 0 n ∧ y = n) ∨ (¬!(isSemiformula L).pi 0 n ∧ !qqVerumDef y)”

/-- The graph of `henkinFormula L`. -/
noncomputable def henkinFormulaGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y n u.
    (!(isSemiformula L).sigma 0 n ∧ (∃ p < n, !qqExsDef n p) ∧
      ∃ m, !subDef m n 1 ∧ ∃ q, !pi₂Def q m ∧ ∃ w, !qqFvarDef w u ∧
        ∃ r, !(substs1Graph L) r w q ∧ !(impGraph L) y n r) ∨
    (¬(!(isSemiformula L).pi 0 n ∧ ∃ p < n, !qqExsDef n p) ∧ !qqVerumDef y)”

variable {L}

instance formulaOfCode.defined :
    𝚺ᴬ₁-Function₁[V] formulaOfCode L via formulaOfCodeGraph L := .mk fun v ↦ by
  by_cases h : IsFormula L (v 1) <;> simp [formulaOfCodeGraph, formulaOfCode, h]

instance formulaOfCode.definable : 𝚺ᴬ₁-Function₁ (formulaOfCode (V := V) L) :=
  formulaOfCode.defined.to_definable

instance henkinFormula.defined :
    𝚺ᴬ₁-Function₂[V] henkinFormula L via henkinFormulaGraph L := .mk fun v ↦ by
  by_cases h : IsSemiformula L 0 (v 1) ∧ ∃ p < v 1, v 1 = ^∃ p
  · simp [henkinFormulaGraph, henkinFormula, h]
  · have h' : ¬(IsFormula L (v 1) ∧ ∃ p < v 1, v 1 = ^∃ p) := h
    simp only [not_and, not_exists] at h
    simp [henkinFormulaGraph, henkinFormula, h']
    tauto

instance henkinFormula.definable : 𝚺ᴬ₁-Function₂ (henkinFormula (V := V) L) :=
  henkinFormula.defined.to_definable

@[simp]
lemma isFormula_formulaOfCode (n : V) : IsFormula L (formulaOfCode L n) := by
  unfold formulaOfCode
  split_ifs with h <;> simp [h]

@[simp]
lemma formulaOfCode_of_isFormula {n : V} (h : IsFormula L n) : formulaOfCode L n = n :=
  ite_eq_left h

lemma henkinFormula_exs {α : V} (hα : IsSemiformula L 1 α) (u : V) :
    henkinFormula L (^∃ α) u = imp L (^∃ α) (substs1 L ^&u α) := by
  unfold henkinFormula
  rw [ite_eq_left ⟨by simpa using hα, α, by simp, rfl⟩]
  simp [qqExs]

@[simp]
lemma isFormula_henkinFormula (n u : V) : IsFormula L (henkinFormula L n u) := by
  unfold henkinFormula
  split_ifs with h
  · obtain ⟨hn, α, -, rfl⟩ := h
    have hα : IsSemiformula L 1 α := by simpa using hn
    have e : π₂ ((^∃ α) - 1) = α := by simp [qqExs]
    rw [e]
    exact IsSemiformula.imp.mpr ⟨hn, IsSemiformula.substs1 (by simp) hα⟩
  · simp

end formula

section derivable

variable {L : Language} [L.Encodable] [L.LORDefinable] {S : Theory L} [S.Presentation 𝚺 1]

lemma Derivable.of_and {s p q c : V} (hc : c = p ∨ c = q) (h : Derivable S (insert (p ^⋏ q) s)) :
    Derivable S (insert c s) := by
  obtain ⟨hpq, hs⟩ := IsFormulaSet.insert_iff.mp h.isFormulaSet
  obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hpq
  have hF : IsFormulaSet L (insert (p ^⋏ q) (insert c s)) := by
    rcases hc with rfl | rfl <;> simp [hpq, hp, hq, hs]
  have h₁ : (p ^⋏ q ⫽ s) ⊆ (p ^⋏ q ⫽ c ⫽ s) := by
    intro x hx
    grind [mem_bitInsert_iff]
  apply Derivable.cut (p ^⋏ q) (.wk hF h₁ h)
  rw [neg_and hp.isUFormula hq.isUFormula]
  rcases hc with rfl | rfl <;> exact .or (.em (by simp [hp, hq, hs]) c (by simp) (by simp))

/-- The negation of a Henkin formula whose witness is fresh for the formulas of a sequent that are
not sentences can be added to the sequent. -/
lemma not_derivable_insert_neg_henkinFormula {Γ n u : V} (hn : n ≤ u)
    (hΓ : ∀ q ∈ Γ, q ≤ u ∨ L.IsSentence q) (h : ¬Derivable S Γ) :
    ¬Derivable S (insert (neg L (henkinFormula L n u)) Γ) := by
  intro hd
  by_cases hn' : IsFormula L n ∧ ∃ p < n, n = ^∃ p
  · obtain ⟨hn', α, hαn, rfl⟩ := hn'
    have hα : IsSemiformula L 1 α := by simpa using hn'
    have hβ : IsFormula L (substs1 L ^&u α) := IsSemiformula.substs1 (by simp) hα
    rw [henkinFormula_exs hα, imp, neg_or hn'.isUFormula.neg hβ.isUFormula,
      IsUFormula.neg_neg hn'.isUFormula] at hd
    have h₁ : Derivable S (insert (^∃ α) Γ) := hd.of_and (.inl rfl)
    exact h <| h₁.cut _ <|
      Derivable.neg_exs_of_fresh hΓ (hαn.le.trans hn) hα (hd.of_and (.inr rfl))
  · have hΓ' := (IsFormulaSet.insert_iff.mp hd.isFormulaSet).2
    rw [henkinFormula, ite_eq_right hn', neg_verum] at hd
    exact h (.cut ^⊤ (.verum (by simp [hΓ']) (by simp)) (by rwa [neg_verum]))

end derivable

/-- A complete extension of `T` in `V` with Henkin witnesses, every initial segment of which is
coded in `V`.

- [Kay91, Theorem 13.13] -/
structure Completion {L : Language} [L.Encodable] [L.LORDefinable] (T : Theory L)
    [T.Presentation 𝚺 1] (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  Mem : V → Prop
  coded : ∀ a : V, ∃ s : V, ∀ x < a, x ∈ s ↔ Mem x
  isFormula : ∀ x : V, Mem x → IsFormula L x
  complete : ∀ x : V, IsFormula L x → Mem x ∨ Mem (neg L x)
  consistent : ∀ s : V, (∀ x ∈ s, Mem (neg L x)) → ¬Derivable T s
  exists_witness : ∀ α : V, IsSemiformula L 1 α → Mem (^∃ α) → ∃ u, Mem (substs1 L ^&u α)

namespace Completion

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Presentation 𝚺 1]
  (C : Completion T V)

instance : Membership V (Completion T V) := ⟨fun C x ↦ C.Mem x⟩

@[simp, grind =]
lemma mem_def {x : V} : x ∈ C ↔ C.Mem x := Iff.rfl

/-- The arguments below `a` at which a `𝚺ᴬ₁` function takes its value in the completion are
coded. -/
lemma exists_mem_iff_apply_mem {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (a : V) :
    ∃ s : V, ∀ i < a, i ∈ s ↔ f i ∈ C := by
  obtain ⟨t, ht, -⟩ := sigma₁_replacement hf (under a)
  obtain ⟨s, hs⟩ := C.coded t
  obtain ⟨s', -, hs'⟩ := finset_comprehension₁ (Γ := 𝚺) (P := fun i ↦ f i ∈ s) (by definability) a
  use s'
  intro i hi
  exact (hs' i hi).trans <| hs _ <| lt_of_mem <| (ht _).mpr ⟨i, mem_under_iff.mpr hi, rfl⟩

section closure

lemma mem_of_derivable {s ψ : V} (hψ : IsFormula L ψ) (hs : ∀ p ∈ s, neg L p ∈ C)
    (h : Derivable T (insert ψ s)) : ψ ∈ C := by
  by_contra hM
  apply C.consistent (insert ψ s) _ h
  intro x hx
  obtain rfl | hx : x = ψ ∨ x ∈ s := by simpa using hx
  · exact (C.complete x hψ).resolve_left hM
  · exact hs x hx

lemma mem_neg_iff {φ : V} (hφ : IsFormula L φ) : neg L φ ∈ C ↔ φ ∉ C := by
  constructor
  · intro h₁ h₂
    apply C.consistent {φ, neg L φ} _ (.em (by simp [hφ]) φ (by simp) (by simp))
    intro x hx
    obtain rfl | rfl : x = φ ∨ x = neg L φ := by simpa using hx
    · exact h₁
    · simpa [IsUFormula.neg_neg hφ.isUFormula] using h₂
  · exact fun h ↦ (C.complete φ hφ).resolve_left h

lemma mem_of_provable {φ : V} (hφ : IsFormula L φ) (h : Provable T φ) : φ ∈ C :=
  C.mem_of_derivable hφ (s := ∅) (by simp) (by simpa using h.toDerivable)

variable {φ ψ : Formula V L}

lemma mem_of_tprovable (h : T.internalize V ⊢ φ) : φ.val ∈ C :=
  C.mem_of_provable (Semiformula.isSemiformula_zero φ) (tprovable_iff_provable.mp h)

lemma mem_modus_ponens (hφ : φ.val ∈ C) (h : (φ 🡒 ψ).val ∈ C) :
    ψ.val ∈ C := by
  have hφ' : IsFormula L φ.val := Semiformula.isSemiformula_zero φ
  have hχ : IsFormula L (φ 🡒 ψ).val := Semiformula.isSemiformula_zero _
  apply C.mem_of_derivable (Semiformula.isSemiformula_zero ψ)
    (s := {neg L φ.val, neg L (φ 🡒 ψ).val})
  · intro p hp
    obtain rfl | rfl : p = neg L φ.val ∨ p = neg L (φ 🡒 ψ).val := by simpa using hp
    · simpa [IsUFormula.neg_neg hφ'.isUFormula] using hφ
    · simpa [IsUFormula.neg_neg hχ.isUFormula] using h
  · apply Derivable.modusPonens_typed (φ := φ)
    · exact .em (by simp [hφ']) (φ 🡒 ψ).val (by simp) (by simp)
    · exact .em (by simp [hφ']) φ.val (by simp) (by simp)

lemma mem_of_tprovable_imp (h : T.internalize V ⊢ φ 🡒 ψ)
    (hφ : φ.val ∈ C) : ψ.val ∈ C :=
  C.mem_modus_ponens hφ (C.mem_of_tprovable h)

@[simp, grind =]
lemma mem_not_iff : (∼φ).val ∈ C ↔ φ.val ∉ C :=
  C.mem_neg_iff (Semiformula.isSemiformula_zero φ)

@[simp, grind .]
lemma not_mem_falsum : (⊥ : Formula V L).val ∉ C :=
  C.mem_not_iff.mp <| C.mem_of_tprovable <| by simp [Entailment.verum]

@[simp, grind =]
lemma mem_and_iff : (φ ⋏ ψ).val ∈ C ↔ φ.val ∈ C ∧ ψ.val ∈ C := by
  constructor
  · intro h
    exact ⟨C.mem_of_tprovable_imp Entailment.and₁ h, C.mem_of_tprovable_imp Entailment.and₂ h⟩
  · rintro ⟨h₁, h₂⟩
    exact C.mem_modus_ponens h₂ (C.mem_of_tprovable_imp Entailment.and₃ h₁)

@[simp, grind =]
lemma mem_or_iff : (φ ⋎ ψ).val ∈ C ↔ φ.val ∈ C ∨ ψ.val ∈ C := by
  have e : φ ⋎ ψ = ∼(∼φ ⋏ ∼ψ) := by simp
  rw [e]
  grind

@[simp, grind =]
lemma mem_exs_iff {φ : Semiformula V L 1} :
    (∃¹ φ).val ∈ C ↔ ∃ u : V, (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := C.exists_witness φ.val (Semiformula.isSemiformula_one φ) h
    use u
    simpa [substs1] using hu
  · rintro ⟨u, hu⟩
    exact C.mem_of_tprovable_imp (TProof.subst_imp_exs (T := T) φ _) hu

@[simp, grind =]
lemma mem_all_iff {φ : Semiformula V L 1} :
    (∀¹ φ).val ∈ C ↔ ∀ u : V, (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val ∈ C := by
  constructor
  · intro h u
    exact C.mem_of_tprovable_imp (TProof.all_imp_subst (T := T) φ _) h
  · intro h
    by_contra hn
    have h₁ : (∼(∀¹ φ)).val ∈ C := C.mem_not_iff.mpr hn
    rw [Semiformula.neg_all] at h₁
    obtain ⟨u, hu⟩ := C.mem_exs_iff.mp h₁
    rw [Semiformula.substs_neg, C.mem_not_iff] at hu
    exact hu (h u)

@[simp, grind =]
lemma mem_conj_iff {k : ℕ} (v : Fin k → Formula V L) :
    (Matrix.conj v).val ∈ C ↔ ∀ i, (v i).val ∈ C := by
  induction k with
  | zero => simpa using C.mem_of_tprovable (φ := (⊤ : Formula V L)) (by simp)
  | succ k ih =>
    rw [Matrix.conj, C.mem_and_iff, ih, Fin.forall_fin_succ]
    exact Iff.rfl

end closure

section equality

variable [L.Eq]

/-- The completion contains the axioms of equality. -/
class HasEqAxioms : Prop where
  eqAxiom_mem : ∀ σ ∈ 𝗘𝗤 L, (⌜σ⌝ : Formula V L).val ∈ C

instance [𝗘𝗤 L ⪯ T] : C.HasEqAxioms :=
  ⟨fun _ hσ ↦ C.mem_of_tprovable (tprovable_quote_eqAxiom T hσ)⟩

variable [C.HasEqAxioms]

/-- The free variables `^&u` and `^&v` are provably equal in the completion. -/
def Equal (u v : V) : Prop :=
  (Semiformula.equal (Semiterm.fvar u) (Semiterm.fvar v) : Formula V L).val ∈ C

/-- The free variable `^&a` is the least of the free variables provably equal to it. -/
def IsRepresentative (a : V) : Prop := ∀ y < a, ¬C.Equal y a

lemma mem_equal_refl (t : Semiterm V L 0) : (Semiformula.equal t t).val ∈ C :=
  C.mem_of_tprovable_imp (tprovable_eqRefl_imp T t) (HasEqAxioms.eqAxiom_mem _ .refl)

variable {s t u : Semiterm V L 0}

lemma mem_equal_symm (h : (Semiformula.equal s t).val ∈ C) :
    (Semiformula.equal t s).val ∈ C :=
  C.mem_modus_ponens h <|
    C.mem_of_tprovable_imp (tprovable_eqSymm_imp T s t) (HasEqAxioms.eqAxiom_mem _ .symm)

lemma mem_equal_trans (h₁ : (Semiformula.equal s t).val ∈ C)
    (h₂ : (Semiformula.equal t u).val ∈ C) : (Semiformula.equal s u).val ∈ C :=
  C.mem_modus_ponens (C.mem_and_iff.mpr ⟨h₁, h₂⟩) <|
    C.mem_of_tprovable_imp (tprovable_eqTrans_imp T s t u) (HasEqAxioms.eqAxiom_mem _ .trans)

variable {k : ℕ} {s u : SemitermVec V L k 0}

lemma mem_equal_func (f : L.Func k)
    (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C) :
    (Semiformula.equal (Semiterm.func f s) (Semiterm.func f u)).val ∈ C :=
  C.mem_modus_ponens ((C.mem_conj_iff _).mpr h) <|
    C.mem_of_tprovable_imp (tprovable_eqFuncExt_imp T s u f) <|
      HasEqAxioms.eqAxiom_mem _ (.funcExt f)

lemma mem_rel_iff (R : L.Rel k) (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C) :
    (Semiformula.rel R s).val ∈ C ↔ (Semiformula.rel R u).val ∈ C := by
  have h₁ {s u : SemitermVec V L k 0} (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C)
      (hs : (Semiformula.rel R s).val ∈ C) : (Semiformula.rel R u).val ∈ C :=
    C.mem_modus_ponens hs <| C.mem_modus_ponens ((C.mem_conj_iff _).mpr h) <|
      C.mem_of_tprovable_imp (tprovable_eqRelExt_imp T s u R) <|
        HasEqAxioms.eqAxiom_mem _ (.relExt R)
  exact ⟨h₁ h, h₁ fun i ↦ C.mem_equal_symm (h i)⟩

lemma Equal.refl (u : V) : C.Equal u u := C.mem_equal_refl (Semiterm.fvar u)

variable {C} {u v w a b : V}

lemma Equal.symm (h : C.Equal u v) : C.Equal v u := C.mem_equal_symm h

lemma Equal.trans (h₁ : C.Equal u v) (h₂ : C.Equal v w) : C.Equal u w :=
  C.mem_equal_trans h₁ h₂

variable (C) in
lemma exists_isRepresentative (u : V) : ∃ a, C.IsRepresentative a ∧ C.Equal a u := by
  have hf : 𝚺ᴬ₁-Function₁[V] fun a ↦
      (Semiformula.equal (Semiterm.fvar a) (Semiterm.fvar u) : Formula V L).val := by
    simp only [Semiformula.equal, Semiformula.rel_val, Nat.cast_ofNat, SemitermVec.val_succ,
      Matrix.head_cons, Semiterm.fvar_val, Matrix.tail_cons, SemitermVec.val_nil]
    definability
  obtain ⟨s, hs⟩ := C.exists_mem_iff_apply_mem hf (u + 1)
  have hu : u ∈ s := (hs u (lt_add_one u)).mpr (Equal.refl C u)
  obtain ⟨a, ha, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1 (P := (· ∈ s))
    (by definability) hu
  have hau : a < u + 1 := lt_succ_iff_le.mpr <| not_lt.mp fun h ↦ hmin u h hu
  replace ha : C.Equal a u := (hs a hau).mp ha
  use a
  exact ⟨fun y hy hya ↦ hmin y hy <| (hs y (hy.trans hau)).mpr (hya.trans ha), ha⟩

lemma IsRepresentative.eq_of_equal (ha : C.IsRepresentative a)
    (hb : C.IsRepresentative b) (h : C.Equal a b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hb a hab h).elim
  · exact hab
  · exact (ha b hab h.symm).elim

lemma Equal.iff_eq (ha : C.IsRepresentative a) (hb : C.IsRepresentative b) :
    C.Equal a b ↔ a = b :=
  ⟨ha.eq_of_equal hb, by rintro rfl; exact Equal.refl C a⟩

variable (C) in
lemma exists_isRepresentative_equal (t : Semiterm V L 0) :
    ∃ y, C.IsRepresentative y ∧ (Semiformula.equal t (Semiterm.fvar y)).val ∈ C := by
  have h₁ : (∃¹ (Semiformula.equal t.bShift (Semiterm.bvar 0))).val ∈ C :=
    C.mem_of_tprovable_imp (TProof.subst_imp_exs (T := T) _ t) <| by
      simpa [Semiformula.equal] using C.mem_equal_refl t
  obtain ⟨u, hu⟩ := C.mem_exs_iff.mp h₁
  obtain ⟨a, ha, hau⟩ := C.exists_isRepresentative u
  have h₂ : (Semiformula.equal t (Semiterm.fvar u)).val ∈ C := by
    simpa [Semiformula.equal] using hu
  use a
  exact ⟨ha, C.mem_equal_trans h₂ hau.symm⟩

end equality

end Completion

section HenkinSet

variable {L : Language} [L.Encodable] [L.LORDefinable] (S : Theory L) [S.Presentation 𝚺 1]

variable (L) in
open Classical in
/-- The context after the `n`-th decision, given the context `s` before it. It extends `s` by the
negation of the Henkin formula of `n` with the witness `^&(n + s)`, and by the negation of the
formula with code `n` if the sequent of `s`, that negated Henkin formula and the formula is
derivable in the sense of `D`, and by the formula itself otherwise. -/
noncomputable def henkinStep (D : V → Prop) (n s : V) : V :=
  insert (neg L (henkinFormula L n (n + s)))
    (insert (if D (insert (neg L (henkinFormula L n (n + s)))
        (insert (formulaOfCode L n) s)) then neg L (formulaOfCode L n) else formulaOfCode L n) s)

variable (L) in
/-- The formula defining `henkinStep L D` for the predicate `D` that `δ` defines. -/
noncomputable def henkinStepDef (δ : ArithmeticSemisentence 1) : ArithmeticSemisentence 3 :=
  “y n s. ∃ h, !(henkinFormulaGraph L) h n (n + s) ∧ ∃ nh, !(negGraph L) nh h ∧
    ∃ f, !(formulaOfCodeGraph L) f n ∧ ∃ a, !insertDef a f s ∧ ∃ b, !insertDef b nh a ∧
    ((!δ b ∧ ∃ nf, !(negGraph L) nf f ∧ ∃ c, !insertDef c nf s ∧ !insertDef y nh c) ∨
      (¬!δ b ∧ !insertDef y nh a))”

instance henkinStepDef_defined {D : V → Prop} {δ : ArithmeticSemisentence 1}
    [ℒₒᵣ-predicate[V] D via δ] : ℒₒᵣ-function₂[V] (henkinStep L D) via henkinStepDef L δ :=
  .mk fun v ↦ by
    by_cases h : D (insert (neg L (henkinFormula L (v 1) (v 1 + v 2)))
      (insert (formulaOfCode L (v 1)) (v 2))) <;> simp [henkinStepDef, henkinStep, h]

/-- The `𝚺ᴬ₂` graph of `henkinStep L (Derivable S)`. -/
noncomputable def henkinStepGraph : 𝚺ᴬ₂.Semisentence 3 :=
  .mkSigma (henkinStepDef L (derivable S)) (by simp [henkinStepDef])

instance henkinStep.defined : 𝚺ᴬ₂-Function₂[V] henkinStep L (Derivable S) via henkinStepGraph S :=
  .mk fun v ↦ by
    have : ℒₒᵣ-predicate[V] Derivable S via derivable S := ⟨Derivable.defined.df⟩
    simp [henkinStepGraph]

instance henkinStep.graphDelta_defined :
    𝚫ᴬ₂-Function₂[V] henkinStep L (Derivable S) via (henkinStepGraph S).graphDelta :=
  (henkinStep.defined S).graph_delta

instance henkinStep.definable : 𝚫ᴬ₂-Function₂ (henkinStep L (V := V) (Derivable S)) :=
  (henkinStep.graphDelta_defined S).to_definable

/-- `y` is the sequence of the first `n + 1` contexts of the decision sequence of the Henkin
completion of `S` starting from the context `c₀`. -/
def IsHenkinSeq (c₀ n y : V) : Prop :=
  Seq y ∧ lh y = n + 1 ∧ znth y 0 = c₀ ∧
    ∀ i < n, znth y (i + 1) = henkinStep L (Derivable S) i (znth y i)

/-- The `𝚫ᴬ₂` formula saying that `y` is a decision sequence of length `n + 1` starting from
`c₀`. -/
noncomputable def isHenkinSeq : 𝚫ᴬ₂.Semisentence 3 := .mkDelta
  (.mkSigma “c₀ n y. !seqDef y ∧ !lhDef (n + 1) y ∧ !znthDef c₀ y 0 ∧
    ∀ i < n, ∃ a, !znthDef a y (i + 1) ∧ ∃ b, !znthDef b y i ∧ !(henkinStepGraph S).val a i b”)
  (.mkPi “c₀ n y. !seqDef y ∧ !lhDef (n + 1) y ∧ !znthDef c₀ y 0 ∧
    ∀ i < n, ∀ a, !znthDef a y (i + 1) → ∀ b, !znthDef b y i →
      !(henkinStepGraph S).graphDelta.pi.val a i b”)

instance IsHenkinSeq.defined : 𝚫ᴬ₂-Relation₃[V] IsHenkinSeq S via isHenkinSeq S := .mk
  ⟨by intro v; simp [isHenkinSeq], by
    intro v
    simp [isHenkinSeq, IsHenkinSeq, eq_comm (a := lh (v 2)), eq_comm (a := znth (v 2) 0)]⟩

instance IsHenkinSeq.definable : 𝚫ᴬ₂-Relation₃ (IsHenkinSeq (V := V) S) :=
  (IsHenkinSeq.defined S).to_definable

lemma exists_isHenkinSeq (c₀ n : V) : ∃ y, IsHenkinSeq S c₀ n y := by
  induction n using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚺 2 with
  | definable => definability
  | zero =>
    exact ⟨∅ ⁀' c₀, seq_empty.seqCons c₀, by simp,
      (seq_empty.seqCons c₀).znth_eq_of_mem (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, hlh, h0, hstep⟩ := ih
    let b := henkinStep L (Derivable S) n (znth y n)
    have hcons := hy.seqCons b
    have hlt : ∀ {i}, i ≤ n → znth (y ⁀' b) i = znth y i := by
      intro i hi
      exact hcons.znth_eq_of_mem <| Seq.subset_seqCons _ _ <| hy.znth <| by
        rw [hlh]; exact lt_succ_iff_le.mpr hi
    have hlast : znth (y ⁀' b) (n + 1) = b := by
      simpa [hlh] using hcons.znth_eq_of_mem (Seq.mem_seqCons y b)
    have hstep' : ∀ i < n + 1, znth (y ⁀' b) (i + 1) =
        henkinStep L (Derivable S) i (znth (y ⁀' b) i) := by
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with (hi | rfl)
      · rw [hlt (succ_le_iff_lt.mpr hi), hlt hi.le, hstep i hi]
      · rw [hlast, hlt le_rfl]
    exact ⟨y ⁀' b, hcons, by simp [hy, hlh], by rw [hlt zero_le, h0],
      hstep'⟩

variable {S} in
private lemma IsHenkinSeq.znth_eq {c₀ n m y y' : V} (hy : IsHenkinSeq S c₀ n y)
    (hy' : IsHenkinSeq S c₀ m y')
    {i : V} (hn : i ≤ n) (hm : i ≤ m) : znth y i = znth y' i := by
  revert hn hm
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _ _; rw [hy.2.2.1, hy'.2.2.1]
  case succ i ih =>
    intro hn hm
    have hn' : i < n := succ_le_iff_lt.mp hn
    have hm' : i < m := succ_le_iff_lt.mp hm
    rw [hy.2.2.2 i hn', hy'.2.2.2 i hm', ih hn'.le hm'.le]

/-- The contexts of the decision sequence of the Henkin completion of `S` starting from the
context `c₀`. -/
noncomputable def henkinContext (c₀ n : V) : V :=
  znth (Classical.choose (exists_isHenkinSeq S c₀ n)) n

variable {S} in
private lemma IsHenkinSeq.znth_eq_henkinContext {c₀ n y : V} (hy : IsHenkinSeq S c₀ n y) :
    znth y n = henkinContext S c₀ n :=
  hy.znth_eq (Classical.choose_spec (exists_isHenkinSeq S c₀ n)) le_rfl le_rfl

@[simp]
lemma henkinContext_zero (c₀ : V) : henkinContext S c₀ 0 = c₀ := by
  obtain ⟨y, hy⟩ := exists_isHenkinSeq S c₀ (0 : V)
  rw [← hy.znth_eq_henkinContext, hy.2.2.1]

lemma henkinContext_succ (c₀ n : V) :
    henkinContext S c₀ (n + 1) = henkinStep L (Derivable S) n (henkinContext S c₀ n) := by
  obtain ⟨y, hy⟩ := exists_isHenkinSeq S c₀ (n + 1)
  rw [← hy.znth_eq_henkinContext, hy.2.2.2 n (lt_add_one n)]
  exact congrArg (henkinStep L (Derivable S) n) <|
    hy.znth_eq (Classical.choose_spec (exists_isHenkinSeq S c₀ n)) le_self_add le_rfl

/-- The `𝚫ᴬ₂` graph of `henkinContext S`. -/
noncomputable def henkinContextGraph : 𝚫ᴬ₂.Semisentence 3 := .mkDelta
  (.mkSigma “c c₀ n. ∃ y, !(isHenkinSeq S).sigma.val c₀ n y ∧ !znthDef c y n”)
  (.mkPi “c c₀ n. ∀ y, !(isHenkinSeq S).sigma.val c₀ n y → !znthDef c y n”)

variable {S} in
private lemma eq_henkinContext_iff_exists {c c₀ n : V} :
    c = henkinContext S c₀ n ↔ ∃ y, IsHenkinSeq S c₀ n y ∧ c = znth y n :=
  ⟨fun h ↦ let ⟨y, hy⟩ := exists_isHenkinSeq S c₀ n; ⟨y, hy, h.trans hy.znth_eq_henkinContext.symm⟩,
    by rintro ⟨y, hy, rfl⟩; exact hy.znth_eq_henkinContext⟩

variable {S} in
private lemma eq_henkinContext_iff_forall {c c₀ n : V} :
    c = henkinContext S c₀ n ↔ ∀ y, IsHenkinSeq S c₀ n y → c = znth y n :=
  ⟨by rintro rfl y hy; exact hy.znth_eq_henkinContext.symm,
    fun h ↦ let ⟨y, hy⟩ := exists_isHenkinSeq S c₀ n; (h y hy).trans hy.znth_eq_henkinContext⟩

instance henkinContext.defined :
    𝚫ᴬ₂-Function₂[V] henkinContext S via henkinContextGraph S := .mk
  ⟨fun v ↦ by
    simpa [henkinContextGraph] using
      eq_henkinContext_iff_exists.symm.trans
        (eq_henkinContext_iff_forall (c := v 0) (c₀ := v 1) (n := v 2)),
  fun v ↦ by simpa [henkinContextGraph] using (eq_henkinContext_iff_exists (S := S)).symm⟩

instance henkinContext.definable : 𝚫ᴬ₂-Function₂ (henkinContext (V := V) S) :=
  (henkinContext.defined S).to_definable

/-- The Henkin set of `S` starting from the context `c₀`: the formulas `x` such that the sequent
of `henkinContext S c₀ x`, `x` and the negated Henkin formula of `x` with the witness
`^&(x + henkinContext S c₀ x)` is derivable. -/
def HenkinSet (c₀ x : V) : Prop :=
  IsFormula L x ∧ Derivable S (insert (neg L (henkinFormula L x (x + henkinContext S c₀ x)))
    (insert x (henkinContext S c₀ x)))

/-- The `𝚺ᴬ₁` formula saying that `x` is decided positively along the context `c`. -/
noncomputable def henkinMemDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “x c. !(isSemiformula L).sigma 0 x ∧ ∃ h, !(henkinFormulaGraph L) h x (x + c) ∧
    ∃ nh, !(negGraph L) nh h ∧ ∃ a, !insertDef a x c ∧ ∃ b, !insertDef b nh a ∧ !(derivable S) b”

/-- The `𝚫ᴬ₂` formula defining the Henkin set of `S` starting from `c₀`. -/
noncomputable def henkinSetDef : 𝚫ᴬ₂.Semisentence 2 := .mkDelta
  (.mkSigma “c₀ x. ∃ c, !(henkinContextGraph S).sigma.val c c₀ x ∧ !(henkinMemDef S) x c”
    (by simp))
  (.mkPi “c₀ x. ∀ c, !(henkinContextGraph S).sigma.val c c₀ x → !(henkinMemDef S) x c”
    (by simp))

instance henkinMemDef.defined :
    𝚺ᴬ₁-Relation[V] (fun x c ↦ IsFormula L x ∧
      Derivable S (insert (neg L (henkinFormula L x (x + c))) (insert x c))) via henkinMemDef S :=
  .mk fun v ↦ by simp [henkinMemDef]

instance HenkinSet.defined : 𝚫ᴬ₂-Relation[V] (HenkinSet S) via henkinSetDef S := .mk
  ⟨by intro v; simp [henkinSetDef], by intro v; simp [henkinSetDef, HenkinSet]⟩

/-- The Henkin set is `𝚫ᴬ₂`-definable.

- [Lin97, Theorem 6.4]
- [HP98, Theorem I.4.25] -/
theorem henkinSet_definable : 𝚫ᴬ₂-Relation[V] (HenkinSet S) :=
  (HenkinSet.defined S).to_definable

section context

variable {S} {c₀ : V}

lemma HenkinSet.isFormula {x : V} (h : HenkinSet S c₀ x) : IsFormula L x := h.1

private lemma mem_henkinContext_decision (n : V) :
    (open Classical in
      if Derivable S (insert (neg L (henkinFormula L n (n + henkinContext S c₀ n)))
        (insert (formulaOfCode L n) (henkinContext S c₀ n))) then neg L (formulaOfCode L n)
      else formulaOfCode L n) ∈ henkinContext S c₀ (n + 1) := by
  simp [henkinContext_succ, henkinStep]

private lemma henkinSet_iff {n : V} (hn : IsFormula L n) :
    HenkinSet S c₀ n ↔ Derivable S (insert (neg L (henkinFormula L n (n + henkinContext S c₀ n)))
      (insert (formulaOfCode L n) (henkinContext S c₀ n))) := by
  simp [HenkinSet, hn]

private lemma neg_mem_henkinContext_of_henkinSet {n : V} (h : HenkinSet S c₀ n) :
    neg L n ∈ henkinContext S c₀ (n + 1) := by
  have := mem_henkinContext_decision (S := S) (c₀ := c₀) n
  rwa [ite_eq_left ((henkinSet_iff h.isFormula).mp h), formulaOfCode_of_isFormula h.isFormula]
    at this

private lemma mem_henkinContext_of_not_henkinSet {n : V} (hn : IsFormula L n)
    (h : ¬HenkinSet S c₀ n) :
    n ∈ henkinContext S c₀ (n + 1) := by
  have := mem_henkinContext_decision (S := S) (c₀ := c₀) n
  rwa [ite_eq_right (mt (henkinSet_iff hn).mpr h), formulaOfCode_of_isFormula hn] at this

private lemma isFormulaSet_henkinContext (hc₀ : IsFormulaSet L c₀) (n : V) :
    IsFormulaSet L (henkinContext S c₀ n) := by
  have : 𝚫ᴬ₂-Predicate[V] IsFormulaSet L :=
    Bounding.HierarchySymbol.Definable.of_lt IsFormulaSet.definable (by simp)
  induction n using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚫 2 with
  | definable => definability
  | zero => simpa using hc₀
  | succ n ih =>
    rw [henkinContext_succ, henkinStep]
    split_ifs <;> simp [ih]

private lemma mem_henkinContext_of_le {n m x : V} (hnm : n ≤ m) (h : x ∈ henkinContext S c₀ n) :
    x ∈ henkinContext S c₀ m := by
  obtain ⟨k, rfl⟩ := exists_add_of_le hnm
  clear hnm
  induction k using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚫 2 with
  | definable => definability
  | zero => simpa using h
  | succ k ih =>
    rw [← add_assoc]
    simp [henkinContext_succ, henkinStep, ih]

private lemma exists_forall_mem_henkinContext {s : V}
    (h : ∀ p ∈ s, ∃ m : V, p ∈ henkinContext S c₀ m) :
    ∃ m : V, ∀ p ∈ s, p ∈ henkinContext S c₀ m := by
  have key : ∀ y : V, ∃ m : V, ∀ p ∈ s, p < y → p ∈ henkinContext S c₀ m := by
    intro y
    induction y using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚺 2 with
    | definable => definability
    | zero =>
      use 0
      intro p _ hp
      simp at hp
    | succ y ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases hy : y ∈ s
      · obtain ⟨m', hm'⟩ := h y hy
        use max m m'
        intro p hp hpy
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hpy) with hpy | rfl
        · exact mem_henkinContext_of_le (le_max_left _ _) (hm p hp hpy)
        · exact mem_henkinContext_of_le (le_max_right _ _) hm'
      · use m
        intro p hp hpy
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hpy) with hpy | rfl
        · exact hm p hp hpy
        · exact absurd hp hy
  obtain ⟨m, hm⟩ := key (s + 1)
  exact ⟨m, fun p hp ↦ hm p hp (lt_of_lt_of_le (lt_of_mem hp) le_self_add)⟩

end context

section theorems

variable {c₀ : V} (hc₀ : IsFormulaSet L c₀)

include hc₀ in
/-- Provable formulas are in the Henkin set. -/
theorem HenkinSet.of_provable {φ : V} (hφ : IsFormula L φ) (h : Provable S φ) :
    HenkinSet S c₀ φ := by
  apply (henkinSet_iff hφ).mpr
  apply h.toDerivable.wk
  · simpa using isFormulaSet_henkinContext hc₀ _
  · intro x hx
    obtain rfl : x = φ := by simpa using hx
    simp [hφ]

variable {S} (hcons : ¬Derivable S c₀)
include hc₀ hcons

omit hc₀ in
/-- No context of the decision sequence is derivable when `c₀` is not. -/
theorem not_derivable_henkinContext (n : V) : ¬Derivable S (henkinContext S c₀ n) := by
  have : 𝚫ᴬ₂-Predicate[V] Derivable S :=
    Bounding.HierarchySymbol.Definable.of_lt (Derivable.definable (T := S)) (by simp)
  induction n using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚫 2 with
  | definable => definability
  | zero => simpa using hcons
  | succ n ih =>
    intro h
    rw [henkinContext_succ, henkinStep] at h
    by_cases hD : Derivable S (insert (neg L (henkinFormula L n (n + henkinContext S c₀ n)))
        (insert (formulaOfCode L n) (henkinContext S c₀ n)))
    · rw [ite_eq_left hD] at h
      exact not_derivable_insert_neg_henkinFormula le_self_add
        (fun _ hq ↦ .inl <| (lt_of_mem hq).le.trans le_add_self) ih
        (.cut (formulaOfCode L n) hD.exchange h.exchange)
    · rw [ite_eq_right hD] at h
      exact hD h

private lemma henkinSet_of_forall_mem {s ψ : V} (hψ : IsFormula L ψ)
    (hs : ∃ m : V, ∀ p ∈ s, p ∈ henkinContext S c₀ m) (h : Derivable S (insert ψ s)) :
    HenkinSet S c₀ ψ := by
  by_contra hM
  obtain ⟨m, hm⟩ := hs
  have h₁ : (ψ ⫽ s) ⊆ henkinContext S c₀ (max m (ψ + 1)) := by
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact mem_henkinContext_of_le (le_max_right _ _) (mem_henkinContext_of_not_henkinSet hψ hM)
    · exact mem_henkinContext_of_le (le_max_left _ _) (hm x hx)
  exact not_derivable_henkinContext hcons (max m (ψ + 1))
    (h.wk (isFormulaSet_henkinContext hc₀ _) h₁)

/-- If `ψ` is derivable from the negations of formulas in the Henkin set, then `ψ` is in the
Henkin set. -/
theorem HenkinSet.of_derivable {s ψ : V} (hψ : IsFormula L ψ)
    (hs : ∀ p ∈ s, HenkinSet S c₀ (neg L p)) (h : Derivable S (insert ψ s)) : HenkinSet S c₀ ψ := by
  have h₁ : ∀ p ∈ s, ∃ m : V, p ∈ henkinContext S c₀ m := by
    intro p hp
    have hM := hs p hp
    have hp' : IsFormula L p := IsSemiformula.neg_iff.mp hM.isFormula
    use neg L p + 1
    simpa [IsUFormula.neg_neg hp'.isUFormula] using neg_mem_henkinContext_of_henkinSet hM
  exact henkinSet_of_forall_mem hc₀ hcons hψ (exists_forall_mem_henkinContext h₁) h

/-- The negation of every formula of the initial context is in the Henkin set. -/
lemma HenkinSet.neg_of_mem {x : V} (hx : x ∈ c₀) : HenkinSet S c₀ (neg L x) := by
  apply henkinSet_of_forall_mem hc₀ hcons (s := {x}) (hc₀ x hx).neg
  · use 0
    intro p hp
    obtain rfl : p = x := by simpa using hp
    simpa using hx
  · exact .em (by simp [hc₀ x hx]) x (by simp) (by simp)

/-- The negation of a formula is in the Henkin set if and only if the formula is not.

- [Lin97, Theorem 6.4]
- [HP98, Theorem I.4.25] -/
theorem HenkinSet.neg_iff {φ : V} (hφ : IsFormula L φ) :
    HenkinSet S c₀ (neg L φ) ↔ ¬HenkinSet S c₀ φ := by
  constructor
  · intro h₁ h₂
    have e₁ := neg_mem_henkinContext_of_henkinSet h₂
    have e₂ := neg_mem_henkinContext_of_henkinSet h₁
    rw [IsUFormula.neg_neg hφ.isUFormula] at e₂
    exact not_derivable_henkinContext hcons (max (φ + 1) (neg L φ + 1))
      (.em (isFormulaSet_henkinContext hc₀ _) φ (mem_henkinContext_of_le (le_max_right _ _) e₂)
        (mem_henkinContext_of_le (le_max_left _ _) e₁))
  · intro h
    exact henkinSet_of_forall_mem hc₀ hcons (s := {φ}) hφ.neg
      ⟨φ + 1, by simpa using mem_henkinContext_of_not_henkinSet hφ h⟩
      (.em (by simp [hφ]) φ (by simp) (by simp))

/-- Every Henkin formula with witness `^&(n + henkinContext S c₀ n)` is in the Henkin set. -/
theorem HenkinSet.henkinFormula_henkinContext (n : V) :
    HenkinSet S c₀ (henkinFormula L n (n + henkinContext S c₀ n)) := by
  have hH := isFormula_henkinFormula (L := L) n (n + henkinContext S c₀ n)
  exact henkinSet_of_forall_mem hc₀ hcons
    (s := {neg L (henkinFormula L n (n + henkinContext S c₀ n))}) hH
    ⟨n + 1, by simp [henkinContext_succ, henkinStep]⟩
    (.em (by simp [hH]) (henkinFormula L n (n + henkinContext S c₀ n)) (by simp) (by simp))

/-- The Henkin set is closed under modus ponens. -/
theorem HenkinSet.modus_ponens {α β : V} (hα : HenkinSet S c₀ α)
    (hαβ : HenkinSet S c₀ (imp L α β)) : HenkinSet S c₀ β := by
  have hF : IsFormula L α ∧ IsFormula L β := by simpa using hαβ.isFormula
  have e : neg L (imp L α β) = α ^⋏ neg L β := by
    rw [imp, neg_or hF.1.isUFormula.neg hF.2.isUFormula, IsUFormula.neg_neg hF.1.isUFormula]
  apply HenkinSet.of_derivable hc₀ hcons (s := insert (neg L α) {neg L (imp L α β)}) hF.2
  · intro p hp
    obtain rfl | rfl : p = neg L α ∨ p = neg L (imp L α β) := by simpa using hp
    · simpa [IsUFormula.neg_neg hF.1.isUFormula] using hα
    · simpa [IsUFormula.neg_neg hαβ.isFormula.isUFormula] using hαβ
  · exact .ofSetEq (s' := insert (α ^⋏ neg L β) (insert β (insert (neg L α) (∅ : V))))
      (fun x ↦ by simp [e]; tauto)
      (.and (.em (by simp [hF.1, hF.2]) α (by simp) (by simp))
        (.em (by simp [hF.1, hF.2]) β (by simp) (by simp)))

/-- If an existential formula is in the Henkin set, so is one of its instances at a free
variable.

- [Lin97, Theorem 6.4]
- [HP98, Theorem I.4.25] -/
theorem HenkinSet.exists_substs1 {α : V} (hα : IsSemiformula L 1 α) (h : HenkinSet S c₀ (^∃ α)) :
    ∃ u, HenkinSet S c₀ (substs1 L ^&u α) := by
  have h₁ := HenkinSet.henkinFormula_henkinContext hc₀ hcons (^∃ α)
  rw [henkinFormula_exs hα] at h₁
  exact ⟨_, HenkinSet.modus_ponens hc₀ hcons h h₁⟩

end theorems

variable {S} in
lemma not_derivable_empty_of_consistent (hcons : S.Consistent V) : ¬Derivable S (∅ : V) := by
  intro h
  apply hcons
  have : (⌜(⊥ : Sentence L)⌝ : V) = ^⊥ := by simp [Sentence.quote_def, Semiformula.quote_def]
  rw [this]
  exact (h.wk (by simp) (by simp)).toProvable

section completion

variable {S} {c₀ : V}

/-- The completion of `S` given by the Henkin set of a sequent `c₀` not derivable from `S`. -/
def Completion.ofHenkinSet (hc₀ : IsFormulaSet L c₀) (hcons : ¬Derivable S c₀) :
    Completion S V where
  Mem := HenkinSet S c₀
  coded a := by
    have : Fact (1 ≤ 2) := ⟨one_le_two⟩
    have := henkinSet_definable (V := V) S
    obtain ⟨s, -, hs⟩ := finset_comprehension (Γ := 𝚺) (m := 2) (P := HenkinSet S c₀)
      (by definability) a
    exact ⟨s, hs⟩
  isFormula _ h := h.isFormula
  complete x hx := by
    by_cases h : HenkinSet S c₀ x
    · exact Or.inl h
    · exact Or.inr ((HenkinSet.neg_iff hc₀ hcons hx).mpr h)
  consistent s hs hd := by
    have h₁ : HenkinSet S c₀ ^⊥ :=
      HenkinSet.of_derivable hc₀ hcons (s := s) (by simp) hs
        (hd.wk (by simp [hd.isFormulaSet]) (by intro x hx; simp [hx]))
    have h₂ : HenkinSet S c₀ (neg L ^⊥) :=
      HenkinSet.of_provable S hc₀ (by simp)
        (by simpa using (Derivable.verum (by simp) (by simp)).toProvable)
    exact (HenkinSet.neg_iff hc₀ hcons (by simp)).mp h₂ h₁
  exists_witness α hα h := HenkinSet.exists_substs1 hc₀ hcons hα h

@[simp]
lemma Completion.mem_ofHenkinSet {hc₀ : IsFormulaSet L c₀} {hcons : ¬Derivable S c₀} {x : V} :
    x ∈ Completion.ofHenkinSet hc₀ hcons ↔ HenkinSet S c₀ x := Iff.rfl

end completion

section closure

theorem henkinSet_of_tprovable {φ : Formula V L} (h : S.internalize V ⊢ φ) :
    HenkinSet S ∅ φ.val :=
  HenkinSet.of_provable S IsFormulaSet.empty (Semiformula.isSemiformula_zero φ)
    (tprovable_iff_provable.mp h)

variable (hcons : S.Consistent V)

/-- The completion of `S` given by the Henkin set of the empty sequent. -/
def henkinCompletion : Completion S V :=
  .ofHenkinSet .empty (not_derivable_empty_of_consistent hcons)

include hcons

theorem henkinSet_of_tprovable_imp {φ ψ : Formula V L} (h : S.internalize V ⊢ φ 🡒 ψ)
    (hφ : HenkinSet S ∅ φ.val) : HenkinSet S ∅ ψ.val :=
  (henkinCompletion S hcons).mem_of_tprovable_imp h hφ

theorem henkinSet_neg_iff {φ : Formula V L} : HenkinSet S ∅ (∼φ).val ↔ ¬HenkinSet S ∅ φ.val :=
  (henkinCompletion S hcons).mem_not_iff

theorem henkinSet_not_falsum : ¬HenkinSet S ∅ (⊥ : Formula V L).val :=
  (henkinCompletion S hcons).not_mem_falsum

theorem henkinSet_and_iff {φ ψ : Formula V L} :
    HenkinSet S ∅ (φ ⋏ ψ).val ↔ HenkinSet S ∅ φ.val ∧ HenkinSet S ∅ ψ.val :=
  (henkinCompletion S hcons).mem_and_iff

theorem henkinSet_or_iff {φ ψ : Formula V L} :
    HenkinSet S ∅ (φ ⋎ ψ).val ↔ HenkinSet S ∅ φ.val ∨ HenkinSet S ∅ ψ.val :=
  (henkinCompletion S hcons).mem_or_iff

theorem henkinSet_exs_iff {φ : Semiformula V L 1} :
    HenkinSet S ∅ (∃¹ φ).val ↔
      ∃ u : V, HenkinSet S ∅ (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val :=
  (henkinCompletion S hcons).mem_exs_iff

theorem henkinSet_all_iff {φ : Semiformula V L 1} :
    HenkinSet S ∅ (∀¹ φ).val ↔
      ∀ u : V, HenkinSet S ∅ (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val :=
  (henkinCompletion S hcons).mem_all_iff

theorem henkinSet_conj_iff {k : ℕ} (v : Fin k → Formula V L) :
    HenkinSet S ∅ (Matrix.conj v).val ↔ ∀ i, HenkinSet S ∅ (v i).val :=
  (henkinCompletion S hcons).mem_conj_iff v

end closure

section equality

variable [L.Eq] [𝗘𝗤 L ⪯ S]

/-- The free variables `^&u` and `^&v` are provably equal in the Henkin set. -/
def HenkinEq (u v : V) : Prop :=
  HenkinSet S ∅ (Semiformula.equal (Semiterm.fvar u) (Semiterm.fvar v) : Formula V L).val

/-- The free variable `^&a` is the least of the free variables provably equal to it. -/
def IsRepresentative (a : V) : Prop := ∀ y < a, ¬HenkinEq S y a

theorem henkinSet_equal_refl (t : Semiterm V L 0) : HenkinSet S ∅ (Semiformula.equal t t).val :=
  henkinSet_of_tprovable S <| tprovable_equal_refl S t

theorem HenkinEq.refl (u : V) : HenkinEq S u u := henkinSet_equal_refl S (Semiterm.fvar u)

variable (hcons : S.Consistent V)
include hcons

theorem henkinSet_equal_symm {s t : Semiterm V L 0}
    (h : HenkinSet S ∅ (Semiformula.equal s t).val) : HenkinSet S ∅ (Semiformula.equal t s).val :=
  (henkinCompletion S hcons).mem_equal_symm h

theorem henkinSet_equal_trans {s t u : Semiterm V L 0}
    (h₁ : HenkinSet S ∅ (Semiformula.equal s t).val)
    (h₂ : HenkinSet S ∅ (Semiformula.equal t u).val) : HenkinSet S ∅ (Semiformula.equal s u).val :=
  (henkinCompletion S hcons).mem_equal_trans h₁ h₂

theorem henkinSet_equal_func {k : ℕ} (f : L.Func k) {s u : SemitermVec V L k 0}
    (h : ∀ i, HenkinSet S ∅ (Semiformula.equal (s i) (u i)).val) :
    HenkinSet S ∅ (Semiformula.equal (Semiterm.func f s) (Semiterm.func f u)).val :=
  (henkinCompletion S hcons).mem_equal_func f h

theorem henkinSet_rel_iff {k : ℕ} (R : L.Rel k) {s u : SemitermVec V L k 0}
    (h : ∀ i, HenkinSet S ∅ (Semiformula.equal (s i) (u i)).val) :
    HenkinSet S ∅ (Semiformula.rel R s).val ↔ HenkinSet S ∅ (Semiformula.rel R u).val :=
  (henkinCompletion S hcons).mem_rel_iff R h

theorem HenkinEq.symm {u v : V} (h : HenkinEq S u v) : HenkinEq S v u :=
  henkinSet_equal_symm S hcons h

theorem HenkinEq.trans {u v w : V} (h₁ : HenkinEq S u v) (h₂ : HenkinEq S v w) :
    HenkinEq S u w :=
  henkinSet_equal_trans S hcons h₁ h₂

theorem exists_isRepresentative (u : V) : ∃ a, IsRepresentative S a ∧ HenkinEq S a u :=
  (henkinCompletion S hcons).exists_isRepresentative u

theorem IsRepresentative.eq_of_henkinEq {a b : V} (ha : IsRepresentative S a)
    (hb : IsRepresentative S b) (h : HenkinEq S a b) : a = b :=
  Completion.IsRepresentative.eq_of_equal (C := henkinCompletion S hcons) ha hb h

theorem exists_isRepresentative_henkinFunc {k : ℕ} (f : L.Func k) (v : Fin k → V) :
    ∃ y, IsRepresentative S y ∧
      HenkinSet S ∅ (Semiformula.equal (Semiterm.func f (fun i ↦ Semiterm.fvar (v i)))
        (Semiterm.fvar y) : Formula V L).val :=
  (henkinCompletion S hcons).exists_isRepresentative_equal _

theorem IsRepresentative.eq_of_henkinFunc {k : ℕ} (f : L.Func k) (v : Fin k → V) {y y' : V}
    (hy : IsRepresentative S y) (hy' : IsRepresentative S y')
    (h : HenkinSet S ∅ (Semiformula.equal (Semiterm.func f (fun i ↦ Semiterm.fvar (v i)))
      (Semiterm.fvar y) : Formula V L).val)
    (h' : HenkinSet S ∅ (Semiformula.equal (Semiterm.func f (fun i ↦ Semiterm.fvar (v i)))
      (Semiterm.fvar y') : Formula V L).val) : y = y' :=
  hy.eq_of_henkinEq S hcons hy'
    (henkinSet_equal_trans S hcons (henkinSet_equal_symm S hcons h) h')

theorem henkinSet_equal_fvar_iff {a b : V} (ha : IsRepresentative S a) (hb : IsRepresentative S b) :
    HenkinSet S ∅ (Semiformula.equal (Semiterm.fvar a) (Semiterm.fvar b) : Formula V L).val ↔
      a = b :=
  Completion.Equal.iff_eq (C := henkinCompletion S hcons) ha hb

end equality

section operators

variable [L.Eq]

/-- The `𝚷ᴬ₂` formula of `henkinDomain S`. -/
noncomputable def henkinDomainDef : 𝚷ᴬ₂.Semisentence 1 := .mkPi
  “a. ∀ y < a, ∀ t, !qqFvarDef t y → ∀ s, !qqFvarDef s a → ∀ e, !mkVec₂Def e t s →
    ∀ c, !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e →
    ¬!(henkinSetDef S).sigma.val 0 c”
  (by simp)

/-- The `𝚺ᴬ₂` formula of `henkinRel S R`. -/
noncomputable def henkinRelDef {k : ℕ} (R : L.Rel k) : 𝚺ᴬ₂.Semisentence k := .mkSigma
  “∃ w, !lenDef ↑k w ∧ (⋀ i, ∃ z, !nthDef z w ↑(i : Fin k).val ∧ !qqFvarDef z #i.succ.succ) ∧
    ∃ c, !qqRelDef c ↑k ↑(Encodable.encode R) w ∧ !(henkinSetDef S).sigma.val 0 c”
  (by simp)

/-- The `𝚺ᴬ₂` formula of `henkinFunc S f`. -/
noncomputable def henkinFuncDef {k : ℕ} (f : L.Func k) : 𝚺ᴬ₂.Semisentence (k + 1) := .mkSigma
  “z. ∃ w, !lenDef ↑k w ∧
    (⋀ i, ∃ t, !nthDef t w ↑(i : Fin k).val ∧ !qqFvarDef t #i.succ.succ.succ) ∧
    ∃ t, !qqFuncDef t ↑k ↑(Encodable.encode f) w ∧ ∃ s, !qqFvarDef s z ∧ ∃ e, !mkVec₂Def e t s ∧
    ∃ c, !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e ∧
    !(henkinSetDef S).sigma.val 0 c”
  (by simp)

/-- The representatives of the free variables up to provable equality. -/
noncomputable def henkinDomain : Semiformula.Operator ℒₒᵣ 1 := ⟨(henkinDomainDef S).val⟩

/-- The relation symbol `R` holds of the free variables `y₀, …, y_{k-1}` when `R(^&y₀, …)` is in
the Henkin set. -/
noncomputable def henkinRel {k : ℕ} (R : L.Rel k) : Semiformula.Operator ℒₒᵣ k :=
  ⟨(henkinRelDef S R).val⟩

/-- The function symbol `f` maps the free variables `y₀, …, y_{k-1}` to `z` when
`f(^&y₀, …) = ^&z` is in the Henkin set. -/
noncomputable def henkinFunc {k : ℕ} (f : L.Func k) : Semiformula.Operator ℒₒᵣ (k + 1) :=
  ⟨(henkinFuncDef S f).val⟩

@[simp]
theorem henkinDomain_val (a : V) : (henkinDomain S).val ![a] ↔ IsRepresentative S a := by
  simp [henkinDomain, henkinDomainDef, Semiformula.Operator.val, IsRepresentative, HenkinEq,
    Semiformula.equal, numeral_eq_natCast, quote_rel_def, emptyset_def]

omit [L.Eq] in
@[simp]
theorem henkinRel_val {k : ℕ} (R : L.Rel k) (v : Fin k → V) :
    (henkinRel S R).val v ↔
      HenkinSet S ∅ (Semiformula.rel R (fun i ↦ Semiterm.fvar (v i)) : Formula V L).val := by
  simp [henkinRel, henkinRelDef, Semiformula.Operator.val]
  simp only [← and_assoc, ← eq_matrixToVec_iff, exists_eq_left]
  rfl

@[simp]
theorem henkinFunc_val {k : ℕ} (f : L.Func k) (z : V) (v : Fin k → V) :
    (henkinFunc S f).val (z :> v) ↔
      HenkinSet S ∅ (Semiformula.equal (Semiterm.func f (fun i ↦ Semiterm.fvar (v i)))
        (Semiterm.fvar z) : Formula V L).val := by
  simp [henkinFunc, henkinFuncDef, Semiformula.Operator.val]
  simp only [← and_assoc, ← eq_matrixToVec_iff, exists_eq_left]
  rfl

end operators

end HenkinSet

section satisfaction

variable {L : Language} [L.Encodable] [L.LORDefinable] (S : Theory L) [S.Presentation 𝚺 1]

/-- The instance of the coded formula `a` by the free variables listed by the first `n` entries of
`s` is in the Henkin set of `S`. -/
def HenkinSatisfies (a n s : V) : Prop := HenkinSet S ∅ (subst L (henkinFvarVec n s) a)

/-- The `𝚺ᴬ₂` formula defining `HenkinSatisfies S`. -/
noncomputable def henkinSatisfiesDef : 𝚺ᴬ₂.Semisentence 3 := .mkSigma
  “a n s. ∃ w, !henkinFvarVecGraph w n s ∧ ∃ c, !(substsGraph L) c w a ∧
    !(henkinSetDef S).sigma.val 0 c”
  (by simp)

instance HenkinSatisfies.defined :
    𝚺ᴬ₂-Relation₃[V] (HenkinSatisfies S) via henkinSatisfiesDef S := .mk fun v ↦ by
  simp [henkinSatisfiesDef, HenkinSatisfies, emptyset_def]

section equality

variable [L.Eq]

/-- The equation of the instance of the coded term `t` by the free variables listed by the first
`n` entries of `s` with the free variable `^&z` is in the Henkin set of `S`. -/
def HenkinEquates (t n s z : V) : Prop :=
  HenkinSet S ∅ (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V)
    ?[termSubst L (henkinFvarVec n s) t, ^&z])

/-- The `𝚺ᴬ₂` formula defining `HenkinEquates S`. -/
noncomputable def henkinEquatesDef : 𝚺ᴬ₂.Semisentence 4 := .mkSigma
  “t n s z. ∃ w, !henkinFvarVecGraph w n s ∧ ∃ u, !(termSubstGraph L) u w t ∧
    ∃ x, !qqFvarDef x z ∧ ∃ e, !mkVec₂Def e u x ∧
    ∃ c, !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e ∧
    !(henkinSetDef S).sigma.val 0 c”
  (by simp)

instance HenkinEquates.defined :
    𝚺ᴬ₂-Relation₄[V] (HenkinEquates S) via henkinEquatesDef S := .mk fun v ↦ by
  simp [henkinEquatesDef, HenkinEquates, numeral_eq_natCast, emptyset_def]

instance IsRepresentative.defined :
    𝚷ᴬ₂-Predicate[V] (IsRepresentative S) via henkinDomainDef S := .mk fun v ↦ by
  simp [henkinDomainDef, IsRepresentative, HenkinEq, Semiformula.equal, numeral_eq_natCast,
    quote_rel_def, emptyset_def]

end equality

section closure

variable {S}

private lemma henkinSet_subst_iff {n p : V} (hp : IsSemiformula L n p) (s : V) :
    HenkinSatisfies S p n s ↔ HenkinSet S ∅
      (⟨subst L (henkinFvarVec n s) p, hp.subst (isSemitermVec_henkinFvarVec L n s)⟩ :
        Formula V L).val := Iff.rfl

private lemma henkinSatisfies_ppair_iff {n p : V} (hp : IsSemiformula L (n + 1) p) (s u : V) :
    HenkinSatisfies S p (n + 1) (ppair u s) ↔
      HenkinSet S ∅ ((⟨subst L (qVec L (henkinFvarVec n s)) p, by
        simpa using hp.subst (isSemitermVec_henkinFvarVec L n s).qVec⟩ :
          Semiformula V L 1).subst ![(Semiterm.fvar u : Term V L)]).val := by
  rw [Semiformula.val_subst_fvar, HenkinSatisfies, henkinFvarVec_ppair,
    substs1_subst_qVec (isSemitermVec_henkinFvarVec L n s) hp (by simp)]

variable (hcons : S.Consistent V)
include hcons

omit hcons in
lemma henkinSatisfies_verum (n s : V) : HenkinSatisfies S ^⊤ n s := by
  simpa [HenkinSatisfies] using henkinSet_of_tprovable S (φ := (⊤ : Formula V L)) (by simp)

lemma not_henkinSatisfies_falsum (n s : V) : ¬HenkinSatisfies S ^⊥ n s := by
  simpa [HenkinSatisfies] using henkinSet_not_falsum S hcons

lemma henkinSatisfies_and_iff {n p q : V} (hp : IsSemiformula L n p) (hq : IsSemiformula L n q)
    (s : V) :
    HenkinSatisfies S (p ^⋏ q) n s ↔ HenkinSatisfies S p n s ∧ HenkinSatisfies S q n s := by
  rw [henkinSet_subst_iff hp, henkinSet_subst_iff hq, ← henkinSet_and_iff S hcons]
  simp [HenkinSatisfies, hp.isUFormula, hq.isUFormula]

lemma henkinSatisfies_or_iff {n p q : V} (hp : IsSemiformula L n p) (hq : IsSemiformula L n q)
    (s : V) :
    HenkinSatisfies S (p ^⋎ q) n s ↔ HenkinSatisfies S p n s ∨ HenkinSatisfies S q n s := by
  rw [henkinSet_subst_iff hp, henkinSet_subst_iff hq, ← henkinSet_or_iff S hcons]
  simp [HenkinSatisfies, hp.isUFormula, hq.isUFormula]

lemma henkinSatisfies_neg_iff {n p : V} (hp : IsSemiformula L n p) (s : V) :
    HenkinSatisfies S (neg L p) n s ↔ ¬HenkinSatisfies S p n s := by
  rw [henkinSet_subst_iff hp, ← henkinSet_neg_iff S hcons, HenkinSatisfies,
    substs_neg hp (isSemitermVec_henkinFvarVec L n s)]
  rfl

lemma henkinSatisfies_all_iff {n p : V} (hp : IsSemiformula L (n + 1) p) (s : V) :
    HenkinSatisfies S (^∀ p) n s ↔ ∀ u, HenkinSatisfies S p (n + 1) (ppair u s) := by
  have hw := isSemitermVec_henkinFvarVec L n s
  let φ : Semiformula V L 1 := ⟨subst L (qVec L (henkinFvarVec n s)) p, by
    simpa using hp.subst hw.qVec⟩
  have h₁ : HenkinSatisfies S (^∀ p) n s ↔ HenkinSet S ∅ (∀¹ φ).val := by
    simp [HenkinSatisfies, φ, hp.isUFormula]
  rw [h₁, henkinSet_all_iff S hcons]
  exact forall_congr' fun u ↦ (henkinSatisfies_ppair_iff hp s u).symm

lemma henkinSatisfies_exs_iff {n p : V} (hp : IsSemiformula L (n + 1) p) (s : V) :
    HenkinSatisfies S (^∃ p) n s ↔ ∃ u, HenkinSatisfies S p (n + 1) (ppair u s) := by
  have hw := isSemitermVec_henkinFvarVec L n s
  let φ : Semiformula V L 1 := ⟨subst L (qVec L (henkinFvarVec n s)) p, by
    simpa using hp.subst hw.qVec⟩
  have h₁ : HenkinSatisfies S (^∃ p) n s ↔ HenkinSet S ∅ (∃¹ φ).val := by
    simp [HenkinSatisfies, φ, hp.isUFormula]
  rw [h₁, henkinSet_exs_iff S hcons]
  exact exists_congr fun u ↦ (henkinSatisfies_ppair_iff hp s u).symm

omit hcons in
lemma henkinSatisfies_zero_iff {p : V} (hp : IsFormula L p) (s : V) :
    HenkinSatisfies S p 0 s ↔ HenkinSet S ∅ p := by
  rw [HenkinSatisfies, henkinFvarVec_zero,
    subst_eq_self hp (by simp) (fun i hi ↦ absurd hi (by simp))]

end closure

section atomic

variable [L.Eq] {S}

omit [L.Eq] in
private lemma isSemiterm_termSubst {n t : V} (ht : IsSemiterm L n t) (s : V) :
    IsSemiterm L 0 (termSubst L (henkinFvarVec n s) t) :=
  (isSemitermVec_henkinFvarVec L n s).termSubst ht

private lemma henkinEquates_iff {n t : V} (ht : IsSemiterm L n t) (s z : V) :
    HenkinEquates S t n s z ↔ HenkinSet S ∅ (Semiformula.equal
      (⟨termSubst L (henkinFvarVec n s) t, isSemiterm_termSubst ht s⟩ : Term V L)
      (Semiterm.fvar z)).val := by
  simp [HenkinEquates, Semiformula.equal, quote_rel_def]

omit [L.Eq] in
lemma isSemitermVec_matrixToVec {n : V} {k : ℕ} {t : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) : IsSemitermVec L (k : V) n (matrixToVec t) := by
  apply IsSemitermVec.iff.mpr
  apply And.intro (by simp)
  intro i hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < k := by exact_mod_cast hi
  have e := matrixToVec_nth t ⟨j, hj⟩
  beta_reduce at e
  rw [e]
  exact ht _

omit [L.Eq] in
private lemma termSubstVec_matrixToVec {n : V} {k : ℕ} {t : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) (s : V) :
    termSubstVec L (k : V) (henkinFvarVec n s) (matrixToVec t) =
      SemitermVec.val (fun j ↦ (⟨termSubst L (henkinFvarVec n s) (t j),
        isSemiterm_termSubst (ht j) s⟩ : Term V L)) := by
  have hv := (isSemitermVec_matrixToVec ht).isUTerm
  apply nth_ext' (k : V) (by simp [hv]) (by simp)
  intro i hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < k := by exact_mod_cast hi
  rw [nth_termSubstVec hv hi]
  have e := SemitermVec.val_nth_eq (fun j ↦
    (⟨termSubst L (henkinFvarVec n s) (t j), isSemiterm_termSubst (ht j) s⟩ : Term V L))
    ⟨j, hj⟩
  beta_reduce at e
  rw [e]
  have e' := matrixToVec_nth t ⟨j, hj⟩
  beta_reduce at e'
  rw [e']

variable (hcons : S.Consistent V)
include hcons

variable [𝗘𝗤 L ⪯ S]

lemma henkinSatisfies_rel_iff {k : ℕ} (R : L.Rel k) {n : V} {t z : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) (s : V) (h : ∀ j, HenkinEquates S (t j) n s (z j)) :
    HenkinSatisfies S (^rel (k : V) ⌜R⌝ (matrixToVec t)) n s ↔
      HenkinSet S ∅ (Semiformula.rel R (fun j ↦ Semiterm.fvar (z j)) : Formula V L).val := by
  have hv := (isSemitermVec_matrixToVec ht).isUTerm
  rw [HenkinSatisfies, substs_rel (by simp) hv, termSubstVec_matrixToVec ht s,
    ← Semiformula.rel_val]
  exact henkinSet_rel_iff S hcons R fun j ↦ (henkinEquates_iff (ht j) s (z j)).mp (h j)

lemma henkinEquates_func_iff {k : ℕ} (f : L.Func k) {n : V} {t z : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) (s y : V) (h : ∀ j, HenkinEquates S (t j) n s (z j)) :
    HenkinEquates S (^func (k : V) ⌜f⌝ (matrixToVec t)) n s y ↔
      HenkinSet S ∅ (Semiformula.equal (Semiterm.func f fun j ↦ Semiterm.fvar (z j))
        (Semiterm.fvar y) : Formula V L).val := by
  have hv := isSemitermVec_matrixToVec ht
  have ht' : IsSemiterm L n (^func (k : V) ⌜f⌝ (matrixToVec t)) :=
    IsSemiterm.func.mpr ⟨by simp, hv⟩
  rw [henkinEquates_iff ht']
  have e : (⟨termSubst L (henkinFvarVec n s) (^func (k : V) ⌜f⌝ (matrixToVec t)),
      isSemiterm_termSubst ht' s⟩ : Term V L) = Semiterm.func f (fun j ↦
        ⟨termSubst L (henkinFvarVec n s) (t j), isSemiterm_termSubst (ht j) s⟩) := by
    apply Semiterm.ext
    change termSubst L _ _ = _
    rw [Semiterm.func_val, termSubst_func (by simp) hv.isUTerm, termSubstVec_matrixToVec ht s]
  rw [e]
  have hfz := henkinSet_equal_func S hcons f
    fun j ↦ (henkinEquates_iff (ht j) s (z j)).mp (h j)
  constructor
  · intro hf
    exact henkinSet_equal_trans S hcons (henkinSet_equal_symm S hcons hfz) hf
  · intro hf
    exact henkinSet_equal_trans S hcons hfz hf

lemma exists_henkinEquates {n t : V} (ht : IsSemiterm L n t) (s : V) :
    ∃ z, IsRepresentative S z ∧ HenkinEquates S t n s z := by
  let u : Term V L := ⟨termSubst L (henkinFvarVec n s) t, isSemiterm_termSubst ht s⟩
  have h₁ : S.internalize V ⊢ ∃¹ (Semiformula.equal u.bShift (Semiterm.bvar 0)) :=
    TProof.ex_intro! _ u <| by simpa [Semiformula.equal] using tprovable_equal_refl S u
  obtain ⟨w, hw⟩ := (henkinSet_exs_iff S hcons).mp (henkinSet_of_tprovable S h₁)
  obtain ⟨z, hz, hzw⟩ := exists_isRepresentative S hcons w
  have h₂ : HenkinSet S ∅ (Semiformula.equal u (Semiterm.fvar w) : Formula V L).val := by
    simpa [Semiformula.equal] using hw
  exact ⟨z, hz, (henkinEquates_iff ht s z).mpr
    (henkinSet_equal_trans S hcons h₂ (HenkinEq.symm S hcons hzw))⟩

lemma henkinSatisfies_rel_iff_forall {k : ℕ} (R : L.Rel k) {n : V} {t : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) (s : V) :
    (∀ z : Fin k → V, (∀ j, IsRepresentative S (z j) ∧ HenkinEquates S (t j) n s (z j)) →
      HenkinSet S ∅ (Semiformula.rel R (fun j ↦ Semiterm.fvar (z j)) : Formula V L).val) ↔
      HenkinSatisfies S (^rel (k : V) ⌜R⌝ (matrixToVec t)) n s := by
  constructor
  · intro h
    choose z hz using fun j ↦ exists_henkinEquates hcons (ht j) s
    exact (henkinSatisfies_rel_iff hcons R ht s fun j ↦ (hz j).2).mpr (h z hz)
  · intro h z hz
    exact (henkinSatisfies_rel_iff hcons R ht s fun j ↦ (hz j).2).mp h

lemma henkinEquates_func_iff_forall {k : ℕ} (f : L.Func k) {n : V} {t : Fin k → V}
    (ht : ∀ j, IsSemiterm L n (t j)) (s y : V) :
    (∀ z : Fin k → V, (∀ j, IsRepresentative S (z j) ∧ HenkinEquates S (t j) n s (z j)) →
      HenkinSet S ∅ (Semiformula.equal (Semiterm.func f fun j ↦ Semiterm.fvar (z j))
        (Semiterm.fvar y) : Formula V L).val) ↔
      HenkinEquates S (^func (k : V) ⌜f⌝ (matrixToVec t)) n s y := by
  constructor
  · intro h
    choose z hz using fun j ↦ exists_henkinEquates hcons (ht j) s
    exact (henkinEquates_func_iff hcons f ht s y fun j ↦ (hz j).2).mpr (h z hz)
  · intro h z hz
    exact (henkinEquates_func_iff hcons f ht s y fun j ↦ (hz j).2).mp h

omit hcons [𝗘𝗤 L ⪯ S] in
lemma henkinEquates_bvar_iff {n i : V} (hi : i < n) (s z : V) :
    HenkinEquates S (^#i) n s z ↔ HenkinEq S ((dec s).[i]) z := by
  simp [HenkinEquates, HenkinEq, Semiformula.equal, quote_rel_def,
    nth_henkinFvarVec _ _ _ hi]

end atomic

end satisfaction

section arithmetic

variable {S : ArithmeticTheory} [S.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ S] (hcons : S.Consistent V)

include hcons

/-- Satisfaction in the Henkin set of an arithmetical theory respects provable equality of the
first entry of the list. -/
lemma henkinSatisfies_ppair_of_henkinEq {n p : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p) (s : V)
    {u v : V} (huv : HenkinEq S u v) (h : HenkinSatisfies S p (n + 1) (ppair u s)) :
    HenkinSatisfies S p (n + 1) (ppair v s) := by
  rw [henkinSatisfies_ppair_iff hp] at h ⊢
  have e : (Semiformula.equal (Semiterm.fvar u) (Semiterm.fvar v) : Formula V ℒₒᵣ) =
      (Semiterm.fvar u ≐ Semiterm.fvar v) := by
    ext; simp [Semiformula.equal, Arithmetic.qqEQ]
  have huv' : HenkinSet S ∅ (Semiterm.fvar u ≐ Semiterm.fvar v : Formula V ℒₒᵣ).val := by
    rw [← e]; exact huv
  exact HenkinSet.modus_ponens IsFormulaSet.empty (not_derivable_empty_of_consistent hcons) h
    (henkinSet_of_tprovable_imp S hcons (Arithmetic.replace S _ _ _) huv')

lemma henkinSatisfies_all_iff_isRepresentative {n p : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (s : V) :
    HenkinSatisfies S (^∀ p) n s ↔
      ∀ y, IsRepresentative S y → HenkinSatisfies S p (n + 1) (ppair y s) := by
  rw [henkinSatisfies_all_iff hcons hp]
  constructor
  · intro h y _
    exact h y
  · intro h u
    obtain ⟨y, hy, hyu⟩ := exists_isRepresentative S hcons u
    exact henkinSatisfies_ppair_of_henkinEq hcons hp s hyu (h y hy)

lemma henkinSatisfies_exs_iff_isRepresentative {n p : V} (hp : IsSemiformula ℒₒᵣ (n + 1) p)
    (s : V) :
    HenkinSatisfies S (^∃ p) n s ↔
      ∃ y, IsRepresentative S y ∧ HenkinSatisfies S p (n + 1) (ppair y s) := by
  rw [henkinSatisfies_exs_iff hcons hp]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, hy, hyu⟩ := exists_isRepresentative S hcons u
    exact ⟨y, hy, henkinSatisfies_ppair_of_henkinEq hcons hp s
      (HenkinEq.symm S hcons hyu) hu⟩
  · rintro ⟨y, -, hy⟩
    exact ⟨y, hy⟩

end arithmetic

end HenkinCompletion

end FFL.FirstOrder.Arithmetic.Bootstrapping
