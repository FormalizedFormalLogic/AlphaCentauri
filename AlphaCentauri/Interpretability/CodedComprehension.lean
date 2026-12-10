module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Exponential.BitRelation
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Pairing.Square

/-!
# Coded comprehension

Finitely many sentences saying that sets coded by binary digits are closed under the operations
generating the bounded formulas.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- `c` has an exponential. -/
def smallDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “c. ∃ y, !exponentialDef c y”

variable {N : Type*} [ORingStructure N] {k : ℕ}

namespace CodedComprehension

/-- `e` belongs to the set coded by `u`, read through `bitDef`. -/
def Mem (e u : N) : Prop := N ⊧/![e, u] bitDef.val

/-- `c` has an exponential, read through `smallDef`. -/
def Small (c : N) : Prop := N ⊧/![c] smallDef.val

end CodedComprehension

open CodedComprehension

/-- Comprehension for `θ e c q⃗` over `e < c`, for every `c` satisfying `smallDef`. -/
def codeComprehension (θ : 𝚺ᴬ₀.Semisentence (k + 2)) : ArithmeticSentence :=
  ∀¹* “∀ c, !smallDef c → ∃ w, ∀ e < c, (!bitDef e w ↔ !θ.val e c ⋯)”

lemma models_codeComprehension_iff {θ : 𝚺ᴬ₀.Semisentence (k + 2)} :
    N↓[ℒₒᵣ] ⊧ codeComprehension θ ↔
      ∀ (q : Fin k → N) (c : N), Small c → ∃ w, ∀ e < c, Mem e w ↔ N ⊧/(e :> c :> q) θ.val := by
  have h (e w c : N) (q : Fin k → N) : (Semiterm.val (L := ℒₒᵣ) (e :> w :> c :> q) Empty.elim ∘
      (#0 :> #2 :> fun i ↦ #i.succ.succ.succ)) = e :> c :> q := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => cases i using Fin.cases <;> simp
  simp [codeComprehension, models_iff, Small, Mem, h]

namespace CodedComprehension

/-! ### The formulas `θ e c q⃗` of the comprehension sentences -/

/-- `⊥`. -/
def falsity : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “e c. ⊥”

/-- `¬(e ∈ u)`. -/
def complement : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “e c u. ¬!bitDef e u”

/-- `e ∈ u ∧ e ∈ v`. -/
def intersection : 𝚺ᴬ₀.Semisentence 4 := .mkSigma “e c u v. !bitDef e u ∧ !bitDef e v”

/-- `e ∈ u ∨ e ∈ v`. -/
def union : 𝚺ᴬ₀.Semisentence 4 := .mkSigma “e c u v. !bitDef e u ∨ !bitDef e v”

/-- `∀ z < d, ⟨z, e⟩ ∈ u` for the pairing `squarePair`. -/
def boundedForall : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “e c d u. ∀ z < d, !bitDef ((z + e) * (z + e) + z) u”

/-- `∃ z < d, ⟨z, e⟩ ∈ u` for the pairing `squarePair`. -/
def boundedExists : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma “e c d u. ∃ z < d, !bitDef ((z + e) * (z + e) + z) u”

/-- `∃ x r < c, e = ⟨x, x, r⟩` for the pairing `squarePair`. -/
def variableZero : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma “e c. ∃ x < c, ∃ r < c,
    e = (x + ((x + r) * (x + r) + x)) * (x + ((x + r) * (x + r) + x)) + x”

/-- `∃ y x r < c, e = ⟨y, x, r⟩ ∧ ⟨y, r⟩ ∈ u` for the pairing `squarePair`. -/
def variableShift : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma “e c u. ∃ y < c, ∃ x < c, ∃ r < c,
    e = (y + ((x + r) * (x + r) + x)) * (y + ((x + r) * (x + r) + x)) + y ∧
    !bitDef ((y + r) * (y + r) + y) u”

/-- `∃ r < c, e = ⟨p, r⟩` for the pairing `squarePair`. -/
def constant : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “e c p. ∃ r < c, e = (p + r) * (p + r) + p”

/-- `∃ y r < c, ∃ y₁ y₂ < d, e = ⟨y, r⟩ ∧ y = y₁ + y₂ ∧ ⟨y₁, r⟩ ∈ u ∧ ⟨y₂, r⟩ ∈ v` for the
pairing `squarePair`. -/
def addition : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma “e c d u v. ∃ y < c, ∃ r < c, ∃ y₁ < d, ∃ y₂ < d,
    e = (y + r) * (y + r) + y ∧ y = y₁ + y₂ ∧
    !bitDef ((y₁ + r) * (y₁ + r) + y₁) u ∧ !bitDef ((y₂ + r) * (y₂ + r) + y₂) v”

/-- `∃ y r < c, ∃ y₁ y₂ < d, e = ⟨y, r⟩ ∧ y = y₁ * y₂ ∧ ⟨y₁, r⟩ ∈ u ∧ ⟨y₂, r⟩ ∈ v` for the
pairing `squarePair`. -/
def multiplication : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma “e c d u v. ∃ y < c, ∃ r < c, ∃ y₁ < d, ∃ y₂ < d,
    e = (y + r) * (y + r) + y ∧ y = y₁ * y₂ ∧
    !bitDef ((y₁ + r) * (y₁ + r) + y₁) u ∧ !bitDef ((y₂ + r) * (y₂ + r) + y₂) v”

/-- `∃ y < d, ⟨y, e⟩ ∈ u ∧ ⟨y, e⟩ ∈ v` for the pairing `squarePair`. -/
def equality : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma “e c d u v. ∃ y < d,
    !bitDef ((y + e) * (y + e) + y) u ∧ !bitDef ((y + e) * (y + e) + y) v”

/-- `∃ y₁ y₂ < d, y₁ < y₂ ∧ ⟨y₁, e⟩ ∈ u ∧ ⟨y₂, e⟩ ∈ v` for the pairing `squarePair`. -/
def lessThan : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma “e c d u v. ∃ y₁ < d, ∃ y₂ < d, y₁ < y₂ ∧
    !bitDef ((y₁ + e) * (y₁ + e) + y₁) u ∧ !bitDef ((y₂ + e) * (y₂ + e) + y₂) v”

/-- The formulas of the comprehension sentences of `codedComprehension`. -/
def formulas : List ((k : ℕ) × 𝚺ᴬ₀.Semisentence (k + 2)) :=
  [⟨0, falsity⟩, ⟨1, complement⟩, ⟨2, intersection⟩, ⟨2, union⟩, ⟨2, boundedForall⟩,
    ⟨2, boundedExists⟩, ⟨0, variableZero⟩, ⟨1, variableShift⟩, ⟨1, constant⟩, ⟨3, addition⟩,
    ⟨3, multiplication⟩, ⟨3, equality⟩, ⟨3, lessThan⟩]

/-- `0` satisfies `smallDef`. -/
def smallZero : ArithmeticSentence := “!smallDef 0”

/-- `smallDef` is closed under the successor. -/
def smallSucc : ArithmeticSentence := “∀ x, !smallDef x → !smallDef (x + 1)”

/-- Every coded set containing some `⟨y, 0⟩` contains a least one. -/
def leastPair : ArithmeticSentence :=
  “∀ u, (∃ y, !bitDef ((y + 0) * (y + 0) + y) u) →
    ∃ y, !bitDef ((y + 0) * (y + 0) + y) u ∧ ∀ z < y, ¬!bitDef ((z + 0) * (z + 0) + z) u”

end CodedComprehension

/-- The closure conditions of coded sets. -/
def codedComprehension : ArithmeticTheory :=
  {CodedComprehension.smallZero, CodedComprehension.smallSucc, CodedComprehension.leastPair} ∪
    {σ | ∃ θ ∈ CodedComprehension.formulas, σ = codeComprehension θ.2}

lemma codedComprehension_finite : codedComprehension.Finite := by
  apply Set.Finite.union (Set.toFinite _)
  apply (CodedComprehension.formulas.finite_toSet.image fun θ ↦ codeComprehension θ.2).subset
  rintro σ ⟨θ, hθ, rfl⟩
  use θ
  exact ⟨hθ, rfl⟩

namespace CodedComprehension

lemma models_smallZero_iff : N↓[ℒₒᵣ] ⊧ smallZero ↔ Small (0 : N) := by
  simp [smallZero, models_iff, Small]

lemma models_smallSucc_iff : N↓[ℒₒᵣ] ⊧ smallSucc ↔ ∀ x : N, Small x → Small (x + 1) := by
  simp [smallSucc, models_iff, Small]

lemma models_leastPair_iff :
    N↓[ℒₒᵣ] ⊧ leastPair ↔ ∀ u : N, (∃ y, Mem (squarePair y 0) u) →
      ∃ y, Mem (squarePair y 0) u ∧ ∀ z < y, ¬Mem (squarePair z 0) u := by
  simp [leastPair, models_iff, Mem, squarePair]

section closure

variable [N↓[ℒₒᵣ] ⊧* codedComprehension] {c y : N}

private lemma models_of_mem {σ : ArithmeticSentence} (h : σ ∈ codedComprehension) :
    N↓[ℒₒᵣ] ⊧ σ :=
  Semantics.ModelsSet.models _ h

lemma small_zero : Small (0 : N) := models_smallZero_iff.mp <| models_of_mem <| Or.inl (by simp)

lemma Small.succ (hc : Small c) : Small (c + 1) :=
  models_smallSucc_iff.mp (models_of_mem <| Or.inl (by simp)) c hc

lemma exists_least {u : N} (h : Mem (squarePair y 0) u) :
    ∃ y, Mem (squarePair y 0) u ∧ ∀ z < y, ¬Mem (squarePair z 0) u :=
  models_leastPair_iff.mp (models_of_mem <| Or.inl (by simp)) u ⟨y, h⟩

private lemma exists_code_of_mem_formulas {θ : 𝚺ᴬ₀.Semisentence (k + 2)} (hθ : ⟨k, θ⟩ ∈ formulas)
    (q : Fin k → N) (hc : Small c) : ∃ w, ∀ e < c, Mem e w ↔ N ⊧/(e :> c :> q) θ.val :=
  models_codeComprehension_iff.mp (models_of_mem <| Or.inr ⟨_, hθ, rfl⟩) q c hc

lemma exists_falsity (hc : Small c) : ∃ w, ∀ e < c, ¬Mem e w := by
  simpa [falsity] using exists_code_of_mem_formulas (θ := falsity) (by simp [formulas]) ![] hc

lemma exists_complement (hc : Small c) (u : N) : ∃ w, ∀ e < c, Mem e w ↔ ¬Mem e u := by
  simpa [complement, Mem] using
    exists_code_of_mem_formulas (θ := complement) (by simp [formulas]) ![u] hc

lemma exists_intersection (hc : Small c) (u v : N) :
    ∃ w, ∀ e < c, Mem e w ↔ Mem e u ∧ Mem e v := by
  simpa [intersection, Mem] using
    exists_code_of_mem_formulas (θ := intersection) (by simp [formulas]) ![u, v] hc

lemma exists_union (hc : Small c) (u v : N) : ∃ w, ∀ e < c, Mem e w ↔ Mem e u ∨ Mem e v := by
  simpa [union, Mem] using exists_code_of_mem_formulas (θ := union) (by simp [formulas]) ![u, v] hc

lemma exists_boundedForall (hc : Small c) (d u : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∀ z < d, Mem (squarePair z e) u := by
  simpa [boundedForall, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := boundedForall) (by simp [formulas]) ![d, u] hc

lemma exists_boundedExists (hc : Small c) (d u : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ z < d, Mem (squarePair z e) u := by
  simpa [boundedExists, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := boundedExists) (by simp [formulas]) ![d, u] hc

lemma exists_variableZero (hc : Small c) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ x < c, ∃ r < c, e = squarePair x (squarePair x r) := by
  simpa [variableZero, squarePair] using
    exists_code_of_mem_formulas (θ := variableZero) (by simp [formulas]) ![] hc

lemma exists_variableShift (hc : Small c) (u : N) :
    ∃ w, ∀ e < c, Mem e w ↔
      ∃ y < c, ∃ x < c, ∃ r < c, e = squarePair y (squarePair x r) ∧ Mem (squarePair y r) u := by
  simpa [variableShift, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := variableShift) (by simp [formulas]) ![u] hc

lemma exists_constant (hc : Small c) (p : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ r < c, e = squarePair p r := by
  simpa [constant, squarePair] using
    exists_code_of_mem_formulas (θ := constant) (by simp [formulas]) ![p] hc

lemma exists_addition (hc : Small c) (d u v : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ y < c, ∃ r < c, ∃ y₁ < d, ∃ y₂ < d, e = squarePair y r ∧
      y = y₁ + y₂ ∧ Mem (squarePair y₁ r) u ∧ Mem (squarePair y₂ r) v := by
  simpa [addition, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := addition) (by simp [formulas]) ![d, u, v] hc

lemma exists_multiplication (hc : Small c) (d u v : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ y < c, ∃ r < c, ∃ y₁ < d, ∃ y₂ < d, e = squarePair y r ∧
      y = y₁ * y₂ ∧ Mem (squarePair y₁ r) u ∧ Mem (squarePair y₂ r) v := by
  simpa [multiplication, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := multiplication) (by simp [formulas]) ![d, u, v] hc

lemma exists_equality (hc : Small c) (d u v : N) :
    ∃ w, ∀ e < c, Mem e w ↔ ∃ y < d, Mem (squarePair y e) u ∧ Mem (squarePair y e) v := by
  simpa [equality, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := equality) (by simp [formulas]) ![d, u, v] hc

lemma exists_lessThan (hc : Small c) (d u v : N) :
    ∃ w, ∀ e < c, Mem e w ↔
      ∃ y₁ < d, ∃ y₂ < d, y₁ < y₂ ∧ Mem (squarePair y₁ e) u ∧ Mem (squarePair y₂ e) v := by
  simpa [lessThan, Mem, squarePair] using
    exists_code_of_mem_formulas (θ := lessThan) (by simp [formulas]) ![d, u, v] hc

end closure

end CodedComprehension

section ISigma0

open CodedComprehension

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma CodedComprehension.mem_iff_bitRelation {e u : V} : Mem e u ↔ BitRelation e u :=
  bitRelation_defined.iff (v := ![e, u])

lemma CodedComprehension.small_iff_exists_exponential {c : V} :
    Small c ↔ ∃ y, Exponential c y := by
  simp [Small, smallDef]

lemma models_codeComprehension (θ : 𝚺ᴬ₀.Semisentence (k + 2)) :
    V↓[ℒₒᵣ] ⊧ codeComprehension θ := by
  apply models_codeComprehension_iff.mpr
  intro q c hc
  obtain ⟨y, hy⟩ := small_iff_exists_exponential.mp hc
  have hθ : 𝚺ᴬ₀.DefinablePred fun e : V ↦ V ⊧/(e :> c :> q) θ.val :=
    Bounding.HierarchySymbol.Definable.mkPolarity (Γ := 𝚺) (m := 0)
      (Rew.bind (#0 :> &c :> fun i ↦ &(q i)) Empty.elim ▹ θ.val)
      (Bounding.Hierarchy.rew _ (by simp)) fun w ↦ by
        simp [Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons', Empty.eq_elim]
  obtain ⟨w, -, hw⟩ := exists_code_of_exponential hθ hy
  use w
  intro e he
  rw [mem_iff_bitRelation]
  exact hw e he

lemma ISigma0.provable_codeComprehension (θ : 𝚺ᴬ₀.Semisentence (k + 2)) :
    𝗜𝚺₀ ⊢ codeComprehension θ :=
  Arithmetic.complete.{0} _ _ fun _ _ _ ↦ models_codeComprehension θ

lemma ISigma0.provable_of_mem_codedComprehension {σ : ArithmeticSentence}
    (h : σ ∈ codedComprehension) : 𝗜𝚺₀ ⊢ σ := by
  rcases h with (rfl | rfl | rfl) | ⟨θ, -, rfl⟩
  · apply Arithmetic.complete.{0}
    intro V _ _
    simp [models_smallZero_iff, small_iff_exists_exponential]
  · apply Arithmetic.complete.{0}
    intro V _ _
    apply models_smallSucc_iff.mpr
    intro x hx
    obtain ⟨y, hy⟩ := small_iff_exists_exponential.mp hx
    apply small_iff_exists_exponential.mpr
    use 2 * y
    exact Exponential.exponential_succ_mul_two.mpr hy
  · apply Arithmetic.complete.{0}
    intro V _ _
    simp only [models_leastPair_iff, mem_iff_bitRelation]
    rintro u ⟨y, hy⟩
    exact ISigma0.least_number (P := fun y ↦ BitRelation (squarePair y 0) u)
      (by unfold squarePair; definability) hy
  · exact provable_codeComprehension θ.2

end ISigma0

end FFL.FirstOrder.Arithmetic
