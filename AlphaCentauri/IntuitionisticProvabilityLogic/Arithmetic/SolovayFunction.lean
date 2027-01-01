module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.CourseOfValues
public import AlphaCentauri.FirstOrder.Arithmetic.R0.FixedPoint
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DepthDerivability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ToClassical
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.IntuitionisticProvabilityLogic.Arithmetic.Sigma1
public import AlphaCentauri.IntuitionisticProvabilityLogic.Kripke.Perfect
public import AlphaCentauri.IntuitionisticProvabilityLogic.iGL.Arithmetic
public import Foundation.FirstOrder.Arithmetic.Function.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Solovay function of a perfect Kripke model

A function from numbers to the worlds of a finite Kripke model, defined together with the
`𝚺ᴬ₁`-realization and the sentences that it gives by the diagonal lemma, and its elementary
properties in the models of `𝗜𝚺₁` and in `𝗛𝗔`.

- [AM18]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic.SolovayFunction

open Entailment FirstOrder FirstOrder.Arithmetic FirstOrder.Arithmetic.Bootstrapping
  FirstOrder.Arithmetic.Bootstrapping.Arithmetic FirstOrder.Arithmetic.HeytingArithmetic Kripke
  Kripke.Model
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Ranks -/

section rank

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {d k m n p r : V}

noncomputable def depthProvableDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “k p. ∃ s, !insertDef s ↑(Encodable.encode (⊤ : Sentenceᵢ ℒₒᵣ)) 0 ∧ !depthDerivableᵢ k s p”

instance depthProvable_defined :
    𝚺ᴬ₁-Relation[V] (fun k p ↦ DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} p) via depthProvableDef :=
  .mk fun v ↦ by
    simp [depthProvableDef, DepthDerivableᵢ.defined.df, Sentenceᵢ.quote_eq_encode,
      singleton_eq_insert, emptyset_def]

/-- `d` witnesses that `p` is derivable in `𝗛𝗔` by a derivation in which every formula has depth at
most `k`. -/
def IsWitness (d k p : V) : Prop := V ⊧/![d, k, p] (minimalGraphMatrix depthProvableDef).val

instance isWitness_defined :
    𝚺ᴬ₀-Relation₃[V] IsWitness via minimalGraphMatrix depthProvableDef := .mk fun v ↦ by
  simp [IsWitness, ← Matrix.fun_eq_vec_three]

instance isWitness_definable : 𝚺ᴬ₀-Relation₃[V] IsWitness := isWitness_defined.to_definable

lemma exists_isWitness_iff :
    (∃ d, IsWitness d k p) ↔ DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} p := by
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁ := ModelsTheory.of_provably_subtheory V 𝗕𝚺₁ 𝗜𝚺₁ inferInstance
  exact (evalb_iff_exists_minimalGraphMatrix depthProvableDef ![k, p]).symm.trans <| by simp

/-- `r` is the value of `rank p n`. -/
def IsRank (r p n : V) : Prop :=
  (r = n + 1 ∨ r ≤ n ∧ ∃ d ≤ n, IsWitness d r p) ∧ ∀ k < r, ∀ d ≤ n, ¬IsWitness d k p

noncomputable def rankDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “r p n. (r = n + 1 ∨ r ≤ n ∧ ∃ d <⁺ n, !(minimalGraphMatrix depthProvableDef) d r p) ∧
    ∀ k < r, ∀ d <⁺ n, ¬!(minimalGraphMatrix depthProvableDef) d k p”

instance isRank_defined : 𝚺ᴬ₀-Relation₃[V] IsRank via rankDef := .mk fun v ↦ by
  simp [rankDef, IsRank]

lemma existsUnique_isRank (p n : V) : ∃! r, IsRank r p n := by
  have h : ∃ r, r = n + 1 ∨ r ≤ n ∧ ∃ d ≤ n, IsWitness d r p := ⟨n + 1, .inl rfl⟩
  obtain ⟨r₀, h₀⟩ := h
  obtain ⟨r, hr, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
    (P := fun r ↦ r = n + 1 ∨ r ≤ n ∧ ∃ d ≤ n, IsWitness d r p) (by definability) h₀
  have hrn : r ≤ n + 1 := hr.elim le_of_eq fun h ↦ h.1.trans le_self_add
  have h : IsRank r p n := by
    use hr
    intro k hk d hd h
    exact hmin k hk <| .inr ⟨lt_succ_iff_le.mp <| lt_of_lt_of_le hk hrn, d, hd, h⟩
  use r, h
  rintro r' ⟨hr', hmin'⟩
  rcases lt_trichotomy r' r with h' | h' | h'
  · rcases hr' with rfl | ⟨-, d, hd, hw⟩
    · exact (not_lt_of_ge hrn h').elim
    · exact (h.2 r' h' d hd hw).elim
  · exact h'
  · rcases hr with rfl | ⟨-, d, hd, hw⟩
    · have hr'n : r' ≤ n + 1 := hr'.elim le_of_eq fun h ↦ h.1.trans le_self_add
      exact (not_lt_of_ge hr'n h').elim
    · exact (hmin' r h' d hd hw).elim

/-- The least `k ≤ n` such that some `d ≤ n` witnesses that `p` is derivable in `𝗛𝗔` with depth at
most `k`, and `n + 1` if there is none. -/
noncomputable def rank (p n : V) : V := Classical.choose! (existsUnique_isRank p n)

lemma isRank_rank (p n : V) : IsRank (rank p n) p n :=
  Classical.choose!_spec (existsUnique_isRank p n)

instance rank_defined : 𝚺ᴬ₀-Function₂[V] rank via rankDef := .mk fun v ↦ by
  simp [rank, Classical.choose!_eq_iff_right, isRank_defined.df]

instance rank_definable : 𝚺ᴬ₀-Function₂[V] rank := rank_defined.to_definable

@[simp, grind .]
lemma rank_le (p n : V) : rank p n ≤ n + 1 :=
  (isRank_rank p n).1.elim le_of_eq fun h ↦ h.1.trans le_self_add

lemma rank_le_of_isWitness (h : IsWitness d k p) (hd : d ≤ n) : rank p n ≤ k := by
  by_contra! hk
  exact (isRank_rank p n).2 k hk d hd h

lemma exists_isWitness_rank (h : rank p n ≤ n) : ∃ d ≤ n, IsWitness d (rank p n) p := by
  rcases (isRank_rank p n).1 with h' | h'
  · simp [h'] at h
  · exact h'.2

end rank

/-! ### The recursion -/

section recursion

variable {κ α : Type*} (K : Model κ α) [K.IsFiniteTree]

/-- The number coding a world. -/
noncomputable def code (x : K.World) : ℕ := Finite.equivFin K.World x

variable {K} in
@[simp, grind =]
lemma code_inj {x y : K.World} : code K x = code K y ↔ x = y := by
  simp [code, Fin.val_inj]

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The relation `R` of worlds on the numbers coding them. -/
def CodedRel (R : K.World → K.World → Prop) (a b : V) : Prop :=
  ∃ x y, R x y ∧ a = code K x ∧ b = code K y

open Classical in
noncomputable def codedRelDef (R : K.World → K.World → Prop) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (⩖ p ∈ (Set.toFinite {p : K.World × K.World | R p.1 p.2}).toFinset,
    “a b. a = ↑(code K p.1) ∧ b = ↑(code K p.2)”)

instance codedRel_defined (R : K.World → K.World → Prop) :
    𝚺ᴬ₀-Relation[V] CodedRel K R via codedRelDef K R := .mk fun v ↦ by
  simp [codedRelDef, CodedRel]

instance codedRel_definable (R : K.World → K.World → Prop) : 𝚺ᴬ₀-Relation[V] CodedRel K R :=
  (codedRel_defined K R).to_definable

variable {K} in
@[simp, grind =]
lemma codedRel_code_iff {R : K.World → K.World → Prop} {x y : K.World} :
    CodedRel K R (code K x : V) (code K y) ↔ R x y := by
  constructor
  · rintro ⟨x', y', h, hx, hy⟩
    obtain rfl := code_inj.mp <| Nat.cast_injective hx
    obtain rfl := code_inj.mp <| Nat.cast_injective hy
    exact h
  · exact fun h ↦ ⟨x, y, h, rfl, rfl⟩

variable {K} in
/-- The number `n` has the tag `(i, x)`. -/
def IsTag (n i : V) (x : K.World) : Prop := π₁ n = ⟪i, (code K x : V)⟫

variable {K} in
lemma exists_isTag (n i : V) (x : K.World) : ∃ m, n ≤ m ∧ IsTag (m + 1) i x := by
  have h : n + 1 ≤ ⟪⟪i, (code K x : V)⟫, n + 1⟫ := le_pair_right _ _
  obtain ⟨d, hd⟩ := exists_add_of_le h
  use n + d
  constructor
  · simp
  · rw [IsTag, add_right_comm, ← hd, pi₁_pair]

noncomputable def isTagDef (i : ℕ) (x : K.World) : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “n. ∃ t <⁺ n, !pi₁Def t n ∧ !pairDef t ↑i ↑(code K x)”

instance isTag_defined (i : ℕ) (x : K.World) :
    𝚺ᴬ₀-Predicate[V] (fun n ↦ IsTag n i x) via isTagDef K i x := .mk fun v ↦ by
  suffices ⟪(i : V), (code K x : V)⟫ ≤ v 0 ∧ ⟪(i : V), (code K x : V)⟫ = π₁ (v 0) ↔
      π₁ (v 0) = ⟪(i : V), (code K x : V)⟫ by simpa [isTagDef, IsTag]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ pi₁_le_self _, h.symm⟩⟩

/-- The step from `x` to `z` at a number with the tag `(i, z)`, where `r` and `s` are the ranks of
`z` and `x` at `n`, and `w` is the value at `r`. -/
def Moves (n i x z r s w : V) : Prop :=
  (i = 1 ∧ CodedRel K (· ⊏ ·) x z ∧ r ≤ n) ∨
    (i = 2 ∧ CodedRel K (fun x z ↦ x ≼ z ∧ ¬x ⊏ z) x z ∧ r < s ∧ r < n ∧
      CodedRel K (· ⊏ ·) w z)

noncomputable def movesDef : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “n i x z r s w. (i = 1 ∧ !(codedRelDef K (· ⊏ ·)) x z ∧ r ≤ n) ∨
    (i = 2 ∧ !(codedRelDef K fun x z ↦ x ≼ z ∧ ¬x ⊏ z) x z ∧ r < s ∧ r < n ∧
      !(codedRelDef K (· ⊏ ·)) w z)”

@[simp]
lemma val_movesDef {v : Fin 7 → V} :
    V ⊧/v (movesDef K).val ↔ Moves K (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  simp [movesDef, Moves]

open Classical in
/-- The value at `n` computed from the sequence `T` of the values below `n`, where the vector `c`
lists the codes of the formulas whose ranks are used. -/
noncomputable def next (c n T : V) : V :=
  if n = 0 then code K K.root else
  if Moves K n (π₁ (π₁ n)) (znth T (n - 1)) (π₂ (π₁ n)) (rank c.[π₂ (π₁ n)] n)
    (rank c.[znth T (n - 1)] n) (znth T (rank c.[π₂ (π₁ n)] n))
  then π₂ (π₁ n) else znth T (n - 1)

noncomputable def walkBlueprint : CourseOfValues.Blueprint 1 where
  val := .mkSigma “y T n c. (n = 0 ∧ y = ↑(code K K.root)) ∨ (n ≠ 0 ∧
    ∃ m, !subDef m n 1 ∧ ∃ x, !znthDef x T m ∧ ∃ t, !pi₁Def t n ∧ ∃ i, !pi₁Def i t ∧
    ∃ z, !pi₂Def z t ∧ ∃ p, !nthDef p c z ∧ ∃ q, !nthDef q c x ∧ ∃ r, !rankDef r p n ∧
    ∃ s, !rankDef s q n ∧ ∃ w, !znthDef w T r ∧
    ((!(movesDef K) n i x z r s w ∧ y = z) ∨ (¬!(movesDef K) n i x z r s w ∧ y = x)))”

noncomputable def walkConstruction : CourseOfValues.Construction V (walkBlueprint K) where
  val v n T := next K (v 0) n T
  val_defined := .mk fun v ↦ by
    simp only [next]
    split_ifs <;> simp_all [walkBlueprint]

variable {K} in
/-- The value at `n` of the recursion for the vector `c` of codes of formulas. -/
noncomputable def walkAt (c n : V) : V := (walkConstruction K).result ![c] n

noncomputable def walkAtDef : 𝚺ᴬ₁.Semisentence 3 :=
  (walkBlueprint K).resultDef.rew (Rew.subst ![#1, #2, #0])

@[simp]
lemma val_walkAtDef {v : Fin 3 → V} :
    V ⊧/v (walkAtDef K).val ↔ v 1 = walkAt (K := K) (v 0) (v 2) := by
  simp [walkAtDef, walkAt, (walkConstruction K).result_defined.iff, Matrix.constant_eq_singleton]

instance walkAt_definable : 𝚺ᴬ₁-Function₂[V] walkAt (K := K) :=
  ⟨(walkAtDef K).rew (Rew.embSubsts ![#1, #0, #2]), by
    intro v
    simp⟩

variable {K}

lemma walkAt_zero (c : V) : walkAt (K := K) c 0 = code K K.root := by
  rw [walkAt, CourseOfValues.Construction.result_eq]
  simp [walkConstruction, next]

open Classical in
lemma walkAt_succ (c n : V) : walkAt (K := K) c (n + 1) =
    if Moves K (n + 1) (π₁ (π₁ (n + 1))) (walkAt (K := K) c n) (π₂ (π₁ (n + 1)))
      (rank c.[π₂ (π₁ (n + 1))] (n + 1)) (rank c.[walkAt (K := K) c n] (n + 1))
      (walkAt (K := K) c (rank c.[π₂ (π₁ (n + 1))] (n + 1)))
    then π₂ (π₁ (n + 1)) else walkAt (K := K) c n := by
  have h (m : V) (hm : m < n + 1) :
      znth ((walkConstruction K).table ![c] (n + 1)) m = walkAt (K := K) c m :=
    (walkConstruction K).znth_table hm
  rw [walkAt, CourseOfValues.Construction.result_eq]
  change next K c (n + 1) _ = _
  have e : n + 1 - 1 = n := by simp
  rw [next, ite_eq_right (by simp), e, h n (by simp)]
  congr 1
  simp only [Moves, eq_iff_iff]
  grind

lemma exists_walkAt_eq_code (c n : V) : ∃ x : K.World, walkAt (K := K) c n = code K x := by
  suffices CodedRel K Eq (walkAt (K := K) c n) (walkAt (K := K) c n) by
    obtain ⟨x, -, -, h, -⟩ := this
    exact ⟨x, h⟩
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [walkAt_zero]
  case succ n ih =>
    rw [walkAt_succ]
    split_ifs with h
    · rcases h with ⟨-, ⟨-, z, -, -, h⟩, -⟩ | ⟨-, ⟨-, z, -, -, h⟩, -⟩ <;> simp [h]
    · exact ih

end recursion

section sentences

variable {κ α : Type*} (K : Model κ α) [K.IsFiniteTree] (F : 𝚺ᴬ₁.Semisentence 2)

noncomputable def visitOf (x : K.World) : ArithmeticSentence := “∃ n, !F.val ↑(code K x) n”

noncomputable def limitOf (x : K.World) : ArithmeticSentence :=
  “∃ n, ∀ m, n ≤ m → !F.val ↑(code K x) m”

open Classical in
noncomputable def realizationOf : Sigma1Realization α where
  val a := (⩖ x ∈ (Set.toFinite {x : K.World | K x a}).toFinset, visitOf K F x)ⁱ
  mem a := ⟨_, by simp [visitOf], rfl⟩

variable [DecidableEq α] (Γ : FormulaFinset α)

open Classical in
/-- The conjunction of the formulas `B` with `□B` a subformula of `Γ` that is forced at `x`.

- [AM18] -/
noncomputable def boxConj (x : K.World) : Formula α :=
  (Γ.subfmls.prebox.filter fun B ↦ World.Forces K x (□B)).conj

noncomputable def worldOf (x : K.World) : ArithmeticSentence :=
  limitOf K F x ⋏ fefermanProvabilityPredᵢ (Theoryᵢ.Presentation.formula 𝗛𝗔).val
    ((boxConj K Γ x).interpret (realizationOf K F).toRealization 𝗛𝗔.standardProvability)

variable {K F Γ} in
@[simp]
lemma toIntuitionistic_worldOf {x : K.World} : (worldOf K F Γ x)ⁱ = (limitOf K F x)ⁱ ⋏
    𝗛𝗔.standardProvability
      ((boxConj K Γ x).interpret (realizationOf K F).toRealization 𝗛𝗔.standardProvability) := by
  rw [worldOf, Semiformula.toIntuitionistic_and, Theoryᵢ.standardProvability,
    fefermanProvability_apply]

end sentences

/-! ### The fixed point -/

section coded

private def Coded {k : ℕ} (Φ : 𝚺ᴬ₁.Semisentence 2 → Semisentenceᵢ ℒₒᵣ k) : Prop :=
  ∃ g : ℕ → ℕ, (𝚺ᴬ₁-Function₁ g) ∧ ∀ F, g ⌜F.valⁱ⌝ = ⌜Φ F⌝

namespace Coded

variable {k : ℕ} {Φ Ψ : 𝚺ᴬ₁.Semisentence 2 → Semisentenceᵢ ℒₒᵣ k}

private lemma const (φ : Semisentenceᵢ ℒₒᵣ k) : Coded fun _ ↦ φ :=
  ⟨fun _ ↦ ⌜φ⌝, by definability, fun _ ↦ rfl⟩

private lemma subst (w : Fin 2 → ClosedSemiterm ℒₒᵣ k) : Coded fun F ↦ F.valⁱ ⇜ w := by
  use fun e ↦ substᵢ ℒₒᵣ (SemitermVec.val fun i ↦
    (⌜(Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ k)⌝ : Bootstrapping.Semiterm ℕ ℒₒᵣ k)) e
  constructor
  · definability
  · intro F
    simp [Sentenceᵢ.quote_def, Rewriting.emb_subst_eq_subst_emb, Semiformulaᵢ.quote_subst]

private lemma and (h₁ : Coded Φ) (h₂ : Coded Ψ) : Coded fun F ↦ Φ F ⋏ Ψ F := by
  obtain ⟨f, hf, ef⟩ := h₁
  obtain ⟨g, hg, eg⟩ := h₂
  exact ⟨fun e ↦ f e ^⋏ g e, by definability, by simp [ef, eg]⟩

private lemma or (h₁ : Coded Φ) (h₂ : Coded Ψ) : Coded fun F ↦ Φ F ⋎ Ψ F := by
  obtain ⟨f, hf, ef⟩ := h₁
  obtain ⟨g, hg, eg⟩ := h₂
  exact ⟨fun e ↦ f e ^⋎ g e, by definability, by simp [ef, eg]⟩

private lemma imp (h₁ : Coded Φ) (h₂ : Coded Ψ) : Coded fun F ↦ Φ F 🡒 Ψ F := by
  obtain ⟨f, hf, ef⟩ := h₁
  obtain ⟨g, hg, eg⟩ := h₂
  exact ⟨fun e ↦ f e ^🡒 g e, by definability, by simp [ef, eg]⟩

variable {Φ : 𝚺ᴬ₁.Semisentence 2 → Semisentenceᵢ ℒₒᵣ (k + 1)}

private lemma all (h : Coded Φ) : Coded fun F ↦ ∀¹ Φ F := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨fun e ↦ ^∀ f e, by definability, by simp [ef]⟩

private lemma exs (h : Coded Φ) : Coded fun F ↦ ∃¹ Φ F := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨fun e ↦ ^∃ f e, by definability, by simp [ef]⟩

private lemma standardProvability {Φ : 𝚺ᴬ₁.Semisentence 2 → Sentenceᵢ ℒₒᵣ} (h : Coded Φ) :
    Coded fun F ↦ 𝗛𝗔.standardProvability (Φ F) := by
  obtain ⟨f, hf, ef⟩ := h
  use fun e ↦ substNumeralsᵢ ⌜𝗛𝗔.standardProvability.prov⌝ ![f e]
  constructor
  · simp only [substNumeralsᵢ, matrixToVec_succ, matrixToVec_nil]
    definability
  · intro F
    have h := substNumeralsᵢ_app_quote (V := ℕ) 𝗛𝗔.standardProvability.prov ![⌜Φ F⌝]
    simpa [ef, ProvabilityAbstraction.Provabilityᵢ.pr, Matrix.constant_eq_singleton] using h

private lemma disj' {ι : Type*} {Φ : ι → 𝚺ᴬ₁.Semisentence 2 → ArithmeticSemisentence k}
    (h : ∀ i, Coded fun F ↦ (Φ i F)ⁱ) (s : List ι) :
    Coded fun F ↦ (s.disj' fun i ↦ Φ i F)ⁱ := by
  induction s with
  | nil => exact const ⊥
  | cons i s ih =>
    cases s with
    | nil => exact h i
    | cons j s => exact (h i).or ih

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree]

private lemma visitOf (x : K.World) : Coded fun F ↦ (visitOf K F x)ⁱ := by
  simpa [SolovayFunction.visitOf, Semiformula.toIntuitionistic_rew] using
    (subst ![↑(code K x), #0]).exs

private lemma limitOf (x : K.World) : Coded fun F ↦ (limitOf K F x)ⁱ := by
  have h := ((const (“m n. ¬n ≤ m” : ArithmeticSemisentence 2)ⁱ).or
    (subst ![↑(code K x), #0])).all.exs
  simpa [SolovayFunction.limitOf, Semiformula.toIntuitionistic_rew, Semiformula.imp_eq] using h

private lemma interpret (A : Formula α) : Coded fun F ↦
    A.interpret (realizationOf K F).toRealization 𝗛𝗔.standardProvability := by
  induction A with
  | atom a => exact disj' visitOf _
  | falsum => exact const ⊥
  | and A B ihA ihB => exact ihA.and ihB
  | or A B ihA ihB => exact ihA.or ihB
  | imp A B ihA ihB => exact ihA.imp ihB
  | box A ih => exact ih.standardProvability

private lemma worldOf [DecidableEq α] (Γ : FormulaFinset α) (x : K.World) :
    Coded fun F ↦ (worldOf K F Γ x)ⁱ := by
  simpa using (limitOf x).and (interpret (boxConj K Γ x)).standardProvability

end Coded

end coded

section fixedpoint

variable {κ α : Type*} (K : Model κ α) [K.IsFiniteTree] [DecidableEq α] (Γ : FormulaFinset α)

/-- The vector of the codes of the sentences `∼(worldOf K F Γ x)ⁱ`. -/
noncomputable def refutationsOf (F : 𝚺ᴬ₁.Semisentence 2) : ℕ :=
  matrixToVec fun i ↦ ⌜∼(worldOf K F Γ ((Finite.equivFin K.World).symm i))ⁱ⌝

lemma exists_computable_refutationsOf :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ F, f ⌜F.valⁱ⌝ = refutationsOf K Γ F := by
  choose g hg eg using fun x : K.World ↦ (Coded.worldOf Γ x).imp (.const ⊥)
  use fun e ↦ matrixToVec fun i ↦ g ((Finite.equivFin K.World).symm i) e
  constructor
  · exact computable_iff_sigma1.mpr <| definable_matrixToVec fun i ↦ hg _
  · intro F
    simp only [eg]
    rfl

/-- The diagonal function: if `e` is the code of `φⁱ`, it gives `refutationsOf K Γ F` for the graph
`F` obtained from `φ` by substituting `e` for the first variable. -/
noncomputable def refutationsDiag (e : ℕ) : ℕ :=
  (exists_computable_refutationsOf K Γ).choose (substNumeralParamsᵢ 2 e e)

private lemma computable_refutationsDiag : Computable (refutationsDiag K Γ) := by
  apply (exists_computable_refutationsOf K Γ).choose_spec.1.comp
  have h : 𝚺ᴬ₁-Function₂ (substNumeralParamsᵢ 2 : ℕ → ℕ → ℕ) :=
    substNumeralParamsᵢ.defined.to_definable
  exact (computable₂_iff_sigma1.mpr h).comp Computable.id Computable.id

private lemma refutationsDiag_quote {δ : ArithmeticSemisentence 3}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (δ ⇜ (⌜δⁱ⌝ :> fun i ↦ #i) : ArithmeticSemisentence 2)) :
    refutationsDiag K Γ ⌜δⁱ⌝ = refutationsOf K Γ (.mkSigma _ h) := by
  rw [refutationsDiag, substNumeralParamsᵢ_app_quote,
    ← (exists_computable_refutationsOf K Γ).choose_spec.2,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma, Rewriting.subst, Rewriting.subst,
    Semiformula.toIntuitionistic_rew]

noncomputable def walkDiag : ArithmeticSemisentence 3 :=
  R0.computableSubst (refutationsDiag K Γ) (walkAtDef K).val 𝚺

lemma hierarchy_walkDiag : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (walkDiag K Γ) :=
  R0.computableSubst_hierarchy (walkAtDef K).sigma_prop

/-- The graph of the Solovay function.

- [AM18] -/
noncomputable def walkGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma (walkDiag K Γ ⇜ (⌜(walkDiag K Γ)ⁱ⌝ :> fun i ↦ #i)) ((hierarchy_walkDiag K Γ).rew _)

/-- The vector of the codes of the sentences `∼(world K Γ x)ⁱ`. -/
noncomputable def refutations : ℕ := refutationsOf K Γ (walkGraph K Γ)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma refutationsDiag_walkDiag :
    refutationsDiag K Γ ⌜(walkDiag K Γ)ⁱ⌝ = refutations K Γ := by
  rw [refutations, walkGraph]
  exact refutationsDiag_quote K Γ _

omit [DecidableEq α] in
private lemma models_diag_iff {f : ℕ → ℕ} (hf : Computable f) {δ : ArithmeticSemisentence 3}
    (hδ : δ = R0.computableSubst f (walkAtDef K).val 𝚺) {φ : Semisentenceᵢ ℒₒᵣ 3} {c : ℕ}
    (hc : f ⌜φ⌝ = c) {v : Fin 2 → V} :
    V ⊧/v (δ ⇜ (⌜φ⌝ :> fun i ↦ #i)) ↔ v 0 = walkAt (K := K) (c : V) (v 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory V 𝗥₀ 𝗜𝚺₁ inferInstance
  have h := R0.eval_computableSubst (Γ := 𝚺) (θ := (walkAtDef K).val) hf ⌜φ⌝ v
  rw [← hδ, hc, val_walkAtDef] at h
  simpa [Semiformula.eval_substs, Matrix.comp_vecCons', Function.comp_def, numeral_eq_natCast,
    Sentenceᵢ.coe_quote_eq_quote] using h

lemma models_walkGraph_iff {v : Fin 2 → V} :
    V ⊧/v (walkGraph K Γ).val ↔ v 0 = walkAt (K := K) (refutations K Γ : V) (v 1) := by
  have h := models_diag_iff (V := V) K (computable_refutationsDiag K Γ) (walkDiag.eq_1 K Γ)
    (refutationsDiag_walkDiag K Γ) (v := v)
  rwa [walkGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma]

end fixedpoint

/-! ### The Solovay function in a model of `𝗜𝚺₁` -/

section walk

variable {κ α : Type*} (K : Model κ α) [K.IsFiniteTree] [DecidableEq α] (Γ : FormulaFinset α)

/-- The sentence saying that the Solovay function takes the value `x`. -/
noncomputable abbrev visit (x : K.World) : ArithmeticSentence := visitOf K (walkGraph K Γ) x

/-- The sentence `L = x`, saying that the Solovay function takes the value `x` from some number on.

- [AM18] -/
noncomputable abbrev limit (x : K.World) : ArithmeticSentence := limitOf K (walkGraph K Γ) x

/-- The `𝚺ᴬ₁`-realization that sends `a` to the disjunction of `visit K Γ x` for the worlds `x` that
force `a`.

- [AM18] -/
noncomputable abbrev realization : Sigma1Realization α := realizationOf K (walkGraph K Γ)

/-- The conjunction of `limit K Γ x` and of the provability in `𝗛𝗔` of the interpretation of
`boxConj K Γ x`.

- [AM18] -/
noncomputable abbrev world (x : K.World) : ArithmeticSentence := worldOf K (walkGraph K Γ) Γ x

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma nth_refutations (x : K.World) :
    (refutations K Γ : V).[(code K x : V)] = ⌜∼(world K Γ x)ⁱ⌝ := by
  rw [refutations, refutationsOf, natCast_matrixToVec, code, matrixToVec_nth,
    Sentenceᵢ.coe_quote_eq_quote, Equiv.symm_apply_apply]

/-- The Solovay function.

- [AM18] -/
noncomputable def walk (n : V) : K.World :=
  (exists_walkAt_eq_code (K := K) (refutations K Γ : V) n).choose

lemma walkAt_refutations (n : V) :
    walkAt (K := K) (refutations K Γ : V) n = code K (walk K Γ n) :=
  (exists_walkAt_eq_code (K := K) (refutations K Γ : V) n).choose_spec

instance walk_defined :
    𝚺ᴬ₁-Function₁[V] (fun n ↦ (code K (walk K Γ n) : V)) via walkGraph K Γ := .mk fun v ↦ by
  rw [models_walkGraph_iff, walkAt_refutations]
  rfl

instance walk_definable : 𝚺ᴬ₁-Function₁[V] fun n ↦ (code K (walk K Γ n) : V) :=
  (walk_defined K Γ).to_definable

/-- The rank of `∼(world K Γ x)ⁱ` at `n`: the least `k ≤ n` such that some `d ≤ n` witnesses that it
is derivable in `𝗛𝗔` with depth at most `k`, and `n + 1` if there is none.

- [AM18] -/
noncomputable def worldRank (x : K.World) (n : V) : V := rank ⌜∼(world K Γ x)ⁱ⌝ n

variable {K}

/-- The conditions under which the Solovay function moves to `x` at `n + 1`.

- [AM18] -/
def MovesTo (n : V) (x : K.World) : Prop :=
  (IsTag (n + 1) 1 x ∧ walk K Γ n ⊏ x ∧ worldRank K Γ x (n + 1) ≤ n + 1) ∨
  (IsTag (n + 1) 2 x ∧ walk K Γ n ≼ x ∧ ¬walk K Γ n ⊏ x ∧
    worldRank K Γ x (n + 1) < worldRank K Γ (walk K Γ n) (n + 1) ∧
    worldRank K Γ x (n + 1) ≤ n ∧ walk K Γ (worldRank K Γ x (n + 1)) ⊏ x)

variable {Γ}

@[simp, grind =]
lemma walk_zero : walk K Γ (0 : V) = K.root := by
  have h := walkAt_refutations K Γ (0 : V)
  rwa [walkAt_zero, Nat.cast_inj, code_inj, eq_comm] at h

private lemma moves_iff {n : V} {x : K.World} (hx : π₂(π₁(n + 1)) = (code K x : V)) :
    Moves K (n + 1) (π₁ (π₁ (n + 1))) (walkAt (K := K) (refutations K Γ : V) n) (π₂ (π₁ (n + 1)))
      (rank (refutations K Γ : V).[π₂ (π₁ (n + 1))] (n + 1))
      (rank (refutations K Γ : V).[walkAt (K := K) (refutations K Γ : V) n] (n + 1))
      (walkAt (K := K) (refutations K Γ : V)
        (rank (refutations K Γ : V).[π₂ (π₁ (n + 1))] (n + 1))) ↔ MovesTo Γ n x := by
  have h (i : V) : π₁ (π₁ (n + 1)) = i ↔ IsTag (n + 1) i x := by
    rw [IsTag, ← hx]
    constructor
    · rintro rfl
      simp
    · intro h
      rw [h, pi₁_pair]
  simp only [hx, walkAt_refutations, nth_refutations, Moves, MovesTo, codedRel_code_iff, h,
    worldRank, lt_succ_iff_le, and_assoc]

lemma walk_succ_of_movesTo {n : V} {x : K.World} (h : MovesTo Γ n x) : walk K Γ (n + 1) = x := by
  have hx : π₂ (π₁ (n + 1)) = (code K x : V) := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, pi₂_pair]
  have e := walkAt_succ (K := K) (refutations K Γ : V) n
  rw [ite_eq_left ((moves_iff hx).mpr h), walkAt_refutations, hx] at e
  simpa using e

lemma walk_succ_of_forall_not_movesTo {n : V} (h : ∀ x : K.World, ¬MovesTo Γ n x) :
    walk K Γ (n + 1) = walk K Γ n := by
  have e := walkAt_succ (K := K) (refutations K Γ : V) n
  rw [ite_eq_right, walkAt_refutations, walkAt_refutations] at e
  · simpa using e
  · intro hM
    obtain ⟨x, hx⟩ : ∃ x : K.World, π₂ (π₁ (n + 1)) = (code K x : V) := by
      rcases hM with ⟨-, ⟨-, z, -, -, h⟩, -⟩ | ⟨-, ⟨-, z, -, -, h⟩, -⟩ <;> exact ⟨z, h⟩
    exact h x <| (moves_iff hx).mp hM

lemma walk_succ_eq_or (n : V) :
    walk K Γ (n + 1) = walk K Γ n ∨ MovesTo Γ n (walk K Γ (n + 1)) := by
  by_cases h : ∃ x : K.World, MovesTo Γ n x
  · obtain ⟨x, h⟩ := h
    exact .inr <| walk_succ_of_movesTo h ▸ h
  · push Not at h
    exact .inl <| walk_succ_of_forall_not_movesTo h

/-- Once the rank of `∼(world K Γ x)ⁱ` is at most `k`, it stays so. -/
lemma exists_forall_worldRank_le {x : K.World} {k : V}
    (h : DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ x)ⁱ⌝) :
    ∃ d, ∀ n, d ≤ n → worldRank K Γ x n ≤ k := by
  obtain ⟨d, hd⟩ := exists_isWitness_iff.mpr h
  exact ⟨d, fun n hn ↦ rank_le_of_isWitness hd hn⟩

lemma depthDerivableᵢ_worldRank {x : K.World} {n : V} (h : worldRank K Γ x n ≤ n) :
    DepthDerivableᵢ (worldRank K Γ x n) {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ x)ⁱ⌝ := by
  obtain ⟨d, -, h⟩ := exists_isWitness_rank h
  exact exists_isWitness_iff.mp ⟨d, h⟩

@[simp, grind .]
lemma walk_iRel_walk_add [K.IsPerfect] (n m : V) : walk K Γ n ≼ walk K Γ (n + m) := by
  suffices CodedRel K (· ≼ ·) (code K (walk K Γ n) : V) (code K (walk K Γ (n + m))) by
    simpa using this
  induction m using ISigma1.sigma1_succ_induction
  · simp only [← walkAt_refutations]
    definability
  case zero => simpa using K.iRel_refl _
  case succ m ih =>
    rw [codedRel_code_iff] at ih ⊢
    apply K.iRel_trans ih
    rw [← add_assoc]
    rcases walk_succ_eq_or (Γ := Γ) (K := K) (n + m) with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact h ▸ K.iRel_refl _
    · exact IsPerfect.iRel_of_mRel h
    · exact h

lemma walk_iRel_walk [K.IsPerfect] {n m : V} (h : n ≤ m) : walk K Γ n ≼ walk K Γ m := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  exact walk_iRel_walk_add n d

variable (Γ V) in
/-- The value of the Solovay function is `x` from some number on. -/
def IsLimit (x : K.World) : Prop := ∃ n : V, ∀ m, n ≤ m → walk K Γ m = x

lemma exists_isLimit [K.IsPerfect] (n : V) : ∃ x, walk K Γ n ≼ x ∧ IsLimit Γ V x := by
  have hwf : WellFounded fun y x : K.World ↦ x ≼ y ∧ x ≠ y := by
    have : IsTrans K.World fun y x ↦ x ≼ y ∧ x ≠ y := by
      constructor
      rintro z y x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
      use K.iRel_trans h₃ h₁
      rintro rfl
      exact h₄ <| Std.Antisymm.antisymm (r := K.IRel) _ _ h₃ h₁
    have : Std.Irrefl fun y x : K.World ↦ x ≼ y ∧ x ≠ y := ⟨fun _ h ↦ h.2 rfl⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  generalize hx : walk K Γ n = x
  induction x using hwf.induction generalizing n with
  | h x ih =>
    by_cases h : ∀ m, n ≤ m → walk K Γ m = x
    · exact ⟨x, K.iRel_refl x, n, h⟩
    · push Not at h
      obtain ⟨m, hm, h⟩ := h
      have hxm : x ≼ walk K Γ m := hx ▸ walk_iRel_walk hm
      obtain ⟨y, hy, hl⟩ := ih _ ⟨hxm, h.symm⟩ m rfl
      exact ⟨y, K.iRel_trans hxm hy, hl⟩

lemma IsLimit.not_depthDerivableᵢ [K.IsPerfect] {x y : K.World} (hx : IsLimit Γ V x) (hxy : x ⊏ y)
    (k : V) : ¬DepthDerivableᵢ k {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} ⌜∼(world K Γ y)ⁱ⌝ := by
  intro h
  obtain ⟨n, hn⟩ := hx
  obtain ⟨d, hd⟩ := exists_forall_worldRank_le h
  obtain ⟨m, hm, ht⟩ := exists_isTag (n + d + k) 1 y
  have hnm : n ≤ m := le_trans (le_trans le_self_add le_self_add) hm
  have hdm : d ≤ m + 1 := (le_trans (le_trans le_add_self le_self_add) hm).trans le_self_add
  have hkm : k ≤ m + 1 := (le_trans le_add_self hm).trans le_self_add
  have h₁ : walk K Γ (m + 1) = y :=
    walk_succ_of_movesTo <| .inl ⟨ht, (hn m hnm).symm ▸ hxy, (hd _ hdm).trans hkm⟩
  rw [hn _ (hnm.trans le_self_add)] at h₁
  subst h₁
  exact (ConverseWellFounded.irrefl (r := K.MRel)).irrefl x hxy

lemma IsLimit.not_fefermanProvableᵢ [K.IsPerfect] {x y : K.World} (hx : IsLimit Γ V x)
    (hxy : x ⊏ y) : ¬FefermanProvableᵢ isAxiom.val (⌜∼(world K Γ y)ⁱ⌝ : V) := by
  intro h
  obtain ⟨d, hd⟩ := fefermanProvableᵢ_iff_exists_depthDerivableᵢ.mp h
  exact hx.not_depthDerivableᵢ hxy (max d 1) <|
    (DepthDerivableᵢ.singleton_quote_verum_iff (by simp)).mpr <| hd.mono (by simp)

end walk

/-! ### The Solovay function in `𝗛𝗔` -/

section formulas

variable {κ α : Type*} (K : Model κ α) [K.IsFiniteTree] [DecidableEq α] (Γ : FormulaFinset α)

/-- The formula saying that the value of the Solovay function at `n` is `x`. -/
noncomputable def walkEq (x : K.World) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “n. !(walkGraph K Γ).val ↑(code K x) n”

open Classical in
/-- The formula saying that the value of the Solovay function at `n` sees `x`. -/
noncomputable def walkMRel (x : K.World) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (⩖ w ∈ (Set.toFinite {w : K.World | w ⊏ x}).toFinset, (walkEq K Γ w).val)

/-- The formula saying that `r` is the rank of `σ` at `n`. -/
noncomputable def rankOf (σ : Sentenceᵢ ℒₒᵣ) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “r n. !rankDef r ↑(Encodable.encode σ) n”

/-- The condition of the first clause for a move to `y`, where `σ` is `∼(world K Γ y)ⁱ`. -/
noncomputable def moveMRel (y : K.World) (σ : Sentenceᵢ ℒₒᵣ) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “n. !(isTagDef K 1 y) (n + 1) ∧ ∃ r, !(rankOf σ) r (n + 1) ∧ r ≤ n + 1”

/-- The condition of the second clause for a move from `x` to `y`, where `σ` is `∼(world K Γ y)ⁱ`
and `π` is `∼(world K Γ x)ⁱ`. -/
noncomputable def moveIRel (y : K.World) (σ π : Sentenceᵢ ℒₒᵣ) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “n. !(isTagDef K 2 y) (n + 1) ∧ ∃ r, !(rankOf σ) r (n + 1) ∧ ∃ s, !(rankOf π) s (n + 1) ∧
    r < s ∧ r ≤ n ∧ !(walkMRel K Γ y) r”

open Classical in
/-- The formula saying of `n` that the Solovay function moves from `x` to `y` at `n + 1`.

- [AM18] -/
noncomputable def moveDef (x y : K.World) : 𝚺ᴬ₁.Semisentence 1 :=
  if x ⊏ y then moveMRel K y (∼(world K Γ y)ⁱ)
  else if x ≼ y then moveIRel K Γ y (∼(world K Γ y)ⁱ) (∼(world K Γ x)ⁱ)
  else .mkSigma “n. ⊥”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp]
lemma models_walkEq_iff {x : K.World} {v : Fin 1 → V} :
    V ⊧/v (walkEq K Γ x).val ↔ walk K Γ (v 0) = x := by
  simp [walkEq, (walk_defined K Γ).df, eq_comm]

@[simp]
lemma models_walkMRel_iff {x : K.World} {v : Fin 1 → V} :
    V ⊧/v (walkMRel K Γ x).val ↔ walk K Γ (v 0) ⊏ x := by
  simp [walkMRel]

@[simp]
lemma models_rankOf_iff {σ : Sentenceᵢ ℒₒᵣ} {v : Fin 2 → V} :
    V ⊧/v (rankOf σ).val ↔ v 0 = rank ⌜σ⌝ (v 1) := by
  simp [rankOf, Sentenceᵢ.quote_eq_encode]

omit [DecidableEq α] in
private lemma models_moveMRel_iff {y : K.World} {σ : Sentenceᵢ ℒₒᵣ} {v : Fin 1 → V} :
    V ⊧/v (moveMRel K y σ).val ↔ IsTag (v 0 + 1) 1 y ∧ rank ⌜σ⌝ (v 0 + 1) ≤ v 0 + 1 := by
  simp [moveMRel, (isTag_defined K 1 y).df]

private lemma models_moveIRel_iff {y : K.World} {σ π : Sentenceᵢ ℒₒᵣ} {v : Fin 1 → V} :
    V ⊧/v (moveIRel K Γ y σ π).val ↔ IsTag (v 0 + 1) 2 y ∧
      rank ⌜σ⌝ (v 0 + 1) < rank ⌜π⌝ (v 0 + 1) ∧ rank ⌜σ⌝ (v 0 + 1) ≤ v 0 ∧
        walk K Γ (rank ⌜σ⌝ (v 0 + 1)) ⊏ y := by
  simp [moveIRel, (isTag_defined K 2 y).df]

lemma models_moveDef_iff {x y : K.World} {v : Fin 1 → V} (hx : walk K Γ (v 0) = x) :
    V ⊧/v (moveDef K Γ x y).val ↔ MovesTo Γ (v 0) y := by
  rw [MovesTo, hx, worldRank, worldRank, moveDef]
  split_ifs with h₁ h₂
  · rw [models_moveMRel_iff]
    tauto
  · rw [models_moveIRel_iff]
    tauto
  · simp [h₁, h₂]

@[simp]
lemma models_visit_iff {x : K.World} {v : Fin 0 → V} :
    V ⊧/v (visit K Γ x) ↔ ∃ n : V, walk K Γ n = x := by
  simp [visitOf, (walk_defined K Γ).df, eq_comm]

@[simp]
lemma models_limit_iff {x : K.World} {v : Fin 0 → V} : V ⊧/v (limit K Γ x) ↔ IsLimit Γ V x := by
  simp [limitOf, IsLimit, (walk_defined K Γ).df, eq_comm]

end formulas

section provable

variable {κ α : Type*} {K : Model κ α} [K.IsFiniteTree] [DecidableEq α] {Γ : FormulaFinset α}

/-- `𝗛𝗔` proves that the Solovay function starts at the root.

- [AM18] -/
theorem provable_walk_zero : 𝗛𝗔 ⊢ ((walkEq K Γ K.root).val ⇜ ![‘0’] : ArithmeticSentence)ⁱ :=
  provable_of_models_pi2.{0} (k := 0) ((walkEq K Γ K.root).sigma_prop.rew _) fun M _ _ v ↦ by
    simp [Semiformula.eval_substs]

open Classical in
/-- `𝗛𝗔` proves that the Solovay function is total and that its values are worlds.

- [AM18] -/
theorem provable_all_disj_walkEq :
    𝗛𝗔 ⊢ ∀¹ (⩖ x ∈ (Set.toFinite (Set.univ : Set K.World)).toFinset, (walkEq K Γ x).val)ⁱ :=
  provable_of_models_pi2.{0} (k := 1) (by simp) fun M _ _ v ↦ by simp

/-- `𝗛𝗔` proves that the Solovay function is single-valued.

- [AM18] -/
theorem provable_walkGraph_unique : 𝗛𝗔 ⊢ ∀¹* (((walkGraph K Γ).val ⇜ ![#0, #2] ⋏
    (walkGraph K Γ).val ⇜ ![#1, #2] : ArithmeticSemisentence 3)ⁱ 🡒 “#0 = #1”ⁱ) :=
  provable_imp_of_models.{0} (k := 3) (by simp) fun M _ _ v ↦ by
    simp [(walk_defined K Γ).df, Semiformula.eval_substs]
    grind

lemma provable_all_not_walkEq_and_walkEq {x y : K.World} (h : x ≠ y) :
    𝗛𝗔 ⊢ ∀¹ ((walkEq K Γ x).valⁱ ⋏ (walkEq K Γ y).valⁱ 🡒 ⊥) :=
  provable_imp_of_models.{0} (k := 1) (φ := (walkEq K Γ x).val ⋏ (walkEq K Γ y).val) (ψ := ⊥)
    (by simp) fun M _ _ v ↦ by
      simp
      grind

/-- `𝗛𝗔` proves that the Solovay function moves to a world if the condition of one of the two
clauses holds.

- [AM18] -/
theorem provable_all_walk_succ_of_move (x y : K.World) :
    𝗛𝗔 ⊢ ∀¹ ((walkEq K Γ x).valⁱ ⋏ (moveDef K Γ x y).valⁱ 🡒
      ((walkEq K Γ y).val ⇜ ![‘#0 + 1’])ⁱ) :=
  provable_imp_of_models.{0} (k := 1) (φ := (walkEq K Γ x).val ⋏ (moveDef K Γ x y).val)
    (ψ := (walkEq K Γ y).val ⇜ ![‘#0 + 1’]) ((walkEq K Γ y).sigma_prop.rew _) fun M _ _ v h ↦ by
      have h : walk K Γ (v 0) = x ∧ M ⊧/v (moveDef K Γ x y).val := by simpa using h
      simpa [Semiformula.eval_substs] using walk_succ_of_movesTo <|
        (models_moveDef_iff K Γ h.1).mp h.2

open Classical in
/-- `𝗛𝗔` proves that the Solovay function keeps its value unless the condition of one of the two
clauses holds for some world.

- [AM18] -/
theorem provable_all_walk_succ_eq_or_move (x : K.World) :
    𝗛𝗔 ⊢ ∀¹ ((walkEq K Γ x).valⁱ 🡒 ((walkEq K Γ x).val ⇜ ![‘#0 + 1’] ⋎
      ⩖ y ∈ (Set.toFinite (Set.univ : Set K.World)).toFinset, (moveDef K Γ x y).val)ⁱ) :=
  provable_imp_of_models.{0} (k := 1) (φ := (walkEq K Γ x).val) (by simp) fun M _ _ v h ↦ by
    have h : walk K Γ (v 0) = x := by simpa using h
    suffices walk K Γ (v 0 + 1) = x ∨ ∃ y, M ⊧/v (moveDef K Γ x y).val by
      simpa [Semiformula.eval_substs]
    exact (walk_succ_eq_or (v 0)).imp (·.trans h) fun h' ↦ ⟨_, (models_moveDef_iff K Γ h).mpr h'⟩

variable [K.IsPerfect]

open Classical in
/-- `𝗛𝗔` proves that the Solovay function is increasing for `≼`.

- [AM18] -/
theorem provable_all_walk_iRel_walk_add :
    𝗛𝗔 ⊢ ∀¹* (⩖ p ∈ (Set.toFinite {p : K.World × K.World | p.1 ≼ p.2}).toFinset,
      (walkEq K Γ p.1).val ⇜ ![#0] ⋏ (walkEq K Γ p.2).val ⇜ ![‘#0 + #1’] :
        ArithmeticSemisentence 2)ⁱ :=
  provable_of_models_pi2.{0} (k := 2) (by simp) fun M _ _ v ↦ by
    simp [Semiformula.eval_substs]

open Classical in
/-- `𝗜𝚺₁` proves that the Solovay function, once at `x`, comes to rest at some `y` with `x ≼ y`.

- [AM18] -/
theorem provable_visit_imp_disj_limit (x : K.World) :
    𝗜𝚺₁ ⊢ visit K Γ x 🡒 ⩖ y ∈ (Set.toFinite {y : K.World | x ≼ y}).toFinset, limit K Γ y :=
  complete 𝗜𝚺₁ _ fun (M : Type) _ _ ↦ by
    suffices (∃ n : M, walk K Γ n = x) → ∃ y, x ≼ y ∧ IsLimit Γ M y by simpa [models_iff]
    rintro ⟨n, rfl⟩
    exact exists_isLimit n

private lemma provable_imp_neg_of_and {σ π : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ ⋏ π 🡒 ⊥) :
    𝗛𝗔 ⊢ σ 🡒 ∼π := by
  int_prover [h]

/-- If `x ⊏ y`, then `𝗛𝗔` proves from `limit K Γ x` that it does not refute `world K Γ y`.

- [AM18] -/
theorem provable_limit_imp_not_standardProvability {x y : K.World} (h : x ⊏ y) :
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼𝗛𝗔.standardProvability (∼(world K Γ y)ⁱ) := by
  rw [Theoryᵢ.standardProvability, fefermanProvability_apply]
  apply provable_imp_neg_of_and
  exact provable_imp_of_models.{0} (k := 0)
    (φ := limit K Γ x ⋏ fefermanProvabilityPredᵢ isAxiom.val (∼(world K Γ y)ⁱ)) (ψ := ⊥) (by simp)
    fun M _ _ v h' ↦ by
      have h' : IsLimit Γ M x ∧ FefermanProvableᵢ isAxiom.val (⌜∼(world K Γ y)ⁱ⌝ : M) := by
        simpa using h'
      exact h'.1.not_fefermanProvableᵢ h h'.2

/-- If `x ⊏ y`, then `𝗛𝗔` proves from `limit K Γ x` that `𝗣𝗔` does not refute `world K Γ y`.

- [AM18] -/
theorem provable_limit_imp_not_standardProvability_peano {x y : K.World} (h : x ⊏ y) :
    𝗛𝗔 ⊢ (limit K Γ x)ⁱ 🡒 ∼(𝗣𝗔.standardProvability (∼world K Γ y))ⁱ :=
  C_trans (provable_limit_imp_not_standardProvability h) <|
    contra <| K_left <| provable_standardProvability_peano_neg_iff _

omit [K.IsPerfect] in
/-- If all implications of `A` are inside boxes and `x` forces `A`, then `𝗛𝗔` proves the
interpretation of `A` from `world K Γ x`.

- [AM18] -/
theorem provable_world_imp_interpret {x : K.World} {A : Formula α} (hA : A ∈ Γ.subfmls)
    (hm : A.ImpModalized) (h : World.Forces K x A) :
    𝗛𝗔 ⊢ (world K Γ x)ⁱ 🡒
      A.interpret (realization K Γ).toRealization 𝗛𝗔.standardProvability := by
  induction A with
  | atom a =>
    rw [world, toIntuitionistic_worldOf]
    apply C_trans and₁
    exact provable_imp_of_models.{0} (k := 0) (φ := limit K Γ x) (by simp [visitOf])
      fun M _ _ v h' ↦ by
        obtain ⟨n, hn⟩ := (models_limit_iff K Γ).mp h'
        suffices ∃ y, K y a ∧ ∃ n : M, walk K Γ n = y by simpa
        exact ⟨x, h, n, hn n le_rfl⟩
  | falsum => exact (World.not_forces_bot h).elim
  | and A B ihA ihB =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_left
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_and_right
    exact CK_of_C_of_C (ihA h₁ hm.1 h.1) (ihB h₂ hm.2 h.2)
  | or A B ihA ihB =>
    have h₁ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_left
    have h₂ := FormulaFinset.mem_subfmls_subfmls hA Formula.mem_subfmls_or_right
    rcases h with h | h
    · exact C_trans (ihA h₁ hm.1 h) or₁
    · exact C_trans (ihB h₂ hm.2 h) or₂
  | imp A B => exact (Formula.not_impModalized_imp hm).elim
  | box A =>
    have h₁ : 𝐢𝐆𝐋 ⊢ boxConj K Γ x 🡒 A := by
      classical
      exact left_Fconj_intro <| Finset.mem_filter.mpr ⟨FormulaFinset.mem_prebox.mpr hA, h⟩
    rw [world, toIntuitionistic_worldOf]
    exact C_trans and₂ <| ProvabilityAbstraction.Provabilityᵢ.mono <|
      Logic.iGL.arithmetical_soundness h₁

end provable

end FFL.IntuitionisticProvabilityLogic.SolovayFunction

end
