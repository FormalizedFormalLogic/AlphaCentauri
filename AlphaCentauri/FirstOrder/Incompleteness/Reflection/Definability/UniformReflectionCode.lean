module

public import Foundation.FirstOrder.Incompleteness.Reflection.Uniform
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Definability.SSNums
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import AlphaCentauri.FirstOrder.Syntax
/-!
# `𝚺ᴬ₁` presentation of the uniform reflection schema

The uniform reflection schema has a `𝚺ᴬ₁` presentation.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.FirstOrder.Theory Bootstrapping Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


lemma quote_bShift {k : ℕ} (φ : ArithmeticSemisentence k) :
    (⌜(Rew.bShift ▹ φ : ArithmeticSemisentence (k + 1))⌝ : V) =
      subst ℒₒᵣ (bvarVec 1 (k : V)) ⌜φ⌝ := by
  erw [Rew.bShift_eq_subst, Semisentence.quote_substs]
  simp [bvarVec_eq_matrixToVec]

lemma subst_quote_bShift {k : ℕ} (φ : ArithmeticSemisentence k) :
    subst ℒₒᵣ (numeral 0 ∷ bvarVec 0 (k : V))
      (⌜(Rew.bShift ▹ φ : ArithmeticSemisentence (k + 1))⌝ : V) = ⌜φ⌝ := by
  have h : (Rew.bShift ▹ φ : ArithmeticSemisentence (k + 1)) ⇜
      ((↑(0 : ℕ) : ClosedSemiterm ℒₒᵣ k) :> fun i ↦ #i) = φ := by
    change (Rew.subst _) ▹ (Rew.bShift ▹ φ) = φ
    rw [← TransitiveRewriting.comp_app]
    have hid : (Rew.subst ((↑(0 : ℕ) : ClosedSemiterm ℒₒᵣ k) :> fun i ↦ #i)).comp Rew.bShift =
        Rew.id := by
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
    simp [hid]
  have e := Semisentence.quote_substs (V := V)
    ((↑(0 : ℕ) : ClosedSemiterm ℒₒᵣ k) :> fun i ↦ #i) (Rew.bShift ▹ φ)
  rw [h] at e
  rw [e]
  simp [bvarVec_eq_matrixToVec, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

variable (T : ArithmeticTheory) [T.Presentation 𝚺 1]

/-- The code of `T.uniformReflectionSchema φ` as a function of the arity `k` and the code `q` of
`φ`. -/
noncomputable def uniformReflectionCode (k q : V) : V :=
  qqAlls (^∀ (imp ℒₒᵣ (subst ℒₒᵣ (^#0 ∷ numeral q ∷ bvarVec 1 k) (ssnumsCode k))
    (imp ℒₒᵣ (subst ℒₒᵣ ?[^#0] ⌜T.standardProvability.prov⌝) (subst ℒₒᵣ (bvarVec 1 k) q)))) k

lemma uniformReflectionCode_quote {k : ℕ} (φ : ArithmeticSemisentence k) :
    uniformReflectionCode T (k : V) ⌜φ⌝ = ⌜T.uniformReflectionSchema φ⌝ := by
  rw [Theory.uniformReflectionSchema, Bootstrapping.quote_allClosure_sentence, Sentence.quote_all,
    Semisentence.quote_imp, Semisentence.quote_imp]
  erw [Semisentence.quote_substs, Semisentence.quote_substs, Rew.bShift_eq_subst,
    Semisentence.quote_substs]
  simp only [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_def,
    Matrix.cons_val_zero, Matrix.cons_val_succ, matrixToVec_nil,
    Semiterm.empty_quote_bvar, Semiterm.empty_quote_numeral, Fin.val_succ, Nat.cast_succ,
    ← bvarVec_eq_matrixToVec, ← ssnumsCode_quote, ← Sentence.quote_eq_encode]
  simp [uniformReflectionCode]

noncomputable def uniformReflectionCodeGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y k q.
    ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ m, !numeralGraph m q ∧ ∃ bs, !bvarVecDef bs 1 k ∧
    ∃ v₁, !adjoinDef v₁ m bs ∧ ∃ v₀, !adjoinDef v₀ z₀ v₁ ∧ ∃ c, !ssnumsCodeGraph c k ∧
    ∃ a, !(substsGraph ℒₒᵣ) a v₀ c ∧ ∃ u, !adjoinDef u z₀ 0 ∧
    ∃ pr, !(substsGraph ℒₒᵣ) pr u ↑(Encodable.encode T.standardProvability.prov) ∧
    ∃ sh, !(substsGraph ℒₒᵣ) sh bs q ∧ ∃ i₂, !(impGraph ℒₒᵣ) i₂ pr sh ∧
    ∃ i₁, !(impGraph ℒₒᵣ) i₁ a i₂ ∧ ∃ al, !qqAllDef al i₁ ∧ !qqAllsDef y al k”

instance uniformReflectionCode.defined :
    𝚺ᴬ₁-Function₂ (uniformReflectionCode T : V → V → V) via uniformReflectionCodeGraph T :=
  .mk fun v ↦ by
    simp [uniformReflectionCodeGraph, uniformReflectionCode, Sentence.quote_eq_encode,
      numeral_eq_natCast]

lemma le_uniformReflectionCode (k q : V) :
    subst ℒₒᵣ (bvarVec 1 k) q ≤ uniformReflectionCode T k q :=
  (lt_or_right _ _).le.trans <| (lt_or_right _ _).le.trans <| (le_qqAll _).trans <| le_qqAlls _ _

/-- `UniformReflectionR T S p` holds when `p` codes `T.uniformReflectionSchema φ` for a
semisentence `φ` whose code satisfies `S`. -/
def UniformReflectionR (S : V → Prop) (p : V) : Prop :=
  ∃ k ≤ p, ∃ b ≤ p, ∃ q, q = subst ℒₒᵣ (numeral 0 ∷ bvarVec 0 k) b ∧
    (ℒₒᵣ).IsSemisentence k q ∧ S q ∧ p = uniformReflectionCode T k q

noncomputable def chUniformReflection (cond : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p.
    ∃ k < p + 1, ∃ b < p + 1, ∃ w, !bvarVecDef w 0 k ∧ ∃ z, !numeralGraph z 0 ∧
      ∃ v, !adjoinDef v z w ∧ ∃ q, !(substsGraph ℒₒᵣ) q v b ∧
        !(isSemisentence ℒₒᵣ).sigma k q ∧ !cond q ∧ !(uniformReflectionCodeGraph T) p k q”

instance UniformReflectionR.defined {S : V → Prop} {cond : 𝚺ᴬ₁.Semisentence 1}
    [hcond : 𝚺ᴬ₁-Predicate[V] S via cond] :
    𝚺ᴬ₁-Predicate[V] (UniformReflectionR T S : V → Prop) via chUniformReflection T cond :=
  .mk fun v ↦ by
    simp [chUniformReflection, UniformReflectionR, Bounding.HierarchySymbol.Semiformula.val_sigma,
      lt_succ_iff_le]

lemma uniformReflectionR_quote_iff {S : ℕ → Prop} {Γ : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop}
    (hS : ∀ k (φ : ArithmeticSemisentence k), S ⌜φ⌝ ↔ Γ φ) (ψ : ArithmeticSemiproposition 0) :
    UniformReflectionR T S (⌜ψ⌝ : ℕ) ↔ ∃ σ ∈ 𝗥𝗙𝗡[Γ] T, ψ = σ := by
  constructor
  · rintro ⟨k, -, b, -, q, -, hq, hSq, hp⟩
    obtain ⟨φ, rfl⟩ := hq.sound
    use T.uniformReflectionSchema φ
    and_intros
    · use k, φ
      and_intros
      · exact (hS k φ).mp hSq
      · rfl
    · apply (Semiformula.quote_inj_iff (V := ℕ)).mp
      rw [hp, ← Sentence.quote_def]
      simpa using uniformReflectionCode_quote (V := ℕ) T φ
  · rintro ⟨_, ⟨k, φ, hφ, rfl⟩, rfl⟩
    have hp : (⌜(T.uniformReflectionSchema φ : ArithmeticSemiproposition 0)⌝ : ℕ) =
        uniformReflectionCode T k ⌜φ⌝ := by
      simpa [← Sentence.quote_def] using (uniformReflectionCode_quote (V := ℕ) T φ).symm
    rw [hp]
    use k
    and_intros
    · exact index_le_qqAlls _ _
    · use ⌜(Rew.bShift ▹ φ : ArithmeticSemisentence (k + 1))⌝
      and_intros
      · rw [quote_bShift]
        simpa using le_uniformReflectionCode (V := ℕ) T k ⌜φ⌝
      · use ⌜φ⌝
        apply And.intro
        · simpa using (subst_quote_bShift (V := ℕ) φ).symm
        · exact ⟨by simpa using Language.IsSemisentence.quote (V := ℕ) φ, (hS k φ).mpr hφ, rfl⟩

noncomputable abbrev _root_.FFL.FirstOrder.Theory.uniformReflectionOn.sigma1_presentation_of
    {Γ : ∀ {k : ℕ}, ArithmeticSemisentence k → Prop} {cond : 𝚺ᴬ₁.Semisentence 1} {S : ℕ → Prop}
    (hS : 𝚺ᴬ₁-Predicate S via cond) (hC : ∀ k (φ : ArithmeticSemisentence k), S ⌜φ⌝ ↔ Γ φ) :
    Theory.Presentation (𝗥𝗙𝗡[Γ] T) 𝚺 1 where
  prenex := (chUniformReflection T cond).sigma_prop.prenex
  mem_iff ψ := by
    have := hS
    simpa [models_iff, Bounding.Hierarchy.models_prenex, ← Sentence.quote_def,
      -Bounding.Prenex.val_sigmaInv] using uniformReflectionR_quote_iff T hC ψ

noncomputable instance (Γ : Polarity) (n : ℕ) :
    Theory.Presentation (𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n] T) 𝚺 1 :=
  Theory.uniformReflectionOn.sigma1_presentation_of T (IsPrenexHierarchy.defined_sigma Γ n)
    fun _ ↦ isPrenexHierarchy_quote_iff

end FFL.FirstOrder.Arithmetic
