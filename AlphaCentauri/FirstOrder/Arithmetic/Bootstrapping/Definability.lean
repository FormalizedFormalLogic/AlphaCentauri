module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic

/-!
# The axioms of `𝗛𝗔` on codes

A `𝚺ᴬ₁`-formula recognizing the codes of the axioms of `𝗛𝗔` by the form of the axioms.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

namespace Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def Bootstrapping.qqSuccIndᵢ (q : V) : V :=
  (substs1ᵢ ℒₒᵣ ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ q ^⋏
    ^∀ (q ^🡒 substs1ᵢ ℒₒᵣ ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ q)) ^🡒 ^∀ q

/-- The graph of `qqSuccIndᵢ`, where `z` and `s` are the codes of the terms `0` and `#0 + 1`.
They are parameters of this definition so that the proof of its `Defined` instance does not
evaluate them. -/
noncomputable def Bootstrapping.qqSuccIndᵢGraphOf (z s : ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y q.
    ∃ a, !(substs1ᵢGraph ℒₒᵣ) a ↑z q ∧
    ∃ b, !(substs1ᵢGraph ℒₒᵣ) b ↑s q ∧
    ∃ i, !qqImpDef i q b ∧
    ∃ u, !qqAllDef u i ∧
    ∃ c, !qqAndDef c a u ∧
    ∃ v, !qqAllDef v q ∧
    !qqImpDef y c v”

lemma Bootstrapping.qqSuccIndᵢGraphOf_defined (z s : ℕ) :
    𝚺ᴬ₁-Function₁ (fun q : V ↦ (substs1ᵢ ℒₒᵣ ↑z q ^⋏ ^∀ (q ^🡒 substs1ᵢ ℒₒᵣ ↑s q)) ^🡒 ^∀ q)
      via qqSuccIndᵢGraphOf z s :=
  .mk fun v ↦ by simp [qqSuccIndᵢGraphOf]

noncomputable def Bootstrapping.qqSuccIndᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  qqSuccIndᵢGraphOf ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝

instance Bootstrapping.qqSuccIndᵢ.defined :
    𝚺ᴬ₁-Function₁ (qqSuccIndᵢ : V → V) via qqSuccIndᵢGraph := by
  unfold qqSuccIndᵢ qqSuccIndᵢGraph
  rw [← Semiterm.coe_quote_eq_quote (V := V) (‘0’ : ArithmeticSemiterm ℕ 0),
    ← Semiterm.coe_quote_eq_quote (V := V) (‘#0 + 1’ : ArithmeticSemiterm ℕ 1)]
  exact qqSuccIndᵢGraphOf_defined _ _

instance Bootstrapping.qqSuccIndᵢ.definable : 𝚺ᴬ₁-Function₁ (qqSuccIndᵢ : V → V) :=
  qqSuccIndᵢ.defined.to_definable

@[grind =]
lemma Bootstrapping.quote_succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) :
    (⌜succIndᵢ φ⌝ : V) = qqSuccIndᵢ ⌜φ⌝ := by
  simp [succIndᵢ_eq, qqSuccIndᵢ, Semiformulaᵢ.quote_subst, substs1ᵢ, Matrix.constant_eq_singleton,
    Semiterm.quote_def]

/-- `p` codes the universal closure of an induction axiom: the formula with code `b`, with its bound
variables replaced by free ones, is the induction axiom of the formula with code `q`. -/
def IsInductionAxiomᵢ (p : V) : Prop :=
  ∃ b q, p = qqAlls b (bvᵢ ℒₒᵣ b + 1) ∧ IsUFormulaᵢ ℒₒᵣ b ∧ IsSemiformulaᵢ ℒₒᵣ 1 q ∧
    substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ b + 1)) b = qqSuccIndᵢ q

noncomputable def isInductionAxiomᵢ : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ b q m, !(bvᵢGraph ℒₒᵣ) m b ∧ !qqAllsDef p b (m + 1) ∧ !(isUFormulaᵢ ℒₒᵣ).sigma b ∧
    !(isSemiformulaᵢ ℒₒᵣ).sigma 1 q ∧
    ∃ fv, !fvarVecDef fv (m + 1) ∧ ∃ s, !(substᵢGraph ℒₒᵣ) s fv b ∧ !qqSuccIndᵢGraph s q”

instance IsInductionAxiomᵢ.defined :
    𝚺ᴬ₁-Predicate (IsInductionAxiomᵢ : V → Prop) via isInductionAxiomᵢ := .mk fun v ↦ by
  simp [isInductionAxiomᵢ, IsInductionAxiomᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
    -qqAlls_succ, -fvarVec_succ]

instance IsInductionAxiomᵢ.definable : 𝚺ᴬ₁-Predicate (IsInductionAxiomᵢ : V → Prop) :=
  IsInductionAxiomᵢ.defined.to_definable

@[simp, grind =]
lemma isInductionAxiomᵢ_quote_iff {σ : Sentenceᵢ ℒₒᵣ} :
    IsInductionAxiomᵢ (⌜σ⌝ : ℕ) ↔ σ ∈ InductionSchemeᵢ ℒₒᵣ fun _ ↦ True := by
  constructor
  · rintro ⟨b, q, hp, hb, hq, hs⟩
    obtain ⟨φ, rfl⟩ := IsSemiformulaᵢ.sound hq
    obtain ⟨m, hm⟩ : ∃ m, bvᵢ ℒₒᵣ b = m := ⟨_, rfl⟩
    rw [hm] at hp hs
    obtain ⟨β, rfl⟩ : ∃ β : Semipropositionᵢ ℒₒᵣ (0 + (m + 1)), ⌜β⌝ = b :=
      IsSemiformulaᵢ.sound ⟨hb, by
        rw [hm, zero_add]
        exact Or.inr <| Nat.lt_succ_self m⟩
    have hσ : (Rewriting.emb σ : Propositionᵢ ℒₒᵣ) = ∀¹* β :=
      (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by
        rw [← Sentenceᵢ.quote_def, hp, Semiformulaᵢ.quote_allClosure, natCast_nat]
        exact congrArg _ (Nat.zero_add _).symm
    have hfree : β.freeVariables = 0 := by
      rw [← Semiformulaᵢ.freeVariables_allClosure β, ← hσ, Semiformulaᵢ.freeVariables_emb]
    obtain ⟨χ, hχ⟩ : ∃ χ : Propositionᵢ ℒₒᵣ,
        β ⇜ (fun i : Fin (0 + (m + 1)) ↦ (&↑i : SyntacticTerm ℒₒᵣ)) = χ := ⟨_, rfl⟩
    have hχφ : χ = succIndᵢ φ := (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by
      rw [← hχ, Semiformulaᵢ.quote_subst_fvar, quote_succIndᵢ, ← hs, natCast_nat]
      exact congrArg (fun k ↦ substᵢ ℒₒᵣ (fvarVec k) _) (Nat.zero_add _)
    have hfv : χ.fvSup ≤ m + 1 := by
      have h₁ : ∀ x ∈ χ.freeVariables, x < m + 1 := by
        rw [← hχ]
        exact Semiformulaᵢ.mem_of_mem_freeVariables_rew (s := {x | x < m + 1}) (fun i x hx ↦ by
          obtain rfl : x = i := by simpa using hx
          exact i.isLt.trans_eq (zero_add _)) (by simp [hfree])
      apply Multiset.sup_le.mpr
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact h₁ x hx
    have hfix : (Rew.fixitr 0 (m + 1) ▹ χ : Semipropositionᵢ ℒₒᵣ (0 + (m + 1))) = β := by
      rw [← hχ]
      unfold Rewriting.subst
      rw [← TransitiveRewriting.comp_app]
      conv_rhs => rw [← ReflectiveRewriting.id_app β]
      apply Semiformulaᵢ.rew_eq_of_funEqOn
      · intro x
        simp [Rew.comp_app, Rew.fixitr_fvar, show (x : ℕ) < m + 1 by omega]
      · simp [hfree]
    have hm' : χ.fvSup = m := by
      rw [← Semiformulaᵢ.bvᵢ_quote_fixitr χ hfv, hfix, hm]
    use φ, trivial
    apply (Sentenceᵢ.quote_inj_iff (V := ℕ)).mp
    rw [Sentenceᵢ.quote_def, Sentenceᵢ.quote_def, hσ, ← hχφ, Semiformulaᵢ.emb_univCl, hm', hfix]
  · rintro ⟨φ, -, rfl⟩
    obtain ⟨χ, hχ⟩ : ∃ χ, succIndᵢ φ = χ := ⟨_, rfl⟩
    have hbv := Semiformulaᵢ.bvᵢ_quote_fixitr χ (Nat.le_succ χ.fvSup)
    use ⌜(Rew.fixitr 0 (χ.fvSup + 1) ▹ χ : Semipropositionᵢ ℒₒᵣ (0 + (χ.fvSup + 1)))⌝, ⌜φ⌝
    rw [hbv]
    and_intros
    · rw [hχ, Sentenceᵢ.quote_def, Semiformulaᵢ.emb_univCl, Semiformulaᵢ.quote_allClosure,
        natCast_nat]
      exact congrArg _ (Nat.zero_add _)
    · exact Semiformulaᵢ.quote_isUFormulaᵢ _
    · exact Semiformulaᵢ.quote_isSemiformulaᵢ₁ φ
    · have h := Semiformulaᵢ.quote_subst_fvar (V := ℕ)
        (Rew.fixitr 0 (χ.fvSup + 1) ▹ χ : Semipropositionᵢ ℒₒᵣ (0 + (χ.fvSup + 1)))
      rw [natCast_nat, Semiformulaᵢ.subst_fixitr_fvar χ (Nat.le_succ _)] at h
      rw [← quote_succIndᵢ, hχ, h]
      exact congrArg (fun k ↦ substᵢ ℒₒᵣ (fvarVec k) _) (Nat.zero_add _).symm

namespace HeytingArithmetic

def IsAxiom (p : V) : Prop := (∃ σ ∈ 𝗶𝗣𝗔⁻, p = ⌜σ⌝) ∨ IsInductionAxiomᵢ p

noncomputable def isAxiom : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  ((⩖ σ ∈ IntuitionisticPeanoMinus.finite.toFinset, “x. x = ↑(Encodable.encode σ)”) ⋎
    isInductionAxiomᵢ.val)

instance IsAxiom.defined : 𝚺ᴬ₁-Predicate (IsAxiom : V → Prop) via isAxiom := .mk fun v ↦ by
  simp [isAxiom, IsAxiom, Sentenceᵢ.quote_eq_encode]

instance IsAxiom.definable : 𝚺ᴬ₁-Predicate (IsAxiom : V → Prop) := IsAxiom.defined.to_definable

@[grind =]
lemma models_isAxiom_iff {p : V} : V ⊧/![p] isAxiom.val ↔ IsAxiom p :=
  IsAxiom.defined.iff (v := ![p])

@[simp, grind =]
lemma isAxiom_quote_iff {σ : Sentenceᵢ ℒₒᵣ} : IsAxiom (⌜σ⌝ : ℕ) ↔ σ ∈ 𝗛𝗔 := by
  simp [IsAxiom, HeytingArithmetic]

noncomputable instance : 𝗛𝗔.Presentation 𝚺 1 where
  formula := isAxiom
  mem_iff σ := by simp

end HeytingArithmetic

end Arithmetic

end FFL.FirstOrder
