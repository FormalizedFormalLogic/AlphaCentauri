module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Basic

/-!
# The axioms of `𝗛𝗔` on codes

A `𝚺ᴬ₁`-formula recognizing the codes of the axioms of `𝗛𝗔` by the form of the axioms, and the codes
of the induction axioms of an arbitrary language.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

namespace Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Induction axioms of a language -/

section

variable {L : Language} [L.ORing] [L.Encodable] [L.LORDefinable]

variable (L) in
/-- The code of the induction axiom of the formula of `L` with code `q`. -/
noncomputable def Bootstrapping.qqSuccIndInᵢ (q : V) : V :=
  (substs1ᵢ L ⌜(‘0’ : SyntacticTerm L)⌝ q ^⋏
    ^∀ (q ^🡒 substs1ᵢ L ⌜(‘#0 + 1’ : SyntacticSemiterm L 1)⌝ q)) ^🡒 ^∀ q

variable (L) in
/-- The graph of `qqSuccIndInᵢ`, where `z` and `s` are the codes of the terms `0` and `#0 + 1`.
They are parameters of this definition so that the proof of its `Defined` instance does not
evaluate them. -/
noncomputable def Bootstrapping.qqSuccIndInᵢGraphOf (z s : ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y q.
    ∃ a, !(substs1ᵢGraph L) a ↑z q ∧
    ∃ b, !(substs1ᵢGraph L) b ↑s q ∧
    ∃ i, !qqImpDef i q b ∧
    ∃ u, !qqAllDef u i ∧
    ∃ c, !qqAndDef c a u ∧
    ∃ v, !qqAllDef v q ∧
    !qqImpDef y c v”

omit [L.ORing] in
lemma Bootstrapping.qqSuccIndInᵢGraphOf_defined (z s : ℕ) :
    𝚺ᴬ₁-Function₁ (fun q : V ↦ (substs1ᵢ L ↑z q ^⋏ ^∀ (q ^🡒 substs1ᵢ L ↑s q)) ^🡒 ^∀ q)
      via qqSuccIndInᵢGraphOf L z s :=
  .mk fun v ↦ by simp [qqSuccIndInᵢGraphOf]

variable (L) in
noncomputable def Bootstrapping.qqSuccIndInᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  qqSuccIndInᵢGraphOf L ⌜(‘0’ : SyntacticTerm L)⌝ ⌜(‘#0 + 1’ : SyntacticSemiterm L 1)⌝

instance Bootstrapping.qqSuccIndInᵢ.defined :
    𝚺ᴬ₁-Function₁ (qqSuccIndInᵢ L : V → V) via qqSuccIndInᵢGraph L := by
  unfold qqSuccIndInᵢ qqSuccIndInᵢGraph
  rw [← Semiterm.coe_quote_eq_quote (V := V) (‘0’ : SyntacticTerm L),
    ← Semiterm.coe_quote_eq_quote (V := V) (‘#0 + 1’ : SyntacticSemiterm L 1)]
  exact qqSuccIndInᵢGraphOf_defined _ _

instance Bootstrapping.qqSuccIndInᵢ.definable : 𝚺ᴬ₁-Function₁ (qqSuccIndInᵢ L : V → V) :=
  qqSuccIndInᵢ.defined.to_definable

@[grind =]
lemma Bootstrapping.quote_succIndInᵢ (φ : Semipropositionᵢ L 1) :
    (⌜succIndᵢ φ⌝ : V) = qqSuccIndInᵢ L ⌜φ⌝ := by
  simp [succIndᵢ_eq, qqSuccIndInᵢ, Semiformulaᵢ.quote_subst, substs1ᵢ, Matrix.constant_eq_singleton,
    Semiterm.quote_def]

variable (L) in
/-- `p` codes the universal closure of an induction axiom: the formula with code `b`, with its bound
variables replaced by free ones, is the induction axiom of the formula with code `q`. -/
def IsInductionAxiomInᵢ (p : V) : Prop :=
  ∃ b q, p = qqAlls b (bvᵢ L b + 1) ∧ IsUFormulaᵢ L b ∧ IsSemiformulaᵢ L 1 q ∧
    substᵢ L (fvarVec (bvᵢ L b + 1)) b = qqSuccIndInᵢ L q

variable (L) in
noncomputable def isInductionAxiomInᵢ : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ b q m, !(bvᵢGraph L) m b ∧ !qqAllsDef p b (m + 1) ∧ !(isUFormulaᵢ L).sigma b ∧
    !(isSemiformulaᵢ L).sigma 1 q ∧
    ∃ fv, !fvarVecDef fv (m + 1) ∧ ∃ s, !(substᵢGraph L) s fv b ∧ !(qqSuccIndInᵢGraph L) s q”

instance IsInductionAxiomInᵢ.defined :
    𝚺ᴬ₁-Predicate (IsInductionAxiomInᵢ L : V → Prop) via isInductionAxiomInᵢ L := .mk fun v ↦ by
  simp [isInductionAxiomInᵢ, IsInductionAxiomInᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
    -qqAlls_succ, -fvarVec_succ]

instance IsInductionAxiomInᵢ.definable : 𝚺ᴬ₁-Predicate (IsInductionAxiomInᵢ L : V → Prop) :=
  IsInductionAxiomInᵢ.defined.to_definable

@[simp, grind =]
lemma isInductionAxiomInᵢ_quote_iff {σ : Sentenceᵢ L} :
    IsInductionAxiomInᵢ L (⌜σ⌝ : ℕ) ↔ σ ∈ InductionSchemeᵢ L fun _ ↦ True := by
  constructor
  · rintro ⟨b, q, hp, hb, hq, hs⟩
    obtain ⟨φ, rfl⟩ := IsSemiformulaᵢ.sound hq
    obtain ⟨m, hm⟩ : ∃ m, bvᵢ L b = m := ⟨_, rfl⟩
    rw [hm] at hp hs
    obtain ⟨β, rfl⟩ : ∃ β : Semipropositionᵢ L (0 + (m + 1)), ⌜β⌝ = b :=
      IsSemiformulaᵢ.sound ⟨hb, by
        rw [hm, zero_add]
        exact Or.inr <| Nat.lt_succ_self m⟩
    have hσ : (Rewriting.emb σ : Propositionᵢ L) = ∀¹* β :=
      (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by
        rw [← Sentenceᵢ.quote_def, hp, Semiformulaᵢ.quote_allClosure, natCast_nat]
        exact congrArg _ (Nat.zero_add _).symm
    have hfree : β.freeVariables = 0 := by
      rw [← Semiformulaᵢ.freeVariables_allClosure β, ← hσ, Semiformulaᵢ.freeVariables_emb]
    obtain ⟨χ, hχ⟩ : ∃ χ : Propositionᵢ L,
        β ⇜ (fun i : Fin (0 + (m + 1)) ↦ (&↑i : SyntacticTerm L)) = χ := ⟨_, rfl⟩
    have hχφ : χ = succIndᵢ φ := (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by
      rw [← hχ, Semiformulaᵢ.quote_subst_fvar, quote_succIndInᵢ, ← hs, natCast_nat]
      exact congrArg (fun k ↦ substᵢ L (fvarVec k) _) (Nat.zero_add _)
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
    have hfix : (Rew.fixitr 0 (m + 1) ▹ χ : Semipropositionᵢ L (0 + (m + 1))) = β := by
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
    use ⌜(Rew.fixitr 0 (χ.fvSup + 1) ▹ χ : Semipropositionᵢ L (0 + (χ.fvSup + 1)))⌝, ⌜φ⌝
    rw [hbv]
    and_intros
    · rw [hχ, Sentenceᵢ.quote_def, Semiformulaᵢ.emb_univCl, Semiformulaᵢ.quote_allClosure,
        natCast_nat]
      exact congrArg _ (Nat.zero_add _)
    · exact Semiformulaᵢ.quote_isUFormulaᵢ _
    · exact Semiformulaᵢ.quote_isSemiformulaᵢ₁ φ
    · have h := Semiformulaᵢ.quote_subst_fvar (V := ℕ)
        (Rew.fixitr 0 (χ.fvSup + 1) ▹ χ : Semipropositionᵢ L (0 + (χ.fvSup + 1)))
      rw [natCast_nat, Semiformulaᵢ.subst_fixitr_fvar χ (Nat.le_succ _)] at h
      rw [← quote_succIndInᵢ, hχ, h]
      exact congrArg (fun k ↦ substᵢ L (fvarVec k) _) (Nat.zero_add _).symm

end

/-! ### Induction axioms of arithmetic -/

noncomputable def Bootstrapping.qqSuccIndᵢ (q : V) : V :=
  (substs1ᵢ ℒₒᵣ ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ q ^⋏
    ^∀ (q ^🡒 substs1ᵢ ℒₒᵣ ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ q)) ^🡒 ^∀ q

lemma Bootstrapping.qqSuccIndInᵢ_oRing (q : V) : qqSuccIndInᵢ ℒₒᵣ q = qqSuccIndᵢ q := rfl

noncomputable def Bootstrapping.qqSuccIndᵢGraph : 𝚺ᴬ₁.Semisentence 2 := qqSuccIndInᵢGraph ℒₒᵣ

instance Bootstrapping.qqSuccIndᵢ.defined :
    𝚺ᴬ₁-Function₁ (qqSuccIndᵢ : V → V) via qqSuccIndᵢGraph :=
  qqSuccIndInᵢ.defined

instance Bootstrapping.qqSuccIndᵢ.definable : 𝚺ᴬ₁-Function₁ (qqSuccIndᵢ : V → V) :=
  qqSuccIndᵢ.defined.to_definable

@[grind =]
lemma Bootstrapping.quote_succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) :
    (⌜succIndᵢ φ⌝ : V) = qqSuccIndᵢ ⌜φ⌝ :=
  quote_succIndInᵢ φ

/-- `p` codes the universal closure of an induction axiom: the formula with code `b`, with its bound
variables replaced by free ones, is the induction axiom of the formula with code `q`. -/
def IsInductionAxiomᵢ (p : V) : Prop :=
  ∃ b q, p = qqAlls b (bvᵢ ℒₒᵣ b + 1) ∧ IsUFormulaᵢ ℒₒᵣ b ∧ IsSemiformulaᵢ ℒₒᵣ 1 q ∧
    substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ b + 1)) b = qqSuccIndᵢ q

lemma isInductionAxiomInᵢ_oRing {p : V} : IsInductionAxiomInᵢ ℒₒᵣ p ↔ IsInductionAxiomᵢ p := Iff.rfl

noncomputable def isInductionAxiomᵢ : 𝚺ᴬ₁.Semisentence 1 := isInductionAxiomInᵢ ℒₒᵣ

instance IsInductionAxiomᵢ.defined :
    𝚺ᴬ₁-Predicate (IsInductionAxiomᵢ : V → Prop) via isInductionAxiomᵢ :=
  IsInductionAxiomInᵢ.defined

instance IsInductionAxiomᵢ.definable : 𝚺ᴬ₁-Predicate (IsInductionAxiomᵢ : V → Prop) :=
  IsInductionAxiomᵢ.defined.to_definable

@[simp, grind =]
lemma isInductionAxiomᵢ_quote_iff {σ : Sentenceᵢ ℒₒᵣ} :
    IsInductionAxiomᵢ (⌜σ⌝ : ℕ) ↔ σ ∈ InductionSchemeᵢ ℒₒᵣ fun _ ↦ True :=
  isInductionAxiomInᵢ_quote_iff

/-! ### Axioms of `𝗛𝗔` -/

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
