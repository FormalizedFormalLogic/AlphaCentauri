module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.EquationalTheory
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InductionAxiom
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.PredicateSubstitution
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Substitution

/-!
# Substitution of coded formulas in coded derivations

Inside every model of `𝗜𝚺₁`, substituting the code of a formula of arithmetic, standard or not, for
the predicate symbol maps the codes of the theorems of `𝗛𝗔ˣ[k]` to codes of theorems of `𝗛𝗔`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bootstrapping Semiformulaᵢ

open _root_.FFL.FirstOrder.Language (Hom predicate)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k m : ℕ}

/-! ### Axioms of `𝗛𝗔ˣ[k]` -/

namespace HeytingArithmeticPredicate

lemma finite_axioms (k : ℕ) :
    (lMap (Hom.add₁ ℒₒᵣ (predicate k)) '' 𝗶𝗣𝗔⁻ ∪ 𝗘𝗤ᵢ (Language.add ℒₒᵣ (predicate k))).Finite :=
  (IntuitionisticPeanoMinus.finite.image _).union (Theoryᵢ.Eq.finite _)

def IsAxiom (k : ℕ) (p : V) : Prop :=
  (∃ σ ∈ lMap (Hom.add₁ ℒₒᵣ (predicate k)) '' 𝗶𝗣𝗔⁻ ∪ 𝗘𝗤ᵢ (Language.add ℒₒᵣ (predicate k)),
    p = ⌜σ⌝) ∨ IsInductionAxiomInᵢ (Language.add ℒₒᵣ (predicate k)) p

noncomputable def isAxiom (k : ℕ) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  ((⩖ σ ∈ (finite_axioms k).toFinset, “x. x = ↑(Encodable.encode σ)”) ⋎
    (isInductionAxiomInᵢ (Language.add ℒₒᵣ (predicate k))).val)

instance IsAxiom.defined : 𝚺ᴬ₁-Predicate (IsAxiom k : V → Prop) via isAxiom k := .mk fun v ↦ by
  simp [isAxiom, IsAxiom, Sentenceᵢ.quote_eq_encode, -Set.mem_union]

instance IsAxiom.definable : 𝚺ᴬ₁-Predicate (IsAxiom k : V → Prop) := IsAxiom.defined.to_definable

@[simp, grind =]
lemma isAxiom_quote_iff {σ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))} :
    IsAxiom k (⌜σ⌝ : ℕ) ↔ σ ∈ 𝗛𝗔ˣ[k] :=
  or_congr (by simp [-Set.mem_union]) isInductionAxiomInᵢ_quote_iff

noncomputable instance : 𝗛𝗔ˣ[k].Presentation 𝚺 1 where
  formula := isAxiom k
  mem_iff σ := by simp

end HeytingArithmeticPredicate

end FFL.FirstOrder.Arithmetic

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Bootstrapping.Arithmetic Semiformulaᵢ

open _root_.FFL.FirstOrder.Language (Hom predicate)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k m : ℕ}

variable {L : Language} [L.Encodable] [L.LORDefinable] {p s x : V}

/-! ### Derivations -/

/-- Substituting the code `x` of a formula, which has no other variables than the arguments of the
predicate symbol, maps derivable coded sequents to derivable ones. -/
theorem Derivableᵢ.substPredicate (hx : IsSemiformulaᵢ L ↑k x) (hsh : shiftᵢ L x = x)
    (h : Derivableᵢ (L.add (predicate k)) s p) :
    Derivableᵢ L (setSubstPredicateᵢ L k x s) (substPredicateᵢ L k x p) := by
  apply h.induction (Γ := 𝚺) (P := fun s p ↦
    Derivableᵢ L (setSubstPredicateᵢ L k x s) (substPredicateᵢ L k x p))
  · definability
  · intro s r p q d₁ d₂ hs hr h
    have hS := hs.substPredicate hx
    have mem {y : V} (hy : y ∈ s) : substPredicateᵢ L k x y ∈ setSubstPredicateᵢ L k x s :=
      substPredicateᵢ_mem_setSubstPredicateᵢ hy
    have free {y : V} (hy : IsSemiformulaᵢ (L.add (predicate k)) 1 y) :
        substPredicateᵢ L k x (freeᵢ (L.add (predicate k)) y) =
          freeᵢ L (substPredicateᵢ L k x y) := by
      rw [freeᵢ_substPredicateᵢ hx hy, hsh]
    have shifts {y : V} (hy : IsFormulaSetᵢ (L.add (predicate k)) y) :
        setSubstPredicateᵢ L k x (setShiftᵢ (L.add (predicate k)) y) =
          setShiftᵢ L (setSubstPredicateᵢ L k x y) := by
      rw [setShiftᵢ_setSubstPredicateᵢ hx hy, hsh]
    have shift {y : V} (hy : IsFormulaᵢ (L.add (predicate k)) y) :
        substPredicateᵢ L k x (shiftᵢ (L.add (predicate k)) y) =
          shiftᵢ L (substPredicateᵢ L k x y) := by
      rw [shiftᵢ_substPredicateᵢ hx hy.isUFormulaᵢ, hsh]
    cases h with
    | initial h => exact .initial hS (mem h)
    | falsum h => exact .falsum hS (hr.substPredicate hx) (by simpa using mem h)
    | weakening h d => exact .weakening hS (setSubstPredicateᵢ_subset_of_subset h) d.2
    | shift e e' d =>
      rw [e, e', shifts d.1.isFormulaSetᵢ, shift d.1.isFormulaᵢ]
      exact d.2.shift
    | cut d d' => exact d.2.cut (by simpa using d'.2)
    | andRight e d d' =>
      rw [e, substPredicateᵢ_and d.1.isFormulaᵢ.isUFormulaᵢ d'.1.isFormulaᵢ.isUFormulaᵢ]
      exact d.2.andRight d'.2
    | andLeft h d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.and.mp (hs _ h)
      replace h := mem h
      rw [substPredicateᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .andLeft h (by simpa using d.2)
    | orRight₁ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, substPredicateᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₁ (hq.substPredicate hx)
    | orRight₂ e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, substPredicateᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact d.2.orRight₂ (hp.substPredicate hx)
    | orLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.or.mp (hs _ h)
      replace h := mem h
      rw [substPredicateᵢ_or hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .orLeft h (by simpa using d.2) (by simpa using d'.2)
    | impRight e d =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (e ▸ hr)
      rw [e, substPredicateᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ]
      exact .impRight (by simpa using d.2)
    | impLeft h d d' =>
      obtain ⟨hp, hq⟩ := IsSemiformulaᵢ.imp.mp (hs _ h)
      replace h := mem h
      rw [substPredicateᵢ_imp hp.isUFormulaᵢ hq.isUFormulaᵢ] at h
      exact .impLeft h d.2 (by simpa using d'.2)
    | allRight e d =>
      have hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p := by simpa [e] using hr
      rw [e, substPredicateᵢ_all hp.isUFormulaᵢ]
      apply allRight (hp.substPredicate hx)
      rw [← free hp, ← shifts hs]
      exact d.2
    | allLeft h ht d =>
      have hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p := by simpa using hs _ h
      replace h := mem h
      rw [substPredicateᵢ_all hp.isUFormulaᵢ] at h
      apply allLeft h ht.termDropPredicate
      rw [substs1ᵢ_substPredicateᵢ hx ht hp]
      simpa using d.2
    | exsRight e ht d =>
      have hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p := by simpa [e] using hr
      rw [e, substPredicateᵢ_exs hp.isUFormulaᵢ]
      apply exsRight (hp.substPredicate hx) ht.termDropPredicate
      rw [substs1ᵢ_substPredicateᵢ hx ht hp]
      exact d.2
    | exsLeft h d =>
      have hp : IsSemiformulaᵢ (L.add (predicate k)) 1 p := by simpa using hs _ h
      replace h := mem h
      rw [substPredicateᵢ_exs hp.isUFormulaᵢ] at h
      apply exsLeft h
      rw [← free hp, ← shifts hs, ← shift hr, ← setSubstPredicateᵢ_insert]
      exact d.2

/-! ### Induction axioms -/

/-- The shape of a sentence that is an induction axiom of `L`. -/
lemma _root_.FFL.FirstOrder.Arithmetic.IsInductionAxiomInᵢ.exists_eq_qqAlls [L.ORing] {c : V}
    (h : IsInductionAxiomInᵢ L c) (hc : IsSentenceᵢ L c) :
    ∃ n r p, c = qqAlls r n ∧ IsSemiformulaᵢ L n r ∧ shiftᵢ L r = r ∧
      IsSemiformulaᵢ L (n + 1) p ∧ shiftᵢ L p = p ∧
      substᵢ L (fvarVec n) r = qqSuccIndInᵢ L (substᵢ L (qVec L (fvarVec n)) p) := by
  obtain ⟨r, q, rfl, hr, -, e⟩ := h
  have hr' : IsSemiformulaᵢ L (bvᵢ L r + 1) r := ⟨hr, le_self_add⟩
  have hsr : shiftᵢ L r = r := by
    apply (shiftᵢ_eq_self_iff hr).mpr
    rw [← freeVariablesᵢ_qqAlls hr, hc.freeVariablesᵢ_eq]
  obtain ⟨r₁, r₂, rfl, -, e'⟩ := exists_eq_imp_of_substᵢ_eq hr e
  obtain ⟨hr₁, hr₂⟩ := IsSemiformulaᵢ.imp.mp hr'
  obtain ⟨p, rfl, rfl⟩ := exists_eq_all_of_substᵢ_eq hr₂.isUFormulaᵢ e'
  have hp := IsSemiformulaᵢ.all.mp hr₂
  have hsp : shiftᵢ L p = p := by
    have h := hsr
    rw [shiftᵢ_imp hr₁.isUFormulaᵢ hr₂.isUFormulaᵢ, shiftᵢ_all hp.isUFormulaᵢ, qqImp_inj,
      qqAll_inj] at h
    exact h.2
  exact ⟨_, _, p, rfl, hr', hsr, hp, hsp, e⟩

private lemma substPredicateᵢ_qqSuccIndInᵢ {q : V} (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hq : IsSemiformulaᵢ (Language.add ℒₒᵣ (predicate k)) 1 q) :
    substPredicateᵢ ℒₒᵣ k x (qqSuccIndInᵢ (Language.add ℒₒᵣ (predicate k)) q) =
      qqSuccIndᵢ (substPredicateᵢ ℒₒᵣ k x q) := by
  have h := hq.isUFormulaᵢ
  have hz := Semiterm.quote_isSemiterm₀ (V := V)
    (‘0’ : SyntacticTerm (Language.add ℒₒᵣ (predicate k)))
  have ht := Semiterm.quote_isSemiterm₁ (V := V)
    (‘#0 + 1’ : SyntacticSemiterm (Language.add ℒₒᵣ (predicate k)) 1)
  have h₀ := (IsSemiformulaᵢ.substs1 hz hq).isUFormulaᵢ
  have h₁ := (IsSemiformulaᵢ.substs1 ht hq).isUFormulaᵢ
  have l₀ : (‘0’ : SyntacticTerm ℒₒᵣ).lMap (Hom.add₁ ℒₒᵣ (predicate k)) = ‘0’ := by
    simp [Semiterm.Operator.operator, Semiterm.Operator.numeral_zero,
      Semiterm.Operator.Zero.term_eq, Rew.func, Matrix.empty_eq]
  have l₁ : (‘#0 + 1’ : SyntacticSemiterm ℒₒᵣ 1).lMap (Hom.add₁ ℒₒᵣ (predicate k)) =
      ‘#0 + 1’ := by
    simp [Semiterm.Operator.operator, Semiterm.Operator.numeral_one, Semiterm.Operator.One.term_eq,
      Semiterm.Operator.Add.term_eq, Rew.func, Matrix.fun_eq_vec_two, Matrix.empty_eq]
  have ez : termDropPredicate ℒₒᵣ k (⌜(‘0’ : SyntacticTerm (Language.add ℒₒᵣ (predicate k)))⌝ : V) =
      ⌜(‘0’ : SyntacticTerm ℒₒᵣ)⌝ := by
    rw [← l₀, Semiterm.termDropPredicate_quote_lMap]
  have et : termDropPredicate ℒₒᵣ k
      (⌜(‘#0 + 1’ : SyntacticSemiterm (Language.add ℒₒᵣ (predicate k)) 1)⌝ : V) =
      ⌜(‘#0 + 1’ : SyntacticSemiterm ℒₒᵣ 1)⌝ := by
    rw [← l₁, Semiterm.termDropPredicate_quote_lMap]
  simp [qqSuccIndᵢ, qqSuccIndInᵢ, h, h₀, h₁, ← substs1ᵢ_substPredicateᵢ hx hz hq,
    ← substs1ᵢ_substPredicateᵢ hx ht hq, ez, et]

private lemma fefermanProvableᵢ_of_isInductionAxiomInᵢ (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) (hp : IsSentenceᵢ (Language.add ℒₒᵣ (predicate k)) p)
    (h : IsInductionAxiomInᵢ (Language.add ℒₒᵣ (predicate k)) p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x p) := by
  obtain ⟨n, r, q, rfl, hr, hsr, hq, hsq, e⟩ := h.exists_eq_qqAlls hp
  have hf := isSemitermVec_fvarVec (L := Language.add ℒₒᵣ (predicate k)) n 0
  have hfq : IsSemitermVec (Language.add ℒₒᵣ (predicate k)) (n + 1) 1
      (qVec (Language.add ℒₒᵣ (predicate k)) (fvarVec n)) := by simpa using hf.qVec
  have e₁ := substᵢ_substPredicateᵢ hx hr hf
  have e₂ := substᵢ_substPredicateᵢ hx hq hfq
  rw [e, substPredicateᵢ_qqSuccIndInᵢ hx (hq.subst hfq), ← e₂, termDropPredicateVec_qVec hf,
    termDropPredicateVec_fvarVec] at e₁
  have hsr' : shiftᵢ ℒₒᵣ (substPredicateᵢ ℒₒᵣ k x r) = substPredicateᵢ ℒₒᵣ k x r := by
    rw [shiftᵢ_substPredicateᵢ hx hr.isUFormulaᵢ, hsh, hsr]
  have hsq' : shiftᵢ ℒₒᵣ (substPredicateᵢ ℒₒᵣ k x q) = substPredicateᵢ ℒₒᵣ k x q := by
    rw [shiftᵢ_substPredicateᵢ hx hq.isUFormulaᵢ, hsh, hsq]
  obtain ⟨a, ha, d⟩ := fefermanProvableᵢ_qqSuccIndᵢ (hq.substPredicate hx) hsq'
  use a, ha
  rw [substPredicateᵢ_qqAlls hr.isUFormulaᵢ]
  exact .qqAlls_of_fvarVec (hr.substPredicate hx) hsr'
    (setShiftᵢ_eq_self fun y hy ↦ (ha y hy).1.shift_eq) (e₁ ▸ d)

/-! ### Equality axioms -/

private lemma of_conj {n : ℕ} {τ : ArithmeticSemisentence 1} {w : V}
    {ψ : Fin m → Semisentenceᵢ ℒₒᵣ n}
    (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ w ⌜Matrix.conj ψ⌝)) (i : Fin m) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ w ⌜ψ i⌝) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have h' : FefermanDerivableᵢ τ s
        (substᵢ ℒₒᵣ w ⌜ψ 0⌝ ^⋏ substᵢ ℒₒᵣ w ⌜Matrix.conj (Matrix.vecTail ψ)⌝) := by
      simpa [Matrix.conj] using h
    cases i using Fin.cases with
    | zero => exact h'.and_left
    | succ i => exact ih h'.and_right i

private lemma isEqAxiomᵢ_cases {σ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))}
    (h : IsEqAxiomᵢ (Language.add ℒₒᵣ (predicate k)) σ) :
    (∃ π, IsEqAxiomᵢ ℒₒᵣ π ∧ lMap (Hom.add₁ ℒₒᵣ (predicate k)) π = σ) ∨
      σ = Theoryᵢ.Eq.relExt ((Hom.add₂ ℒₒᵣ (predicate k)).rel .pred) := by
  have heq : (Language.RelSubst.ofHom (Hom.add₁ ℒₒᵣ (predicate k))).rel Language.Eq.eq =
      .rel Language.Eq.eq (#·) := rfl
  have e {ξ : Type} {n : ℕ} := HeytingArithmetic.substRel_eq (ξ := ξ) (n := n) _ heq
  cases h with
  | refl => exact .inl ⟨_, .refl, by simp [Theoryᵢ.Eq.refl, e]⟩
  | symm => exact .inl ⟨_, .symm, by simp [Theoryᵢ.Eq.symm, e]⟩
  | trans => exact .inl ⟨_, .trans, by simp [Theoryᵢ.Eq.trans, e]⟩
  | funcExt f =>
    rcases f with f | ⟨⟨⟩⟩
    exact .inl ⟨_, .funcExt f, HeytingArithmetic.substRel_funcExt _ heq f⟩
  | relExt R =>
    rcases R with R | ⟨⟨⟩⟩
    · exact .inl ⟨_, .relExt R, HeytingArithmetic.substRel_relExt _ heq R⟩
    · exact .inr rfl

private lemma fefermanProvableᵢ_substPredicateᵢ_allClosure (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) (φ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate k)) m)
    (h : FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (substᵢ ℒₒᵣ (fvarVec ↑m) (substPredicateᵢ ℒₒᵣ k x ⌜φ⌝))) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x ⌜∀¹* φ⌝) := by
  have hφ := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
  obtain ⟨a, ha, d⟩ := h
  use a, ha
  rw [Sentenceᵢ.quote_allClosure, substPredicateᵢ_qqAlls hφ.isUFormulaᵢ]
  apply Derivableᵢ.qqAlls_of_fvarVec (hφ.substPredicate hx) _
    (setShiftᵢ_eq_self fun y hy ↦ (ha y hy).1.shift_eq) d
  rw [shiftᵢ_substPredicateᵢ hx hφ.isUFormulaᵢ, hsh, shiftᵢ_quote]

/-- Coded formulas are closed under the replacement of equal terms. -/
private lemma fefermanProvableᵢ_ext (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x) (hsh : shiftᵢ ℒₒᵣ x = x)
    (t u : Fin k → ClosedSemiterm ℒₒᵣ m) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x
      ⌜∀¹* (lMap (Hom.add₁ ℒₒᵣ (predicate k)) (Matrix.conj fun i ↦ ᵢ“!!(t i) = !!(u i)”) 🡒
        rel ((Hom.add₂ ℒₒᵣ (predicate k)).rel .pred)
          (fun i ↦ (t i).lMap (Hom.add₁ ℒₒᵣ (predicate k))) 🡒
        rel ((Hom.add₂ ℒₒᵣ (predicate k)).rel .pred)
          (fun i ↦ (u i).lMap (Hom.add₁ ℒₒᵣ (predicate k))))⌝) := by
  apply fefermanProvableᵢ_substPredicateᵢ_allClosure hx hsh
  have hv (t : Fin k → ClosedSemiterm ℒₒᵣ m) :
      IsSemitermVec ℒₒᵣ (k : V) ↑m (matrixToVec fun i ↦ ⌜t i⌝) :=
    .matrixToVec fun i ↦ Semiterm.quote_isSemiterm (Rew.emb (t i))
  have hf := isSemitermVec_fvarVec (L := ℒₒᵣ) (V := V) ↑m 0
  have ht := hx.subst (hv t)
  have hu := hx.subst (hv u)
  have ht' := hx.subst (hf.termSubstVec (hv t))
  have hc := (Sentenceᵢ.quote_isSemiformulaᵢ (V := V)
    (Matrix.conj fun i ↦ ᵢ“!!(t i) = !!(u i)”)).subst hf
  rw [Sentenceᵢ.quote_imp, Sentenceᵢ.quote_imp, substPredicateᵢ_imp (by simp) (by simp),
    substPredicateᵢ_imp (by simp) (by simp), Sentenceᵢ.substPredicateᵢ_quote_lMap,
    Sentenceᵢ.substPredicateᵢ_quote_rel_pred, Sentenceᵢ.substPredicateᵢ_quote_rel_pred,
    substᵢ_imp (by simp) (by simp [ht.isUFormulaᵢ, hu.isUFormulaᵢ]),
    substᵢ_imp ht.isUFormulaᵢ hu.isUFormulaᵢ, substᵢ_substᵢ hx hf (hv t),
    substᵢ_substᵢ hx hf (hv u)]
  apply fefermanDerivableᵢ_empty_iff.mp
  apply FefermanDerivableᵢ.impRight
  apply FefermanDerivableᵢ.impRight
  apply FefermanDerivableᵢ.substᵢ_congr (fun _ ↦ .of_presentation) (hf.termSubstVec (hv t))
    (hf.termSubstVec (hv u)) _ hx hsh (.initial (by simp [ht', hc]) (by simp))
  intro i hi
  obtain ⟨i, rfl⟩ := eq_nat_of_lt_nat hi
  have hi' : i < k := by simpa using hi
  have e (t : Fin k → ClosedSemiterm ℒₒᵣ m) :
      (termSubstVec ℒₒᵣ ↑k (fvarVec ↑m) (matrixToVec fun i ↦ ⌜t i⌝)).[(i : V)] =
        termSubst ℒₒᵣ (fvarVec ↑m) ⌜t ⟨i, hi'⟩⌝ := by
    rw [nth_termSubstVec (hv t).isUTerm hi]
    exact congrArg _ <| matrixToVec_nth (fun i ↦ (⌜t i⌝ : V)) ⟨i, hi'⟩
  have e' : (⌜(ᵢ“!!(t ⟨i, hi'⟩) = !!(u ⟨i, hi'⟩)” : Semisentenceᵢ ℒₒᵣ m)⌝ : V) =
      ⌜t ⟨i, hi'⟩⌝ ^= ⌜u ⟨i, hi'⟩⌝ := by
    rw [Sentenceᵢ.quote_rel]
    rfl
  rw [e t, e u, ← substᵢ_qqEQ (by simp) (by simp), ← e']
  exact of_conj (ψ := fun i ↦ ᵢ“!!(t i) = !!(u i)”) (.initial (by simp [ht', hc]) (by simp))
    ⟨i, hi'⟩

private lemma fefermanProvableᵢ_relExt (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x) (hsh : shiftᵢ ℒₒᵣ x = x) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x
      ⌜Theoryᵢ.Eq.relExt ((Hom.add₂ ℒₒᵣ (predicate k)).rel .pred)⌝) := by
  have heq : (Language.RelSubst.ofHom (Hom.add₁ ℒₒᵣ (predicate k))).rel Language.Eq.eq =
      .rel Language.Eq.eq (#·) := rfl
  simpa [Theoryᵢ.Eq.relExt, HeytingArithmetic.substRel_eq _ heq, Function.comp_def] using
    fefermanProvableᵢ_ext hx hsh (fun i ↦ #(i.addCast k)) (fun i ↦ #(i.addNat k))

/-! ### Theorems of `𝗛𝗔ˣ[k]` -/

private lemma fefermanProvableᵢ_of_isAxiom (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) (hp : IsSentenceᵢ (Language.add ℒₒᵣ (predicate k)) p)
    (h : HeytingArithmeticPredicate.IsAxiom k p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x p) := by
  rcases h with ⟨σ, ⟨π, hπ, rfl⟩ | hσ, rfl⟩ | h
  · rw [Sentenceᵢ.substPredicateᵢ_quote_lMap]
    exact .of_presentation (T := 𝗛𝗔) <| Entailment.by_axm <| Set.mem_union_left _ hπ
  · rcases isEqAxiomᵢ_cases hσ with ⟨π, hπ, rfl⟩ | rfl
    · rw [Sentenceᵢ.substPredicateᵢ_quote_lMap]
      exact .of_presentation (T := 𝗛𝗔) <| Entailment.by_axm <| Set.mem_union_left _ <|
        IsIntuitionisticPeanoMinusAxiom.equal π hπ
    · exact fefermanProvableᵢ_relExt hx hsh
  · exact fefermanProvableᵢ_of_isInductionAxiomInᵢ hx hsh hp h

/-- Inside a model of `𝗜𝚺₁`, substituting the code `x` of a formula of arithmetic for the predicate
symbol maps the theorems of `𝗛𝗔ˣ[k]` to theorems of `𝗛𝗔`. The formula need not be standard, and has
no other variables than the arguments of the predicate symbol. -/
theorem FefermanProvableInᵢ.substPredicate_heytingArithmetic (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x)
    (h : FefermanProvableInᵢ (Language.add ℒₒᵣ (predicate k))
      (HeytingArithmeticPredicate.isAxiom k).val p) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x p) := by
  obtain ⟨s, hs, d⟩ := h
  apply FefermanProvableᵢ.of_derivableᵢ _ (d.substPredicate hx hsh)
  intro y hy
  obtain ⟨q, hq, rfl⟩ := mem_setSubstPredicateᵢ_iff.mp hy
  exact fefermanProvableᵢ_of_isAxiom hx hsh (hs q hq).1 (by simpa using (hs q hq).2)

lemma FefermanProvableᵢ.substPredicate_of_provable (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) {σ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))} (h : 𝗛𝗔ˣ[k] ⊢ σ) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val (substPredicateᵢ ℒₒᵣ k x ⌜σ⌝) :=
  FefermanProvableInᵢ.substPredicate_heytingArithmetic hx hsh <|
    FefermanProvableInᵢ.of_presentation h

/-- The instances at coded closed terms of the image of a theorem of `𝗛𝗔ˣ[k]` are provable. -/
lemma FefermanProvableᵢ.substPredicate_of_provable_allClosure (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) {φ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate k)) m}
    (h : 𝗛𝗔ˣ[k] ⊢ ∀¹* φ) {w : V} (hw : IsSemitermVec ℒₒᵣ ↑m 0 w) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (substᵢ ℒₒᵣ w (substPredicateᵢ ℒₒᵣ k x ⌜φ⌝)) := by
  have hφ := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) φ
  obtain ⟨s, hs, d⟩ := substPredicate_of_provable hx hsh h
  rw [Sentenceᵢ.quote_allClosure, substPredicateᵢ_qqAlls hφ.isUFormulaᵢ] at d
  exact ⟨s, hs, .of_qqAlls (hφ.substPredicate hx) hw d⟩

/-- The numeral instances of the image of a theorem of `𝗛𝗔ˣ[k]` are provable. -/
lemma FefermanProvableᵢ.substPredicate_numeral_of_provable_all (hx : IsSemiformulaᵢ ℒₒᵣ ↑k x)
    (hsh : shiftᵢ ℒₒᵣ x = x) {φ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate k)) 1}
    (h : 𝗛𝗔ˣ[k] ⊢ ∀¹ φ) (n : V) :
    FefermanProvableᵢ HeytingArithmetic.isAxiom.val
      (substs1ᵢ ℒₒᵣ (numeral n) (substPredicateᵢ ℒₒᵣ k x ⌜φ⌝)) :=
  substPredicate_of_provable_allClosure (φ := φ) hx hsh h (by simp)

end FFL.FirstOrder.Arithmetic.Bootstrapping
