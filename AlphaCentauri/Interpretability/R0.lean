module

public import AlphaCentauri.Interpretability.LocallyFinitelySatisfiable
public import AlphaCentauri.Interpretability.R0.Approximation
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Q

/-!
# Interpretability in $\mathsf{R}_0$
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

namespace R0

private lemma val_numeral {N : ℕ} :
    (n : ℕ) → (ORingStructure.numeral n : Fin (N + 1)).val = n % (N + 1)
  | 0 => by simp [ORingStructure.numeral]
  | 1 => by simp [ORingStructure.numeral]
  | n + 2 => by
    rw [ORingStructure.numeral, Fin.val_add, val_numeral (n + 1), Fin.val_one', ← Nat.add_mod]

/--
$\mathsf{R}_0$ is locally finitely satisfiable.
- [Hor11, §3, Proposition 3.2]
- [Hor12, §1]
-/
theorem locallyFinitelySatisfiable : (𝗥₀ : ArithmeticTheory).LocallyFinitelySatisfiable := by
  apply Theory.LocallyFinitelySatisfiable.of_eventually fun N ↦ Fin (N + 1)
  rintro σ ⟨⟩
  case equal h =>
    exact .of_forall fun N ↦ Theory.models (Fin (N + 1)) (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) h
  case Ω₁ n m =>
    apply Filter.Eventually.of_forall
    intro N
    simp [models_iff, Fin.ext_iff, Fin.val_add, val_numeral, Nat.add_mod]
  case Ω₂ n m =>
    apply Filter.Eventually.of_forall
    intro N
    simp [models_iff, Fin.ext_iff, Fin.val_mul, val_numeral, Nat.mul_mod]
  case Ω₃ n =>
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    suffices ∀ x : Fin (N + 1), ↑x < n ↔ ∃ i < n, ↑x = i % (N + 1) by
      simpa [models_iff, Fin.ext_iff, Fin.lt_def, val_numeral,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hN)]
    intro x
    constructor
    · intro hx
      use x
      simp [hx, Nat.mod_eq_of_lt x.isLt]
    · rintro ⟨i, hi, hx⟩
      rw [hx, Nat.mod_eq_of_lt (by omega)]
      exact hi

/--
$\mathsf{R}_0$ does not interpret $\mathsf{Q}$.
- [Hor11, §3, Proposition 3.2]
- [Hor12, §1]
-/
theorem notInterprets_Q : 𝗥₀ ⋫ 𝗤 :=
  DirectInterpretation.notInterprets_of_not_hasFiniteModel locallyFinitelySatisfiable
    RobinsonQ.finiteAxiomatizable RobinsonQ.not_hasFiniteModel

open Visser ORingStructure Encodable DirectTranslation

variable {L : Language} [L.Eq] [L.Encodable] {A : 𝚺ᴬ₀.Semisentence 2} {T : Theory L}

/-- The translation that describes the structures coded by the certificates. -/
def certificateTranslation (h : ∀ j : ℕ, ∃ c : ℕ, IsCertificate A (eqCode L) c j) :
    DirectTranslation 𝗥₀ L where
  domain := ⟨inDomainDef (hasStageDef A (eqCode L)) (memStageDef A (eqCode L))
    (isStageDef A (eqCode L))⟩
  rel {n} R := ⟨describedRel (hasStageDef A (eqCode L)) (memStageDef A (eqCode L))
    (isStageDef A (eqCode L)) n (encode R)⟩
  func {n} f := ⟨describedFunc (hasStageDef A (eqCode L)) (memStageDef A (eqCode L))
    (isStageDef A (eqCode L)) n (encode f)⟩
  domain_nonempty := by
    apply complete.{0}
    intro V _ _
    have := isApproximable_holds (V := V) h
    apply (models_domainNonempty_iff _).mpr
    use 0
    simpa only [Semiformula.Operator.val, Semiformula.eval_substs] using
      (Defined.eval_iff _).mpr ⟨this.zero, this.domain_zero⟩
  func_defined {n} f := by
    apply complete.{0}
    intro V _ _
    have := isApproximable_holds (V := V) h
    apply (models_funcDefined_iff _ _).mpr
    intro e he
    have he (i) := (Defined.eval_iff _).mp (he i)
    have env := this.env he
    obtain ⟨a, ha, hda, hfa⟩ := this.func_total (f := encode f) env.1 env.2
    simp only [Semiformula.Operator.val, Defined.eval_iff]
    use a
    constructor
    · exact ⟨⟨ha, hda⟩, hfa⟩
    · rintro b ⟨hb, hfb⟩
      exact this.func_unique (this.pair _ _ (this.num _) (this.num _)) env.1 hb.1 ha hfb hfa
  preserve_eq := by
    apply complete.{0}
    intro V _ _
    have := isApproximable_holds (V := V) h
    apply (models_preserveEq_iff _ _).mpr
    intro x y hx hy
    have hx := (Defined.eval_iff _).mp hx
    have hy := (Defined.eval_iff _).mp hy
    simpa [Semiformula.Operator.val] using this.eq_iff hx.1 hy.1 hx.2 hy.2

variable [L.Finite] [L.Primcodable] [𝗘𝗤 L ⪯ T]

/--
A recursively enumerable locally finitely satisfiable theory is interpretable in $\mathsf{R}_0$.
- [Vis14]
-/
lemma nonempty_interpretation_of_locallyFinitelySatisfiable (hT : REPred (· ∈ T))
    (h : T.LocallyFinitelySatisfiable) : Nonempty (𝗥₀ ⊳ T) := by
  have hP : REPred fun p ↦ ∃ σ ∈ T, encode σ = p := by
    have heq : PrimrecPred fun x : ℕ × Sentence L ↦ encode x.2 = x.1 :=
      Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst
    exact REPred.projection (p := fun x : ℕ × Sentence L ↦ x.2 ∈ T ∧ encode x.2 = x.1) <|
      (hT.comp Computable.snd).and heq.computablePred.to_re
  let φ : ArithmeticSemisentence 1 := codeOfREPred fun p ↦ ∃ σ ∈ T, encode σ = p
  have hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ := by simp [φ, codeOfREPred, codeOfPartrec']
  let A : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “p w. !(hφ.prenex.sigmaInv.val) w p” (by simp)
  have hA (p : ℕ) : (∃ σ ∈ T, encode σ = p) ↔ ∃ w, ℕ ⊧/![p, w] A.val := by
    have := (codeOfREPred_spec hP (x := p)).symm.trans <|
      ((Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) hφ).choose_spec ℕ ![p]
        Empty.elim).trans <| hφ.prenex.models_sigmaInv _
    simpa [A, Matrix.comp_vecCons'] using this
  have hcert (j : ℕ) : ∃ c : ℕ, IsCertificate A (eqCode L) c j := by
    obtain ⟨F, hF, hfin, hEQ⟩ :=
      Theory.exists_finite_subset_weakerThan (Theory.Eq.finite (L := L)) (inferInstance : 𝗘𝗤 L ⪯ T)
    let G : Theory L := F ∪ {σ | σ ∈ T ∧ encode σ ≤ j}
    have hG : G.Finite := by
      apply hfin.union <| Set.Finite.of_finite_image ((Set.finite_Iic j).subset _)
        encode_injective.injOn
      rintro _ ⟨σ, ⟨-, h⟩, rfl⟩
      exact h
    have : 𝗘𝗤 L ⪯ G := hEQ.trans <| Entailment.WeakerThan.ofSubset Set.subset_union_left
    obtain ⟨V, _, _, _, _, hV⟩ := (h G (Set.union_subset hF fun _ h ↦ h.1) hG).exists_eq
    apply exists_isCertificate (W := V)
    intro p hp w _ hw
    obtain ⟨σ, hσ, rfl⟩ := (hA p).mpr ⟨w, hw⟩
    use σ
    exact ⟨rfl, models_theory_iff.mp hV σ <| .inr ⟨hσ, hp⟩⟩
  have sound (σ : Sentence L) (hσ : σ ∈ T) : 𝗥₀ ⊢ (certificateTranslation hcert).translate σ := by
    apply complete.{0}
    intro V _ _
    have h := isApproximable_holds (V := V) hcert
    have hW : IsDescribedBy L (IsSmall (HasStage A (eqCode L)) (MemStage A (eqCode L)))
        (fun k ↦ Holds (HasStage A (eqCode L)) (MemStage A (eqCode L)) (IsStage A (eqCode L))
          (numeral k)) (Model.val : (certificateTranslation hcert).Model V → V) := {
      mem a := (inDomain_defined.iff _).mp a.dom
      exists_eq x hx hdx := ⟨⟨x, (inDomain_defined.iff _).mpr ⟨hx, hdx⟩⟩, rfl⟩
      rel _ v := describedRel_defined.iff (Model.val ∘ v)
      func f v := (describedFunc_defined.iff _).mp <| Model.eval_func f v }
    obtain ⟨w, hw⟩ := (hA _).mp ⟨σ, hσ, rfl⟩
    exact Model.translate_iff.mpr <| hW.evalb h ![] σ <| h.sat_axiom hw
  exact ⟨⟨certificateTranslation hcert, sound⟩⟩

/--
A recursively enumerable theory of a finite language is interpretable in $\mathsf{R}_0$ if and only
if it is locally finitely satisfiable.
- [Hor11, §3, Theorem 3.3]
- [Hor12, §4]
- [Vis14]
-/
theorem nonempty_interpretation_iff_locallyFinitelySatisfiable (hT : REPred (· ∈ T)) :
    Nonempty (𝗥₀ ⊳ T) ↔ T.LocallyFinitelySatisfiable :=
  ⟨fun ⟨π⟩ ↦ π.locallyFinitelySatisfiable locallyFinitelySatisfiable,
    nonempty_interpretation_of_locallyFinitelySatisfiable hT⟩

end R0

end FFL.FirstOrder.Arithmetic
