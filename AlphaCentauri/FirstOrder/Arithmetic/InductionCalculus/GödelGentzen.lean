module

public import AlphaCentauri.FirstOrder.LK.Induction.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.LJ.Derivable

@[expose] public section
/-!
# Negative translation of the sequent calculus with an induction rule

The Gödel–Gentzen translation maps derivations of `LKI[C]` to derivations of `𝐋𝐉𝐈[T, D]`, and
`𝗣𝗔` proves `σ` if and only if `𝗛𝗔` proves `σᴺ`.
-/

namespace FFL.FirstOrder.Arithmetic

open Rewriting LawfulSyntacticRewriting LJ.Derivation

instance {n : ℕ} : RewriteClosed (n := n) fun _ ↦ True := ⟨fun _ _ _ ↦ trivial⟩

namespace InductionCalculus.Derivation

variable {𝓢 : InductionCalculus} {Γ : LK.Sequent ℒₒᵣ}
  {φ : ArithmeticProposition}

/-- Discharges a translated negated formula from a contradiction. -/
def deductNeg (d : (∼(Γ + ⦃φ⦄))ᴺ ⊢ᴵ[𝓢]! some ⊥) : (∼Γ)ᴺ ⊢ᴵ[𝓢]! some (∼(∼φ)ᴺ) :=
  positiveImply (d.cast (by simp) rfl)

/-- Proves the translation of a formula whose translated negation is contradictory. -/
def deduct (d : (∼(Γ + ⦃φ⦄))ᴺ ⊢ᴵ[𝓢]! some ⊥) : (∼Γ)ᴺ ⊢ᴵ[𝓢]! some φᴺ :=
  d.deductNeg.cutOne (ofLJ (negDoubleNegation' φ).1)

end InductionCalculus.Derivation

namespace LKI

open InductionCalculus InductionCalculus.Derivation

/-- The Gödel–Gentzen translation of an `LKI[C]`-derivable sequent is refutable in `𝓢`, provided
the induction class of `𝓢` contains the translations of the formulas of `C` and `𝓢` proves the
translations of the axioms of `𝗣𝗔⁻`. -/
@[grind .]
theorem derivable_doubleNegation {C : ArithmeticSemiformula ℕ 1 → Prop}
    {𝓢 : InductionCalculus} (hC : ∀ φ, C φ → 𝓢.inductionClass φᴺ) (hT : ∀ σ ∈ 𝗣𝗔⁻, 𝓢 ⊢ σᴺ)
    {Γ : LK.Sequent ℒₒᵣ} (h : ⊢ᴸᴷᴵ[C] Γ) :
    (∼Γ)ᴺ ⊢ᴵ[𝓢] some ⊥ := by
  obtain ⟨d⟩ := h
  induction d with
  | axm h =>
    rename_i σ
    obtain ⟨e⟩ := hT σ h
    have e : 0 ⊢ᴵ[𝓢]! some (σ : ArithmeticProposition)ᴺ :=
      e.cast rfl (by simp [Semiformula.emb_doubleNegation])
    have n := (ofLJ (𝓢 := 𝓢) (negDoubleNegation (σ : ArithmeticProposition)).2).cutOne
      (e.negativeNeg.cast (by simp) rfl)
    exact ⟨n.weakeningRight.cast (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | ind φ hφ t _ ih =>
    rename_i Γ _
    obtain ⟨ih⟩ := ih
    obtain ⟨base⟩ : Nonempty ((∼Γ)ᴺ + ⦃(φ/[‘0’])ᴺ⦄ ⊢ᴸᴶ¹ some (φ/[‘0’])ᴺ) :=
      (eta _).nonempty_of_subset fun _ h ↦ Multiset.mem_add.mpr (.inr h)
    have hshift : (∼Γ⁺)ᴺ = ((∼Γ)ᴺ)⁺ := by
      rw [← Rewriting.shifts_neg, LK.Sequent.shift_doubleNegation]
    have step : ((∼Γ)ᴺ)⁺ + ⦃free φᴺ⦄ ⊢ᴵ[𝓢]! some ((shift φᴺ)/[‘&0 + 1’]) :=
      (deduct (Γ := Γ⁺ + ⦃∼(free φ)⦄) (φ := (shift φ)/[‘&0 + 1’])
        (ih.cast (by simp [add_assoc]) rfl)).cast
        (by simp [hshift, Semiformula.rew_doubleNegation])
        (by simp [← Semiformula.rew_doubleNegation])
    have concl : (∼Γ)ᴺ + ⦃(φ/[‘0’])ᴺ⦄ ⊢ᴵ[𝓢]! some (φ/[t])ᴺ :=
      (ind φᴺ (hC φ hφ) t ((ofLJ base).cast rfl (by simp [← Semiformula.rew_doubleNegation])) <|
        (step.weakening (φ := shift (φ/[‘0’])ᴺ)).cast
          (by simp [Rewriting.shifts, add_right_comm]) rfl).cast rfl
        (by simp [← Semiformula.rew_doubleNegation])
    have n := (ofLJ (𝓢 := 𝓢) (negDoubleNegation (φ/[t])).2).cut concl.negativeNeg
    exact ⟨n.weakeningRight.cast
      (by simp [LK.Sequent.doubleNegation]; abel) rfl⟩
  | identity R v =>
    exact ⟨((ofLJ (eta (∼(.rel R v) : Propositionᵢ ℒₒᵣ))).negativeNeg.cast
      (by simp [LK.Sequent.doubleNegation]) rfl).weakeningRight⟩
  | verum =>
    exact ⟨(ofLJ (eta (⊥ : Propositionᵢ ℒₒᵣ))).cast (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | and _ _ ihφ ihψ =>
    obtain ⟨dφ⟩ := ihφ
    obtain ⟨dψ⟩ := ihψ
    exact ⟨((positiveAnd dφ.deductNeg dψ.deductNeg).negativeNeg.cast
      (by simp [LK.Sequent.doubleNegation]) rfl).weakeningRight⟩
  | or _ ih =>
    rename_i Γ φ ψ _
    obtain ⟨d⟩ := ih
    exact ⟨(negativeAnd (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ) (ψ := (∼ψ)ᴺ) (d.cast (by simp) rfl)).cast
      (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | all _ ih =>
    rename_i Γ φ _
    obtain ⟨d⟩ := ih
    have hshift : (∼Γ⁺)ᴺ = ((∼Γ)ᴺ)⁺ := by
      rw [← Rewriting.shifts_neg, LK.Sequent.shift_doubleNegation]
    have dFree : ((∼Γ)ᴺ)⁺ ⊢ᴵ[𝓢]! some (∼free ((∼φ)ᴺ) : Propositionᵢ ℒₒᵣ) :=
      d.deductNeg.cast (by simp [hshift]) (by simp [Semiformula.rew_doubleNegation])
    have dAll := positiveForall (Γ := (∼Γ)ᴺ) (φ := ∼(∼φ)ᴺ)
      (dFree.cast rfl (by simp [Semiformula.rew_doubleNegation]))
    exact ⟨(dAll.negativeNeg.cast (by simp [LK.Sequent.doubleNegation]) rfl).weakeningRight⟩
  | exs _ ih =>
    rename_i Γ φ t _
    obtain ⟨d⟩ := ih
    exact ⟨(negativeForall (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ) (t := t)
      (d.cast (by simp [Semiformula.rew_doubleNegation]) rfl)).cast
      (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | cut _ _ ih ihn =>
    rename_i Γ Δ φ _ _
    obtain ⟨d⟩ := ih
    obtain ⟨dn⟩ := ihn
    exact ⟨(d.deduct.cut (Δ := (∼Δ)ᴺ) (dn.cast (by simp) rfl)).cast
      (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | contraction _ ih =>
    rename_i Γ φ _
    obtain ⟨d⟩ := ih
    exact ⟨(contraction (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ)
      (d.cast (by simp [LK.Sequent.doubleNegation]) rfl)).cast
      (by simp [LK.Sequent.doubleNegation]) rfl⟩
  | weakening _ ih =>
    rename_i Γ φ _
    obtain ⟨d⟩ := ih
    exact ⟨(d.weakening (φ := (∼φ)ᴺ)).cast (by simp [LK.Sequent.doubleNegation]) rfl⟩

end LKI

namespace HeytingArithmetic

/-- The classical reading of a theorem of Heyting arithmetic is true in every model of `𝗣𝗔`. -/
@[grind →]
lemma models_toClassical_of_provable {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) {M : Type} [Nonempty M]
    [Tarski.Structure ℒₒᵣ M] (hM : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) :
    M↓[ℒₒᵣ] ⊧ σᶜ := by
  obtain ⟨d⟩ := provable_iff.mp h
  have hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    models_theory_iff.mpr fun τ hτ ↦ models_theory_iff.mp hM τ (Or.inl hτ)
  have := d.sound (PeanoMinus.models_iff_toClassical.mp hPA)
    (fun _ _ ↦ models_theory_iff.mp hM _ (Or.inr ⟨_, trivial, rfl⟩))
    (fun _ ↦ Classical.arbitrary M) (by simp)
  simpa [models_iff, Matrix.empty_eq] using this

end HeytingArithmetic

namespace Peano

variable {σ : ArithmeticSentence}

/-- `𝗣𝗔` proves `σ` if and only if Heyting arithmetic proves `σᴺ`. -/
@[grind =]
theorem provable_iff_doubleNegation_heytingArithmetic : 𝗣𝗔 ⊢ σ ↔ 𝗛𝗔 ⊢ σᴺ := by
  rw [HeytingArithmetic.provable_iff]
  constructor
  · intro h
    obtain ⟨d⟩ := LKI.derivable_doubleNegation (𝓢 := 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]) (fun _ _ ↦ trivial)
      (fun _ h ↦ InductionCalculus.provable_of_provable
        (PeanoMinus.provable_iff_doubleNegation.mp (Entailment.by_axm h)))
      (LKI.derivable_of_provable_induction (C := fun _ ↦ True) h)
    have d : (∼((0 : LK.Sequent ℒₒᵣ) + ⦃(σ : ArithmeticProposition)⦄))ᴺ
        ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]]! some ⊥ := d.cast (by simp) rfl
    exact ⟨d.deduct.cast (by simp [LK.Sequent.doubleNegation])
      (by simp [Semiformula.emb_doubleNegation])⟩
  · intro h
    apply Theory.Proof.small_complete
    apply consequence_iff.mpr
    intro M _ _ hM
    have :=
      HeytingArithmetic.models_toClassical_of_provable (HeytingArithmetic.provable_iff.mpr h) hM
    simpa [models_iff] using this

/-- `𝗣𝗔` is consistent if and only if Heyting arithmetic is. -/
@[grind =]
theorem unprovable_falsum_iff_heytingArithmetic : 𝗣𝗔 ⊬ ⊥ ↔ 𝗛𝗔 ⊬ ⊥ :=
  (provable_iff_doubleNegation_heytingArithmetic (σ := ⊥)).not

end Peano

end FFL.FirstOrder.Arithmetic
