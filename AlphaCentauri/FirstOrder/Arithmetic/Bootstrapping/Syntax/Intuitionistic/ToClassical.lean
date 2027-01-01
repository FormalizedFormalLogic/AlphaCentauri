module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Closure
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.ToClassical

/-!
# The classical reading on codes

The function `toClassicalᵢ L` maps the code of an intuitionistic formula inside a model of `𝗜𝚺₁` to
the code of its classical reading. It commutes with shift, substitution, `free` and universal
closure.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace ToClassicalᵢ

variable (L)

-- With `impGraph L` in `imp`, the kernel runs out of memory on `construction`.
noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. !qqRelDef y k R v”
  falsum := .mkSigma “y param. !qqFalsumDef y”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. ∃ n, !(negGraph L) n y₁ ∧ !qqOrDef y n y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel _ := fun k R v ↦ ^rel k R v
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp _ := fun _ _ y₁ y₂ ↦ imp L y₁ y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint, imp]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end ToClassicalᵢ

open ToClassicalᵢ

variable (L)

/-- The classical reading on codes, from intuitionistic to classical formulas. -/
noncomputable def toClassicalᵢ (p : V) : V := (ToClassicalᵢ.construction L).result L 0 p

noncomputable def toClassicalᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  (ToClassicalᵢ.blueprint L).result L |>.rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

instance toClassicalᵢ.defined :
    𝚺ᴬ₁-Function₁[V] toClassicalᵢ L via toClassicalᵢGraph L := .mk fun v ↦ by
  simpa [toClassicalᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    using! (ToClassicalᵢ.construction L).result_defined.defined ![v 0, 0, v 1]

instance toClassicalᵢ.definable : 𝚺ᴬ₁-Function₁[V] toClassicalᵢ L :=
  toClassicalᵢ.defined.to_definable

instance toClassicalᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₁[V] toClassicalᵢ L :=
  toClassicalᵢ.definable.of_sigmaOne

section

variable {k m n p q t w R v : V}

@[simp, grind =]
lemma toClassicalᵢ_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    toClassicalᵢ L (^rel k R v) = ^rel k R v := by
  simp [toClassicalᵢ, hR, hv, construction]

@[simp, grind =]
lemma toClassicalᵢ_falsum : toClassicalᵢ L (^⊥ : V) = ^⊥ := by
  simp [toClassicalᵢ, construction]

@[simp, grind =]
lemma toClassicalᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    toClassicalᵢ L (p ^⋏ q) = toClassicalᵢ L p ^⋏ toClassicalᵢ L q := by
  simp [toClassicalᵢ, hp, hq, construction]

@[simp, grind =]
lemma toClassicalᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    toClassicalᵢ L (p ^⋎ q) = toClassicalᵢ L p ^⋎ toClassicalᵢ L q := by
  simp [toClassicalᵢ, hp, hq, construction]

@[simp, grind =]
lemma toClassicalᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    toClassicalᵢ L (p ^🡒 q) = imp L (toClassicalᵢ L p) (toClassicalᵢ L q) := by
  simp [toClassicalᵢ, hp, hq, construction]

@[simp, grind =]
lemma toClassicalᵢ_all (hp : IsUFormulaᵢ L p) :
    toClassicalᵢ L (^∀ p) = ^∀ (toClassicalᵢ L p) := by
  simp [toClassicalᵢ, hp, construction]

@[simp, grind =]
lemma toClassicalᵢ_exs (hp : IsUFormulaᵢ L p) :
    toClassicalᵢ L (^∃ p) = ^∃ (toClassicalᵢ L p) := by
  simp [toClassicalᵢ, hp, construction]

@[simp, grind .]
lemma IsUFormulaᵢ.toClassical (hp : IsUFormulaᵢ L p) : IsUFormula L (toClassicalᵢ L p) := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

@[simp, grind =]
lemma bv_toClassicalᵢ (hp : IsUFormulaᵢ L p) : bv L (toClassicalᵢ L p) = bvᵢ L p := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all [imp]

@[simp, grind .]
lemma IsSemiformulaᵢ.toClassical (hp : IsSemiformulaᵢ L n p) :
    IsSemiformula L n (toClassicalᵢ L p) :=
  ⟨hp.isUFormulaᵢ.toClassical, by simpa [hp.isUFormulaᵢ] using hp.bv_le⟩

@[grind =]
lemma shift_toClassicalᵢ (hp : IsUFormulaᵢ L p) :
    shift L (toClassicalᵢ L p) = toClassicalᵢ L (shiftᵢ L p) := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | imp p q hp hq ihp ihq =>
    simp [hp, hq, hp.toClassical, hq.toClassical, imp, ← ihp, ← ihq,
      shift_neg hp.toClassical.isSemiformula]
  | _ => simp_all

lemma subst_toClassicalᵢ (hp : IsSemiformulaᵢ L n p) :
    IsSemitermVec L n m w →
    subst L w (toClassicalᵢ L p) = toClassicalᵢ L (substᵢ L w p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n k R v hR hv =>
    intro hw
    have hv' := hw.termSubstVec hv
    simp [hR, hv.isUTerm, hv'.isUTerm]
  | falsum n => simp
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ, (hq.subst hw).isUFormulaᵢ,
      ihp hw, ihq hw]
  | imp n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ, (hq.subst hw).isUFormulaᵢ,
      imp, substs_neg hp.toClassical hw, ihp hw, ihq hw]
  | all n p hp ih | exs n p hp ih =>
    intro hw
    simp [hp.isUFormulaᵢ, (hp.subst hw.qVec).isUFormulaᵢ, ih hw.qVec]

lemma substs1_toClassicalᵢ (ht : IsSemiterm L n t) (hp : IsSemiformulaᵢ L 1 p) :
    substs1 L t (toClassicalᵢ L p) = toClassicalᵢ L (substs1ᵢ L t p) :=
  subst_toClassicalᵢ hp (m := n) (by simp [ht])

@[grind =]
lemma free_toClassicalᵢ (hp : IsSemiformulaᵢ L 1 p) :
    free L (toClassicalᵢ L p) = toClassicalᵢ L (freeᵢ L p) := by
  rw [free, shift_toClassicalᵢ hp.isUFormulaᵢ, substs1_toClassicalᵢ (n := 0) (by simp) hp.shift,
    freeᵢ]

@[grind =]
lemma toClassicalᵢ_qqAlls (hp : IsUFormulaᵢ L p) (k : V) :
    toClassicalᵢ L (qqAlls p k) = qqAlls (toClassicalᵢ L p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

@[grind .]
lemma IsSentenceᵢ.toClassical (hp : IsSentenceᵢ L p) : L.IsSentence (toClassicalᵢ L p) :=
  .of_shift_eq hp.isFormulaᵢ.toClassical <| by
    rw [shift_toClassicalᵢ hp.isFormulaᵢ.isUFormulaᵢ, hp.shift_eq]

end

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable] {n : ℕ}

@[grind =]
lemma Semiformulaᵢ.quote_toClassical (φ : Semipropositionᵢ L n) :
    (⌜φᶜ⌝ : V) = toClassicalᵢ L ⌜φ⌝ := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel R v => simp [quote_rel]
  | hImp φ ψ ihφ ihψ => simp [← ihφ, ← ihψ, Semiformula.quote_def]
  | _ => simp [*]

@[grind =]
lemma Sentenceᵢ.quote_toClassical (σ : Semisentenceᵢ L n) :
    (⌜σᶜ⌝ : V) = toClassicalᵢ L ⌜σ⌝ := by
  rw [Sentence.quote_def, ← Semiformulaᵢ.toClassical_emb, Semiformulaᵢ.quote_toClassical,
    Sentenceᵢ.quote_def]

end FFL.FirstOrder
