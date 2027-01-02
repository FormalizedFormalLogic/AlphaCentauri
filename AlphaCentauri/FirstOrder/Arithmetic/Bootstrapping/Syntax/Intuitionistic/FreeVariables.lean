module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables

/-!
# Free variables of coded intuitionistic formulas

The finite set of the free variables of a coded intuitionistic formula inside a model of `𝗜𝚺₁`,
coded intuitionistic sentences, and the codes of universal closures and of the formulas obtained by
exchanging free and bound variables.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FreeVariablesᵢ

variable (L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y param k R v. ∃ M, !(termFreeVariablesVecGraph L) M k v ∧ !listUnionDef y M”
  falsum := .mkSigma “y param. y = 0”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !unionDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !unionDef y y₁ y₂”
  imp := .mkSigma “y param p₁ p₂ y₁ y₂. !unionDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁”

noncomputable def construction : UformulaRec1ᵢ.Construction V (blueprint L) where
  rel {_} := fun k _ v ↦ listUnion (termFreeVariablesVec L k v)
  falsum {_} := ∅
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ∪ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ∪ y₂
  imp {_} := fun _ _ y₁ y₂ ↦ y₁ ∪ y₂
  all {_} := fun _ ys ↦ ys.[0]
  exs {_} := fun _ ys ↦ ys.[0]
  rel_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]; simp
  falsum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FreeVariablesᵢ

section freeVariablesᵢ

open FreeVariablesᵢ

variable {Γ : Polarity} {m : ℕ} {k p q v R : V}

variable (L)

noncomputable def freeVariablesᵢ (p : V) : V := (construction L).result L 0 p

noncomputable def freeVariablesᵢGraph : 𝚺ᴬ₁.Semisentence 2 :=
  (blueprint L).result L |>.rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

instance freeVariablesᵢ.defined : 𝚺ᴬ₁-Function₁[V] freeVariablesᵢ L via freeVariablesᵢGraph L :=
  .mk fun v ↦ by
    simpa [freeVariablesᵢGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! (construction L).result_defined.defined ![v 0, 0, v 1]

instance freeVariablesᵢ.definable : 𝚺ᴬ₁-Function₁[V] freeVariablesᵢ L :=
  freeVariablesᵢ.defined.to_definable

instance freeVariablesᵢ.definable' : Γᴬ_[m + 1]-Function₁[V] freeVariablesᵢ L :=
  freeVariablesᵢ.definable.of_sigmaOne

@[simp, grind =]
lemma freeVariablesᵢ_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    freeVariablesᵢ L (^rel k R v) = listUnion (termFreeVariablesVec L k v) := by
  simp [freeVariablesᵢ, hR, hv, construction]

@[simp, grind =]
lemma freeVariablesᵢ_falsum : freeVariablesᵢ L (^⊥ : V) = ∅ := by
  simp [freeVariablesᵢ, construction]

@[simp, grind =]
lemma freeVariablesᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    freeVariablesᵢ L (p ^⋏ q) = freeVariablesᵢ L p ∪ freeVariablesᵢ L q := by
  simp [freeVariablesᵢ, hp, hq, construction]

@[simp, grind =]
lemma freeVariablesᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    freeVariablesᵢ L (p ^⋎ q) = freeVariablesᵢ L p ∪ freeVariablesᵢ L q := by
  simp [freeVariablesᵢ, hp, hq, construction]

@[simp, grind =]
lemma freeVariablesᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    freeVariablesᵢ L (p ^🡒 q) = freeVariablesᵢ L p ∪ freeVariablesᵢ L q := by
  simp [freeVariablesᵢ, hp, hq, construction]

@[simp, grind =]
lemma freeVariablesᵢ_all (hp : IsUFormulaᵢ L p) :
    freeVariablesᵢ L (^∀ p) = freeVariablesᵢ L p := by
  simp [freeVariablesᵢ, hp, construction]

@[simp, grind =]
lemma freeVariablesᵢ_exs (hp : IsUFormulaᵢ L p) :
    freeVariablesᵢ L (^∃ p) = freeVariablesᵢ L p := by
  simp [freeVariablesᵢ, hp, construction]

lemma shiftᵢ_eq_self_iff (hp : IsUFormulaᵢ L p) :
    shiftᵢ L p = p ↔ freeVariablesᵢ L p = ∅ := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    rw [shiftᵢ_rel hR hv, freeVariablesᵢ_rel hR hv, qqRel_inj, termShiftVec_eq_self_iff hv]
    simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [shiftᵢ_and hp hq, freeVariablesᵢ_and hp hq, qqAnd_inj, ihp, ihq]
    simp [mem_ext_iff, forall_and]
  | or p q hp hq ihp ihq =>
    rw [shiftᵢ_or hp hq, freeVariablesᵢ_or hp hq, qqOr_inj, ihp, ihq]
    simp [mem_ext_iff, forall_and]
  | imp p q hp hq ihp ihq =>
    rw [shiftᵢ_imp hp hq, freeVariablesᵢ_imp hp hq, qqImp_inj, ihp, ihq]
    simp [mem_ext_iff, forall_and]
  | all p hp ih => rw [shiftᵢ_all hp, freeVariablesᵢ_all hp, qqAll_inj, ih]
  | exs p hp ih => rw [shiftᵢ_exs hp, freeVariablesᵢ_exs hp, qqExs_inj, ih]

end freeVariablesᵢ

variable (L)

structure IsSentenceᵢ (p : V) : Prop where
  isFormulaᵢ : IsFormulaᵢ L p
  freeVariablesᵢ_eq : freeVariablesᵢ L p = ∅

noncomputable def isSentenceᵢ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “p. !(isSemiformulaᵢ L).sigma 0 p ∧ !(freeVariablesᵢGraph L) 0 p”)
  (.mkPi “p. !(isSemiformulaᵢ L).pi 0 p ∧ ∀ y, !(freeVariablesᵢGraph L) y p → y = 0”)

variable {L}

@[grind =]
lemma isSentenceᵢ_iff {p : V} : IsSentenceᵢ L p ↔ IsFormulaᵢ L p ∧ freeVariablesᵢ L p = ∅ :=
  ⟨fun h ↦ ⟨h.isFormulaᵢ, h.freeVariablesᵢ_eq⟩, by
    rintro ⟨hp, h⟩
    exact ⟨hp, h⟩⟩

@[simp, grind =]
lemma shiftᵢ_quote {n : ℕ} (φ : Semisentenceᵢ L n) : shiftᵢ L (⌜φ⌝ : V) = ⌜φ⌝ := by
  rw [Sentenceᵢ.quote_def, ← Semiformulaᵢ.quote_shift,
    Semiformulaᵢ.shift_eq_self_iff.mpr (Semiformulaᵢ.freeVariables_emb φ)]

@[simp, grind =]
lemma freeVariablesᵢ_quote {n : ℕ} (φ : Semisentenceᵢ L n) : freeVariablesᵢ L (⌜φ⌝ : V) = ∅ :=
  (shiftᵢ_eq_self_iff (Sentenceᵢ.quote_isUFormulaᵢ φ)).mp (shiftᵢ_quote φ)

namespace IsSentenceᵢ

instance defined : 𝚫ᴬ₁-Predicate (IsSentenceᵢ (V := V) L) via isSentenceᵢ L := .mk <| by
  constructor
  · intro v
    simp [isSentenceᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      IsSemiformulaᵢ.defined.iff, freeVariablesᵢ.defined.iff, eq_comm]
  · intro v
    simp [isSentenceᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma,
      IsSemiformulaᵢ.defined.iff, freeVariablesᵢ.defined.iff, isSentenceᵢ_iff, emptyset_def,
      eq_comm]

instance definable : 𝚫ᴬ₁-Predicate (IsSentenceᵢ (V := V) L) := defined.to_definable

@[grind →]
lemma shift_eq {p : V} (h : IsSentenceᵢ L p) : shiftᵢ L p = p :=
  (shiftᵢ_eq_self_iff h.isFormulaᵢ.isUFormulaᵢ).mpr h.freeVariablesᵢ_eq

@[simp, grind .]
lemma quote (σ : Sentenceᵢ L) : IsSentenceᵢ L (⌜σ⌝ : V) where
  isFormulaᵢ := Sentenceᵢ.quote_isSemiformulaᵢ₀ σ
  freeVariablesᵢ_eq := freeVariablesᵢ_quote σ

lemma sound {p : ℕ} (h : IsSentenceᵢ L p) : ∃ σ : Sentenceᵢ L, ⌜σ⌝ = p := by
  obtain ⟨φ, rfl⟩ := IsSemiformulaᵢ.sound h.isFormulaᵢ
  have h₁ : Rewriting.shift φ = φ :=
    (Semiformulaᵢ.quote_inj_iff (V := ℕ)).mp <| by rw [Semiformulaᵢ.quote_shift, h.shift_eq]
  obtain ⟨σ, hσ⟩ :=
    Semiformulaᵢ.exists_emb_eq_of_freeVariables_eq_zero <| Semiformulaᵢ.shift_eq_self_iff.mp h₁
  exact ⟨σ, by rw [Sentenceᵢ.quote_def, hσ]⟩

end IsSentenceᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Semiformulaᵢ

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {n : ℕ}

@[simp, grind =]
lemma quote_castLE (φ : Semipropositionᵢ L n) {n' : ℕ} (h : n ≤ n') :
    (⌜Rew.castLE h ▹ φ⌝ : V) = ⌜φ⌝ := by
  induction φ using rec' generalizing n' with
  | hRel R v =>
    rw [rew_rel, quote_rel, quote_rel]
    simp only [SemitermVec.val]
    congr 2
    funext i
    exact Semiterm.quote_castLE (v i) h
  | hAll φ ih => rw [Rewriting.app_all, quote_all, Rew.q_castLE, ih, quote_all]
  | hExs φ ih => rw [Rewriting.app_exs, quote_exs, Rew.q_castLE, ih, quote_exs]
  | _ => simp [*]

@[grind =]
lemma quote_allClosure (φ : Semipropositionᵢ L n) :
    (⌜(∀¹* φ : Propositionᵢ L)⌝ : V) = qqAlls ⌜φ⌝ ↑n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (∀¹* φ : Propositionᵢ L) = ∀¹* (∀¹ φ) from rfl]
    simpa [qqAlls_all] using ih (∀¹ φ)

@[grind =]
lemma quote_subst_fvar {m : ℕ} (φ : Semipropositionᵢ L m) :
    (⌜φ ⇜ fun i : Fin m ↦ (&↑i : SyntacticTerm L)⌝ : V) = substᵢ L (fvarVec ↑m) ⌜φ⌝ := by
  rw [quote_subst, fvarVec_val_eq]
  rfl

@[grind =]
lemma bvᵢ_quote_fixitr (χ : Propositionᵢ L) {m : ℕ} (hm : χ.fvSup ≤ m) :
    bvᵢ L (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) = χ.fvSup := by
  have hfix : ∀ k, χ.fvSup ≤ k →
      (Rew.fixitr 0 k ▹ χ : Semipropositionᵢ L (0 + k)).freeVariables = 0 := by
    intro k hk
    apply Multiset.eq_zero_of_forall_notMem
    exact mem_of_mem_freeVariables_rew (s := ∅) (fun i ↦ i.elim0) fun x hx ↦ by
      simp [Rew.fixitr_fvar, (lt_fvSup_of_mem hx).trans_le hk]
  have hcode : (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) =
      ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : Semipropositionᵢ L (0 + χ.fvSup))⌝ := by
    have : (Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m)) =
        Rew.castLE (by omega : 0 + χ.fvSup ≤ 0 + m) ▹ (Rew.fixitr 0 χ.fvSup ▹ χ) := by
      rw [← TransitiveRewriting.comp_app]
      apply rew_eq_of_funEqOn (fun x ↦ x.elim0)
      intro x hx
      have h := lt_fvSup_of_mem hx
      simp [Rew.comp_app, Rew.fixitr_fvar, h, h.trans_le hm]
    rw [this, quote_castLE]
  set j := bvᵢ L (⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ : ℕ) with hj
  have hle : j ≤ χ.fvSup := by
    have := (quote_isSemiformulaᵢ (V := ℕ)
      (Rew.fixitr 0 χ.fvSup ▹ χ : Semipropositionᵢ L (0 + χ.fvSup))).bv_le
    rw [← hcode, ← hj, zero_add, natCast_nat] at this
    -- `≤` on a model of arithmetic unfolds to `= ∨ <`.
    obtain h | h := (this : j = χ.fvSup ∨ j < χ.fvSup)
    exacts [h.le, h.le]
  apply le_antisymm hle
  obtain ⟨γ, hγ⟩ : ∃ γ : Semipropositionᵢ L j,
      (⌜γ⌝ : ℕ) = ⌜(Rew.fixitr 0 m ▹ χ : Semipropositionᵢ L (0 + m))⌝ :=
    IsSemiformulaᵢ.sound ⟨quote_isUFormulaᵢ _, Or.inl rfl⟩
  have hjm : j ≤ 0 + m := by omega
  have hcast : (Rew.castLE hjm ▹ γ : Semipropositionᵢ L (0 + m)) = Rew.fixitr 0 m ▹ χ :=
    (quote_inj_iff (V := ℕ)).mp <| by rw [quote_castLE, hγ]
  have hγfree : γ.freeVariables = 0 := by
    apply shift_eq_self_iff.mp
    apply (quote_inj_iff (V := ℕ)).mp
    rw [quote_shift, hγ, ← quote_shift, shift_eq_self_iff.mpr (hfix m hm)]
  have hχ : γ ⇜ (fun i : Fin j ↦ (&↑i : SyntacticTerm L)) = χ := by
    have : (Rew.subst fun i : Fin (0 + m) ↦ (&↑i : SyntacticTerm L)).comp (Rew.castLE hjm) =
        Rew.subst fun i : Fin j ↦ (&↑i : SyntacticTerm L) := by
      ext x <;> simp [Rew.comp_app]
    conv_rhs => rw [← subst_fixitr_fvar χ hm, ← hcast]
    unfold Rewriting.subst
    rw [← TransitiveRewriting.comp_app, this]
  have h₁ : ∀ x ∈ (γ ⇜ fun i : Fin j ↦ (&↑i : SyntacticTerm L)).freeVariables, x < j :=
    mem_of_mem_freeVariables_rew (s := {x | x < j}) (fun i x hx ↦ by
      obtain rfl : x = i := by simpa using hx
      exact i.isLt) (by simp [hγfree])
  rw [hχ] at h₁
  apply Multiset.sup_le.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact h₁ x hx

@[grind =]
lemma _root_.FFL.FirstOrder.Sentenceᵢ.quote_allClosure (σ : Semisentenceᵢ L n) :
    (⌜(∀¹* σ : Sentenceᵢ L)⌝ : V) = qqAlls ⌜σ⌝ ↑n := by
  have e : (Rewriting.emb (∀¹* σ) : Propositionᵢ L) = ∀¹* (Rewriting.emb σ) := by simp
  rw [Sentenceᵢ.quote_def, e, Semiformulaᵢ.quote_allClosure, Sentenceᵢ.quote_def]

end FFL.FirstOrder.Semiformulaᵢ
