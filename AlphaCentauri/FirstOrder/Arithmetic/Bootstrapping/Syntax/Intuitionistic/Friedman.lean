module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Closure
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Friedman

/-!
# Friedman's translation on codes

The function `friedmanTranslationᵢ L a` maps the code of an intuitionistic formula inside a model of
`𝗜𝚺₁` to the code of its Friedman translation by the formula with code `a`. It commutes with shift,
substitution, `free` and universal closure.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FriedmanTranslationᵢ

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y a k R v. ∃ r, !qqRelDef r k R v ∧ !qqOrDef y r a”
  falsum := .mkSigma “y a. y = a”
  and := .mkSigma “y a p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y a p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y a p₁ p₂ y₁ y₂. !qqImpDef y y₁ y₂”
  all := .mkSigma “y a p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y a p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

noncomputable def construction : UformulaRec1ᵢ.Construction V blueprint where
  rel a := fun k R v ↦ (^rel k R v) ^⋎ a
  falsum a := a
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp _ := fun _ _ y₁ y₂ ↦ y₁ ^🡒 y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FriedmanTranslationᵢ

open FriedmanTranslationᵢ

variable (L)

/-- The Friedman translation by `a` on codes. The translating formula is not shifted under the
quantifiers, so this is the translation only if `a` is the code of a formula without bound
variables. -/
noncomputable def friedmanTranslationᵢ (a p : V) : V :=
  FriedmanTranslationᵢ.construction.result L a p

noncomputable def friedmanTranslationᵢGraph : 𝚺ᴬ₁.Semisentence 3 :=
  FriedmanTranslationᵢ.blueprint.result L

variable {L}

instance friedmanTranslationᵢ.defined :
    𝚺ᴬ₁-Function₂[V] friedmanTranslationᵢ L via friedmanTranslationᵢGraph L :=
  FriedmanTranslationᵢ.construction.result_defined

instance friedmanTranslationᵢ.definable : 𝚺ᴬ₁-Function₂[V] friedmanTranslationᵢ L :=
  friedmanTranslationᵢ.defined.to_definable

instance friedmanTranslationᵢ.definable' (Γ m) :
    Γᴬ_[m + 1]-Function₂[V] friedmanTranslationᵢ L :=
  friedmanTranslationᵢ.definable.of_sigmaOne

section

variable {a k n m p q v w R t : V}

@[simp, grind =]
lemma friedmanTranslationᵢ_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    friedmanTranslationᵢ L a (^rel k R v) = (^rel k R v) ^⋎ a := by
  simp [friedmanTranslationᵢ, hR, hv, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_falsum : friedmanTranslationᵢ L a ^⊥ = a := by
  simp [friedmanTranslationᵢ, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    friedmanTranslationᵢ L a (p ^⋏ q) =
      friedmanTranslationᵢ L a p ^⋏ friedmanTranslationᵢ L a q := by
  simp [friedmanTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    friedmanTranslationᵢ L a (p ^⋎ q) =
      friedmanTranslationᵢ L a p ^⋎ friedmanTranslationᵢ L a q := by
  simp [friedmanTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    friedmanTranslationᵢ L a (p ^🡒 q) =
      friedmanTranslationᵢ L a p ^🡒 friedmanTranslationᵢ L a q := by
  simp [friedmanTranslationᵢ, hp, hq, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_all (hp : IsUFormulaᵢ L p) :
    friedmanTranslationᵢ L a (^∀ p) = ^∀ (friedmanTranslationᵢ L a p) := by
  simp [friedmanTranslationᵢ, hp, construction]

@[simp, grind =]
lemma friedmanTranslationᵢ_exs (hp : IsUFormulaᵢ L p) :
    friedmanTranslationᵢ L a (^∃ p) = ^∃ (friedmanTranslationᵢ L a p) := by
  simp [friedmanTranslationᵢ, hp, construction]

@[simp, grind .]
lemma IsUFormulaᵢ.friedmanTranslation (hp : IsUFormulaᵢ L p) (ha : IsUFormulaᵢ L a) :
    IsUFormulaᵢ L (friedmanTranslationᵢ L a p) := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

@[simp, grind .]
lemma IsSemiformulaᵢ.friedmanTranslation (hp : IsSemiformulaᵢ L n p) (ha : IsFormulaᵢ L a) :
    IsSemiformulaᵢ L n (friedmanTranslationᵢ L a p) := by
  have ha' (n : V) : IsSemiformulaᵢ L n a := ⟨ha.isUFormulaᵢ, le_trans ha.bv_le zero_le⟩
  induction hp using IsSemiformulaᵢ.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv => simp [hR, hv, hv.isUTerm, ha']
  | falsum n => simp [ha']
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp, ihq]
  | all n p hp ih | exs n p hp ih => simp [hp.isUFormulaᵢ, ih]

@[simp, grind =]
lemma bvᵢ_friedmanTranslationᵢ (ha : IsFormulaᵢ L a) (hp : IsUFormulaᵢ L p) :
    bvᵢ L (friedmanTranslationᵢ L a p) = bvᵢ L p := by
  have h₁ : bvᵢ L a = 0 := by simpa using ha.bv_le
  have ha' := ha.isUFormulaᵢ
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

@[grind =]
lemma shiftᵢ_friedmanTranslationᵢ (ha : IsUFormulaᵢ L a) (hp : IsUFormulaᵢ L p) :
    shiftᵢ L (friedmanTranslationᵢ L a p) = friedmanTranslationᵢ L (shiftᵢ L a) (shiftᵢ L p) := by
  induction hp using IsUFormulaᵢ.ISigma1.sigma1_succ_induction with
  | definable => definability
  | _ => simp_all

lemma substᵢ_friedmanTranslationᵢ (ha : IsFormulaᵢ L a) (hp : IsSemiformulaᵢ L n p) :
    IsSemitermVec L n m w →
    substᵢ L w (friedmanTranslationᵢ L a p) = friedmanTranslationᵢ L a (substᵢ L w p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing m w with
  | definable => definability
  | rel n k R v hR hv =>
    intro hw
    have hv' := hw.termSubstVec hv
    simp [hR, hv.isUTerm, hv'.isUTerm, ha.isUFormulaᵢ, substᵢ_eq_self₀ ha hw]
  | falsum n =>
    intro hw
    simp [substᵢ_eq_self₀ ha hw]
  | and n p q hp hq ihp ihq | or n p q hp hq ihp ihq | imp n p q hp hq ihp ihq =>
    intro hw
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ, (hq.subst hw).isUFormulaᵢ,
      ha.isUFormulaᵢ, ihp hw, ihq hw]
  | all n p hp ih | exs n p hp ih =>
    intro hw
    simp [hp.isUFormulaᵢ, (hp.subst hw.qVec).isUFormulaᵢ, ha.isUFormulaᵢ, ih hw.qVec]

lemma substs1ᵢ_friedmanTranslationᵢ (ha : IsFormulaᵢ L a) (ht : IsSemiterm L n t)
    (hp : IsSemiformulaᵢ L 1 p) :
    substs1ᵢ L t (friedmanTranslationᵢ L a p) = friedmanTranslationᵢ L a (substs1ᵢ L t p) :=
  substᵢ_friedmanTranslationᵢ ha hp (m := n) (by simp [ht])

@[grind =]
lemma freeᵢ_friedmanTranslationᵢ (ha : IsFormulaᵢ L a) (hp : IsSemiformulaᵢ L 1 p) :
    freeᵢ L (friedmanTranslationᵢ L a p) = friedmanTranslationᵢ L (shiftᵢ L a) (freeᵢ L p) := by
  rw [freeᵢ, shiftᵢ_friedmanTranslationᵢ ha.isUFormulaᵢ hp.isUFormulaᵢ,
    substs1ᵢ_friedmanTranslationᵢ (n := 0) ha.shift (by simp) hp.shift, freeᵢ]

@[grind =]
lemma friedmanTranslationᵢ_qqAlls (hp : IsUFormulaᵢ L p) (k : V) :
    friedmanTranslationᵢ L a (qqAlls p k) = qqAlls (friedmanTranslationᵢ L a p) k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ k ih => simp [hp, ih]

@[grind .]
lemma IsSentenceᵢ.friedmanTranslation (hp : IsSentenceᵢ L p) (ha : IsSentenceᵢ L a) :
    IsSentenceᵢ L (friedmanTranslationᵢ L a p) := by
  have h := hp.isFormulaᵢ.friedmanTranslation ha.isFormulaᵢ
  use h
  apply (shiftᵢ_eq_self_iff h.isUFormulaᵢ).mp
  rw [shiftᵢ_friedmanTranslationᵢ ha.isFormulaᵢ.isUFormulaᵢ hp.isFormulaᵢ.isUFormulaᵢ, ha.shift_eq,
    hp.shift_eq]

end

/-! ### Sets of formulas -/

section setFriedmanTranslationᵢ

instance friedmanTranslationᵢ.definable₁ (a : V) : 𝚺ᴬ₁-Function₁ (friedmanTranslationᵢ L a) := by
  definability

variable (L) in
/-- The image of a coded set of formulas under `friedmanTranslationᵢ L a`. -/
noncomputable def setFriedmanTranslationᵢ (a s : V) : V := hfsImage (friedmanTranslationᵢ L a) s

variable {a p s t : V}

@[simp, grind =]
lemma mem_setFriedmanTranslationᵢ_iff :
    p ∈ setFriedmanTranslationᵢ L a s ↔ ∃ q ∈ s, p = friedmanTranslationᵢ L a q :=
  mem_hfsImage_iff

instance setFriedmanTranslationᵢ.definable : 𝚺ᴬ₁-Function₂[V] setFriedmanTranslationᵢ L := by
  have h : 𝚺ᴬ₁-Relation₃[V] fun t a s ↦ (∀ y ∈ t, ∃ x ∈ s, y = friedmanTranslationᵢ L a x) ∧
      ∀ x ∈ s, friedmanTranslationᵢ L a x ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

@[grind ←]
lemma friedmanTranslationᵢ_mem_setFriedmanTranslationᵢ (h : p ∈ s) :
    friedmanTranslationᵢ L a p ∈ setFriedmanTranslationᵢ L a s :=
  app_mem_hfsImage h

@[grind ←]
lemma setFriedmanTranslationᵢ_subset_of_subset (h : s ⊆ t) :
    setFriedmanTranslationᵢ L a s ⊆ setFriedmanTranslationᵢ L a t :=
  hfsImage_subset_of_subset h

@[simp, grind =]
lemma setFriedmanTranslationᵢ_insert :
    setFriedmanTranslationᵢ L a (insert p s) =
      insert (friedmanTranslationᵢ L a p) (setFriedmanTranslationᵢ L a s) :=
  mem_hfsImage_insert

@[simp, grind .]
lemma IsFormulaSetᵢ.friedmanTranslation (hs : IsFormulaSetᵢ L s) (ha : IsFormulaᵢ L a) :
    IsFormulaSetᵢ L (setFriedmanTranslationᵢ L a s) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setFriedmanTranslationᵢ_iff.mp hx
  exact (hs q hq).friedmanTranslation ha

@[grind =]
lemma setShiftᵢ_setFriedmanTranslationᵢ (ha : IsFormulaᵢ L a) (hs : IsFormulaSetᵢ L s) :
    setShiftᵢ L (setFriedmanTranslationᵢ L a s) =
      setFriedmanTranslationᵢ L (shiftᵢ L a) (setShiftᵢ L s) := mem_ext fun x ↦ by
  have e (q : V) (hq : q ∈ s) : shiftᵢ L (friedmanTranslationᵢ L a q) =
      friedmanTranslationᵢ L (shiftᵢ L a) (shiftᵢ L q) :=
    shiftᵢ_friedmanTranslationᵢ ha.isUFormulaᵢ (hs q hq).isUFormulaᵢ
  simp only [mem_setShiftᵢ_iff, mem_setFriedmanTranslationᵢ_iff]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, e q hq⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (e q hq).symm⟩

end setFriedmanTranslationᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Semiformulaᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

private lemma quote_friedmanTranslation_castLE (A : Propositionᵢ L) {n : ℕ}
    (φ : Semipropositionᵢ L n) :
    (⌜φ^[Rew.castLE n.zero_le ▹ A]⌝ : V) = friedmanTranslationᵢ L ⌜A⌝ ⌜φ⌝ := by
  have e (n : ℕ) : Rew.bShift ▹ (Rew.castLE n.zero_le ▹ A : Semipropositionᵢ L n) =
      Rew.castLE (n + 1).zero_le ▹ A := by
    rw [← TransitiveRewriting.comp_app]
    congr 2
    ext x
    · exact x.elim0
    · simp [Rew.comp_app]
  induction φ using Semiformulaᵢ.rec' with
  | hRel R v => simp [quote_rel]
  | _ => simp [*]

@[grind =]
lemma Semiformulaᵢ.quote_friedmanTranslation (A φ : Propositionᵢ L) :
    (⌜φ^[A]⌝ : V) = friedmanTranslationᵢ L ⌜A⌝ ⌜φ⌝ := by
  simpa using quote_friedmanTranslation_castLE A φ

@[grind =]
lemma Sentenceᵢ.quote_friedmanTranslation (A σ : Sentenceᵢ L) :
    (⌜σ^[A]⌝ : V) = friedmanTranslationᵢ L ⌜A⌝ ⌜σ⌝ := by
  rw [Sentenceᵢ.quote_def, Rewriting.emb, rew_friedmanTranslation,
    Semiformulaᵢ.quote_friedmanTranslation, Sentenceᵢ.quote_def, Sentenceᵢ.quote_def]

section

open Bootstrapping.Arithmetic

private lemma qVec_matrixToVec {k : ℕ} {m : V} {t : Fin k → V} (ht : ∀ i, IsSemiterm ℒₒᵣ m (t i)) :
    qVec ℒₒᵣ (matrixToVec t) = matrixToVec (^#0 :> fun i ↦ termBShift ℒₒᵣ (t i)) := by
  have h {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsUTerm ℒₒᵣ (t i)) :
      termBShiftVec ℒₒᵣ (k : V) (matrixToVec t) = matrixToVec fun i ↦ termBShift ℒₒᵣ (t i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := termBShiftVec_cons (ht 0) (isUTermVec_matrixToVec fun i ↦ ht i.succ)
      simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def, ih fun i ↦ ht i.succ] using h
  rw [qVec, (IsSemitermVec.matrixToVec ht).lh, h fun i ↦ (ht i).isUTerm]
  rfl

private lemma substᵢ_matrixToVec_quote_friedmanTranslation {k : ℕ} (A : Semisentenceᵢ ℒₒᵣ k)
    (v : Fin k → V) {n : ℕ} (φ : Semisentenceᵢ ℒₒᵣ n) {m : V} {t : Fin n → V}
    (ht : ∀ i, IsSemiterm ℒₒᵣ m (t i)) (f : Fin k → Fin n) (hf : ∀ i, t (f i) = numeral (v i)) :
    substᵢ ℒₒᵣ (matrixToVec t) ⌜φ^[A ⇜ fun i ↦ #(f i)]⌝ =
      friedmanTranslationᵢ ℒₒᵣ (substNumeralsᵢ ⌜A⌝ v) (substᵢ ℒₒᵣ (matrixToVec t) ⌜φ⌝) := by
  have hA {n : ℕ} {m : V} {t : Fin n → V} (ht : ∀ i, IsSemiterm ℒₒᵣ m (t i)) (f : Fin k → Fin n)
      (hf : ∀ i, t (f i) = numeral (v i)) :
      substᵢ ℒₒᵣ (matrixToVec t) ⌜A ⇜ fun i ↦ #(f i)⌝ = substNumeralsᵢ ⌜A⌝ v := by
    rw [substᵢ_matrixToVec_quote_rename A f ht, substNumeralsᵢ]
    simp [hf]
  have hS {n : ℕ} {m : V} {t : Fin n → V} (ht : ∀ i, IsSemiterm ℒₒᵣ m (t i))
      (φ : Semisentenceᵢ ℒₒᵣ n) : IsUFormulaᵢ ℒₒᵣ (substᵢ ℒₒᵣ (matrixToVec t) ⌜φ⌝) :=
    ((Sentenceᵢ.quote_isSemiformulaᵢ φ).subst (.matrixToVec ht)).isUFormulaᵢ
  have hB {n : ℕ} (f : Fin k → Fin n) : Rew.bShift ▹ (A ⇜ fun i ↦ (#(f i) : ClosedSemiterm ℒₒᵣ n)) =
      A ⇜ fun i ↦ #((f i).succ) := by
    simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
    exact congrArg (· ▹ A) <| Rew.ext _ _ (by simp [Rew.comp_app]) fun x ↦ x.elim
  have hq {n : ℕ} {m : V} {t : Fin n → V} (ht : ∀ i, IsSemiterm ℒₒᵣ m (t i)) (i) :
      IsSemiterm ℒₒᵣ (m + 1) ((^#0 :> fun i ↦ termBShift ℒₒᵣ (t i) : Fin (n + 1) → V) i) := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [(ht i).termBShift]
  induction φ using Semiformulaᵢ.rec' generalizing m with
  | @hRel n l R w =>
    have h₁ : IsSemiformulaᵢ ℒₒᵣ (n : V) ⌜(.rel R w : Semisentenceᵢ ℒₒᵣ n)⌝ :=
      Sentenceᵢ.quote_isSemiformulaᵢ _
    rw [friedmanTranslation_rel, Sentenceᵢ.quote_or, substᵢ_or h₁.isUFormulaᵢ (by simp), hA ht f hf]
    rw [Sentenceᵢ.quote_rel] at h₁ ⊢
    obtain ⟨hR, hw⟩ := IsSemiformulaᵢ.rel.mp h₁
    rw [substᵢ_rel hR hw.isUTerm, friedmanTranslationᵢ_rel hR
      ((IsSemitermVec.matrixToVec ht).termSubstVec hw).isUTerm]
  | hFalsum => simp [hA ht f hf]
  | hAnd φ ψ ihφ ihψ => simp [ihφ ht f hf, ihψ ht f hf, hS ht]
  | hOr φ ψ ihφ ihψ => simp [ihφ ht f hf, ihψ ht f hf, hS ht]
  | hImp φ ψ ihφ ihψ => simp [ihφ ht f hf, ihψ ht f hf, hS ht]
  | hAll φ ih | hExs φ ih =>
    have h := ih (hq ht) (fun i ↦ (f i).succ) fun i ↦ by simp [hf]
    have h' := hS (hq ht) φ
    rw [← qVec_matrixToVec ht] at h h'
    simp [hB, h, h']

@[grind =]
lemma Sentenceᵢ.substNumeralsᵢ_quote_friedmanTranslation {k : ℕ} (A φ : Semisentenceᵢ ℒₒᵣ k)
    (v : Fin k → V) : substNumeralsᵢ ⌜φ^[A]⌝ v =
      friedmanTranslationᵢ ℒₒᵣ (substNumeralsᵢ ⌜A⌝ v) (substNumeralsᵢ ⌜φ⌝ v) := by
  simpa [substNumeralsᵢ, Rewriting.subst] using
    substᵢ_matrixToVec_quote_friedmanTranslation A v φ (t := fun i ↦ numeral (v i)) (m := 0)
      (by simp) id fun _ ↦ rfl

end

end FFL.FirstOrder
