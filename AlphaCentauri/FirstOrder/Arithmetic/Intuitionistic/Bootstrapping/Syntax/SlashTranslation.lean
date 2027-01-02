module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic

/-!
# Slash translations on codes

Inside a model of `𝗜𝚺₁`, the translation of the codes of intuitionistic formulas that adds to every
implication and to every universal formula a conjunct. For the conjunct saying that the formula
holds and is provable this is the slash translation.

The translation takes two coded vectors of terms, `u` for the bound variables and `g` for the free
variables, and gives the translation at these terms, so that substitution into the translation is
substitution into `u` and `g`.

- [Vis02]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (V L) in
/-- The conjunct that a slash translation adds to an implication or a universal formula. Its value
`E u g p` is a formula about `p` at the terms `u` for the bound variables and the closed terms `g`
for the free variables. The function may have a parameter from the model. -/
structure SlashConjunctᵢ where
  param : V
  toFun : V → V → V → V → V
  graph : 𝚺ᴬ₁.Semisentence 5
  defined : 𝚺ᴬ₁-Function₄ toFun via graph
  isSemiformulaᵢ {k n u g p : V} : IsSemitermVec L k n u → IsSemitermVec L (len g) 0 g →
    IsSemiformulaᵢ L k p → IsSemiformulaᵢ L n (toFun param u g p)
  substᵢ_eq {k n m u w g p : V} : IsSemitermVec L k n u → IsSemitermVec L n m w →
    IsSemitermVec L (len g) 0 g → IsSemiformulaᵢ L k p →
    substᵢ L w (toFun param u g p) = toFun param (termSubstVec L k w u) g p
  shiftᵢ_eq {k n u g p : V} : IsSemitermVec L k n u → IsSemitermVec L (len g) 0 g →
    IsSemiformulaᵢ L k p → (∀ x ∈ freeVariablesᵢ L p, x < len g) →
    shiftᵢ L (toFun param u g p) =
      toFun param (termShiftVec L k u) (termShiftVec L (len g) g) p

namespace SlashConjunctᵢ

instance : CoeFun (SlashConjunctᵢ V L) fun _ ↦ V → V → V → V := ⟨fun E ↦ E.toFun E.param⟩

attribute [instance] defined

instance definable (E : SlashConjunctᵢ V L) : 𝚺ᴬ₁-Function₃[V] E := by
  have h : 𝚺ᴬ₁-Function₄ E.toFun := E.defined.to_definable
  definability

variable (E : SlashConjunctᵢ V L)

noncomputable def blueprint : UformulaRec1ᵢ.Blueprint where
  rel := .mkSigma “y x k R v. ∃ r, !pi₂Def r x ∧ ∃ u, !pi₁Def u r ∧ ∃ g, !pi₂Def g r ∧
    ∃ v₁, !(termFvSubstVecGraph L) v₁ k g v ∧ ∃ v₂, !(termSubstVecGraph L) v₂ k u v₁ ∧
    !qqRelDef y k R v₂”
  falsum := .mkSigma “y x. !qqFalsumDef y”
  and := .mkSigma “y x p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y x p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  imp := .mkSigma “y x p₁ p₂ y₁ y₂. ∃ c, !pi₁Def c x ∧ ∃ r, !pi₂Def r x ∧ ∃ u, !pi₁Def u r ∧
    ∃ g, !pi₂Def g r ∧ ∃ q, !qqImpDef q p₁ p₂ ∧ ∃ e, !E.graph e c u g q ∧
    ∃ i, !qqImpDef i y₁ y₂ ∧ !qqAndDef y i e”
  all := .mkSigma “y x p₁ ys. ∃ c, !pi₁Def c x ∧ ∃ r, !pi₂Def r x ∧ ∃ u, !pi₁Def u r ∧
    ∃ g, !pi₂Def g r ∧ ∃ q, !qqAllDef q p₁ ∧ ∃ e, !E.graph e c u g q ∧
    ∃ y₁, !nthDef y₁ ys 0 ∧ ∃ i, !qqAllDef i y₁ ∧ !qqAndDef y i e”
  exs := .mkSigma “y x p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”
  allChanges := .mkSigma “x' x i. ∃ c, !pi₁Def c x ∧ ∃ r, !pi₂Def r x ∧ ∃ u, !pi₁Def u r ∧
    ∃ g, !pi₂Def g r ∧ ∃ u', !(qVecGraph L) u' u ∧ !pair₃Def x' c u' g”
  exsChanges := .mkSigma “x' x i. ∃ c, !pi₁Def c x ∧ ∃ r, !pi₂Def r x ∧ ∃ u, !pi₁Def u r ∧
    ∃ g, !pi₂Def g r ∧ ∃ u', !(qVecGraph L) u' u ∧ !pair₃Def x' c u' g”

noncomputable def construction : UformulaRec1ᵢ.Construction V E.blueprint where
  rel x := fun k R v ↦ ^rel k R (termSubstVec L k (π₁ (π₂ x)) (termFvSubstVec L k (π₂ (π₂ x)) v))
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  imp x := fun p₁ p₂ y₁ y₂ ↦
    (y₁ ^🡒 y₂) ^⋏ E.toFun (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x)) (p₁ ^🡒 p₂)
  all x := fun p₁ ys ↦ (^∀ ys.[0]) ^⋏ E.toFun (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x)) (^∀ p₁)
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  allChanges x _ := ⟪π₁ x, qVec L (π₁ (π₂ x)), π₂ (π₂ x)⟫
  exsChanges x _ := ⟪π₁ x, qVec L (π₁ (π₂ x)), π₂ (π₂ x)⟫
  rel_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  imp_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]
  allChanges_defined := .mk fun v ↦ by simp [blueprint]
  exChanges_defined := .mk fun v ↦ by simp [blueprint]

end SlashConjunctᵢ

/-- The slash translation with the conjunct `E` of the formula `p`, at the terms `u` for the bound
variables and the closed terms `g` for the free variables. -/
noncomputable def slashᵢ (E : SlashConjunctᵢ V L) (u g p : V) : V :=
  E.construction.result L ⟪E.param, u, g⟫ p

section

variable {E : SlashConjunctᵢ V L}

instance slashᵢ.definable : 𝚺ᴬ₁-Function₃[V] slashᵢ E := by
  have h : 𝚺ᴬ₁-Function₂[V] E.construction.result L := E.construction.result_definable
  unfold slashᵢ
  definability

instance slashᵢ.definable' (Γ m) : Γᴬ_[m + 1]-Function₃[V] slashᵢ E :=
  slashᵢ.definable.of_sigmaOne

variable {k m n u g p q v w R : V}

@[simp, grind =]
lemma slashᵢ_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    slashᵢ E u g (^rel k R v) = ^rel k R (termSubstVec L k u (termFvSubstVec L k g v)) := by
  simp [slashᵢ, hR, hv, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_falsum : slashᵢ E u g ^⊥ = ^⊥ := by simp [slashᵢ, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_and (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    slashᵢ E u g (p ^⋏ q) = slashᵢ E u g p ^⋏ slashᵢ E u g q := by
  simp [slashᵢ, hp, hq, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_or (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    slashᵢ E u g (p ^⋎ q) = slashᵢ E u g p ^⋎ slashᵢ E u g q := by
  simp [slashᵢ, hp, hq, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_imp (hp : IsUFormulaᵢ L p) (hq : IsUFormulaᵢ L q) :
    slashᵢ E u g (p ^🡒 q) = (slashᵢ E u g p ^🡒 slashᵢ E u g q) ^⋏ E u g (p ^🡒 q) := by
  simp [slashᵢ, hp, hq, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_all (hp : IsUFormulaᵢ L p) :
    slashᵢ E u g (^∀ p) = (^∀ (slashᵢ E (qVec L u) g p)) ^⋏ E u g (^∀ p) := by
  simp [slashᵢ, hp, SlashConjunctᵢ.construction]

@[simp, grind =]
lemma slashᵢ_exs (hp : IsUFormulaᵢ L p) :
    slashᵢ E u g (^∃ p) = ^∃ (slashᵢ E (qVec L u) g p) := by
  simp [slashᵢ, hp, SlashConjunctᵢ.construction]

variable (hg : IsSemitermVec L (len g) 0 g)

include hg

lemma slashᵢ_rel_eq (hR : L.IsRel k R) (hv : IsSemitermVec L k n v) :
    slashᵢ E u g (^rel k R v) = substᵢ L u (fvSubstᵢ L g (^rel k R v)) := by
  rw [slashᵢ_rel hR hv.isUTerm, fvSubstᵢ_rel hR hv.isUTerm,
    substᵢ_rel hR ((hg.weaken zero_le).termFvSubstVec hv).isUTerm]

lemma slashᵢ_quote_rel {k n : ℕ} (r : L.Rel k) (v : Fin k → ClosedSemiterm L n) :
    slashᵢ E u g ⌜(.rel r v : Semisentenceᵢ L n)⌝ =
      substᵢ L u ⌜(.rel r v : Semisentenceᵢ L n)⌝ := by
  have h := Sentenceᵢ.quote_isSemiformulaᵢ (V := V) (.rel r v : Semisentenceᵢ L n)
  have e : fvSubstᵢ L g ⌜(.rel r v : Semisentenceᵢ L n)⌝ = ⌜(.rel r v : Semisentenceᵢ L n)⌝ :=
    fvSubstᵢ_eq_self h.isUFormulaᵢ fun x hx ↦ by
      rw [freeVariablesᵢ_quote] at hx
      simp at hx
  rw [Sentenceᵢ.quote_rel] at h e ⊢
  obtain ⟨hR, hv⟩ := IsSemiformulaᵢ.rel.mp h
  rw [slashᵢ_rel_eq hg hR hv, e]

@[simp, grind .]
lemma IsSemiformulaᵢ.slash (hp : IsSemiformulaᵢ L k p) (hu : IsSemitermVec L k n u) :
    IsSemiformulaᵢ L n (slashᵢ E u g p) := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing n u with
  | definable => definability
  | rel k l R v hR hv =>
    simp [hR, hv.isUTerm, hu.termSubstVec ((hg.weaken zero_le).termFvSubstVec hv)]
  | falsum => simp
  | and k p q hp hq ihp ihq | or k p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hu, ihq hu]
  | imp k p q hp hq ihp ihq =>
    have h : IsSemiformulaᵢ L k (p ^🡒 q) := by simp [hp, hq]
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, ihp hu, ihq hu, E.isSemiformulaᵢ hu hg h]
  | all k p hp ih =>
    simp [hp.isUFormulaᵢ, ih hu.qVec, E.isSemiformulaᵢ hu hg (IsSemiformulaᵢ.all.mpr hp)]
  | exs k p hp ih => simp [hp.isUFormulaᵢ, ih hu.qVec]

lemma substᵢ_slashᵢ (hp : IsSemiformulaᵢ L k p) (hu : IsSemitermVec L k n u)
    (hw : IsSemitermVec L n m w) :
    substᵢ L w (slashᵢ E u g p) = slashᵢ E (termSubstVec L k w u) g p := by
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing n m u w with
  | definable => definability
  | rel k l R v hR hv =>
    have hv' := (hg.weaken zero_le).termFvSubstVec hv
    rw [slashᵢ_rel hR hv.isUTerm, substᵢ_rel hR (hu.termSubstVec hv').isUTerm,
      slashᵢ_rel hR hv.isUTerm]
    congr 1
    apply nth_ext' l (by simp [(hu.termSubstVec hv').isUTerm]) (by simp [hv'.isUTerm])
    intro i hi
    rw [nth_termSubstVec (hu.termSubstVec hv').isUTerm hi, nth_termSubstVec hv'.isUTerm hi,
      nth_termSubstVec hv'.isUTerm hi, termSubst_termSubst hu (hv'.nth hi)]
  | falsum => simp
  | and k p q hp hq ihp ihq | or k p q hp hq ihp ihq =>
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.slash hg hu).isUFormulaᵢ,
      (hq.slash hg hu).isUFormulaᵢ, ihp hu hw, ihq hu hw]
  | imp k p q hp hq ihp ihq =>
    have h : IsSemiformulaᵢ L k (p ^🡒 q) := by simp [hp, hq]
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.slash hg hu).isUFormulaᵢ,
      (hq.slash hg hu).isUFormulaᵢ, ihp hu hw, ihq hu hw, (E.isSemiformulaᵢ hu hg h).isUFormulaᵢ,
      E.substᵢ_eq hu hw hg h]
  | all k p hp ih =>
    have h : IsSemiformulaᵢ L k (^∀ p) := by simp [hp]
    simp [hp.isUFormulaᵢ, (hp.slash hg hu.qVec).isUFormulaᵢ, ih hu.qVec hw.qVec,
      (E.isSemiformulaᵢ hu hg h).isUFormulaᵢ, E.substᵢ_eq hu hw hg h, termSubstVec_qVec_qVec hu hw]
  | exs k p hp ih =>
    simp [hp.isUFormulaᵢ, (hp.slash hg hu.qVec).isUFormulaᵢ, ih hu.qVec hw.qVec,
      termSubstVec_qVec_qVec hu hw]

lemma shiftᵢ_slashᵢ (hp : IsSemiformulaᵢ L k p) (hf : ∀ x ∈ freeVariablesᵢ L p, x < len g)
    (hu : IsSemitermVec L k n u) :
    shiftᵢ L (slashᵢ E u g p) =
      slashᵢ E (termShiftVec L k u) (termShiftVec L (len g) g) p := by
  revert hf
  induction hp using IsSemiformulaᵢ.pi1_structural_induction generalizing n u with
  | definable => definability
  | rel k l R v hR hv =>
    intro hf
    have hv' := (hg.weaken zero_le).termFvSubstVec hv
    have hg' := hg.termShiftVec
    have hv'' : IsSemitermVec L l k (termFvSubstVec L l (termShiftVec L (len g) g) v) :=
      IsSemitermVec.termFvSubstVec (by simpa [hg.isUTerm] using hg'.weaken zero_le) hv
    rw [slashᵢ_rel hR hv.isUTerm, shiftᵢ_rel hR (hu.termSubstVec hv').isUTerm,
      slashᵢ_rel hR hv.isUTerm]
    congr 1
    apply nth_ext' l (by simp [(hu.termSubstVec hv').isUTerm]) (by simp [hv''.isUTerm])
    intro i hi
    rw [nth_termShiftVec (hu.termSubstVec hv').isUTerm hi, nth_termSubstVec hv'.isUTerm hi,
      nth_termSubstVec hv''.isUTerm hi, termShift_termSubsts (hv'.nth hi) hu,
      nth_termFvSubstVec hv.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi,
      termShift_termFvSubst_of_lt hg (hv.nth hi) fun x hx ↦
        hf x ((mem_freeVariablesᵢ_rel_iff hR hv.isUTerm).mpr ⟨i, hi, hx⟩)]
  | falsum => simp
  | and k p q hp hq ihp ihq | or k p q hp hq ihp ihq =>
    intro hf
    have hf : (∀ x ∈ freeVariablesᵢ L p, x < len g) ∧ ∀ x ∈ freeVariablesᵢ L q, x < len g := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, or_imp, forall_and] using hf
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.slash hg hu).isUFormulaᵢ,
      (hq.slash hg hu).isUFormulaᵢ, ihp hu hf.1, ihq hu hf.2]
  | imp k p q hp hq ihp ihq =>
    intro hf
    have h : IsSemiformulaᵢ L k (p ^🡒 q) := by simp [hp, hq]
    have hf' : (∀ x ∈ freeVariablesᵢ L p, x < len g) ∧ ∀ x ∈ freeVariablesᵢ L q, x < len g := by
      simpa [hp.isUFormulaᵢ, hq.isUFormulaᵢ, or_imp, forall_and] using hf
    simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, (hp.slash hg hu).isUFormulaᵢ,
      (hq.slash hg hu).isUFormulaᵢ, ihp hu hf'.1, ihq hu hf'.2,
      (E.isSemiformulaᵢ hu hg h).isUFormulaᵢ, E.shiftᵢ_eq hu hg h hf]
  | all k p hp ih =>
    intro hf
    have h : IsSemiformulaᵢ L k (^∀ p) := by simp [hp]
    have hf' : ∀ x ∈ freeVariablesᵢ L p, x < len g := by simpa [hp.isUFormulaᵢ] using hf
    simp [hp.isUFormulaᵢ, (hp.slash hg hu.qVec).isUFormulaᵢ, ih hu.qVec hf',
      (E.isSemiformulaᵢ hu hg h).isUFormulaᵢ, E.shiftᵢ_eq hu hg h hf, termShift_qVec hu]
  | exs k p hp ih =>
    intro hf
    have hf' : ∀ x ∈ freeVariablesᵢ L p, x < len g := by simpa [hp.isUFormulaᵢ] using hf
    simp [hp.isUFormulaᵢ, (hp.slash hg hu.qVec).isUFormulaᵢ, ih hu.qVec hf', termShift_qVec hu]

lemma freeᵢ_slashᵢ_qVec (hp : IsSemiformulaᵢ L (k + 1) p)
    (hf : ∀ x ∈ freeVariablesᵢ L p, x < len g) (hu : IsSemitermVec L k 0 u) :
    freeᵢ L (slashᵢ E (qVec L u) g p) =
      slashᵢ E (^&0 ∷ termShiftVec L k u) (termShiftVec L (len g) g) p := by
  have hg' : IsSemitermVec L (len (termShiftVec L (len g) g)) 0 (termShiftVec L (len g) g) := by
    simp [hg.isUTerm]
  have hq : IsSemitermVec L (k + 1) 1 (qVec L (termShiftVec L k u)) := by
    simpa using hu.termShiftVec.qVec
  rw [freeᵢ, shiftᵢ_slashᵢ hg hp hf hu.qVec, termShift_qVec hu, substs1ᵢ,
    substᵢ_slashᵢ hg' hp hq (m := 0) (by simp), termSubstVec_singleton_qVec hu.termShiftVec]

end

/-! ### Sets of formulas -/

section setSlashᵢ

variable {E : SlashConjunctᵢ V L} {g p s t : V}

instance slashᵢ.definable₁ (u g : V) : 𝚺ᴬ₁-Function₁ (slashᵢ E u g) := by
  definability

variable (E) in
/-- The set of the translations of the formulas in `s`, at the terms `g` for the free variables. -/
noncomputable def setSlashᵢ (g s : V) : V := hfsImage (slashᵢ E 0 g) s

@[simp, grind =]
lemma mem_setSlashᵢ_iff : p ∈ setSlashᵢ E g s ↔ ∃ q ∈ s, p = slashᵢ E 0 g q := mem_hfsImage_iff

instance setSlashᵢ.definable : 𝚺ᴬ₁-Function₂[V] setSlashᵢ E := by
  have h : 𝚺ᴬ₁-Relation₃[V] fun t g s ↦ (∀ y ∈ t, ∃ x ∈ s, y = slashᵢ E 0 g x) ∧
      ∀ x ∈ s, slashᵢ E 0 g x ∈ t := by
    definability
  exact h.of_iff fun _ ↦ eq_hfsImage_iff

@[grind ←]
lemma slashᵢ_mem_setSlashᵢ (h : p ∈ s) : slashᵢ E 0 g p ∈ setSlashᵢ E g s := app_mem_hfsImage h

@[grind ←]
lemma setSlashᵢ_subset_of_subset (h : s ⊆ t) : setSlashᵢ E g s ⊆ setSlashᵢ E g t :=
  hfsImage_subset_of_subset h

@[simp, grind =]
lemma setSlashᵢ_insert :
    setSlashᵢ E g (insert p s) = insert (slashᵢ E 0 g p) (setSlashᵢ E g s) :=
  mem_hfsImage_insert

@[simp, grind .]
lemma IsFormulaSetᵢ.slash (hg : IsSemitermVec L (len g) 0 g) (hs : IsFormulaSetᵢ L s) :
    IsFormulaSetᵢ L (setSlashᵢ E g s) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_setSlashᵢ_iff.mp hx
  exact (hs q hq).slash hg (by simp)

lemma setShiftᵢ_setSlashᵢ (hg : IsSemitermVec L (len g) 0 g) (hs : IsFormulaSetᵢ L s)
    (hf : ∀ q ∈ s, ∀ x ∈ freeVariablesᵢ L q, x < len g) :
    setShiftᵢ L (setSlashᵢ E g s) = setSlashᵢ E (termShiftVec L (len g) g) s :=
  mem_ext fun x ↦ by
    have e (q : V) (hq : q ∈ s) : shiftᵢ L (slashᵢ E 0 g q) =
        slashᵢ E 0 (termShiftVec L (len g) g) q := by
      simpa using shiftᵢ_slashᵢ hg (hs q hq) (hf q hq) (u := 0) (n := 0) (by simp)
    simp only [mem_setShiftᵢ_iff, mem_setSlashᵢ_iff]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, e q hq⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨q, hq, rfl⟩, (e q hq).symm⟩

end setSlashᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
