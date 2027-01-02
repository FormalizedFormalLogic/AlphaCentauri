module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Completion
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.FiniteSubtheory
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.CutFree
public import AlphaCentauri.FirstOrder.Arithmetic.Collection.Strong
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import AlphaCentauri.FirstOrder.Arithmetic.Q.EndExtension
public import AlphaCentauri.FirstOrder.Incompleteness.Reflexive
public import AlphaCentauri.FirstOrder.Incompleteness.StandardProvability

/-!
# Interpretability in extensions of `𝗣𝗔`

An r.e. theory is interpretable in an extension of `𝗣𝗔` if and only if its finite subtheories are.
For extensions of `𝗣𝗔`, interpretability is `𝚷ᴬ₁`-conservativity.

- [Lin97]
- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

namespace Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable] (S : Theory L) [S.Presentation 𝚺 1]

section negatedAxiomsUpTo

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma exists_negatedAxiomsUpTo (x : V) : ∃ s : V, ∀ y, y ∈ s ↔
    ∃ p ≤ x, L.IsSentence p ∧ (∃ w ≤ x, S.IsAxiomWitness w p) ∧ y = neg L p := by
  obtain ⟨c, hcx, hc⟩ := finset_comprehension₁ (Γ := 𝚺)
    (P := fun p ↦ L.IsSentence p ∧ ∃ w ≤ x, S.IsAxiomWitness w p) (by definability) (x + 1)
  obtain ⟨s, hs, -⟩ := sigma₁_replacement (f := neg L) (by definability) c
  use s
  intro y
  rw [hs]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h₁ : p < x + 1 := lt_exp_iff.mp hcx p hp
    obtain ⟨h₂, h₃⟩ := (hc p h₁).mp hp
    exact ⟨p, le_iff_lt_succ.mpr h₁, h₂, h₃, rfl⟩
  · rintro ⟨p, hpx, hp, hw, rfl⟩
    exact ⟨p, (hc p (le_iff_lt_succ.mp hpx)).mpr ⟨hp, hw⟩, rfl⟩

/-- The negations of the axioms of `S` up to `x` that have a witness up to `x`. -/
noncomputable def negatedAxiomsUpTo (x : V) : V := (exists_negatedAxiomsUpTo S x).choose

/-- The formula defining `negatedAxiomsUpTo S`. -/
noncomputable def negatedAxiomsUpToDef : ArithmeticSemisentence 2 :=
  “s x. ∀ y, y ∈ s ↔
    ∃ p <⁺ x, !(isSentence L).sigma p ∧ (∃ w <⁺ x, !S.isAxiomWitness w p) ∧ !(negGraph L) y p”

variable {S} {x y : V}

lemma mem_negatedAxiomsUpTo_iff : y ∈ negatedAxiomsUpTo S x ↔
    ∃ p ≤ x, L.IsSentence p ∧ (∃ w ≤ x, S.IsAxiomWitness w p) ∧ y = neg L p :=
  (exists_negatedAxiomsUpTo S x).choose_spec y

instance negatedAxiomsUpTo_defined :
    ℒₒᵣ-function₁[V] (negatedAxiomsUpTo S) via negatedAxiomsUpToDef S := .mk fun v ↦ by
  simp [negatedAxiomsUpToDef, mem_ext_iff, mem_negatedAxiomsUpTo_iff]

lemma isSentence_of_mem_negatedAxiomsUpTo (h : y ∈ negatedAxiomsUpTo S x) : L.IsSentence y := by
  obtain ⟨p, -, hp, -, rfl⟩ := mem_negatedAxiomsUpTo_iff.mp h
  simpa using hp

lemma isFormulaSet_negatedAxiomsUpTo : IsFormulaSet L (negatedAxiomsUpTo S x) :=
  fun _ h ↦ (isSentence_of_mem_negatedAxiomsUpTo h).isSemiformula

lemma negatedAxiomsUpTo_subset (h : x ≤ y) : negatedAxiomsUpTo S x ⊆ negatedAxiomsUpTo S y := by
  intro z hz
  obtain ⟨p, hp, hps, ⟨w, hw, hwp⟩, rfl⟩ := mem_negatedAxiomsUpTo_iff.mp hz
  exact mem_negatedAxiomsUpTo_iff.mpr ⟨p, hp.trans h, hps, ⟨w, hw.trans h, hwp⟩, rfl⟩

/-- The negation of every axiom of `S` is in `negatedAxiomsUpTo S x` if `x` is nonstandard. -/
lemma neg_quote_mem_negatedAxiomsUpTo (hx : ∀ n : ℕ, (n : V) ≤ x) {σ : Sentence L} (hσ : σ ∈ S) :
    neg L (⌜σ⌝ : V) ∈ negatedAxiomsUpTo S x := by
  apply mem_negatedAxiomsUpTo_iff.mpr
  exact ⟨⌜σ⌝, by simpa using hx ⌜σ⌝, by simp, ⟨_, hx _, Theory.isAxiomWitness_axiomWitness hσ⟩, rfl⟩

/-- If the finite subtheories of `S` are consistent in `V`, the axioms of `S` up to a standard
number are consistent in `V`. -/
lemma not_derivable_negatedAxiomsUpTo_natCast
    (h : ∀ W ⊆ S, ∀ hW : W.Finite,
      let _ := Theory.Presentation.ofFinite W hW
      W.Consistent V) (n : ℕ) :
    ¬Derivable (∅ : Theory L) (negatedAxiomsUpTo S (n : V)) := by
  intro hd
  have hW : {σ ∈ S | (⌜σ⌝ : ℕ) ≤ n}.Finite := by
    apply Set.Finite.of_injOn (f := fun σ ↦ (⌜σ⌝ : ℕ)) (t := Set.Iic n) _ _ (Set.finite_Iic _)
    · exact fun σ hσ ↦ hσ.right
    · intro σ _ σ' _ h
      simpa using h
  have h₁ := h _ (Set.sep_subset _ _) hW
  let _ := Theory.Presentation.ofFinite _ hW
  apply h₁
  apply hd.of_empty.toProvable_of_forall_neg (by simp)
  intro y hy
  obtain ⟨p, hp, hps, ⟨w, hw, hwp⟩, rfl⟩ := mem_negatedAxiomsUpTo_iff.mp hy
  obtain ⟨p, rfl⟩ := eq_nat_of_le_nat hp
  obtain ⟨w, rfl⟩ := eq_nat_of_le_nat hw
  obtain ⟨σ, hσ, rfl⟩ := Theory.exists_mem_quote_eq_of_isAxiomWitness_natCast hps hwp
  rw [Sentence.coe_quote_eq_quote]
  exact Or.inr ⟨_, rfl, internalize_provability <| by_axm <|
    And.intro hσ (by exact_mod_cast hp)⟩

end negatedAxiomsUpTo

section PA

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {S}

/-- If `S` is inconsistent in `V`, already its axioms up to some `x` are. -/
lemma exists_derivable_negatedAxiomsUpTo (h : ¬S.Consistent V) :
    ∃ x : V, Derivable (∅ : Theory L) (negatedAxiomsUpTo S x) := by
  obtain ⟨d, hd, hd'⟩ := not_not.mp h
  obtain ⟨b, hb⟩ := strong_collection (n := 0) (R := fun p w : V ↦ S.IsAxiomWitness w p)
    (by definability) (d + 1)
  use d + b
  have h₁ : Derivable (∅ : Theory L) (fstIdx d ∪ negatedAxiomsUpTo S (d + b)) := by
    apply Derivation.derivable_union_of_replacement isFormulaSet_negatedAxiomsUpTo
      (setShift_eq_self fun x hx ↦ (isSentence_of_mem_negatedAxiomsUpTo hx).shift_eq) _ hd'
    intro p hp hps hpS
    obtain ⟨w, hw, hwp⟩ := hb p (le_iff_lt_succ.mp hp) (Theory.mem_axiomClass_iff.mp hpS)
    use p, mem_negatedAxiomsUpTo_iff.mpr
      ⟨p, hp.trans (by simp), hps, ⟨w, hw.le.trans (by simp), hwp⟩, rfl⟩
    exact Derivable.em (by simp [hps.isSemiformula]) p (by simp) (by simp)
  apply Derivable.cut (^⊥ : V)
  · apply h₁.ofSetEq
    simp [hd, Sentence.quote_def, Semiformula.quote_def]
  · exact Derivable.verum (by simp [isFormulaSet_negatedAxiomsUpTo]) (by simp)

variable (S) in
/-- The formula defining the Henkin set of the axioms of `S` up to `x`, for the greatest `x` up to
which they are consistent. -/
noncomputable def greatestConsistentHenkinSetDef : ArithmeticSemisentence 1 :=
  “z. ∃ x s, !(negatedAxiomsUpToDef S) s x ∧ ¬!(derivable (∅ : Theory L)) s ∧
    (∀ y t, !(negatedAxiomsUpToDef S) t y → ¬!(derivable (∅ : Theory L)) t → y ≤ x) ∧
    !(henkinSetDef (∅ : Theory L)).sigma.val s z”

/-- If the finite subtheories of `S` are consistent in `V` and `S` is not,
`greatestConsistentHenkinSetDef S` defines a completion that contains `S`. -/
lemma exists_completion_of_not_consistent
    (h : ∀ W ⊆ S, ∀ hW : W.Finite,
      let _ := Theory.Presentation.ofFinite W hW
      W.Consistent V) (hS : ¬S.Consistent V) :
    ∃ C : Completion (∅ : Theory L) V,
      (∀ z, V ⊧/![z] (greatestConsistentHenkinSetDef S) ↔ z ∈ C) ∧
        ∀ σ ∈ S, (⌜σ⌝ : Formula V L).val ∈ C := by
  have h₁ := not_derivable_negatedAxiomsUpTo_natCast h
  obtain ⟨b, hb⟩ := exists_derivable_negatedAxiomsUpTo hS
  obtain ⟨x, hx, hx'⟩ := Peano.greatest_number
    (P := fun x : V ↦ ¬Derivable (∅ : Theory L) (negatedAxiomsUpTo S x))
    (Defined.to_definable (φ := “x. ∃ s, !(negatedAxiomsUpToDef S) s x ∧
      ¬!(derivable (∅ : Theory L)) s”) <| .mk fun v ↦ by simp) ⟨_, h₁ 0⟩ (b := b) <| by
      intro y hy
      by_contra! hby
      exact hy <| hb.wk isFormulaSet_negatedAxiomsUpTo (negatedAxiomsUpTo_subset hby.le)
  use .ofHenkinSet isFormulaSet_negatedAxiomsUpTo hx
  constructor
  · intro z
    rw [Completion.mem_ofHenkinSet]
    suffices (∃ y, ¬Derivable (∅ : Theory L) (negatedAxiomsUpTo S y) ∧
        (∀ y', ¬Derivable (∅ : Theory L) (negatedAxiomsUpTo S y') → y' ≤ y) ∧
        HenkinSet ∅ (negatedAxiomsUpTo S y) z) ↔ HenkinSet ∅ (negatedAxiomsUpTo S x) z by
      simpa [greatestConsistentHenkinSetDef] using this
    constructor
    · rintro ⟨y, hy, hy', hz⟩
      rwa [(hy' x hx).antisymm (hx' y hy)]
    · exact fun hz ↦ ⟨x, hx, hx', hz⟩
  · intro σ hσ
    have h₂ := HenkinSet.neg_of_mem isFormulaSet_negatedAxiomsUpTo hx <|
      neg_quote_mem_negatedAxiomsUpTo (fun n ↦ hx' n (h₁ n)) hσ
    rwa [IsUFormula.neg_neg (by simp)] at h₂

end PA

end Bootstrapping

open Bootstrapping

variable {T : ArithmeticTheory} [𝗣𝗔 ⪯ T] {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]
  {S : Theory L} [S.Presentation 𝚺 1] [𝗘𝗤 L ⪯ S]

/-- An extension of `𝗣𝗔` interprets an r.e. theory if it proves the consistency of its finite
subtheories.
- [Lin97]
- [HP98] -/
theorem interpretable_of_forall_provable_consistent
    (h : ∀ W ⊆ S, ∀ hW : W.Finite,
      let _ := Theory.Presentation.ofFinite W hW
      T ⊢ W.consistent.val) : T ⊳ S := by
  have h₁ (φ : ArithmeticSentence) : T ⪯ insert φ T :=
    WeakerThan.ofSubset (Set.subset_insert _ _)
  have h₂ (φ : ArithmeticSentence) : 𝗣𝗔 ⪯ insert φ T :=
    (inferInstance : 𝗣𝗔 ⪯ T).trans (h₁ φ)
  have : T ∪ S.Con ⪯ insert S.consistent.val T :=
    WeakerThan.ofSubset (by rintro σ (hσ | rfl) <;> simp [*])
  let π : insert S.consistent.val T ⊳! S := (henkinInterpretation S T).ofWeakerThanLeft
  let π' : insert (∼S.consistent.val) T ⊳! S := by
    apply Completion.interpretation.{0} (U := ∅) (η := greatestConsistentHenkinSetDef S)
    intro V _ _ hV
    have hT : V↓[ℒₒᵣ] ⊧* T := Semantics.ModelsSet.of_subset hV (Set.subset_insert _ _)
    apply exists_completion_of_not_consistent
    · intro W hWS hW _
      exact (consistent.defined W).mp <| models_of_provable hT (h W hWS hW)
    · have h₃ : V↓[ℒₒᵣ] ⊧ ∼S.consistent.val :=
        hV.models_set (Set.mem_insert _ _)
      simpa [models_iff] using h₃
  exact ⟨π.orCases S.consistent.val π'⟩

/-- An extension `T` of `𝗣𝗔` interprets an r.e. theory `S` if and only if it interprets every finite
subtheory of `S`, if and only if it proves the consistency of every finite subtheory of `S`.
- [Lin97]
- [HP98] -/
theorem interpretable_tfae :
    [T ⊳ S,
      ∀ W ⊆ S, W.Finite → T ⊳ W,
      ∀ W ⊆ S, ∀ hW : W.Finite,
        let _ := Theory.Presentation.ofFinite W hW
        T ⊢ W.consistent.val].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨π⟩ W hWS -
    have : W ⪯ S := WeakerThan.ofSubset hWS
    exact ⟨π.ofWeakerThanRight⟩
  tfae_have 2 → 3 := fun h W hWS hW ↦ provable_consistent_of_interpretable hW (h W hWS hW)
  tfae_have 3 → 1 := interpretable_of_forall_provable_consistent
  tfae_finish

/-- The Orey–Hájek characterization of interpretability. -/
alias orey_hajek := interpretable_tfae

/-- An extension of `𝗣𝗔` proves every `𝚷ᴬ₁` sentence that it interprets together with `𝗤`.
- [Lin97] -/
theorem provable_of_interpretable {π : ArithmeticSentence}
    (hπ : ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π) (h : T ⊳ insert π 𝗤) : T ⊢ π := by
  obtain ⟨τ⟩ := h
  have hf : (insert π 𝗣𝗔⁻ : ArithmeticTheory).Finite := PeanoMinus.finite.insert π
  let _ := Theory.Presentation.ofFinite _ hf
  have : 𝗣𝗔⁻ ⪯ insert π 𝗣𝗔⁻ := WeakerThan.ofSubset (Set.subset_insert _ _)
  have : 𝗜𝚺₁ ⪯ T := (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans inferInstance
  have h₁ : 𝗜𝚺₁ ⊢ (insert π 𝗣𝗔⁻ : ArithmeticTheory).consistent.val 🡒 π :=
    provable_consistent_imp_of_provable hπ.hierarchy <| by_axm <| Set.mem_insert _ _
  exact WeakerThan.pbl h₁ ⨀ provable_consistent_of_interpretable hf
    ⟨(PeanoMinus.interpretationInQOfPi1 hπ.hierarchy).comp τ⟩

/-- An extension `B` of `𝗣𝗔` interprets an r.e. extension `A` of `𝗣𝗔` if and only if every `𝚷ᴬ₁`
sentence provable in `A` is provable in `B`.
- [Lin97]
- [HP98] -/
theorem interpretable_iff_conservative_pi1 {A B : ArithmeticTheory} [A.Presentation 𝚺 1]
    [𝗣𝗔 ⪯ A] [𝗣𝗔 ⪯ B] : B ⊳ A ↔ A ⪯[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] B := by
  constructor
  · rintro ⟨τ⟩ π hπ h
    have : 𝗤 ⪯ 𝗣𝗔 := (inferInstance : 𝗤 ⪯ 𝗣𝗔⁻).trans inferInstance
    have : insert π 𝗤 ⪯ A := WeakerThan.ofAxm! <| by
      rintro σ (rfl | hσ)
      · exact h
      · exact (this.trans ‹𝗣𝗔 ⪯ A›).pbl (by_axm hσ)
    exact provable_of_interpretable hπ ⟨τ.ofWeakerThanRight⟩
  · intro h
    apply interpretable_of_forall_provable_consistent
    intro W hW hf _
    obtain ⟨π, hπ, e⟩ := exists_prenexHierarchy_of_hierarchy 𝗣𝗔 W.consistent.pi_prop
    have hA : A ⊢ W.consistent.val 🡘 π := WeakerThan.pbl (𝓢 := 𝗣𝗔) e
    have hB : B ⊢ W.consistent.val 🡘 π := WeakerThan.pbl (𝓢 := 𝗣𝗔) e
    exact C_of_E_mpr hB ⨀ h π hπ (C_of_E_mp hA ⨀ reflexive_of_Peano_le W hW hf)

end FFL.FirstOrder.Arithmetic

/-!
## Interpretability from consistency for derivations of bounded complexity

An extension of `𝗣𝗔` interprets an r.e. theory if it proves, for every number `n`, that the theory
is not refuted by a derivation in which every formula has complexity at most `n`.
-/

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.Entailment

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable] {S W : Theory L} [S.Presentation 𝚺 1]

/-- For a finite set `W` of axioms of `S` there is a number `n` such that `𝗜𝚺₁` proves: if `S` is
not refuted by a derivation in which every formula has complexity at most `n`, then `W` is
consistent. -/
theorem exists_provable_consistent_of_not_boundedProvable (hWS : W ⊆ S) (hW : W.Finite) :
    let _ := Theory.Presentation.ofFinite W hW
    ∃ n : ℕ, 𝗜𝚺₁ ⊢ ∼((boundedProvable S).val ⇜ ![↑n, ⌜(⊥ : Sentence L)⌝]) 🡒 W.consistent.val := by
  intro _
  obtain ⟨n, hn⟩ := (hW.image Semiformula.complexity).bddAbove
  use n
  apply complete 𝗜𝚺₁ _
  intro (V : Type) _ _
  suffices ¬BoundedProvable S (n : V) ⌜(⊥ : Sentence L)⌝ → W.Consistent V by
    simpa [models_iff, Semiformula.eval_substs, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton] using this
  apply mt
  intro h
  apply h.boundedProvable (by simp)
  intro p hp hσ
  obtain ⟨σ, hσW, rfl⟩ := (mem_axiomClass_ofFinite_iff hW p).mp hp
  apply BoundedProvable.of_mem_axiomClass hσ (Theory.quote_mem_axiomClass <| hWS hσW)
  simpa using hn <| Set.mem_image_of_mem _ hσW

/-- An extension of `𝗣𝗔` interprets an r.e. theory `S` if it proves, for every number `n`, that `S`
is not refuted by a derivation in which every formula has complexity at most `n`. -/
theorem interpretable_of_forall_provable_not_boundedProvable {T : ArithmeticTheory} [𝗣𝗔 ⪯ T]
    [L.Eq] [𝗘𝗤 L ⪯ S]
    (h : ∀ n : ℕ, T ⊢ ∼((boundedProvable S).val ⇜ ![↑n, ⌜(⊥ : Sentence L)⌝])) : T ⊳ S := by
  apply interpretable_of_forall_provable_consistent
  intro W hWS hW _
  obtain ⟨n, hn⟩ := exists_provable_consistent_of_not_boundedProvable hWS hW
  have : 𝗜𝚺₁ ⪯ T := (inferInstance : 𝗜𝚺₁ ⪯ 𝗣𝗔).trans inferInstance
  exact WeakerThan.pbl hn ⨀ h n

end FFL.FirstOrder.Arithmetic
