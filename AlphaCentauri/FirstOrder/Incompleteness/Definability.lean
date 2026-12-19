module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Incompleteness
public import AlphaCentauri.FirstOrder.Arithmetic.EA.IteratedExponentialBound
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! # Presentations of arithmetic theories -/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.Arithmetic.EA

namespace FFL.FirstOrder.Theory.ElementaryPresented

open Arithmetic _root_.FFL.Entailment

variable (T : ArithmeticTheory) [dT : T.Δ₁]

/-- In every model of `𝗘𝗔`, the elementary presentation of `T` defines the same set as the
`𝚫ᴬ₁` presentation of `T`. -/
class Coherent [T.ElementaryPresented] : Prop where
  iff : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V),
    V ⊧/![x] (EA.expDelta1 (ax T)).val ↔ V ⊧/![x] T.Δ₁ch.val

lemma exists_coherent (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], T.Δ₁ch.ProperOn V) :
    ∃ e : T.ElementaryPresented, @Coherent T _ e := by
  obtain ⟨θ, m, hθ⟩ := exists_strictSigma1_matrix_of_properOn T.Δ₁ch h
  let φ : ℬ[<, ℒₑₓₚ].Semisentence 1 :=
    ⟨“x. ∃ w < !!(EA.expIterate m #0), !(Semiformula.lMap Language.Hom.oRingExp θ.val) w x”,
      by simp [EA.closure_lMap_oRingExp θ.bounded]⟩
  have hφ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V) :
      V ⊧/![x] φ.val ↔ V ⊧/![x] T.Δ₁ch.val := by
    rw [(hθ V ![x]).2 x _ (Fin.forall_fin_one.mpr (Or.inl rfl))
      (EA.iteratedExponential_iterate _ m)]
    simp [φ]
  let e : T.ElementaryPresented := ⟨φ, fun ψ ↦ (hφ ℕ _).trans (Theory.Δ₁.mem_iff ψ)⟩
  exact ⟨e, @Coherent.mk T dT e fun V _ _ x ↦ (EA.eval_expDelta1 _ _).trans (hφ V x)⟩

variable [∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔], EA.LocallyDelta0Axioms T V]

/-- A theory whose `𝚫ᴬ₁` presentation has locally `𝚺ᴬ₀` axioms in every model of `𝗘𝗔` is elementary
presented. -/
noncomputable abbrev ofΔ₁ : T.ElementaryPresented :=
  (exists_coherent T fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms T V).properOn).choose

lemma coherent_ofΔ₁ : @Coherent T _ (ofΔ₁ T) :=
  (exists_coherent T fun V _ _ ↦ (inferInstance : EA.LocallyDelta0Axioms T V).properOn).choose_spec

variable {T} [T.ElementaryPresented] [Coherent T]

/-- In every model of `𝗘𝗔`, internal provability in `T` is the same for its elementary presentation
and for its `𝚫ᴬ₁` presentation. -/
lemma Coherent.provable_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] (x : V) :
    @EA.Bootstrapping.Provable V _ _ ℒₒᵣ _ _ T (toΔ₁ T) _ x ↔ EA.Bootstrapping.Provable T x := by
  constructor
  · rintro ⟨d, hd, hD⟩
    exact ⟨d, hd, @EA.Bootstrapping.Derivation.of_ss V _ _ ℒₒᵣ _ _ d T T (toΔ₁ T) dT _ _
      (fun y hy ↦ (Coherent.iff (T := T) V y).mp hy) hD⟩
  · rintro ⟨d, hd, hD⟩
    exact ⟨d, hd, @EA.Bootstrapping.Derivation.of_ss V _ _ ℒₒᵣ _ _ d T T dT (toΔ₁ T) _ _
      (fun y hy ↦ (Coherent.iff (T := T) V y).mpr hy) hD⟩

/-- A theory containing `𝗘𝗔` proves the consistency of `T` for its elementary presentation if it
proves the consistency of `T` for its `𝚫ᴬ₁` presentation. -/
lemma Coherent.provable_consistent {S : ArithmeticTheory} [𝗘𝗔 ⪯ S] (h : S ⊢ T.consistent.val) :
    S ⊢ (@Theory.consistent ℒₒᵣ _ _ T (toΔ₁ T)).val := by
  have : 𝗘𝗤 ℒₒᵣ ⪯ S := WeakerThan.trans (𝓣 := 𝗘𝗔) inferInstance inferInstance
  apply Arithmetic.complete.{0} S
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗘𝗔 := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* S)
  have hV := models_of_provable (M := V) inferInstance h
  simp only [models_iff, Theory.consistent, Bounding.HierarchySymbol.Semiformula.val_mkPi,
    Bootstrapping.provabilityPred, LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.neg_eq, Semiformula.eval_substs] at hV ⊢
  have e : (Semiterm.val (L := ℒₒᵣ) ![] Empty.elim ∘
      ![(⌜(⊥ : ArithmeticSentence)⌝ : ArithmeticSemiterm Empty 0)]) =
      ![((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V)] := by
    funext i
    simp [Arithmetic.gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat,
      numeral_eq_natCast, -Sentence.coe_quote]
  rw [e] at hV ⊢
  intro hE
  apply hV
  have := (Coherent.provable_iff (T := T) ((⌜(⊥ : ArithmeticSentence)⌝ : ℕ) : V)).mp
    (by simpa using hE)
  simpa using this

end FFL.FirstOrder.Theory.ElementaryPresented

namespace FFL.FirstOrder.Arithmetic

open Theory.ElementaryPresented

noncomputable instance PeanoMinus.elementaryPresented :
    (𝗣𝗔⁻ : ArithmeticTheory).ElementaryPresented :=
  ofΔ₁ _

instance PeanoMinus.coherent : Coherent 𝗣𝗔⁻ := coherent_ofΔ₁ _

/-- - [AB05, §3.2] -/
noncomputable instance ElementaryArithmetic.elementaryPresented : 𝗘𝗔.ElementaryPresented := ofΔ₁ _

instance ElementaryArithmetic.coherent : Coherent 𝗘𝗔 := coherent_ofΔ₁ _

noncomputable instance ISigma.elementaryPresented (n : ℕ) : (𝗜𝚺 n).ElementaryPresented := ofΔ₁ _

instance ISigma.coherent (n : ℕ) : Coherent (𝗜𝚺 n) := coherent_ofΔ₁ _

/-- - [AB05, §3.2] -/
noncomputable instance Peano.elementaryPresented : 𝗣𝗔.ElementaryPresented := ofΔ₁ _

instance Peano.coherent : Coherent 𝗣𝗔 := coherent_ofΔ₁ _

open Bootstrapping

instance : Theory.Δ₁.Sentential (𝗣𝗔⁻ : ArithmeticTheory) where
  isSentence {V _ _ p} h := by
    have H : ∀ l : List ArithmeticSentence,
        @Theory.Δ₁.Sentential _ _ _ {φ | φ ∈ l} (Theory.Δ₁.ofList l) := by
      intro l
      induction l with
      | nil =>
        apply @Theory.Δ₁.Sentential.mk _ _ _ _ (Theory.Δ₁.ofList [])
        intro V _ _ p h
        change V ⊧/![p] (⊥ : 𝚺ᴬ₁.Semisentence 1).val at h
        simp at h
      | cons φ l ih =>
        apply @Theory.Δ₁.Sentential.mk _ _ _ _ (Theory.Δ₁.ofList (φ :: l))
        intro V _ _ p h
        let := Theory.Δ₁.singleton φ
        let := Theory.Δ₁.ofList l
        rcases (Theory.Δ₁Class.mem_union (T := {φ}) (U := {φ | φ ∈ l})).mp h with h' | h'
        · exact Theory.Δ₁.Sentential.isSentence (T := {φ}) h'
        · exact ih.isSentence h'
    exact (H PeanoMinus.finite.toFinset.toList).isSentence
      (T := {φ | φ ∈ PeanoMinus.finite.toFinset.toList}) h

instance : Theory.Δ₁.Sentential (𝗣𝗔 : ArithmeticTheory) where
  isSentence {V _ _ p} h := by
    rcases Peano.mem_Δ₁Class_iff.mp h with h | ⟨m, -, b, -, rfl, hU, hsh, hbv, -⟩
    · exact Theory.Δ₁.Sentential.isSentence h
    · have hb : Language.IsSemisentence ℒₒᵣ m b :=
        .of_shift_eq (hbv ▸ hU.isSemiformula) hsh
      exact Language.IsSemisentence.qqAlls (by simpa using hb)

end FFL.FirstOrder.Arithmetic
