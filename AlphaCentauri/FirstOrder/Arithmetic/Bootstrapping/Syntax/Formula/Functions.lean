module

public import AlphaCentauri.FirstOrder.Arithmetic.HFS.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Induction.Basic
public import AlphaCentauri.FirstOrder.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Syntactic functions on codes of terms, formulas and theories
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L : Language} [L.Encodable]
  [L.LORDefinable]

section Quotation

variable {n m k : ℕ}

/-- Every relation and function symbol of `L` in `V` is a standard one. -/
def _root_.FFL.FirstOrder.Language.SymbolsStandard (L : Language) [L.Encodable] [L.LORDefinable]
    (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  (∀ k r : V, L.IsRel k r → ∃ (k' : ℕ) (R : L.Rel k'), k = k' ∧ r = (⌜R⌝ : V)) ∧
  (∀ k f : V, L.IsFunc k f → ∃ (k' : ℕ) (F : L.Func k'), k = k' ∧ f = (⌜F⌝ : V))

/-- Every relation and function symbol of arithmetic in `V` is a standard one. -/
lemma _root_.FFL.FirstOrder.Language.SymbolsStandard.oRing :
    (ℒₒᵣ).SymbolsStandard V := by
  constructor
  · intro k r h
    rcases Arithmetic.isRel_iff_LOR.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · use 2, Language.Eq.eq
      simp
    · use 2, Language.LT.lt
      simp
  · intro k f h
    rcases Arithmetic.isFunc_iff_LOR.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · use 0, Language.Zero.zero
      simp
    · use 0, Language.One.one
      simp
    · use 2, Language.Add.add
      simp
    · use 2, Language.Mul.mul
      simp

@[simp]
lemma _root_.FFL.FirstOrder.Semisentence.shift_quote (σ : Semisentence L n) :
    shift L (⌜σ⌝ : V) = ⌜σ⌝ := by
  have h : Rewriting.shift (Rewriting.emb σ : Semiproposition L n) = Rewriting.emb σ := by
    simpa [Rewriting.shifts] using Rewriting.shifts_emb ({σ} : Multiset (Semisentence L n))
  rw [Sentence.quote_def, ← Semiformula.quote_shift, h]

@[simp]
lemma _root_.FFL.FirstOrder.Semisentence.formulaComplexity_quote (σ : Semisentence L n) :
    formulaComplexity L (⌜σ⌝ : V) = σ.complexity := by
  induction σ using Semiformula.rec' with
  | hrel R v => simp [Sentence.quote_def]
  | hnrel R v => simp [Sentence.quote_def]
  | hverum => simp [Sentence.quote_verum]
  | hfalsum => simp [Sentence.quote_falsum]
  | hand φ ψ ihφ ihψ => simp [ihφ, ihψ, max_def]
  | hor φ ψ ihφ ihψ => simp [ihφ, ihψ, max_def]
  | hall φ ih => simp [ih]
  | hexs φ ih => simp [ih]

lemma _root_.FFL.FirstOrder.Semisentence.quote_conj (φ : Fin k → Semisentence L n) :
    (⌜Matrix.conj φ⌝ : V) = ^⋀ matrixToVec fun i ↦ (⌜φ i⌝ : V) := by
  induction k with
  | zero => simp [Sentence.quote_verum]
  | succ k ih =>
    simpa [Matrix.conj, Matrix.vecHead, Matrix.vecTail, Function.comp_def] using
      ih (Matrix.vecTail φ)

section

variable (w : Fin 0 → ClosedSemiterm ℒₒᵣ n)

@[simp]
lemma _root_.FFL.FirstOrder.Semiterm.empty_quote_func_zero :
    (⌜(.func Language.ORing.Func.zero w : ClosedSemiterm ℒₒᵣ n)⌝ : V) = 𝟎 :=
  Arithmetic.coe_zero_eq.symm

@[simp]
lemma _root_.FFL.FirstOrder.Semiterm.empty_quote_func_one :
    (⌜(.func Language.ORing.Func.one w : ClosedSemiterm ℒₒᵣ n)⌝ : V) = 𝟏 :=
  Arithmetic.coe_one_eq.symm

end

section

variable (w : Fin 2 → ClosedSemiterm ℒₒᵣ n)

@[simp]
lemma _root_.FFL.FirstOrder.Semiterm.empty_quote_func_add :
    (⌜(.func Language.ORing.Func.add w : ClosedSemiterm ℒₒᵣ n)⌝ : V) = ⌜w 0⌝ ^+ ⌜w 1⌝ :=
  rfl

@[simp]
lemma _root_.FFL.FirstOrder.Semiterm.empty_quote_func_mul :
    (⌜(.func Language.ORing.Func.mul w : ClosedSemiterm ℒₒᵣ n)⌝ : V) = ⌜w 0⌝ ^* ⌜w 1⌝ :=
  rfl

end

@[simp]
lemma _root_.FFL.FirstOrder.Semiterm.empty_quote_numeral (k : ℕ) :
    (⌜(↑k : ClosedSemiterm ℒₒᵣ n)⌝ : V) = Bootstrapping.Arithmetic.numeral (k : V) := by
  simp [Semiterm.empty_quote_eq]

/-- The code of the formula obtained by turning the last `m` bound variables of a semisentence into
free variables is a substitution instance of the code of the semisentence. -/
lemma encode_unbindParams (σ : Semisentence L (k + m)) :
    (Encodable.encode (Rew.unbindParams L k m ▹ σ) : V) = subst L (matrixToVec fun i ↦
      ⌜(Fin.append (fun i ↦ #i) (fun j : Fin m ↦ &j) i : SyntacticSemiterm L k)⌝) ⌜σ⌝ := by
  have h : Rew.rewriteMap Fin.val ▹ (Rew.unbindParams L k m ▹ σ) =
      (Rewriting.emb σ : Semiproposition L (k + m)) ⇜
        (Fin.append (fun i ↦ #i) fun j : Fin m ↦ &j : Fin (k + m) → SyntacticSemiterm L k) := by
    unfold Rewriting.emb
    simp only [← TransitiveRewriting.comp_app]
    apply Rewriting.smul_ext'
    apply Rew.ext
    · intro i
      cases i using Fin.addCases <;> simp [Rew.comp_app, Rew.unbindParams]
    · intro x
      exact x.elim
  rw [← Semiformula.encode_rewriteMap (f := Fin.val) (fun _ ↦ rfl), ← Semiformula.quote_eq_encode,
    h, Semiformula.quote_def, Semiformula.typed_quote_substs]
  rfl

lemma quote_neg_sentence (σ : ArithmeticSemisentence n) : (⌜∼σ⌝ : V) = neg ℒₒᵣ (⌜σ⌝ : V) := by
  simp [Sentence.quote_eq, Sentence.typed_quote_def]

lemma quote_allClosure_sentence (θ : ArithmeticSemisentence m) :
    (⌜∀¹* θ⌝ : V) = qqAlls (⌜θ⌝ : V) (m : V) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (∀¹* θ : ArithmeticSentence) = ∀¹* (∀¹ θ) from rfl]
    simpa [Sentence.quote_all, qqAlls_all] using ih (∀¹ θ)

lemma quote_neg_ne_exs {θ : ArithmeticSemisentence m} (h : ∀ ψ, θ ≠ ∀¹ ψ) (p : V) :
    (⌜∼θ⌝ : V) ≠ ^∃ p := by
  induction θ using Semiformula.rec' <;> first
    | exact absurd rfl (h _)
    | simp [Sentence.quote_def, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma satisfies_ofList_ch (l : List ArithmeticSentence) (p : V) :
    V ⊧/![p] (Theory.Δ₁.ofList l).ch.val ↔ ∃ σ ∈ l, p = (⌜σ⌝ : V) := by
  induction l with
  | nil =>
    change V ⊧/![p] (⊥ : 𝚫ᴬ₁.Semisentence 1).val ↔ _
    simp
  | cons φ l ih =>
    change V ⊧/![p] (Theory.Δ₁.ch ({φ} : Theory ℒₒᵣ) ⋎ (Theory.Δ₁.ofList l).ch).val ↔ _
    simp only [Bounding.HierarchySymbol.Semiformula.val_or, LogicalConnective.HomClass.map_or,
      Theory.Δ₁.singleton_toTDef_ch_val, ih]
    simp [Sentence.quote_eq_encode, numeral_eq_natCast]

@[simp]
lemma _root_.FFL.FirstOrder.Semiformula.quote_neg (φ : Semiproposition L n) :
    (⌜∼φ⌝ : V) = neg L ⌜φ⌝ := by
  simp [Semiformula.quote_def]

@[simp]
lemma _root_.FFL.FirstOrder.Semiformula.quote_imp (φ ψ : Semiproposition L n) :
    (⌜φ 🡒 ψ⌝ : V) = imp L ⌜φ⌝ ⌜ψ⌝ := by
  simp [Semiformula.quote_def, imp]

lemma _root_.FFL.FirstOrder.Semiformula.quote_allItr (φ : Semiproposition L (n + k)) :
    (⌜∀¹^[k] φ⌝ : V) = qqAlls (⌜φ⌝ : V) (k : V) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [allItr_succ, qqAlls_all] using ih (∀¹ φ)

lemma _root_.FFL.FirstOrder.Semiformula.quote_conj (φ : Fin k → Semiproposition L n) :
    (⌜Matrix.conj φ⌝ : V) = ^⋀ matrixToVec fun i ↦ (⌜φ i⌝ : V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa [Matrix.conj, Matrix.vecHead, Matrix.vecTail, Function.comp_def] using
      ih (Matrix.vecTail φ)

lemma _root_.FFL.FirstOrder.Semiformula.quote_substs (w : Fin n → SyntacticSemiterm L m)
    (φ : Semiproposition L n) :
    (⌜φ ⇜ w⌝ : V) = subst L (matrixToVec fun i ↦ (⌜w i⌝ : V)) ⌜φ⌝ := by
  simp [Semiformula.quote_def, Semiterm.quote_def]
  rfl

lemma _root_.FFL.FirstOrder.Semisentence.quote_substs (w : Fin n → ClosedSemiterm L m)
    (σ : Semisentence L n) : (⌜σ ⇜ w⌝ : V) = subst L (matrixToVec fun i ↦ (⌜w i⌝ : V)) ⌜σ⌝ := by
  simp [Sentence.quote_def, Rewriting.emb_subst_eq_subst_emb, Semiformula.quote_substs,
    Semiterm.empty_quote_def]

lemma _root_.FFL.FirstOrder.Semisentence.quote_imp (σ τ : Semisentence L n) :
    (⌜σ 🡒 τ⌝ : V) = imp L ⌜σ⌝ ⌜τ⌝ := by
  simp [Sentence.quote_def]

/-! ## Vectors of codes -/

lemma eq_matrixToVec_iff {w : V} {u : Fin k → V} :
    w = matrixToVec u ↔ (k : V) = len w ∧ ∀ i : Fin k, w.[((i : ℕ) : V)] = u i := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₁, h₂⟩
    apply nth_ext' (k : V) h₁.symm (by simp)
    intro i hi
    obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
    simp [h₂]

lemma natCast_adjoin (a b : ℕ) : (((a ∷ b : ℕ)) : V) = (a : V) ∷ (b : V) := by
  simp [adjoin_def, nat_cast_pair]

lemma natCast_matrixToVec {k : ℕ} (v : Fin k → ℕ) :
    ((matrixToVec v : ℕ) : V) = matrixToVec fun i ↦ (v i : V) := by
  induction k with
  | zero => simp
  | succ k ih => simp [natCast_adjoin, ih, Matrix.vecHead, Matrix.vecTail, Function.comp_def]

lemma matrixToVec_definable {f : Fin k → (Fin n → V) → V}
    (hf : ∀ i, 𝚺ᴬ_[m + 1].DefinableFunction (f i)) :
    𝚺ᴬ_[m + 1].DefinableFunction fun v ↦ matrixToVec fun i ↦ f i v := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [matrixToVec_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_def]
    exact Bounding.HierarchySymbol.DefinableFunction₂.comp (hf 0) (ih fun i ↦ hf i.succ)

lemma exists_termVec {v : V} (hv : IsSemitermVec L (k : V) 0 v) :
    ∃ u : Fin k → Term V L, SemitermVec.val u = v := by
  have hu : ∀ i : Fin k, IsSemiterm L 0 v.[((i : ℕ) : V)] := fun i ↦ hv.nth (by simp)
  use fun i ↦ ⟨v.[((i : ℕ) : V)], hu i⟩
  exact (eq_matrixToVec_iff.mpr ⟨hv.lh.symm, fun i ↦ rfl⟩).symm

end Quotation

section Induction

variable {n : V}

/-- Stopgap form of `IsUTerm.induction` usable with `induction`, until Foundation's PR #1065 is
taken in. -/
@[elab_as_elim]
lemma IsUTerm.induction' (Γ : Polarity) {motive : (t : V) → IsUTerm L t → Prop}
    (definable : Γᴬ_[1]-Predicate fun t ↦ ∀ h : IsUTerm L t, motive t h)
    (bvar : ∀ z, motive (^#z) .bvar) (fvar : ∀ x, motive (^&x) (.fvar x))
    (func : ∀ k f v (hf : L.IsFunc k f) (hv : IsUTermVec L k v),
      (∀ i (hi : i < k), motive v.[i] (hv.nth hi)) → motive (^func k f v) (.func hf hv))
    {t : V} (ht : IsUTerm L t) : motive t ht :=
  IsUTerm.induction Γ (P := fun t ↦ ∀ h, motive t h) definable (fun z _ ↦ bvar z)
    (fun x _ ↦ fvar x) (fun k f v hf hv ih _ ↦ func k f v hf hv fun i hi ↦ ih i hi (hv.nth hi))
    t ht ht

/-- Stopgap form of `IsSemiterm.induction` usable with `induction`, until Foundation's PR #1065 is
taken in. -/
@[elab_as_elim]
lemma IsSemiterm.induction' (Γ : Polarity) {motive : (t : V) → IsSemiterm L n t → Prop}
    (definable : Γᴬ_[1]-Predicate fun t ↦ ∀ h : IsSemiterm L n t, motive t h)
    (bvar : ∀ z (hz : z < n), motive (^#z) (by simpa))
    (fvar : ∀ x, motive (^&x) (by simp))
    (func : ∀ k f v (hf : L.IsFunc k f) (hv : IsSemitermVec L k n v),
      (∀ i (hi : i < k), motive v.[i] (hv.nth hi)) → motive (^func k f v) (by simp [hf, hv]))
    {t : V} (ht : IsSemiterm L n t) : motive t ht :=
  IsSemiterm.induction Γ (P := fun t ↦ ∀ h, motive t h) definable (fun z hz _ ↦ bvar z hz)
    (fun x _ ↦ fvar x) (fun k f v hf hv ih _ ↦ func k f v hf hv fun i hi ↦ ih i hi (hv.nth hi))
    t ht ht

/-- Stopgap form of `IsUFormula.induction1` usable with `induction`, until it is restated like the
others in Foundation. -/
@[elab_as_elim]
lemma IsUFormula.induction1' (Γ : Polarity) {motive : (p : V) → IsUFormula L p → Prop}
    (definable : Γᴬ_[1]-Predicate fun p ↦ ∀ h : IsUFormula L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^nrel k r v) (by simp [hr, hv]))
    (verum : motive ^⊤ (by simp))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsUFormula L p) : motive p hp :=
  IsUFormula.induction1 Γ (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun k r v hr hv _ ↦ nrel k r v hr hv)
    (fun _ ↦ verum) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp)) (fun p hp ih _ ↦ exs p hp (ih hp)) p hp hp

/-- Stopgap form of `IsUFormula.ISigma1.sigma1_succ_induction` usable with `induction`, until
Foundation's PR #1065 is taken in. -/
@[elab_as_elim]
lemma IsUFormula.ISigma1.sigma1_succ_induction' {motive : (p : V) → IsUFormula L p → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun p ↦ ∀ h : IsUFormula L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^nrel k r v) (by simp [hr, hv]))
    (verum : motive ^⊤ (by simp))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsUFormula L p) : motive p hp :=
  IsUFormula.ISigma1.sigma1_succ_induction (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun k r v hr hv _ ↦ nrel k r v hr hv)
    (fun _ ↦ verum) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp)) (fun p hp ih _ ↦ exs p hp (ih hp)) p hp hp

/-- Stopgap form of `IsUFormula.ISigma1.pi1_succ_induction` usable with `induction`, until
Foundation's PR #1065 is taken in. -/
@[elab_as_elim]
lemma IsUFormula.ISigma1.pi1_succ_induction' {motive : (p : V) → IsUFormula L p → Prop}
    (definable : 𝚷ᴬ₁-Predicate fun p ↦ ∀ h : IsUFormula L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ k r v (hr : L.IsRel k r) (hv : IsUTermVec L k v),
      motive (^nrel k r v) (by simp [hr, hv]))
    (verum : motive ^⊤ (by simp))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsUFormula L p) (hq : IsUFormula L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsUFormula L p), motive p hp → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsUFormula L p) : motive p hp :=
  IsUFormula.ISigma1.pi1_succ_induction (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun k r v hr hv _ ↦ nrel k r v hr hv)
    (fun _ ↦ verum) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp)) (fun p hp ih _ ↦ exs p hp (ih hp)) p hp hp

/-- Stopgap form of `IsSemiformula.sigma1_structural_induction` usable with `induction`, until
Foundation's PR #1065 is taken in. -/
@[elab_as_elim]
lemma IsSemiformula.sigma1_structural_induction'
    {motive : (n p : V) → IsSemiformula L n p → Prop}
    (definable : 𝚺ᴬ₁-Relation fun n p ↦ ∀ h : IsSemiformula L n p, motive n p h)
    (rel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^nrel k r v) (by simp [hr, hv]))
    (verum : ∀ n, motive n ^⊤ (by simp))
    (falsum : ∀ n, motive n ^⊥ (by simp))
    (and : ∀ n p q (hp : IsSemiformula L n p) (hq : IsSemiformula L n q),
      motive n p hp → motive n q hq → motive n (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ n p q (hp : IsSemiformula L n p) (hq : IsSemiformula L n q),
      motive n p hp → motive n q hq → motive n (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ n p (hp : IsSemiformula L (n + 1) p),
      motive (n + 1) p hp → motive n (^∀ p) (by simp [hp]))
    (exs : ∀ n p (hp : IsSemiformula L (n + 1) p),
      motive (n + 1) p hp → motive n (^∃ p) (by simp [hp]))
    {n p : V} (hp : IsSemiformula L n p) : motive n p hp :=
  IsSemiformula.sigma1_structural_induction (P := fun n p ↦ ∀ h, motive n p h) definable
    (fun n k r v hr hv _ ↦ rel n k r v hr hv) (fun n k r v hr hv _ ↦ nrel n k r v hr hv)
    (fun n _ ↦ verum n) (fun n _ ↦ falsum n)
    (fun n p q hp hq ihp ihq _ ↦ and n p q hp hq (ihp hp) (ihq hq))
    (fun n p q hp hq ihp ihq _ ↦ or n p q hp hq (ihp hp) (ihq hq))
    (fun n p hp ih _ ↦ all n p hp (ih hp)) (fun n p hp ih _ ↦ exs n p hp (ih hp)) hp hp

/-- Stopgap form of `IsSemiformula.pi1_structural_induction` usable with `induction`, until
Foundation's PR #1065 is taken in. -/
@[elab_as_elim]
lemma IsSemiformula.pi1_structural_induction'
    {motive : (n p : V) → IsSemiformula L n p → Prop}
    (definable : 𝚷ᴬ₁-Relation fun n p ↦ ∀ h : IsSemiformula L n p, motive n p h)
    (rel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ n k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k n v),
      motive n (^nrel k r v) (by simp [hr, hv]))
    (verum : ∀ n, motive n ^⊤ (by simp))
    (falsum : ∀ n, motive n ^⊥ (by simp))
    (and : ∀ n p q (hp : IsSemiformula L n p) (hq : IsSemiformula L n q),
      motive n p hp → motive n q hq → motive n (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ n p q (hp : IsSemiformula L n p) (hq : IsSemiformula L n q),
      motive n p hp → motive n q hq → motive n (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ n p (hp : IsSemiformula L (n + 1) p),
      motive (n + 1) p hp → motive n (^∀ p) (by simp [hp]))
    (exs : ∀ n p (hp : IsSemiformula L (n + 1) p),
      motive (n + 1) p hp → motive n (^∃ p) (by simp [hp]))
    {n p : V} (hp : IsSemiformula L n p) : motive n p hp :=
  IsSemiformula.pi1_structural_induction (P := fun n p ↦ ∀ h, motive n p h) definable
    (fun n k r v hr hv _ ↦ rel n k r v hr hv) (fun n k r v hr hv _ ↦ nrel n k r v hr hv)
    (fun n _ ↦ verum n) (fun n _ ↦ falsum n)
    (fun n p q hp hq ihp ihq _ ↦ and n p q hp hq (ihp hp) (ihq hq))
    (fun n p q hp hq ihp ihq _ ↦ or n p q hp hq (ihp hp) (ihq hq))
    (fun n p hp ih _ ↦ all n p hp (ih hp)) (fun n p hp ih _ ↦ exs n p hp (ih hp)) hp hp

/-- Stopgap form of `IsBounded.induction` usable with `induction`, until Foundation's PR #1065 is
taken in. -/
@[elab_as_elim]
lemma IsBounded.induction' (Γ : Polarity) {motive : (p : V) → IsBounded p → Prop}
    (definable : Γᴬ_[1]-Predicate fun p ↦ ∀ h : IsBounded p, motive p h)
    (verum : motive ^⊤ .verum) (falsum : motive ^⊥ .falsum)
    (rel : ∀ k r v, motive (^rel k r v) .rel) (nrel : ∀ k r v, motive (^nrel k r v) .nrel)
    (and : ∀ p q (hp : IsBounded p) (hq : IsBounded q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsBounded p) (hq : IsBounded q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (ball : ∀ t q (ht : IsUTerm ℒₒᵣ t) (hq : IsBounded q),
      motive q hq → motive (qqBall (termBShift ℒₒᵣ t) q) (.ball ht hq))
    (bex : ∀ t q (ht : IsUTerm ℒₒᵣ t) (hq : IsBounded q),
      motive q hq → motive (qqBex (termBShift ℒₒᵣ t) q) (.bex ht hq))
    {p : V} (hp : IsBounded p) : motive p hp :=
  IsBounded.induction Γ (P := fun p ↦ ∀ h, motive p h) definable (fun _ ↦ verum)
    (fun _ ↦ falsum) (fun k r v _ ↦ rel k r v) (fun k r v _ ↦ nrel k r v)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun t q ht hq ih _ ↦ ball t q ht hq (ih hq)) (fun t q ht hq ih _ ↦ bex t q ht hq (ih hq))
    p hp hp

/-- Stopgap form of `IsFormula.sigma1_structural_induction` usable with `induction`, until
Foundation's PR #1065 is taken in. -/
@[elab_as_elim]
lemma IsFormula.sigma1_structural_induction' {motive : (p : V) → IsFormula L p → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun p ↦ ∀ h : IsFormula L p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsTermVec L k v),
      motive (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ k r v (hr : L.IsRel k r) (hv : IsTermVec L k v),
      motive (^nrel k r v) (by simp [hr, hv]))
    (verum : motive ^⊤ (by simp))
    (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsFormula L p) (hq : IsFormula L q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsFormula L p) (hq : IsFormula L q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsSemiformula L 1 p), motive (free L p) hp.free → motive (^∀ p) (by simp [hp]))
    (exs : ∀ p (hp : IsSemiformula L 1 p), motive (free L p) hp.free → motive (^∃ p) (by simp [hp]))
    {p : V} (hp : IsFormula L p) : motive p hp :=
  IsFormula.sigma1_structural_induction (P := fun p ↦ ∀ h, motive p h) definable
    (fun k r v hr hv _ ↦ rel k r v hr hv) (fun k r v hr hv _ ↦ nrel k r v hr hv)
    (fun _ ↦ verum) (fun _ ↦ falsum)
    (fun p q hp hq ihp ihq _ ↦ and p q hp hq (ihp hp) (ihq hq))
    (fun p q hp hq ihp ihq _ ↦ or p q hp hq (ihp hp) (ihq hq))
    (fun p hp ih _ ↦ all p hp (ih hp.free)) (fun p hp ih _ ↦ exs p hp (ih hp.free)) hp hp

end Induction

section TermFunctions

variable {a b i j k k' m n t u v w w' : V}

@[simp] lemma IsSemitermVec.tripleton {t₁ t₂ t₃ : V} :
    IsSemitermVec L 3 n (?[t₁, t₂, t₃] : V) ↔
      IsSemiterm L n t₁ ∧ IsSemiterm L n t₂ ∧ IsSemiterm L n t₃ := by
  rw [show (3 : V) = 2 + 1 by norm_num, IsSemitermVec.cons_iff]; simp

@[simp] lemma termSubstVec_cons₃ {t₁ t₂ t₃ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂)
    (ht₃ : IsUTerm L t₃) : termSubstVec L 3 w (?[t₁, t₂, t₃] : V) =
      ?[termSubst L w t₁, termSubst L w t₂, termSubst L w t₃] := by
  rw [show (3 : V) = 2 + 1 by norm_num, termSubstVec_cons] <;> simp [*]

@[simp] lemma termShiftVec_cons₃ {t₁ t₂ t₃ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂)
    (ht₃ : IsUTerm L t₃) :
    termShiftVec L 3 (?[t₁, t₂, t₃] : V) = ?[termShift L t₁, termShift L t₂, termShift L t₃] := by
  rw [show (3 : V) = 2 + 1 by norm_num, termShiftVec_cons] <;> simp [*]

@[simp] lemma termBShiftVec_cons₃ {t₁ t₂ t₃ : V} (ht₁ : IsUTerm L t₁) (ht₂ : IsUTerm L t₂)
    (ht₃ : IsUTerm L t₃) : termBShiftVec L 3 (?[t₁, t₂, t₃] : V) =
      ?[termBShift L t₁, termBShift L t₂, termBShift L t₃] := by
  rw [show (3 : V) = 2 + 1 by norm_num, termBShiftVec_cons] <;> simp [*]

/-- Substituting the bound variables of a closed semiterm is the identity. -/
lemma termSubst_zero (ht : IsSemiterm L 0 t) : termSubst L v t = t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz => simp at hz
  | fvar x => simp
  | func k f ts hf hts ih =>
    rw [termSubst_func hf hts.isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k (by rw [len_termSubstVec hts.isUTerm]) (by simpa using hts.lh)
    intro i hi
    rw [nth_termSubstVec hts.isUTerm hi]
    exact ih i hi

/-- Bound-shifting a closed semiterm is the identity. -/
lemma termBShift_zero (ht : IsSemiterm L 0 t) : termBShift L t = t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz => simp at hz
  | fvar x => simp
  | func k f ts hf hts ih =>
    rw [termBShift_func hf hts.isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k (by rw [len_termBShiftVec hts.isUTerm]) (by simpa using hts.lh)
    intro i hi
    rw [nth_termBShiftVec hts.isUTerm hi]
    exact ih i hi

lemma IsUTerm.pos (ht : IsUTerm L t) : 0 < t := by
  rcases IsUTerm.case ht with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, -, -, rfl⟩) <;>
    simp [qqBvar, qqFvar, qqFunc]

lemma IsSemiterm.of_termBShift {n t : V} (ht : IsUTerm L t)
    (h : IsSemiterm L (n + 1) (Bootstrapping.termBShift L t)) : IsSemiterm L n t :=
  IsSemiterm.def.mpr ⟨ht, (termBV_termBShift_le ht n).mp (IsSemiterm.def.mp h).2⟩

lemma Semiterm.bShift_eq_subst_nil (t : Term V L) : t.bShift = t.subst ![] := by
  ext
  simp [termBShift_zero t.isSemiterm, termSubst_zero t.isSemiterm]

lemma Semiterm.bShift_subst_nil {k : ℕ} (t : Term V L) :
    (t.subst ![] : Semiterm V L k).bShift = t.subst ![] := by
  ext
  simp [termBShift_zero t.isSemiterm, termSubst_zero t.isSemiterm]

lemma isSemitermVec_fvarVec (m n : V) : IsSemitermVec L m n (fvarVec m) :=
  IsSemitermVec.iff.mpr ⟨len_fvarVec m, fun i hi ↦ by simp [nth_fvarVec m i hi]⟩

lemma nth_qVec_succ (hw : IsUTermVec L k w) (hj : j < k) :
    (qVec L w).[j + 1] = termBShift L w.[j] := by
  rw [qVec, ← hw.lh, nth_adjoin_succ, nth_termBShiftVec hw hj]

lemma nth_qVec_qVec_fvarVec (hi : i < m) : (qVec ℒₒᵣ (qVec ℒₒᵣ (fvarVec m))).[i + 1 + 1] = ^&i := by
  have h₁ : IsUTermVec ℒₒᵣ m (fvarVec m) := (isSemitermVec_fvarVec m 0).isUTerm
  have h₂ : IsUTermVec ℒₒᵣ (m + 1) (qVec ℒₒᵣ (fvarVec m)) :=
    (isSemitermVec_fvarVec m 0).qVec.isUTerm
  rw [nth_qVec_succ h₂ (by simpa using hi), nth_qVec_succ h₁ hi, nth_fvarVec m i hi]
  simp

lemma isSemitermVec_cons_cons (ha : IsSemiterm ℒₒᵣ 0 a)
    (hb : IsSemiterm ℒₒᵣ 0 b) (hw' : IsSemitermVec ℒₒᵣ m 0 w') :
    IsSemitermVec ℒₒᵣ (m + 2) 0 (a ∷ b ∷ w') := by
  rw [← one_add_one_eq_two, ← add_assoc]
  simp [ha, hb, hw']

lemma IsSemitermVec.exists_cons (hw : IsSemitermVec ℒₒᵣ (m + 1) 0 w) :
    ∃ w₀ w', w = w₀ ∷ w' ∧ IsSemiterm ℒₒᵣ 0 w₀ ∧ IsSemitermVec ℒₒᵣ m 0 w' := by
  rcases nil_or_adjoin w with rfl | ⟨w₀, w', rfl⟩
  · simpa using hw.lh
  · use w₀, w'
    exact ⟨rfl, IsSemitermVec.cons_iff.mp hw⟩

/-! ## Congruence of substitution -/

lemma termSubst_congr (ht : IsSemiterm L m t) (H : ∀ i < m, w.[i] = w'.[i]) :
    termSubst L w t = termSubst L w' t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz => simp [H z hz]
  | fvar x => simp
  | func k f v hf hv ih =>
    rw [termSubst_func hf hv.isUTerm, termSubst_func hf hv.isUTerm]
    apply congrArg (qqFunc k f)
    apply nth_ext' k (by rw [len_termSubstVec hv.isUTerm]) (by rw [len_termSubstVec hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi, ih i hi]

lemma IsUTermVec.qVec (hw : IsUTermVec L k w) : IsUTermVec L (k + 1) (qVec L w) := by
  obtain rfl := hw.lh
  simpa [Bootstrapping.qVec] using hw.termBShiftVec.adjoin (t := ^#0) (by simp)

lemma qVec_congr (hw : IsUTermVec L k w) (hw' : IsUTermVec L k' w')
    (hk : m ≤ k) (hk' : m ≤ k') (H : ∀ i < m, w.[i] = w'.[i]) :
    ∀ i < m + 1, (qVec L w).[i] = (qVec L w').[i] := by
  obtain rfl := hw.lh
  obtain rfl := hw'.lh
  intro i hi
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · simp [qVec]
  · replace hi : i < m := by simpa using hi
    simp only [qVec, nth_adjoin_succ]
    rw [nth_termBShiftVec hw (lt_of_lt_of_le hi hk), nth_termBShiftVec hw' (lt_of_lt_of_le hi hk'),
      H i hi]

/-! ## Vectors of bound variables -/

def bvarVec.blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y j. y = 0”
  succ := .mkSigma “y ih k j. ∃ b, !qqBvarDef b (j + k) ∧ !concatDef y ih b”

noncomputable def bvarVec.construction : PR.Construction V bvarVec.blueprint where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦ concat ih (^#(x 0 + k))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `bvarVec j k = ⟨^#j, …, ^#(j + k - 1)⟩`. -/
noncomputable def bvarVec (j k : V) : V := bvarVec.construction.result ![j] k

@[simp]
lemma bvarVec_zero (j : V) : bvarVec j 0 = 0 := by
  simp [bvarVec, bvarVec.construction]

@[simp]
lemma bvarVec_succ (j k : V) : bvarVec j (k + 1) = concat (bvarVec j k) (^#(j + k)) := by
  simp [bvarVec, bvarVec.construction]

/-- The `𝚺ᴬ₁` graph of `bvarVec`, with argument order `(y, j, k)`. -/
def _root_.FFL.FirstOrder.Arithmetic.bvarVecDef : 𝚺ᴬ₁.Semisentence 3 :=
  bvarVec.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance bvarVec_defined : 𝚺ᴬ₁-Function₂ (bvarVec : V → V → V) via bvarVecDef := .mk
  fun v ↦ by simp [bvarVec.construction.result_defined_iff, bvarVecDef]; rfl

instance bvarVec_definable : 𝚺ᴬ₁-Function₂ (bvarVec : V → V → V) :=
  bvarVec_defined.to_definable

instance bvarVec_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (bvarVec : V → V → V) := bvarVec_definable.of_sigmaOne

@[simp]
lemma len_bvarVec (j k : V) : len (bvarVec j k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

lemma nth_bvarVec (j k : V) : ∀ i < k, (bvarVec j k).[i] = ^#(j + i) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hlt | rfl
    · rw [bvarVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih i hlt
    · rw [bvarVec_succ, concat_nth_len' _ _ (by simp)]

lemma IsSemitermVec.bvarVec (h : j + k ≤ n) : IsSemitermVec L k n (bvarVec j k) :=
  IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ by
    rw [nth_bvarVec j k i hi, IsSemiterm.bvar]
    exact lt_of_lt_of_le (by simpa using hi) h⟩

lemma bvarVec_eq_matrixToVec (j : V) (k : ℕ) :
    bvarVec j (k : V) = matrixToVec fun i : Fin k ↦ ^#(((i : ℕ) : V) + j) := by
  apply nth_ext' (k : V) (by simp) (by simp)
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  simp [nth_bvarVec _ _ _ hi, add_comm]

lemma exists_vec_bvar_append (w k : V) :
    ∃ v : V, len v = k + len w ∧ (∀ i < k, v.[i] = ^#i) ∧ ∀ j < len w, v.[k + j] = w.[j] := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun i y : V ↦ (i < k → y = ^#i) ∧ (k ≤ i → y = w.[i - k])) (by definability)
    (l := k + len w) (by
      intro i _
      by_cases hi : i < k
      · use ^#i
        exact ⟨fun _ ↦ rfl, fun h ↦ absurd hi (not_lt.mpr h)⟩
      · use w.[i - k]
        exact ⟨fun h ↦ absurd h hi, fun _ ↦ rfl⟩)
  use v, hvl
  constructor
  · intro i hi
    exact (hv i (by simp [lt_of_lt_of_le hi])).1 hi
  · intro j hj
    simpa using (hv (k + j) (by simpa using hj)).2 (by simp)

/-- The vector `^#0, …, ^#(r - 1), t`. -/
lemma exists_vec_bvar_term (r t : V) :
    ∃ v, len v = r + 1 ∧ (∀ i < r, v.[i] = ^#i) ∧ v.[r] = t := by
  obtain ⟨v, hvl, hv₁, hvk⟩ := exists_vec_bvar_append (?[t] : V) r
  exact ⟨v, by simpa using hvl, hv₁, by simpa using hvk 0 (by simp)⟩

lemma isSemitermVec_fvar_bvar (u : V) : IsSemitermVec L 2 1 (?[^&u, ^#(0 : V)] : V) :=
  IsSemitermVec.adjoin (IsSemitermVec.adjoin (IsSemitermVec.nil _) (by simp)) (by simp)

lemma add_arity_comm (k n : V) : k + 1 + n = n + 1 + k := by
  simp only [add_comm, add_left_comm]

lemma termShiftVec_bvarVec (s n : V) : termShiftVec L n (bvarVec s n) = bvarVec s n := by
  have h₁ : IsUTermVec L n (bvarVec s n) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + n) le_rfl).isUTerm
  apply nth_ext' n (by rw [len_termShiftVec h₁]) (by simp)
  intro i hi
  rw [nth_termShiftVec h₁ hi, nth_bvarVec _ _ _ hi, termShift_bvar]

lemma termShiftVec_bvarVec_cons (i s n : V) :
    termShiftVec L (n + 1) (^#i ∷ bvarVec s n) = ^#i ∷ bvarVec s n := by
  have h₁ : IsUTermVec L n (bvarVec s n) :=
    (IsSemitermVec.bvarVec (L := L) (n := s + n) le_rfl).isUTerm
  rw [termShiftVec_cons (show IsUTerm L ^#i by simp) h₁, termShift_bvar, termShiftVec_bvarVec]

lemma termSubstVec_fvarVec_bvarVec (k : V) :
    termSubstVec ℒₒᵣ k (fvarVec (k + 1)) (bvarVec 1 k) = termShiftVec ℒₒᵣ k (fvarVec k) := by
  have hb := (IsSemitermVec.bvarVec (L := ℒₒᵣ) (j := 1) (k := k) (n := k + 1)
    (by rw [add_comm])).isUTerm
  have hf := (isSemitermVec_fvarVec (L := ℒₒᵣ) k 0).isUTerm
  apply nth_ext' k (by simp [hb]) (by simp [hf])
  intro i hi
  rw [nth_termSubstVec hb hi, nth_bvarVec _ _ _ hi, termSubst_bvar,
    nth_fvarVec (k + 1) (1 + i) (by rw [add_comm 1 i]; simpa using hi), nth_termShiftVec hf hi,
    nth_fvarVec k i hi, termShift_fvar, add_comm]

lemma IsSemitermVec.of_var {L' : Language} [L'.Encodable] [L'.LORDefinable]
    (hw : IsSemitermVec L n m w) (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) :
    IsSemitermVec L' n m w := by
  apply IsSemitermVec.iff.mpr
  use hw.lh
  intro i hi
  have h := hw.nth hi
  rcases hvar i hi with ⟨z, hz⟩ | ⟨x, hx⟩
  · rw [hz] at h
    rw [hz]
    exact IsSemiterm.bvar.mpr (IsSemiterm.bvar.mp h)
  · rw [hx]
    exact IsSemiterm.fvar _ _

lemma termSubst_bvarVec_termBShift (k : V) (ht : IsSemiterm L m t) :
    termSubst L (bvarVec k (m + 1)) (termBShift L t) = termSubst L (bvarVec (k + 1) m) t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [termBShift_bvar, termSubst_bvar, termSubst_bvar, nth_bvarVec _ _ _ (by simpa using hz),
      nth_bvarVec _ _ _ hz]
    congr 1
    simp only [add_comm, add_left_comm]
  | fvar x => simp
  | func k' f v hf hv ih =>
    rw [termBShift_func hf hv.isUTerm, termSubst_func hf hv.termBShiftVec.isUTerm,
      termSubst_func hf hv.isUTerm]
    apply congrArg (qqFunc k' f)
    apply nth_ext' k' (len_termSubstVec hv.termBShiftVec.isUTerm) (len_termSubstVec hv.isUTerm)
    intro i hi
    rw [nth_termSubstVec hv.termBShiftVec.isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      nth_termBShiftVec hv.isUTerm hi, ih i hi]

lemma termBShift_termSubst_bvarVec (k : V) (ht : IsSemiterm L m t) :
    termBShift L (termSubst L (bvarVec k m) t) = termSubst L (bvarVec (k + 1) m) t := by
  induction ht using IsSemiterm.induction' 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [termSubst_bvar, termSubst_bvar, nth_bvarVec _ _ _ hz, nth_bvarVec _ _ _ hz, termBShift_bvar]
    congr 1
    simp only [add_assoc, add_comm, add_left_comm]
  | fvar x => simp
  | func k' f v hf hv ih =>
    have hs : IsSemitermVec L k' (m + k) (termSubstVec L k' (bvarVec k m) v) :=
      (IsSemitermVec.bvarVec (k := m) (n := m + k) (j := k) (add_comm k m).le).termSubstVec hv
    rw [termSubst_func hf hv.isUTerm, termBShift_func hf hs.isUTerm,
      termSubst_func hf hv.isUTerm]
    apply congrArg (qqFunc k' f)
    apply nth_ext' k' (len_termBShiftVec hs.isUTerm) (len_termSubstVec hv.isUTerm)
    intro i hi
    simp only [nth_termBShiftVec hs.isUTerm hi, nth_termSubstVec hv.isUTerm hi]
    exact ih i hi

lemma termSubst_bvarVec_zero (ht : IsSemiterm L m t) : termSubst L (bvarVec 0 m) t = t :=
  termSubst_eq_self ht fun i hi ↦ by rw [nth_bvarVec _ _ _ hi, zero_add]

@[simp]
lemma nth_qVec_zero (w : V) : (qVec L w).[0] = ^#0 := by simp [qVec]

lemma qVec_eq_of_var {L' : Language} [L'.Encodable] [L'.LORDefinable]
    (hw : IsSemitermVec L n m w) (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) :
    qVec L w = qVec L' w := by
  have h₁ : IsUTermVec L (len w) w := by rw [hw.lh]; exact hw.isUTerm
  have h₂ : IsUTermVec L' (len w) w := by rw [hw.lh]; exact (hw.of_var (L' := L') hvar).isUTerm
  have h₃ : termBShiftVec L (len w) w = termBShiftVec L' (len w) w := by
    apply nth_ext' (len w) (len_termBShiftVec h₁) (len_termBShiftVec h₂)
    intro i hi
    rw [nth_termBShiftVec h₁ hi, nth_termBShiftVec h₂ hi]
    rcases hvar i (by rw [hw.lh] at hi; exact hi) with ⟨z, hz⟩ | ⟨x, hx⟩
    · rw [hz, termBShift_bvar, termBShift_bvar]
    · rw [hx, termBShift_fvar, termBShift_fvar]
  unfold qVec
  rw [h₃]

lemma hvar_qVec (hw : IsSemitermVec L n m w)
    (hvar : ∀ i < n, (∃ z, w.[i] = ^#z) ∨ (∃ x, w.[i] = ^&x)) :
    ∀ i < n + 1, (∃ z, (qVec L w).[i] = ^#z) ∨ (∃ x, (qVec L w).[i] = ^&x) := by
  intro i hi
  rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
  · exact Or.inl ⟨0, nth_qVec_zero w⟩
  · have hi' : i < n := by simpa using hi
    rcases hvar i hi' with ⟨z, hz⟩ | ⟨x, hx⟩
    · exact Or.inl ⟨z + 1, by rw [nth_qVec_succ hw.isUTerm hi', hz, termBShift_bvar]⟩
    · exact Or.inr ⟨x, by rw [nth_qVec_succ hw.isUTerm hi', hx, termBShift_fvar]⟩

lemma exists_vec_shift (hw : IsSemitermVec L n m w) (k : V) :
    ∃ v, IsSemitermVec L (n + k) (m + k) v ∧ (∀ i < k, v.[i] = ^#i) ∧
      ∀ j < n, v.[k + j] = termSubst L (bvarVec k m) w.[j] := by
  have hsub : IsSemitermVec L m (m + k) (bvarVec k m) :=
    IsSemitermVec.bvarVec (j := k) (k := m) (n := m + k) (add_comm k m).le
  have hrest : IsSemitermVec L n (m + k) (termSubstVec L n (bvarVec k m) w) :=
    hsub.termSubstVec hw
  have hl : len (termSubstVec L n (bvarVec k m) w) = n := len_termSubstVec hw.isUTerm
  obtain ⟨v, hvl, hv₁, hv₂⟩ := exists_vec_bvar_append (termSubstVec L n (bvarVec k m) w) k
  use v
  and_intros
  · apply IsSemitermVec.iff.mpr
    use by rw [hvl, hl, add_comm]
    intro i hi
    rcases lt_or_ge i k with hik | hik
    · rw [hv₁ i hik]
      exact IsSemiterm.bvar.mpr (lt_of_lt_of_le hik le_add_self)
    · obtain ⟨j, rfl⟩ := exists_add_of_le hik
      have hj' : j < n := by
        rw [add_comm n k] at hi
        exact (add_lt_add_iff_left k).mp hi
      rw [hv₂ j (by rw [hl]; exact hj'), nth_termSubstVec hw.isUTerm hj']
      exact hsub.termSubst (hw.nth hj')
  · exact hv₁
  · intro j hj
    rw [hv₂ j (by rw [hl]; exact hj), nth_termSubstVec hw.isUTerm hj]

lemma isSemitermVec_of_fvar (n : V) (hw : ∀ i < len w, ∃ x, w.[i] = ^&x) :
    IsSemitermVec L (len w) n w :=
  IsSemitermVec.iff.mpr ⟨rfl, fun i hi ↦ by obtain ⟨x, hx⟩ := hw i hi; simp [hx]⟩

lemma IsSemiterm.of_zero (ht : IsSemiterm L 0 t) : IsSemiterm L n t :=
  IsSemiterm.def.mpr ⟨(IsSemiterm.def.mp ht).1, (IsSemiterm.def.mp ht).2.trans (by simp)⟩

lemma qVec_closed (ht : IsSemiterm L 0 t) : qVec L (?[t] : V) = (?[^#(0 : V), t] : V) := by
  simp [qVec, len_adjoin, termBShift_zero ht, termBShiftVec_cons₁ ht.isUTerm]

/-! ## Terms that are bound-shifted -/

lemma termBShift_ne_bvar_zero (ht : IsUTerm L t) : termBShift L t ≠ ^#0 := by
  rcases ht.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩) <;> simp_all
  all_goals simp_all [qqBvar, qqFvar, qqFunc]

lemma eq_bvar_zero_of_termSubst_qVec_eq (hw : IsSemitermVec L n m w)
    (ht : IsSemiterm L (n + 1) t) (h : termSubst L (qVec L w) t = ^#0) : t = ^#0 := by
  rcases ht.case with (⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hf, hv, rfl⟩)
  · rcases zero_or_succ z with rfl | ⟨z, rfl⟩
    · rfl
    · replace hz : z < len w := by simpa [hw.lh] using hz
      rw [termSubst_bvar, qVec, nth_adjoin_succ, nth_termBShiftVec (hw.lh ▸ hw.isUTerm) hz] at h
      exact absurd h (termBShift_ne_bvar_zero (hw.nth (hw.lh ▸ hz)).isUTerm)
  · rw [termSubst_fvar] at h
    simp [qqFvar, qqBvar] at h
  · rw [termSubst_func hf hv.isUTerm] at h
    simp [qqFunc, qqBvar] at h

/-- If the instance of `t` by `qVec L w` is a term with its bound variables shifted by one, so is
`t`. -/
lemma exists_eq_termBShift_of_termSubst_qVec_eq (ht : IsSemiterm L (n + 1) t)
    (hu : IsUTerm L u) (h : termSubst L (qVec L w) t = termBShift L u) :
    ∃ t', IsUTerm L t' ∧ t = termBShift L t' := by
  have hρ : IsSemitermVec L (n + 1) n (^&0 ∷ bvarVec 0 n) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp, IsSemitermVec.bvarVec (by simp)⟩
  have key : t = termBShift L (termSubst L (^&0 ∷ bvarVec 0 n) t) := by
    revert u
    induction ht using IsSemiterm.induction' 𝚷 with
    | definable => definability
    | bvar z hz =>
      intro u hu h
      rcases zero_or_succ z with rfl | ⟨z, rfl⟩
      · simp only [termSubst_bvar, qVec, nth_adjoin_zero] at h
        exact absurd h.symm (termBShift_ne_bvar_zero hu)
      · replace hz : z < n := by simpa using hz
        simp [nth_bvarVec 0 n z hz]
    | fvar x =>
      intro u _ _
      simp
    | func k f v hf hv ih =>
      intro u hu h
      rw [termSubst_func hf hv.isUTerm] at h
      have hρv := hρ.termSubstVec hv
      rcases hu.case with (⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k', f', v', hf', hv', rfl⟩)
      · rw [termBShift_bvar] at h
        simp [qqFunc, qqBvar] at h
      · rw [termBShift_fvar] at h
        simp [qqFunc, qqFvar] at h
      rw [termBShift_func hf' hv', qqFunc_inj] at h
      obtain ⟨rfl, rfl, hvv⟩ := h
      rw [termSubst_func hf hv.isUTerm, termBShift_func hf hρv.isUTerm, qqFunc_inj]
      use rfl, rfl
      apply nth_ext' k hv.lh (by simp [hρv.isUTerm])
      intro i hi
      rw [nth_termBShiftVec hρv.isUTerm hi, nth_termSubstVec hv.isUTerm hi]
      apply ih i hi (hv'.nth hi)
      simpa [nth_termSubstVec hv.isUTerm hi, nth_termBShiftVec hv' hi] using congrArg (·.[i]) hvv
  exact ⟨_, (hρ.termSubst ht).isUTerm, key⟩

end TermFunctions

section FreeVariableSets


variable {Γ : Polarity} {m : ℕ} {f i k p q t v R : V}

/-! ## Terms -/

namespace TermFreeVariables

def blueprint : Language.TermRec.Blueprint 0 where
  bvar := .mkSigma “y z. y = 0”
  fvar := .mkSigma “y x. !insertDef y x 0”
  func := .mkSigma “y k f v v'. !listUnionDef y v'”

noncomputable def construction : Language.TermRec.Construction V blueprint where
  bvar _ _          := ∅
  fvar _ x          := {x}
  func _ _ _ _ v'   := listUnion v'
  bvar_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  fvar_defined := .mk fun v ↦ by simp [blueprint, singleton_eq_insert, emptyset_def]
  func_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]; simp

end TermFreeVariables

section Terms

open TermFreeVariables

lemma isSemitermVec_of_eq_numeral {e : V} (h : ∀ i < len e, ∃ a, e.[i] = Arithmetic.numeral a) :
    IsSemitermVec ℒₒᵣ (len e) 0 e := by
  apply IsSemitermVec.iff.mpr ⟨rfl, ?_⟩
  intro i hi
  obtain ⟨a, ha⟩ := h i hi
  rw [ha]
  exact Arithmetic.numeral_semiterm _ _

variable (L)

/-- The coded set of the free variables of the coded term `t`. -/
noncomputable def termFreeVariables (t : V) : V := construction.result L ![] t

/-- The vector of the coded sets of the free variables of the coded terms in `v`. -/
noncomputable def termFreeVariablesVec (k v : V) : V := construction.resultVec L ![] k v

noncomputable def termFreeVariablesGraph : 𝚺ᴬ₁.Semisentence 2 := blueprint.result L

noncomputable def termFreeVariablesVecGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultVec L

variable {L}

@[simp]
lemma termFreeVariables_bvar (z : V) :
    termFreeVariables L ^#z = ∅ := by simp [termFreeVariables, construction]

@[simp]
lemma termFreeVariables_fvar (x : V) :
    termFreeVariables L ^&x = {x} := by simp [termFreeVariables, construction]

@[simp]
lemma termFreeVariables_func (hkf : L.IsFunc k f) (hv : IsUTermVec L k v) :
    termFreeVariables L (^func k f v) = listUnion (termFreeVariablesVec L k v) := by
  simp [termFreeVariables, construction, hkf, hv]; rfl

@[simp]
lemma len_termFreeVariablesVec (hv : IsUTermVec L k v) :
    len (termFreeVariablesVec L k v) = k := construction.resultVec_lh L _ hv

@[simp]
lemma nth_termFreeVariablesVec (hv : IsUTermVec L k v) (hi : i < k) :
    (termFreeVariablesVec L k v).[i] = termFreeVariables L v.[i] :=
  construction.nth_resultVec L _ hv hi

instance termFreeVariables.defined :
    𝚺ᴬ₁-Function₁ (termFreeVariables (V := V) L) via termFreeVariablesGraph L :=
  construction.result_defined

instance termFreeVariables.definable : 𝚺ᴬ₁-Function₁ (termFreeVariables (V := V) L) :=
  termFreeVariables.defined.to_definable

instance termFreeVariables.definable' : Γᴬ_[m + 1]-Function₁ (termFreeVariables (V := V) L) :=
  termFreeVariables.definable.of_sigmaOne

instance termFreeVariablesVec.defined :
    𝚺ᴬ₁-Function₂ (termFreeVariablesVec (V := V) L) via termFreeVariablesVecGraph L :=
  construction.resultVec_defined

instance termFreeVariablesVec.definable : 𝚺ᴬ₁-Function₂ (termFreeVariablesVec (V := V) L) :=
  termFreeVariablesVec.defined.to_definable

instance termFreeVariablesVec.definable' :
    Γᴬ_[m + 1]-Function₂ (termFreeVariablesVec (V := V) L) :=
  termFreeVariablesVec.definable.of_sigmaOne

lemma termFreeVariablesVec_eq_empty_iff (hv : IsUTermVec L k v) :
    listUnion (termFreeVariablesVec L k v) = ∅ ↔ ∀ i < k, termFreeVariables L v.[i] = ∅ := by
  rw [listUnion_eq_empty_iff, len_termFreeVariablesVec hv]
  exact forall₂_congr fun i hi ↦ by rw [nth_termFreeVariablesVec hv hi]

lemma termShiftVec_eq_self_iff_forall (hv : IsUTermVec L k v) :
    termShiftVec L k v = v ↔ ∀ i < k, termShift L v.[i] = v.[i] := by
  constructor
  · intro h i hi
    rw [← nth_termShiftVec hv hi, h]
  · intro h
    apply nth_ext' k (by simp [hv]) hv.lh.symm
    intro i hi
    rw [nth_termShiftVec hv hi]
    exact h i hi

/-- A coded term has no free variables exactly when shifting its free variables leaves it
unchanged. -/
lemma termShift_eq_self_iff (ht : IsUTerm L t) : termShift L t = t ↔ termFreeVariables L t = ∅ := by
  induction ht using IsUTerm.induction' 𝚺 with
  | definable => definability
  | bvar z =>
    simp
  | fvar x =>
    rw [termShift_fvar, termFreeVariables_fvar]
    exact iff_of_false (by simp [qqFvar]) fun h ↦ by simpa using congrArg (x ∈ ·) h
  | func k f v hf hv ih =>
    rw [termShift_func hf hv, termFreeVariables_func hf hv, qqFunc_inj,
      termShiftVec_eq_self_iff_forall hv, termFreeVariablesVec_eq_empty_iff hv]
    simpa using forall₂_congr ih

lemma termShiftVec_eq_self_iff (hv : IsUTermVec L k v) :
    termShiftVec L k v = v ↔ listUnion (termFreeVariablesVec L k v) = ∅ := by
  rw [termShiftVec_eq_self_iff_forall hv, termFreeVariablesVec_eq_empty_iff hv]
  exact forall₂_congr fun i hi ↦ termShift_eq_self_iff (hv.nth hi)

variable {n : V}

variable (L) in
/-- `t` codes a closed semiterm: a semiterm with `n` bound variables and no free variables. -/
def _root_.FFL.FirstOrder.Language.IsClosedSemiterm (n t : V) : Prop :=
  IsSemiterm L n t ∧ termFreeVariables L t = ∅

variable (L) in
/-- `t` codes a closed term: a term with neither bound nor free variables. -/
abbrev _root_.FFL.FirstOrder.Language.IsClosedTerm (t : V) : Prop := L.IsClosedSemiterm 0 t

variable (L) in
noncomputable def isClosedSemiterm : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “n t. !(isSemiterm L).sigma n t ∧ !(termFreeVariablesGraph L) 0 t”)
  (.mkPi “n t. !(isSemiterm L).pi n t ∧ ∀ y, !(termFreeVariablesGraph L) y t → y = 0”)

instance _root_.FFL.FirstOrder.Language.IsClosedSemiterm.defined :
    𝚫ᴬ₁-Relation (L.IsClosedSemiterm (V := V)) via isClosedSemiterm L := .mk <| by
  constructor
  · intro v
    simp [isClosedSemiterm, Bounding.HierarchySymbol.Semiformula.val_sigma,
      termFreeVariables.defined.iff, eq_comm]
  · intro v
    simp [isClosedSemiterm, Bounding.HierarchySymbol.Semiformula.val_sigma,
      termFreeVariables.defined.iff, Language.IsClosedSemiterm, emptyset_def, eq_comm]

instance _root_.FFL.FirstOrder.Language.IsClosedSemiterm.definable :
    𝚫ᴬ₁-Relation (L.IsClosedSemiterm (V := V)) :=
  (Language.IsClosedSemiterm.defined (L := L) (V := V)).to_definable

lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.isSemiterm (h : L.IsClosedSemiterm n t) :
    IsSemiterm L n t := h.1

lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.termFreeVariables_eq
    (h : L.IsClosedSemiterm n t) : termFreeVariables L t = ∅ := h.2

lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.termShift_eq (h : L.IsClosedSemiterm n t) :
    termShift L t = t :=
  (termShift_eq_self_iff h.isSemiterm.isUTerm).mpr h.termFreeVariables_eq

lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.of_termShift_eq
    (ht : IsSemiterm L n t) (h : termShift L t = t) : L.IsClosedSemiterm n t :=
  ⟨ht, (termShift_eq_self_iff ht.isUTerm).mp h⟩

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.bvar_iff {z : V} :
    L.IsClosedSemiterm n ^#z ↔ z < n := by
  simp [Language.IsClosedSemiterm]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.not_fvar (x : V) :
    ¬L.IsClosedSemiterm n ^&x := by
  intro h
  simpa using h.termShift_eq

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsClosedSemiterm.numeral (n x : V) :
    (ℒₒᵣ).IsClosedSemiterm n (Arithmetic.numeral x) :=
  .of_termShift_eq (Arithmetic.numeral_semiterm n x) (Arithmetic.numeral_shift x)

end Terms

/-! ## Formulas -/

namespace FreeVariables

variable (L)

noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma “y param k R v. ∃ M, !(termFreeVariablesVecGraph L) M k v ∧ !listUnionDef y M”
  nrel := .mkSigma “y param k R v. ∃ M, !(termFreeVariablesVecGraph L) M k v ∧ !listUnionDef y M”
  verum := .mkSigma “y param. y = 0”
  falsum := .mkSigma “y param. y = 0”
  and := .mkSigma “y param p₁ p₂ y₁ y₂. !unionDef y y₁ y₂”
  or := .mkSigma “y param p₁ p₂ y₁ y₂. !unionDef y y₁ y₂”
  all := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁”
  exs := .mkSigma “y param p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ y = y₁”

noncomputable def construction : UformulaRec1.Construction V (blueprint L) where
  rel {_} := fun k _ v ↦ listUnion (termFreeVariablesVec L k v)
  nrel {_} := fun k _ v ↦ listUnion (termFreeVariablesVec L k v)
  verum {_} := ∅
  falsum {_} := ∅
  and {_} := fun _ _ y₁ y₂ ↦ y₁ ∪ y₂
  or {_} := fun _ _ y₁ y₂ ↦ y₁ ∪ y₂
  all {_} := fun _ ys ↦ ys.[0]
  exs {_} := fun _ ys ↦ ys.[0]
  rel_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]; simp
  nrel_defined := .mk fun v ↦ by
    simp only [blueprint, Bounding.HierarchySymbol.Semiformula.val_mkSigma]; simp
  verum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  falsum_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end FreeVariables

section Formulas

open FreeVariables

variable (L)

/-- The coded set of the free variables of the coded formula `p`. -/
noncomputable def freeVariables (p : V) : V := (construction L).result L 0 p

noncomputable def freeVariablesGraph : 𝚺ᴬ₁.Semisentence 2 :=
  (blueprint L).result L |>.rew (Rew.subst ![#0, ‘0’, #1])

variable {L}

instance freeVariables.defined : 𝚺ᴬ₁-Function₁[V] freeVariables L via freeVariablesGraph L :=
  .mk fun v ↦ by
    simpa [freeVariablesGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      using! (construction L).result_defined.defined ![v 0, 0, v 1]

instance freeVariables.definable : 𝚺ᴬ₁-Function₁[V] freeVariables L :=
  freeVariables.defined.to_definable

instance freeVariables.definable' : Γᴬ_[m + 1]-Function₁[V] freeVariables L :=
  freeVariables.definable.of_sigmaOne

@[simp]
lemma freeVariables_rel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    freeVariables L (^rel k R v) = listUnion (termFreeVariablesVec L k v) := by
  simp [freeVariables, hR, hv, construction]

@[simp]
lemma freeVariables_nrel (hR : L.IsRel k R) (hv : IsUTermVec L k v) :
    freeVariables L (^nrel k R v) = listUnion (termFreeVariablesVec L k v) := by
  simp [freeVariables, hR, hv, construction]

@[simp]
lemma freeVariables_verum : freeVariables L (^⊤ : V) = ∅ := by
  simp [freeVariables, construction]

@[simp]
lemma freeVariables_falsum : freeVariables L (^⊥ : V) = ∅ := by
  simp [freeVariables, construction]

@[simp]
lemma freeVariables_and (hp : IsUFormula L p) (hq : IsUFormula L q) :
    freeVariables L (p ^⋏ q) = freeVariables L p ∪ freeVariables L q := by
  simp [freeVariables, hp, hq, construction]

@[simp]
lemma freeVariables_or (hp : IsUFormula L p) (hq : IsUFormula L q) :
    freeVariables L (p ^⋎ q) = freeVariables L p ∪ freeVariables L q := by
  simp [freeVariables, hp, hq, construction]

@[simp]
lemma freeVariables_all (hp : IsUFormula L p) : freeVariables L (^∀ p) = freeVariables L p := by
  simp [freeVariables, hp, construction]

@[simp]
lemma freeVariables_exs (hp : IsUFormula L p) : freeVariables L (^∃ p) = freeVariables L p := by
  simp [freeVariables, hp, construction]

@[simp]
lemma freeVariables_neg (hp : IsUFormula L p) : freeVariables L (neg L p) = freeVariables L p := by
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction' with
  | definable => definability
  | rel k R v hR hv =>
    simp [hR, hv]
  | nrel k R v hR hv =>
    simp [hR, hv]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  | or p q hp hq ihp ihq =>
    simp [hp, hq, hp.neg, hq.neg, ihp, ihq]
  | all p hp ih =>
    simp [hp, hp.neg, ih]
  | exs p hp ih =>
    simp [hp, hp.neg, ih]

/-- A coded formula has no free variables exactly when shifting its free variables leaves it
unchanged. -/
lemma shift_eq_self_iff (hp : IsUFormula L p) : shift L p = p ↔ freeVariables L p = ∅ := by
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction' with
  | definable => definability
  | rel k R v hR hv =>
    rw [shift_rel hR hv, freeVariables_rel hR hv, qqRel_inj, termShiftVec_eq_self_iff hv]
    simp
  | nrel k R v hR hv =>
    rw [shift_nrel hR hv, freeVariables_nrel hR hv, qqNRel_inj, termShiftVec_eq_self_iff hv]
    simp
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq =>
    rw [shift_and hp hq, freeVariables_and hp hq, qqAnd_inj, ihp, ihq]
    simp [mem_ext_iff, forall_and]
  | or p q hp hq ihp ihq =>
    rw [shift_or hp hq, freeVariables_or hp hq, qqOr_inj, ihp, ihq]
    simp [mem_ext_iff, forall_and]
  | all p hp ih =>
    rw [shift_all hp, freeVariables_all hp, qqAll_inj, ih]
  | exs p hp ih =>
    rw [shift_exs hp, freeVariables_exs hp, qqExs_inj, ih]

end Formulas

end FreeVariableSets

section FormulaFunctions

variable {d j k m n p q q₁ q₂ r t u v w R Z : V}

/-! ## Connectives, substitution and shift -/

lemma neg_ne_self (hp : IsUFormula L p) : neg L p ≠ p := by
  rcases hp.case with (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩ | rfl | rfl |
    ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · rw [neg_rel hR hv]; simp [qqRel, qqNRel]
  · rw [neg_nrel hR hv]; simp [qqRel, qqNRel]
  · rw [neg_verum]; simp [qqVerum, qqFalsum]
  · rw [neg_falsum]; simp [qqVerum, qqFalsum]
  · rw [neg_and hq hr]; simp [qqAnd, qqOr]
  · rw [neg_or hq hr]; simp [qqAnd, qqOr]
  · rw [neg_all hq]; simp [qqAll, qqExs]
  · rw [neg_ex hq]; simp [qqAll, qqExs]

lemma subst_subst_qVec_fvarVec (hZ : IsSemiformula ℒₒᵣ (m + 1) Z) (ht : IsSemiterm ℒₒᵣ 2 t) :
    subst ℒₒᵣ ?[t] (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec m)) Z) = subst ℒₒᵣ (t ∷ fvarVec m) Z := by
  have h₁ : IsSemitermVec ℒₒᵣ 1 2 (?[t] : V) := by simp [ht]
  have h₂ : IsSemitermVec ℒₒᵣ (m + 1) 1 (qVec ℒₒᵣ (fvarVec m)) := by
    simpa using (isSemitermVec_fvarVec m 0).qVec
  rw [substs_substs hZ h₁ h₂]
  congr 1
  have h₃ : IsUTermVec ℒₒᵣ m (fvarVec m) := (isSemitermVec_fvarVec m 0).isUTerm
  apply nth_ext' (m + 1) (by simp [(h₁.termSubstVec h₂).lh])
    (by simp)
  intro i hi
  rw [nth_termSubstVec h₂.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec]
  · replace hi : i < m := by simpa using hi
    simp [nth_qVec_succ h₃ hi, nth_fvarVec m i hi]

lemma substs1_subst_qVec (hw : IsSemitermVec L j 0 w)
    (hq : IsSemiformula L (j + 1) q) (ht : IsSemiterm L 0 t) :
    substs1 L t (subst L (qVec L w) q) = subst L (t ∷ w) q := by
  have h₁ : IsSemitermVec L 1 0 (?[t] : V) := by simp [ht]
  have h₂ : IsSemitermVec L (j + 1) 1 (qVec L w) := by simpa using hw.qVec
  rw [substs1, substs_substs hq h₁ h₂]
  congr 1
  apply nth_ext' (j + 1) (by simp [(h₁.termSubstVec h₂).lh]) (by simp [hw.lh])
  intro i hi
  rw [nth_termSubstVec h₂.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec]
  · replace hi : i < j := by simpa using hi
    rw [qVec, nth_adjoin_succ, hw.lh, nth_termBShiftVec hw.isUTerm hi,
      termBShift_zero (hw.nth hi), termSubst_eq_self (hw.nth hi) (by simp)]
    simp

lemma subst_congr (hp : IsSemiformula L m p) {k' w' : V}
    (hw : IsUTermVec L k w) (hw' : IsUTermVec L k' w') (hk : m ≤ k) (hk' : m ≤ k')
    (H : ∀ i < m, w.[i] = w'.[i]) : subst L w p = subst L w' p := by
  revert k k' w w'
  induction hp using IsSemiformula.pi1_structural_induction' with
  | definable => definability
  | rel m l R v hR hv =>
    intro k k' w w' _ _ _ _ H
    rw [substs_rel hR hv.isUTerm, substs_rel hR hv.isUTerm]
    apply congrArg (qqRel l R)
    apply nth_ext' l (by rw [len_termSubstVec hv.isUTerm]) (by rw [len_termSubstVec hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      termSubst_congr (hv.nth hi) H]
  | nrel m l R v hR hv =>
    intro k k' w w' _ _ _ _ H
    rw [substs_nrel hR hv.isUTerm, substs_nrel hR hv.isUTerm]
    apply congrArg (qqNRel l R)
    apply nth_ext' l (by rw [len_termSubstVec hv.isUTerm]) (by rw [len_termSubstVec hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv.isUTerm hi, nth_termSubstVec hv.isUTerm hi,
      termSubst_congr (hv.nth hi) H]
  | verum m => intro k k' w w' _ _ _ _ _; simp
  | falsum m => intro k k' w w' _ _ _ _ _; simp
  | and m p q hp hq ihp ihq =>
    intro k k' w w' hw hw' hk hk' H
    rw [substs_and hp.isUFormula hq.isUFormula, substs_and hp.isUFormula hq.isUFormula,
      ihp hw hw' hk hk' H, ihq hw hw' hk hk' H]
  | or m p q hp hq ihp ihq =>
    intro k k' w w' hw hw' hk hk' H
    rw [substs_or hp.isUFormula hq.isUFormula, substs_or hp.isUFormula hq.isUFormula,
      ihp hw hw' hk hk' H, ihq hw hw' hk hk' H]
  | all m p hp ih =>
    intro k k' w w' hw hw' hk hk' H
    rw [substs_all hp.isUFormula, substs_all hp.isUFormula,
      ih (hw.qVec) (hw'.qVec) (by simpa using hk) (by simpa using hk') (qVec_congr hw hw' hk hk' H)]
  | exs m p hp ih =>
    intro k k' w w' hw hw' hk hk' H
    rw [substs_ex hp.isUFormula, substs_ex hp.isUFormula,
      ih (hw.qVec) (hw'.qVec) (by simpa using hk) (by simpa using hk') (qVec_congr hw hw' hk hk' H)]

section connective

attribute [local simp] substs_rel substs_nrel substs_verum substs_falsum substs_and substs_or
  substs_all substs_ex

local macro "cases_uformula " hp:term : tactic =>
  `(tactic|
    (rcases ($hp).case with
        (⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | rfl | rfl | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp_all;
      all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]))

lemma exists_eq_or_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = q₁ ^⋎ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋎ p₂ ∧ subst L w p₁ = q₁ ∧ subst L w p₂ = q₂ := by
  cases_uformula hp

lemma exists_eq_and_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = q₁ ^⋏ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋏ p₂ ∧ subst L w p₁ = q₁ ∧ subst L w p₂ = q₂ := by
  cases_uformula hp

lemma exists_eq_all_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = ^∀ q) :
    ∃ p₁, p = ^∀ p₁ ∧ subst L (qVec L w) p₁ = q := by
  cases_uformula hp

lemma exists_eq_exs_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = ^∃ q) :
    ∃ p₁, p = ^∃ p₁ ∧ subst L (qVec L w) p₁ = q := by
  cases_uformula hp

lemma exists_eq_rel_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = ^rel k R v) :
    ∃ v', IsUTermVec L k v' ∧ p = ^rel k R v' ∧ termSubstVec L k w v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inl =>
    rw [substs_rel hR hv, qqRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma exists_eq_nrel_of_subst_eq (hp : IsUFormula L p) (h : subst L w p = ^nrel k R v) :
    ∃ v', IsUTermVec L k v' ∧ p = ^nrel k R v' ∧ termSubstVec L k w v' = v := by
  rcases hp.case with (⟨k', R', v', hR, hv, rfl⟩ | ⟨k', R', v', hR, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩)
  case inr.inl =>
    rw [substs_nrel hR hv, qqNRel_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    use v'
  all_goals simp_all
  all_goals simp_all [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs]

lemma exists_eq_or_of_shift_eq (hp : IsUFormula L p) (h : shift L p = q₁ ^⋎ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋎ p₂ ∧ shift L p₁ = q₁ ∧ shift L p₂ = q₂ := by
  cases_uformula hp

lemma exists_eq_and_of_shift_eq (hp : IsUFormula L p) (h : shift L p = q₁ ^⋏ q₂) :
    ∃ p₁ p₂, p = p₁ ^⋏ p₂ ∧ shift L p₁ = q₁ ∧ shift L p₂ = q₂ := by
  cases_uformula hp

lemma exists_eq_all_of_shift_eq (hp : IsUFormula L p) (h : shift L p = ^∀ q) :
    ∃ p₁, p = ^∀ p₁ ∧ shift L p₁ = q := by
  cases_uformula hp

lemma exists_eq_exs_of_shift_eq (hp : IsUFormula L p) (h : shift L p = ^∃ q) :
    ∃ p₁, p = ^∃ p₁ ∧ shift L p₁ = q := by
  cases_uformula hp

end connective

/-- Structural induction on one-variable formulas whose quantifier case instantiates the inner
bound variable with the free variable `^&(g (^∀ p))`. -/
@[elab_as_elim]
lemma IsSemiformula.sigma1_induction_fvar {g : V → V} (hg : 𝚺ᴬ₁-Function₁ g)
    {motive : (p : V) → IsSemiformula L 1 p → Prop}
    (definable : 𝚺ᴬ₁-Predicate fun p : V ↦ ∀ h : IsSemiformula L 1 p, motive p h)
    (rel : ∀ k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k 1 v),
      motive (^rel k r v) (by simp [hr, hv]))
    (nrel : ∀ k r v (hr : L.IsRel k r) (hv : IsSemitermVec L k 1 v),
      motive (^nrel k r v) (by simp [hr, hv]))
    (verum : motive ^⊤ (by simp)) (falsum : motive ^⊥ (by simp))
    (and : ∀ p q (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q),
      motive p hp → motive q hq → motive (p ^⋏ q) (by simp [hp, hq]))
    (or : ∀ p q (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q),
      motive p hp → motive q hq → motive (p ^⋎ q) (by simp [hp, hq]))
    (all : ∀ p (hp : IsSemiformula L 2 p),
      motive (Bootstrapping.subst L ?[^&(g (^∀ p)), ^#(0 : V)] p)
        (hp.subst (isSemitermVec_fvar_bvar _)) →
        motive (^∀ p) (by simpa [one_add_one_eq_two] using hp))
    (exs : ∀ p (hp : IsSemiformula L 2 p),
      motive (Bootstrapping.subst L ?[^&(g (^∃ p)), ^#(0 : V)] p)
        (hp.subst (isSemitermVec_fvar_bvar _)) →
        motive (^∃ p) (by simpa [one_add_one_eq_two] using hp))
    {p : V} (hp : IsSemiformula L 1 p) : motive p hp := by
  have hm : 𝚺ᴬ₁-Function₁[V] formulaComplexity L := inferInstance
  let f : V → V := fun p ↦ max p (Bootstrapping.subst L ?[^&(g p), ^#(0 : V)] (π₂ (p - 1)))
  have hf : 𝚺ᴬ₁-Function₁ f := by unfold f; definability
  have key (p : V) : ∀ hp : IsSemiformula L 1 p, motive p hp := by
    induction p using measured_bounded_sigma1_order_induction' (V := V) hm hf with
    | definable => exact definable
    | ind p ih =>
      intro hp
      rcases IsSemiformula.case_iff.mp hp with
        (⟨k, R, v, hR, hv, rfl⟩ | ⟨k, R, v, hR, hv, rfl⟩
          | rfl | rfl
          | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩
          | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩)
      · exact rel _ _ _ hR hv
      · exact nrel _ _ _ hR hv
      · exact verum
      · exact falsum
      · have ih₁ : motive p₁ h₁ :=
          ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
              (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
        have ih₂ : motive p₂ h₂ :=
          ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
              (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
        exact and _ _ h₁ h₂ ih₁ ih₂
      · have ih₁ : motive p₁ h₁ :=
          ih p₁ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
              (by simp [h₁.isUFormula, h₂.isUFormula]) h₁
        have ih₂ : motive p₂ h₂ :=
          ih p₂ (by simp only [le_sup_iff, f]; left; exact le_of_lt <| by simp)
              (by simp [h₁.isUFormula, h₂.isUFormula]) h₂
        exact or _ _ h₁ h₂ ih₁ ih₂
      · replace h₁ : IsSemiformula L 2 p₁ := by simpa [one_add_one_eq_two] using h₁
        have hw : IsSemitermVec L 2 1 (?[^&(g (^∀ p₁)), ^#(0 : V)] : V) :=
          isSemitermVec_fvar_bvar _
        have h₂ : IsSemiformula L 1 (Bootstrapping.subst L ?[^&(g (^∀ p₁)), ^#(0 : V)] p₁) :=
          h₁.subst hw
        exact all _ h₁ <| ih (Bootstrapping.subst L ?[^&(g (^∀ p₁)), ^#(0 : V)] p₁)
          (by simp only [le_sup_iff, f]; right; simp [qqAll])
          (by simp [fomulaComplexity_substs h₁ hw, h₁.isUFormula]) h₂
      · replace h₁ : IsSemiformula L 2 p₁ := by simpa [one_add_one_eq_two] using h₁
        have hw : IsSemitermVec L 2 1 (?[^&(g (^∃ p₁)), ^#(0 : V)] : V) :=
          isSemitermVec_fvar_bvar _
        have h₂ : IsSemiformula L 1 (Bootstrapping.subst L ?[^&(g (^∃ p₁)), ^#(0 : V)] p₁) :=
          h₁.subst hw
        exact exs _ h₁ <| ih (Bootstrapping.subst L ?[^&(g (^∃ p₁)), ^#(0 : V)] p₁)
          (by simp only [le_sup_iff, f]; right; simp [qqExs])
          (by simp [fomulaComplexity_substs h₁ hw, h₁.isUFormula]) h₂
  exact key p hp

lemma exists_map_qqConj {f : V → V} [𝚺ᴬ₁-Function₁ f]
    (hand : ∀ p q, IsUFormula L p → IsUFormula L q → f (p ^⋏ q) = f p ^⋏ f q) (hverum : f ^⊤ = ^⊤)
    (ps : V) (hps : ∀ i < len ps, IsSemiformula L n ps.[i]) :
    ∃ qs, len qs = len ps ∧ (∀ i < len ps, qs.[i] = f ps.[i]) ∧ f (^⋀ ps) = ^⋀ qs := by
  revert hps
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => intro _; use 0; simp [hverum]
  case adjoin p ps ih =>
    intro hps
    have h₁ : IsSemiformula L n p := by simpa using hps 0 (by simp)
    have h₂ : ∀ i < len ps, IsSemiformula L n ps.[i] := by
      intro i hi
      simpa using hps (i + 1) (by simpa using hi)
    obtain ⟨qs, hlen, hq, hsh⟩ := ih h₂
    use f p ∷ qs
    and_intros
    · simp [hlen]
    · intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp
      · simpa using hq i (by simpa using hi)
    · rw [qqConj_cons, qqConj_cons, hand p _ h₁.isUFormula (qqConj_semiformula.mpr h₂).isUFormula,
        hsh]

lemma shift_imp (hp : IsSemiformula L n p) (hq : IsSemiformula L n q) :
    shift L (imp L p q) = imp L (shift L p) (shift L q) := by
  unfold imp
  rw [shift_or hp.isUFormula.neg hq.isUFormula, shift_neg hp]

lemma subst_eq_self_of_le (hp : IsSemiformula L m p) (hw : IsUTermVec L k w)
    (hk : m ≤ k) (H : ∀ i < m, w.[i] = ^#i) : subst L w p = p := by
  have h₁ : IsSemitermVec L m m (bvarVec 0 m) := IsSemitermVec.bvarVec (by simp)
  calc subst L w p = subst L (bvarVec 0 m) p := by
        apply subst_congr hp hw h₁.isUTerm hk le_rfl
        intro i hi
        rw [H i hi, nth_bvarVec _ _ _ hi, zero_add]
    _ = p := subst_eq_self hp h₁ fun i hi ↦ by rw [nth_bvarVec _ _ _ hi, zero_add]

lemma subst_imp (hw : IsSemitermVec L n m w) (hp : IsSemiformula L n p)
    (hq : IsSemiformula L n q) : subst L w (imp L p q) = imp L (subst L w p) (subst L w q) := by
  unfold imp
  rw [substs_or hp.isUFormula.neg hq.isUFormula, substs_neg hp hw]

lemma substs1_subst_fvar_bvar (ht : IsSemiterm L 0 t) (hq : IsSemiformula L 2 q) :
    substs1 L t (subst L ?[^&u, ^#(0 : V)] q) = substs1 L (^&u) (subst L ?[^#(0 : V), t] q) := by
  have h₁ : IsSemitermVec L 2 1 (?[^&u, ^#(0 : V)] : V) := isSemitermVec_fvar_bvar u
  have h₂ : IsSemitermVec L 1 0 (?[t] : V) := by simp [ht]
  have h₃ : IsSemitermVec L 2 1 (?[^#(0 : V), t] : V) := by
    simp [IsSemiterm.of_zero ht]
  have h₄ : IsSemitermVec L 1 1 (?[^&u] : V) := by simp
  have h₅ : termSubstVec L 2 (?[t] : V) (?[^&u, ^#(0 : V)] : V) =
      termSubstVec L 2 (?[^&u] : V) (?[^#(0 : V), t] : V) := by
    simp [termSubstVec_cons₂ (t₁ := ^#(0 : V)) (by simp) ht.isUTerm, termSubst_zero ht]
  unfold substs1
  rw [substs_substs hq h₂ h₁, substs_substs hq h₄ h₃, h₅]

lemma subst_iff (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q) (hw : IsSemitermVec L 1 m w) :
    subst L w (iff L p q) = iff L (subst L w p) (subst L w q) := by
  have hpq : IsUFormula L (neg L p ^⋎ q) := (IsSemiformula.imp.mpr ⟨hp, hq⟩).isUFormula
  have hqp : IsUFormula L (neg L q ^⋎ p) := (IsSemiformula.imp.mpr ⟨hq, hp⟩).isUFormula
  unfold iff imp
  rw [substs_and hpq hqp, substs_or hp.isUFormula.neg hq.isUFormula,
    substs_or hq.isUFormula.neg hp.isUFormula, substs_neg hp hw, substs_neg hq hw]

lemma substs1_and (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q) :
    substs1 L t (p ^⋏ q) = substs1 L t p ^⋏ substs1 L t q := by
  exact substs_and hp.isUFormula hq.isUFormula

lemma substs1_or (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q) :
    substs1 L t (p ^⋎ q) = substs1 L t p ^⋎ substs1 L t q := by
  exact substs_or hp.isUFormula hq.isUFormula

lemma pi2_qqAll_sub_one (q : V) : π₂ ((^∀ q) - 1) = q := by
  simp [qqAll]

lemma pi2_qqExs_sub_one (q : V) : π₂ ((^∃ q) - 1) = q := by
  simp [qqExs]

lemma shift_substs1_qqFvar (hp : IsSemiformula L 1 p) :
    shift L (substs1 L (^&j) p) = substs1 L (^&(j + 1)) (shift L p) := by
  have hv : IsSemitermVec L 1 (0 : V) ?[^&j] := by simp
  rw [substs1, shift_substs hp hv]
  congr 1
  apply nth_ext' 1 (by simp) (by simp)
  intro i hi
  rcases (show i = 0 by simpa using hi)
  simp

section sentence

variable (L)

/-- `p` codes a semisentence: a semiformula with `n` bound variables and no free variables. -/
def _root_.FFL.FirstOrder.Language.IsSemisentence (n p : V) : Prop :=
  IsSemiformula L n p ∧ freeVariables L p = ∅

/-- `p` codes a sentence: a formula with neither bound nor free variables left over. -/
abbrev _root_.FFL.FirstOrder.Language.IsSentence (p : V) : Prop := L.IsSemisentence 0 p

noncomputable def isSemisentence : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “n p. !(isSemiformula L).sigma n p ∧ !(freeVariablesGraph L) 0 p”)
  (.mkPi “n p. !(isSemiformula L).pi n p ∧ ∀ y, !(freeVariablesGraph L) y p → y = 0”)

instance _root_.FFL.FirstOrder.Language.IsSemisentence.defined :
    𝚫ᴬ₁-Relation (L.IsSemisentence (V := V)) via isSemisentence L := .mk <| by
  constructor
  · intro v
    simp [isSemisentence, Bounding.HierarchySymbol.Semiformula.val_sigma, IsSemiformula.defined.iff,
      freeVariables.defined.iff, eq_comm]
  · intro v
    simp [isSemisentence, Bounding.HierarchySymbol.Semiformula.val_sigma, IsSemiformula.defined.iff,
      freeVariables.defined.iff, Language.IsSemisentence, emptyset_def, eq_comm]

instance _root_.FFL.FirstOrder.Language.IsSemisentence.definable :
    𝚫ᴬ₁-Relation (L.IsSemisentence (V := V)) :=
  (Language.IsSemisentence.defined (L := L) (V := V)).to_definable

instance _root_.FFL.FirstOrder.Language.IsSemisentence.definable' {m : ℕ} {Γ : SigmaPiDelta} :
    Γᴬ_[m + 1]-Relation (L.IsSemisentence (V := V)) :=
  (Language.IsSemisentence.definable (L := L) (V := V)).of_deltaOne

noncomputable def isSentence : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “p. !(isSemisentence L).sigma 0 p”)
  (.mkPi “p. !(isSemisentence L).pi 0 p”)

variable {L}

instance _root_.FFL.FirstOrder.Language.IsSentence.defined :
    𝚫ᴬ₁-Predicate (L.IsSentence (V := V)) via isSentence L := .mk <| by
  constructor
  · intro v
    simp [isSentence, Bounding.HierarchySymbol.Semiformula.val_sigma]
  · intro v
    simp [isSentence, Bounding.HierarchySymbol.Semiformula.val_sigma]

lemma isSentence_sigma_iff (p : V) : V ⊧/![p] (isSentence L).sigma.val ↔ L.IsSentence p := by
  simp [isSentence, Bounding.HierarchySymbol.Semiformula.val_sigma]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.isSemiformula
    (h : L.IsSemisentence n p) : IsSemiformula L n p := h.1

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.freeVariables_eq
    (h : L.IsSemisentence n p) : freeVariables L p = ∅ := h.2

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.shift_eq (h : L.IsSemisentence n p) :
    shift L p = p :=
  (shift_eq_self_iff h.isSemiformula.isUFormula).mpr h.freeVariables_eq

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.of_shift_eq
    (hp : IsSemiformula L n p) (h : shift L p = p) : L.IsSemisentence n p :=
  ⟨hp, (shift_eq_self_iff hp.isUFormula).mp h⟩

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.quote {n : ℕ} (σ : Semisentence L n) :
    L.IsSemisentence (n : V) ⌜σ⌝ :=
  .of_shift_eq (Sentence.quote_isSemiformula σ) (Semisentence.shift_quote σ)

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.sound {n p : ℕ} (h : L.IsSemisentence n p) :
    ∃ σ : Semisentence L n, ⌜σ⌝ = p := by
  obtain ⟨φ, rfl⟩ := IsSemiformula.sound h.isSemiformula
  have h₁ : Rewriting.shift φ = φ := by simpa [← Semiformula.quote_shift] using h.shift_eq
  use φ.toEmpty (Semiformula.freeVariables_eq_empty_of_shift_eq h₁)
  simp [Sentence.quote_def]

/-- A standard element coding a semisentence is the code of one. -/
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.sound_natCast {n p : ℕ}
    (h : L.IsSemisentence (n : V) p) : ∃ σ : Semisentence L n, ⌜σ⌝ = p :=
  Language.IsSemisentence.sound <| (Defined.shigmaOne_absolute V (Language.IsSemisentence.defined L)
    (Language.IsSemisentence.defined L) ![n, p]).mpr h

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSentence.quote (σ : Sentence L) :
    L.IsSentence (⌜σ⌝ : V) :=
  .of_shift_eq (Sentence.quote_isSemiformula₀ σ) (Semisentence.shift_quote σ)

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.verum (n : V) : L.IsSemisentence n ^⊤ := by
  simp [Language.IsSemisentence]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.falsum (n : V) : L.IsSemisentence n ^⊥ := by
  simp [Language.IsSemisentence]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.and_iff :
    L.IsSemisentence n (p ^⋏ q) ↔ L.IsSemisentence n p ∧ L.IsSemisentence n q := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp h.isSemiformula
    have hs := h.shift_eq
    rw [shift_and hp.isUFormula hq.isUFormula, qqAnd_inj] at hs
    exact ⟨.of_shift_eq hp hs.1, .of_shift_eq hq hs.2⟩
  · rintro ⟨hp, hq⟩
    apply Language.IsSemisentence.of_shift_eq (by simp [hp.isSemiformula, hq.isSemiformula])
    rw [shift_and hp.isSemiformula.isUFormula hq.isSemiformula.isUFormula, hp.shift_eq, hq.shift_eq]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.or_iff :
    L.IsSemisentence n (p ^⋎ q) ↔ L.IsSemisentence n p ∧ L.IsSemisentence n q := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp h.isSemiformula
    have hs := h.shift_eq
    rw [shift_or hp.isUFormula hq.isUFormula, qqOr_inj] at hs
    exact ⟨.of_shift_eq hp hs.1, .of_shift_eq hq hs.2⟩
  · rintro ⟨hp, hq⟩
    apply Language.IsSemisentence.of_shift_eq (by simp [hp.isSemiformula, hq.isSemiformula])
    rw [shift_or hp.isSemiformula.isUFormula hq.isSemiformula.isUFormula, hp.shift_eq, hq.shift_eq]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.all_iff :
    L.IsSemisentence n (^∀ p) ↔ L.IsSemisentence (n + 1) p := by
  unfold Language.IsSemisentence
  rw [IsSemiformula.all]
  apply and_congr_right
  intro hp
  rw [freeVariables_all hp.isUFormula]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.exs_iff :
    L.IsSemisentence n (^∃ p) ↔ L.IsSemisentence (n + 1) p := by
  unfold Language.IsSemisentence
  rw [IsSemiformula.exs]
  apply and_congr_right
  intro hp
  rw [freeVariables_exs hp.isUFormula]

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.neg_iff :
    L.IsSemisentence n (neg L p) ↔ L.IsSemisentence n p := by
  unfold Language.IsSemisentence
  rw [IsSemiformula.neg_iff]
  apply and_congr_right
  intro hp
  rw [freeVariables_neg hp.isUFormula]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.subst (hp : L.IsSemisentence n p)
    (hw : IsSemitermVec L n m w) (hws : termShiftVec L n w = w) :
    L.IsSemisentence m (subst L w p) :=
  .of_shift_eq (hp.isSemiformula.subst hw) <| by
    rw [shift_substs hp.isSemiformula hw, hp.shift_eq, hws]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.substs1_numeral {p : V}
    (hp : (ℒₒᵣ).IsSemisentence 1 p) (a : V) :
    (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (Arithmetic.numeral a) p) :=
  hp.subst (by simp) (by simp [Arithmetic.numeral_shift])

@[simp]
lemma _root_.FFL.FirstOrder.Language.IsSemisentence.imp_iff :
    L.IsSemisentence n (imp L p q) ↔ L.IsSemisentence n p ∧ L.IsSemisentence n q := by
  simp [imp]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.qqConj (ps : V)
    (h : ∀ i < len ps, L.IsSemisentence n ps.[i]) : L.IsSemisentence n (^⋀ ps) := by
  revert h
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin p ps ih =>
    intro h
    rw [qqConj_cons, Language.IsSemisentence.and_iff]
    exact ⟨by simpa using h 0 (by simp), ih fun i hi ↦ by simpa using h (i + 1) (by simpa using hi)⟩

end sentence

lemma shift_neg_substs1_qqFvar (hd : L.IsSemisentence 1 d) :
    shift L (neg L (substs1 L (^&j) d)) = neg L (substs1 L (^&(j + 1)) d) := by
  rw [shift_neg (IsSemiformula.substs1 (n := 0) (by simp) hd.isSemiformula),
    shift_substs1_qqFvar hd.isSemiformula, hd.shift_eq]

/-! ## Blocks of universal quantifiers -/

lemma qqAlls_add (p a b : V) : qqAlls p (a + b) = qqAlls (qqAlls p a) b := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ b ih => rw [← add_assoc, qqAlls_succ, qqAlls_succ, ih]

lemma shift_qqAlls (hp : IsUFormula L p) (k : V) : shift L (qqAlls p k) = qqAlls (shift L p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqAlls_succ, shift_all (isUFormula_qqAlls.mpr hp), ih, qqAlls_succ]

/-- Substituting terms `w` without bound variables for the outermost bound variables of a block of
`k` universal quantifiers: inside the block they become `w'`, which keeps the `k` variables bound
by the block and continues with `w`. -/
lemma subst_qqAlls {w' : V} (hw : IsSemitermVec L (len w) 0 w) (hp : IsUFormula L p)
    (hl : len w' = k + len w) (h₁ : ∀ i < k, w'.[i] = ^#i) (h₂ : ∀ i < len w, w'.[k + i] = w.[i]) :
    subst L w (qqAlls p k) = qqAlls (subst L w' p) k := by
  induction k using ISigma1.pi1_succ_induction generalizing p w'
  · definability
  case zero =>
    have : w' = w := nth_ext' (len w) (by simpa using hl) rfl fun i hi ↦ by simpa using h₂ i hi
    simp [this]
  case succ k ih =>
    obtain ⟨v, hvl, hv₁, hvk⟩ := exists_vec_bvar_append w k
    have hvu : IsUTermVec L (len v) v := ⟨rfl, fun i hi ↦ by
      rcases lt_or_ge i k with hik | hik
      · simp [hv₁ i hik]
      · obtain ⟨j, rfl⟩ := exists_add_of_le hik
        have hj : j < len w := by simpa [hvl] using hi
        simpa [hvk j hj] using (hw.nth hj).isUTerm⟩
    have hqv : qVec L v = w' := by
      apply nth_ext' (k + len w + 1) (by rw [len_qVec hvu, hvl]) (by rw [hl, add_right_comm])
      intro i hi
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · simp [qVec, h₁ 0 (by simp)]
      · have hi' : i < len v := by simpa [hvl] using hi
        rw [qVec, nth_adjoin_succ, nth_termBShiftVec hvu hi']
        rcases lt_or_ge i k with hik | hik
        · rw [hv₁ i hik, termBShift_bvar, h₁ (i + 1) (by simpa using hik)]
        · obtain ⟨j, rfl⟩ := exists_add_of_le hik
          have hj : j < len w := by simpa [hvl] using hi'
          rw [hvk j hj, termBShift_zero (hw.nth hj), ← h₂ j hj, add_right_comm]
    rw [qqAlls_succ', ih (by simpa using hp) hvl hv₁ hvk, substs_all hp,
      ← qqAlls_succ', hqv]

lemma free_qqAlls (hp : IsUFormula L p) (hl : len w = k + 1)
    (h₁ : ∀ i < k, w.[i] = ^#i) (h₂ : w.[k] = ^&0) :
    free L (qqAlls p k) = qqAlls (subst L w (shift L p)) k := by
  rw [free, substs1, shift_qqAlls hp]
  apply subst_qqAlls (by simp) hp.shift (by simpa using hl) h₁
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using h₂

/-! ## Blocks of existential quantifiers -/

def qqExss.blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = x”
  succ := .mkSigma “y ih n x. !qqExsDef y ih”

noncomputable def qqExss.construction : PR.Construction V qqExss.blueprint where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ ^∃ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, qqExs]

/-- `qqExss p k = ^∃ ^∃ ⋯ ^∃ p`, with `k` existential quantifiers. -/
noncomputable def qqExss (p k : V) : V := qqExss.construction.result ![p] k

@[simp]
lemma qqExss_zero (p : V) : qqExss p 0 = p := by simp [qqExss, qqExss.construction]

@[simp]
lemma qqExss_succ (p k : V) : qqExss p (k + 1) = ^∃ (qqExss p k) := by
  simp [qqExss, qqExss.construction]

def _root_.FFL.FirstOrder.Arithmetic.qqExssDef : 𝚺ᴬ₁.Semisentence 3 :=
  qqExss.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance qqExss.defined : 𝚺ᴬ₁-Function₂ (qqExss : V → V → V) via qqExssDef := .mk
  fun v ↦ by simp [qqExss.construction.result_defined_iff, qqExssDef]; rfl

instance qqExss.definable : 𝚺ᴬ₁-Function₂ (qqExss : V → V → V) := qqExss.defined.to_definable

instance qqExss.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Function₂ (qqExss : V → V → V) := qqExss.definable.of_sigmaOne

lemma qqExss_exs (p k : V) : qqExss (^∃ p) k = ^∃ (qqExss p k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqExss_succ, ih, qqExss_succ]

lemma qqExss_succ' (p k : V) : qqExss p (k + 1) = qqExss (^∃ p) k := by
  rw [qqExss_succ, qqExss_exs]

@[simp]
lemma isUFormula_qqExss : IsUFormula L (qqExss p k) ↔ IsUFormula L p := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqExss_succ, IsUFormula.ex, ih]

lemma shift_qqExss (hp : IsUFormula L p) (k : V) : shift L (qqExss p k) = qqExss (shift L p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => rw [qqExss_succ, shift_exs (isUFormula_qqExss.mpr hp), ih, qqExss_succ]

lemma neg_qqAlls (hp : IsUFormula L p) (k : V) : neg L (qqAlls p k) = qqExss (neg L p) k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ, neg_all (isUFormula_qqAlls.mpr hp), ih, qqExss_succ]

lemma IsSemiformula.qqExss (h : IsSemiformula L (n + k) p) : IsSemiformula L n (qqExss p k) := by
  induction k using ISigma1.pi1_succ_induction generalizing n
  · definability
  case zero => simpa using h
  case succ k ih =>
    rw [qqExss_succ, IsSemiformula.exs]
    exact ih (by rwa [add_right_comm, add_assoc])

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.qqExss (h : L.IsSemisentence (n + k) p) :
    L.IsSemisentence n (qqExss p k) :=
  .of_shift_eq (IsSemiformula.qqExss h.isSemiformula) <| by
    rw [shift_qqExss h.isSemiformula.isUFormula, h.shift_eq]

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.qqAlls (h : L.IsSemisentence (n + k) p) :
    L.IsSemisentence n (qqAlls p k) :=
  .of_shift_eq (IsSemiformula.qqAlls h.isSemiformula) <| by
    rw [shift_qqAlls h.isSemiformula.isUFormula, h.shift_eq]

lemma qqExss_inj (hp : ∀ a, p ≠ ^∃ a) (hq : ∀ a, q ≠ ^∃ a)
    (h : qqExss p m = qqExss q n) : m = n ∧ p = q := by
  induction m using ISigma1.pi1_succ_induction generalizing n
  · definability
  case zero =>
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · simpa using h
    · exact absurd (by simpa using h) (hp _)
  case succ m ih =>
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · exact absurd (by simpa using h.symm) (hq _)
    · obtain ⟨rfl, rfl⟩ := ih (by simpa using h)
      exact ⟨rfl, rfl⟩

/-- Instantiating the outermost quantifier of `qqExss q r` with a closed term `t` instantiates the
outermost bound variable `^#r` of `q`, where `v` is the vector `^#0, …, ^#(r - 1), t`. -/
lemma substs1_qqExss {t q v r : V} (ht : IsSemiterm ℒₒᵣ 0 t) (hq : IsSemiformula ℒₒᵣ (r + 1) q)
    (hv : len v = r + 1) (hvb : ∀ i < r, v.[i] = ^#i) (hvr : v.[r] = t) :
    substs1 ℒₒᵣ t (qqExss q r) = qqExss (subst ℒₒᵣ v q) r := by
  induction r using ISigma1.pi1_succ_induction generalizing q v
  · definability
  case zero =>
    have : v = ?[t] := nth_ext' 1 (by simpa using hv) (by simp) (by
      intro i hi
      obtain rfl : i = 0 := by simpa using hi
      simpa using hvr)
    simp [substs1, this]
  case succ r ih =>
    obtain ⟨v', hv'l, hv'b, hv'r⟩ := exists_vec_bvar_term r t
    have hv'u : IsUTermVec ℒₒᵣ (r + 1) v' := by
      constructor
      · exact hv'l.symm
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
      · simp [hv'b i hir]
      · simpa [hv'r] using ht.isUTerm
    have hqv : qVec ℒₒᵣ v' = v := by
      apply nth_ext' (r + 1 + 1) (len_qVec hv'u) hv
      intro i hi
      rcases zero_or_succ i with rfl | ⟨i, rfl⟩
      · simp [qVec, hvb 0 (by simp)]
      · replace hi : i < r + 1 := by simpa using hi
        rw [qVec, nth_adjoin_succ, hv'l, nth_termBShiftVec hv'u hi]
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hir | rfl
        · simp [hv'b i hir, hvb (i + 1) (by simpa using hir)]
        · rw [hv'r, termBShift_zero ht, hvr]
    rw [qqExss_succ', ih (by simpa using hq) hv'l hv'b hv'r, substs_ex hq.isUFormula, qqExss_exs,
      ← qqExss_succ, hqv]

lemma subst_qqAlls_vec (hw : IsSemitermVec L n m w) (hp : IsUFormula L p)
    (hv : IsSemitermVec L (n + k) (m + k) v) (h₁ : ∀ i < k, v.[i] = ^#i)
    (h₂ : ∀ j < n, v.[k + j] = termSubst L (bvarVec k m) w.[j]) :
    subst L w (qqAlls p k) = qqAlls (subst L v p) k := by
  induction k using ISigma1.pi1_succ_induction generalizing p v
  · definability
  case zero =>
    have hvw : v = w := nth_ext' n (by simpa using hv.lh) hw.lh fun i hi ↦ by
      simpa [termSubst_bvarVec_zero (hw.nth hi)] using h₂ i hi
    rw [qqAlls_zero, qqAlls_zero, hvw]
  case succ k ih =>
    obtain ⟨v', hv', hv'₁, hv'₂⟩ := exists_vec_shift hw k
    have hqv : qVec L v' = v := by
      have hl : len (qVec L v') = len v := by rw [len_qVec hv'.isUTerm, hv.lh, add_assoc]
      apply nth_ext' (len v) hl rfl
      intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · rw [nth_qVec_zero, h₁ 0 (by simp)]
      · rcases lt_or_ge i k with hik | hik
        · rw [nth_qVec_succ hv'.isUTerm (lt_of_lt_of_le hik le_add_self), hv'₁ i hik,
            termBShift_bvar, h₁ (i + 1) (by simpa using hik)]
        · obtain ⟨j, rfl⟩ := exists_add_of_le hik
          have hj : j < n := by
            have e : n + (k + 1) = k + (n + 1) := by rw [← add_assoc, add_comm n k, add_assoc]
            rw [hv.lh, e, add_assoc k j 1] at hi
            exact (add_lt_add_iff_right 1).mp ((add_lt_add_iff_left k).mp hi)
          have hkj : k + j < n + k := by
            rw [add_comm n k]
            exact (add_lt_add_iff_left k).mpr hj
          rw [nth_qVec_succ hv'.isUTerm hkj, hv'₂ j hj, termBShift_termSubst_bvarVec k (hw.nth hj),
            show k + j + 1 = k + 1 + j by simp only [add_assoc, add_comm, add_left_comm], h₂ j hj]
    rw [qqAlls_succ' p k, qqAlls_succ' (subst L v p) k,
      ih (IsUFormula.all.mpr hp) hv' hv'₁ hv'₂, substs_all hp, hqv]

end FormulaFunctions

section FormulaHierarchy

variable {Γ Γ' : Polarity} {s s' : ℕ} {θ θ' : V} {a c k m n p q r t u v w : V}

open Arithmetic (qqNLT)

/-! ## Substitution -/

lemma IsUFormula.rel_cases (h : IsUFormula ℒₒᵣ (^rel k r v)) :
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^rel k r v = t ^= u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^rel k r v = t ^< u) := by
  obtain ⟨hr, hv⟩ := IsUFormula.rel.mp h
  rcases Arithmetic.isRel_iff_LOR.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
  · exact Or.inl ⟨a, b, ha, hb, rfl⟩
  · exact Or.inr ⟨a, b, ha, hb, rfl⟩

lemma IsUFormula.nrel_cases (h : IsUFormula ℒₒᵣ (^nrel k r v)) :
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^nrel k r v = t ^≠ u) ∨
    (∃ t u, IsUTerm ℒₒᵣ t ∧ IsUTerm ℒₒᵣ u ∧ ^nrel k r v = qqNLT t u) := by
  obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp h
  rcases Arithmetic.isRel_iff_LOR.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    obtain ⟨a, b, ha, hb, rfl⟩ := IsUTermVec.two_iff.mp hv
  · exact Or.inl ⟨a, b, ha, hb, rfl⟩
  · exact Or.inr ⟨a, b, ha, hb, rfl⟩

lemma IsSemiformula.of_qqBall (ht : IsUTerm ℒₒᵣ t)
    (h : IsSemiformula ℒₒᵣ n (qqBall (termBShift ℒₒᵣ t) p)) :
    IsSemiterm ℒₒᵣ n t ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
  have h' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
    simpa [qqBall, Arithmetic.qqNLT] using h
  exact ⟨h'.1.of_termBShift ht, h'.2⟩

lemma IsSemiformula.of_qqBex (ht : IsUTerm ℒₒᵣ t)
    (h : IsSemiformula ℒₒᵣ n (qqBex (termBShift ℒₒᵣ t) p)) :
    IsSemiterm ℒₒᵣ n t ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
  have h' : IsSemiterm ℒₒᵣ (n + 1) (termBShift ℒₒᵣ t) ∧ IsSemiformula ℒₒᵣ (n + 1) p := by
    simpa [qqBex, Arithmetic.qqLT] using h
  exact ⟨h'.1.of_termBShift ht, h'.2⟩

section

variable (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u)
include ht hu

lemma subst_qqEQ : subst ℒₒᵣ w (t ^= u) = termSubst ℒₒᵣ w t ^= termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqEQ, ht, hu]

lemma subst_qqNEQ : subst ℒₒᵣ w (t ^≠ u) = termSubst ℒₒᵣ w t ^≠ termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqNEQ, ht, hu]

lemma subst_qqLT : subst ℒₒᵣ w (t ^< u) = termSubst ℒₒᵣ w t ^< termSubst ℒₒᵣ w u := by
  simp [Arithmetic.qqLT, ht, hu]

lemma subst_qqNLT :
    subst ℒₒᵣ w (qqNLT t u) = qqNLT (termSubst ℒₒᵣ w t) (termSubst ℒₒᵣ w u) := by
  simp [Arithmetic.qqNLT, ht, hu]

end

section

variable (hw : IsSemitermVec ℒₒᵣ n m w) (ht : IsSemiterm ℒₒᵣ n t)
  (hp : IsUFormula ℒₒᵣ p)
include hw ht hp

lemma subst_qqBall :
    subst ℒₒᵣ w (qqBall (termBShift ℒₒᵣ t) p) =
      qqBall (termBShift ℒₒᵣ (termSubst ℒₒᵣ w t)) (subst ℒₒᵣ (qVec ℒₒᵣ w) p) := by
  have hbt : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht.isUTerm.termBShift
  have hlt : IsUFormula ℒₒᵣ (qqNLT (^#0 : V) (termBShift ℒₒᵣ t)) := by simp [Arithmetic.qqNLT, hbt]
  rw [qqBall, substs_all (by simp [hlt, hp]), substs_or hlt hp, subst_qqNLT (by simp) hbt,
    substs_qVec_bShift ht hw]
  simp [qVec, qqBall]

lemma subst_qqBex :
    subst ℒₒᵣ w (qqBex (termBShift ℒₒᵣ t) p) =
      qqBex (termBShift ℒₒᵣ (termSubst ℒₒᵣ w t)) (subst ℒₒᵣ (qVec ℒₒᵣ w) p) := by
  have hbt : IsUTerm ℒₒᵣ (termBShift ℒₒᵣ t) := ht.isUTerm.termBShift
  have hlt : IsUFormula ℒₒᵣ ((^#0 : V) ^< termBShift ℒₒᵣ t) := by simp [Arithmetic.qqLT, hbt]
  rw [qqBex, substs_ex (by simp [hlt, hp]), substs_and hlt hp, subst_qqLT (by simp) hbt,
    substs_qVec_bShift ht hw]
  simp [qVec, qqBex]

end

lemma IsBounded.subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded p) : IsBounded (subst ℒₒᵣ w p) := by
  induction h using IsBounded.induction' 𝚷 generalizing n m w with
  | definable => definability
  | verum => simp
  | falsum => simp
  | rel k r v =>
    obtain ⟨hr, hv⟩ := IsUFormula.rel.mp hp.isUFormula
    simp [hr, hv]
  | nrel k r v =>
    obtain ⟨hr, hv⟩ := IsUFormula.nrel.mp hp.isUFormula
    simp [hr, hv]
  | and p q _ _ ihp ihq =>
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hp
    rw [substs_and hp.isUFormula hq.isUFormula]
    exact IsBounded.and_iff.mpr ⟨ihp hw hp, ihq hw hq⟩
  | or p q _ _ ihp ihq =>
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hp
    rw [substs_or hp.isUFormula hq.isUFormula]
    exact IsBounded.or_iff.mpr ⟨ihp hw hp, ihq hw hq⟩
  | ball t q ht _ ih =>
    obtain ⟨ht', hq⟩ := hp.of_qqBall ht
    rw [subst_qqBall hw ht' hq.isUFormula]
    exact IsBounded.ball (hw.termSubst ht').isUTerm (ih hw.qVec hq)
  | bex t q ht _ ih =>
    obtain ⟨ht', hq⟩ := hp.of_qqBex ht
    rw [subst_qqBex hw ht' hq.isUFormula]
    exact IsBounded.bex (hw.termSubst ht').isUTerm (ih hw.qVec hq)

lemma subst_qVec_subst_bvarVec_one (hθ : IsSemiformula ℒₒᵣ n θ) (hw : IsSemitermVec ℒₒᵣ n 0 w) :
    subst ℒₒᵣ (qVec ℒₒᵣ w) (subst ℒₒᵣ (bvarVec 1 n) θ) = subst ℒₒᵣ w θ := by
  have hb : IsSemitermVec ℒₒᵣ n (n + 1) (bvarVec 1 n) := IsSemitermVec.bvarVec (by rw [add_comm])
  rw [substs_substs hθ hw.qVec hb]
  congr 1
  apply nth_ext' n (by simp [hb.isUTerm]) hw.lh
  intro i hi
  rw [nth_termSubstVec hb.isUTerm hi, nth_bvarVec 1 n i hi, termSubst_bvar, add_comm,
    nth_qVec_succ hw.isUTerm hi, termBShift_zero (hw.nth hi)]

/-! ## Formulas of complexity zero -/

lemma IsUFormula.isBounded_of_formulaComplexity_eq_zero (hp : IsUFormula ℒₒᵣ p)
    (h : formulaComplexity ℒₒᵣ p = 0) : IsBounded p := by
  rcases hp.case with (⟨k, R, v, -, -, rfl⟩ | ⟨k, R, v, -, -, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩) <;>
    simp_all

lemma IsUFormula.cases_of_formulaComplexity_ne_zero (hp : IsUFormula ℒₒᵣ p)
    (h : formulaComplexity ℒₒᵣ p ≠ 0) :
    (∃ q r, IsUFormula ℒₒᵣ q ∧ IsUFormula ℒₒᵣ r ∧ p = q ^⋏ r) ∨
    (∃ q r, IsUFormula ℒₒᵣ q ∧ IsUFormula ℒₒᵣ r ∧ p = q ^⋎ r) ∨
    (∃ q, IsUFormula ℒₒᵣ q ∧ p = ^∀ q) ∨ (∃ q, IsUFormula ℒₒᵣ q ∧ p = ^∃ q) := by
  rcases hp.case with (⟨k, R, v, -, -, rfl⟩ | ⟨k, R, v, -, -, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, p₂, hp₁, hp₂, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩) <;>
    simp_all

/-! ## Prenex decompositions -/

@[simp]
lemma isUFormula_qqToPrenex : IsUFormula ℒₒᵣ (qqToPrenex Γ s θ) ↔ IsUFormula ℒₒᵣ θ := by
  induction s generalizing Γ <;> simp [*]

@[simp]
lemma isSemiformula_qqToPrenex :
    IsSemiformula ℒₒᵣ n (qqToPrenex Γ s θ) ↔ IsSemiformula ℒₒᵣ (n + s) θ := by
  induction s generalizing Γ n with
  | zero => simp
  | succ s ih => cases Γ <;> simp [ih, add_assoc, add_comm (1 : V)]

lemma neg_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    neg ℒₒᵣ (qqToPrenex Γ s θ) = qqToPrenex Γ.alt s (neg ℒₒᵣ θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => simp [neg_qqQuant (isUFormula_qqToPrenex.mpr hθ), ih]

lemma subst_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    subst ℒₒᵣ w (qqToPrenex Γ s θ) = qqToPrenex Γ s (subst ℒₒᵣ ((qVec ℒₒᵣ)^[s] w) θ) := by
  induction s generalizing Γ w with
  | zero => simp
  | succ s ih =>
    cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih, Function.iterate_succ_apply]

lemma IsSemitermVec.iterate_qVec (hw : IsSemitermVec ℒₒᵣ n m w) (s : ℕ) :
    IsSemitermVec ℒₒᵣ (n + s) (m + s) ((Bootstrapping.qVec ℒₒᵣ)^[s] w) := by
  induction s generalizing n m w with
  | zero => simpa using hw
  | succ s ih =>
    simpa [Function.iterate_succ_apply, add_assoc, add_comm (1 : V)] using ih hw.qVec

lemma IsPrenexHierarchy.subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsPrenexHierarchy Γ s p) :
    IsPrenexHierarchy Γ s (subst ℒₒᵣ w p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθs : IsSemiformula ℒₒᵣ (n + s) θ := isSemiformula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr
    ⟨_, subst_qqToPrenex hθs.isUFormula, hθ.subst (hw.iterate_qVec s) hθs⟩

lemma shift_qqToPrenex (hθ : IsUFormula ℒₒᵣ θ) :
    shift ℒₒᵣ (qqToPrenex Γ s θ) = qqToPrenex Γ s (shift ℒₒᵣ θ) := by
  induction s generalizing Γ with
  | zero => simp
  | succ s ih => cases Γ <;> simp [isUFormula_qqToPrenex.mpr hθ, ih]

lemma exists_qqToPrenex_succ_eq (Γ : Polarity) (s : ℕ) (θ : V) :
    ∃ Γ', qqToPrenex Γ (s + 1) θ = qqToPrenex Γ s (qqQuant Γ' θ) := by
  induction s generalizing Γ with
  | zero => exact ⟨Γ, rfl⟩
  | succ s ih =>
    obtain ⟨Γ', h⟩ := ih Γ.alt
    exact ⟨Γ', by rw [qqToPrenex_succ, h, qqToPrenex_succ]⟩

lemma IsPrenexHierarchy.shift (hp : IsUFormula ℒₒᵣ p) (h : IsPrenexHierarchy Γ s p) :
    IsPrenexHierarchy Γ s (shift ℒₒᵣ p) := by
  obtain ⟨θ, rfl, hθ⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp h
  have hθ' : IsUFormula ℒₒᵣ θ := isUFormula_qqToPrenex.mp hp
  exact isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨_, shift_qqToPrenex hθ', hθ.shift hθ'⟩

/-- A `𝚺ᴬ₀` formula is of the form `qqToPrenex Γ s θ` only for `s ≤ 1`. -/
lemma le_one_of_isBounded_qqToPrenex (h : IsBounded (qqToPrenex Γ s θ)) : s ≤ 1 := by
  match s, h with
  | 0, _ => simp
  | 1, _ => simp
  | s + 2, h =>
    exfalso
    cases Γ
    · obtain ⟨_, _, -, -, he⟩ := IsBounded.of_ex h
      simp [qqAll, qqAnd] at he
    · obtain ⟨_, _, -, -, he⟩ := IsBounded.of_all h
      simp [qqExs, qqOr] at he

lemma qqToPrenex_eq_and (h : qqToPrenex Γ s θ = p ^⋏ q) : s = 0 := by
  rcases s with _ | s
  · rfl
  · cases Γ <;> simp [qqExs, qqAll, qqAnd] at h

lemma qqToPrenex_eq_or (h : qqToPrenex Γ s θ = p ^⋎ q) : s = 0 := by
  rcases s with _ | s
  · rfl
  · cases Γ <;> simp [qqExs, qqAll, qqOr] at h

/-! ## The `𝚺ᴬ₀` and prenex classes -/

private lemma eq_bvar_zero_and_exists_termBShift (hw : IsSemitermVec ℒₒᵣ n m w)
    (ha : IsSemiterm ℒₒᵣ (n + 1) a) (hc : IsSemiterm ℒₒᵣ (n + 1) c) (hu : IsUTerm ℒₒᵣ u)
    (h : termSubstVec ℒₒᵣ 2 (qVec ℒₒᵣ w) (?[a, c] : V) = ?[^#0, termBShift ℒₒᵣ u]) :
    a = ^#0 ∧ ∃ t, IsUTerm ℒₒᵣ t ∧ c = termBShift ℒₒᵣ t := by
  rw [termSubstVec_cons₂ ha.isUTerm hc.isUTerm] at h
  obtain ⟨h₁, h₂⟩ := (adjoin_inj _ _ _ _).mp h
  exact ⟨eq_bvar_zero_of_termSubst_qVec_eq hw ha h₁,
    exists_eq_termBShift_of_termSubst_qVec_eq hc hu ((adjoin_inj _ _ _ _).mp h₂).1⟩

lemma IsBounded.of_subst (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsBounded (Bootstrapping.subst ℒₒᵣ w p)) : IsBounded p := by
  induction hp using IsSemiformula.pi1_structural_induction' generalizing m w with
  | definable => definability
  | rel | nrel | verum | falsum => simp
  | and n p q hp hq ihp ihq =>
    rw [substs_and hp.isUFormula hq.isUFormula, IsBounded.and_iff] at h
    exact IsBounded.and_iff.mpr ⟨ihp hw h.1, ihq hw h.2⟩
  | or n p q hp hq ihp ihq =>
    rw [substs_or hp.isUFormula hq.isUFormula, IsBounded.or_iff] at h
    exact IsBounded.or_iff.mpr ⟨ihp hw h.1, ihq hw h.2⟩
  | all n p hp ih =>
    rw [substs_all hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_all h
    have hb := ih hw.qVec (by simp [he, hq, Arithmetic.qqNLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_or_of_subst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.or.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_nrel_of_subst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift hw ha hc hu hvv
    exact IsBounded.ball ht (IsBounded.or_iff.mp hb).2
  | exs n p hp ih =>
    rw [substs_ex hp.isUFormula] at h
    obtain ⟨_, q, ⟨u, hu, rfl⟩, hq, he⟩ := IsBounded.of_ex h
    have hb := ih hw.qVec (by simp [he, hq, Arithmetic.qqLT])
    obtain ⟨p₁, p₂, rfl, h₁, -⟩ := exists_eq_and_of_subst_eq hp.isUFormula he
    obtain ⟨hp₁, -⟩ := IsSemiformula.and.mp hp
    obtain ⟨v, hv, rfl, hvv⟩ := exists_eq_rel_of_subst_eq hp₁.isUFormula h₁
    obtain ⟨a, c, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
    obtain ⟨ha, hc⟩ : IsSemiterm ℒₒᵣ (n + 1) a ∧ IsSemiterm ℒₒᵣ (n + 1) c := by
      simpa using hp₁
    obtain ⟨rfl, t, ht, rfl⟩ := eq_bvar_zero_and_exists_termBShift hw ha hc hu hvv
    exact IsBounded.bex ht (IsBounded.and_iff.mp hb).2

lemma IsPrenexHierarchy.of_subst
    (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p)
    (h : IsPrenexHierarchy Γ s (Bootstrapping.subst ℒₒᵣ w p)) : IsPrenexHierarchy Γ s p := by
  induction s generalizing Γ n m w p with
  | zero => exact IsBounded.of_subst hw hp h
  | succ s ih =>
    obtain ⟨q, hq, hqs⟩ := h
    cases Γ
    · obtain ⟨p₁, rfl, hp₁⟩ := exists_eq_exs_of_subst_eq hp.isUFormula hq
      exact ⟨p₁, rfl, ih hw.qVec (IsSemiformula.exs.mp hp) (hp₁ ▸ hqs)⟩
    · obtain ⟨p₁, rfl, hp₁⟩ := exists_eq_all_of_subst_eq hp.isUFormula hq
      exact ⟨p₁, rfl, ih hw.qVec (IsSemiformula.all.mp hp) (hp₁ ▸ hqs)⟩

/-! ## Prenex `𝚺` classes with an internal index -/

namespace SigmaPrenexUnwind

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := .mkSigma “y ih i p. ∃ b, !sndIdxDef b ih ∧ !(negGraph ℒₒᵣ) y b”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun x ↦ x 0
  succ := fun _ _ ih ↦ neg ℒₒᵣ (sndIdx ih)
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint, neg.defined.iff]

end SigmaPrenexUnwind

@[simp]
lemma sndIdx_qqExs (p : V) : sndIdx (^∃ p) = p := by simp [qqExs, sndIdx]

@[simp]
lemma sndIdx_qqAll (p : V) : sndIdx (^∀ p) = p := by simp [qqAll, sndIdx]

@[simp]
lemma sndIdx_qqAnd (p q : V) : sndIdx (p ^⋏ q) = ⟪p, q⟫ := by simp [qqAnd, sndIdx]

@[simp]
lemma sndIdx_qqOr (p q : V) : sndIdx (p ^⋎ q) = ⟪p, q⟫ := by simp [qqOr, sndIdx]

/-- `p` with `i` leading quantifiers removed, the body being negated after each removal. -/
noncomputable def sigmaPrenexUnwind (p i : V) : V := SigmaPrenexUnwind.construction.result ![p] i

@[simp]
lemma sigmaPrenexUnwind_zero (p : V) : sigmaPrenexUnwind p 0 = p := by
  simp [sigmaPrenexUnwind, SigmaPrenexUnwind.construction]

lemma sigmaPrenexUnwind_succ (p i : V) :
    sigmaPrenexUnwind p (i + 1) = neg ℒₒᵣ (sndIdx (sigmaPrenexUnwind p i)) := by
  simp [sigmaPrenexUnwind, SigmaPrenexUnwind.construction]

noncomputable def _root_.FFL.FirstOrder.Arithmetic.sigmaPrenexUnwindDef : 𝚺ᴬ₁.Semisentence 3 :=
  SigmaPrenexUnwind.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance sigmaPrenexUnwind.defined :
    𝚺ᴬ₁-Function₂ (sigmaPrenexUnwind : V → V → V) via sigmaPrenexUnwindDef := .mk fun v ↦ by
  simp [SigmaPrenexUnwind.construction.result_defined_iff, sigmaPrenexUnwindDef]; rfl

instance sigmaPrenexUnwind.definable : 𝚺ᴬ₁-Function₂ (sigmaPrenexUnwind : V → V → V) :=
  sigmaPrenexUnwind.defined.to_definable

lemma sigmaPrenexUnwind_succ' (p i : V) :
    sigmaPrenexUnwind p (i + 1) = sigmaPrenexUnwind (neg ℒₒᵣ (sndIdx p)) i := by
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using sigmaPrenexUnwind_succ p 0
  case succ i ih => rw [sigmaPrenexUnwind_succ, ih, ← sigmaPrenexUnwind_succ]

/-- `p` is a prenex `𝚺ᴬ_[k]` formula with strictly alternating unbounded quantifiers, for an
index `k` of the model. -/
def IsSigmaPrenex (k p : V) : Prop :=
  (∀ i < k, ∃ q < sigmaPrenexUnwind p i, sigmaPrenexUnwind p i = ^∃ q) ∧
    IsBounded (sigmaPrenexUnwind p k)

instance IsSigmaPrenex.definable : 𝚫ᴬ₁-Relation (IsSigmaPrenex : V → V → Prop) := by
  unfold IsSigmaPrenex
  definability

@[simp]
lemma isSigmaPrenex_zero_iff : IsSigmaPrenex 0 p ↔ IsBounded p := by simp [IsSigmaPrenex]

lemma isSigmaPrenex_succ_iff :
    IsSigmaPrenex (k + 1) p ↔ ∃ q, p = ^∃ q ∧ IsSigmaPrenex k (neg ℒₒᵣ q) := by
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨q, -, hq⟩ := h 0 (by simp)
    rw [sigmaPrenexUnwind_zero] at hq
    subst hq
    use q
    simp only [true_and, IsSigmaPrenex]
    constructor
    · intro i hi
      simpa [sigmaPrenexUnwind_succ'] using h (i + 1) (by simpa using hi)
    · simpa [sigmaPrenexUnwind_succ'] using hb
  · rintro ⟨q, rfl, h, hb⟩
    constructor
    · intro i hi
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp
      · simpa [sigmaPrenexUnwind_succ'] using h i (by simpa using hi)
    · simpa [sigmaPrenexUnwind_succ'] using hb

lemma isSigmaPrenex_natCast_iff {k : ℕ} (hp : IsUFormula ℒₒᵣ p) :
    IsSigmaPrenex (k : V) p ↔ IsPrenexHierarchy 𝚺 k p := by
  induction k generalizing p with
  | zero => simp [IsPrenexHierarchy]
  | succ k ih =>
    rw [Nat.cast_succ, isSigmaPrenex_succ_iff]
    constructor
    · rintro ⟨q, rfl, h⟩
      have hq : IsUFormula ℒₒᵣ q := by simpa using hp
      use q
      simpa [hq] using ((ih hq.neg).mp h).neg hq.neg
    · rintro ⟨q, rfl, h⟩
      have hq : IsUFormula ℒₒᵣ q := by simpa using hp
      use q
      simpa using (ih hq.neg).mpr (h.neg hq)

lemma IsSigmaPrenex.subst {k p n m w : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (hp : IsSemiformula ℒₒᵣ n p) (h : IsSigmaPrenex k p) : IsSigmaPrenex k (subst ℒₒᵣ w p) := by
  induction k using ISigma1.pi1_succ_induction generalizing p n m w
  · definability
  case zero => simpa using IsBounded.subst hw hp (by simpa using h)
  case succ k ih =>
    obtain ⟨q, rfl, hq⟩ := isSigmaPrenex_succ_iff.mp h
    have hq' : IsSemiformula ℒₒᵣ (n + 1) q := by simpa using hp
    rw [substs_ex hq'.isUFormula]
    apply isSigmaPrenex_succ_iff.mpr
    use Bootstrapping.subst ℒₒᵣ (qVec ℒₒᵣ w) q, rfl
    rw [← substs_neg hq' hw.qVec]
    exact ih hw.qVec hq'.neg hq

end FormulaHierarchy

/-- Every element of the numeration, in every model of `𝗜𝚺₁`, is a sentence. -/
class _root_.FFL.FirstOrder.Theory.Δ₁.Sentential (T : Theory L) [T.Δ₁] : Prop where
  isSentence {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : V}
    (h : p ∈ T.Δ₁Class) : L.IsSentence p

lemma _root_.FFL.FirstOrder.Theory.Δ₁.Sentential.forall_isSentence (T : Theory L) [T.Δ₁]
    [Theory.Δ₁.Sentential T] :
    ∀ p ∈ T.Δ₁Class (V := V), L.IsSentence p := by
  have h : 𝗜𝚺₁ ⊢ (“∀ p, !T.Δ₁ch.sigma.val p → !(isSentence L).sigma.val p” : ArithmeticSentence) :=
    Arithmetic.complete.{0} _ _ fun W _ _ ↦ by
      simpa [models_iff, Bounding.HierarchySymbol.Semiformula.val_sigma] using
        fun p hp ↦ Theory.Δ₁.Sentential.isSentence (T := T) (V := W) (p := p) hp
  simpa [models_iff, Bounding.HierarchySymbol.Semiformula.val_sigma] using
    models_of_provable (M := V) inferInstance h

instance _root_.FFL.FirstOrder.Theory.Δ₁.Sentential.union (T U : Theory L) [T.Δ₁] [U.Δ₁]
    [Theory.Δ₁.Sentential T] [Theory.Δ₁.Sentential U] : Theory.Δ₁.Sentential (T ∪ U) where
  isSentence h := by
    rcases Theory.Δ₁Class.mem_union.mp h with h | h <;> exact Theory.Δ₁.Sentential.isSentence h

instance _root_.FFL.FirstOrder.Theory.Δ₁.Sentential.singleton (σ : Sentence L) :
    Theory.Δ₁.Sentential {σ} where
  isSentence {V} _ _ p h := by
    have hp : p = ⌜σ⌝ := by
      change V ⊧/![p] ({σ} : Theory L).Δ₁ch.val at h
      rw [Theory.Δ₁.singleton_toTDef_ch_val] at h
      simpa [Sentence.quote_eq_encode, Arithmetic.numeral_eq_natCast] using h
    rw [hp]
    exact .quote σ

/-- The numeration of `T` restricted to the codes of sentences. -/
noncomputable abbrev _root_.FFL.FirstOrder.Theory.Δ₁.sentential (T : Theory L) (d : T.Δ₁) :
    T.Δ₁ where
  ch := T.Δ₁ch ⋏ isSentence L
  mem_iff φ := by
    rw [Bounding.HierarchySymbol.Semiformula.val_and, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, d.mem_iff φ]
    constructor
    · intro h
      exact h.1
    · rintro ⟨σ, hσ, rfl⟩
      apply And.intro ⟨σ, hσ, rfl⟩
      change ℕ ⊧/![_] (isSentence L).sigma.val
      rw [isSentence_sigma_iff]
      exact .quote σ
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      (fun V _ _ ↦
        Bounding.HierarchySymbol.Semiformula.ProperOn.and (by simp)
          Language.IsSentence.defined.proper)

lemma _root_.FFL.FirstOrder.Theory.Δ₁.isSentence_of_sentential (T : Theory L) (d : T.Δ₁)
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {p : V}
    (h : V ⊧/![p] (Theory.Δ₁.sentential T d).ch.val) : L.IsSentence p :=
  (isSentence_sigma_iff p).mp h.2

instance (T : Theory L) (d : T.Δ₁) : @Theory.Δ₁.Sentential L _ _ T (Theory.Δ₁.sentential T d) :=
  @Theory.Δ₁.Sentential.mk L _ _ T (Theory.Δ₁.sentential T d) fun h ↦
    Theory.Δ₁.isSentence_of_sentential T d h

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma _root_.FFL.FirstOrder.Theory.Δ₁.sentential_subset (T : Theory L) (d : T.Δ₁) :
    @Theory.Δ₁Class V _ L _ _ T (Theory.Δ₁.sentential T d) ⊆ T.Δ₁Class := by
  intro p h
  change V ⊧/![p] T.Δ₁ch.val
  have h₁ := h.1
  rw [Bounding.HierarchySymbol.Semiformula.val_sigma] at h₁
  exact h₁

lemma _root_.FFL.FirstOrder.Theory.Δ₁.sentential_consistent (T : Theory L) [d : T.Δ₁]
    (h : T.Consistent V) :
    letI := Theory.Δ₁.sentential T d
    T.Consistent V := by
  intro hp
  apply h
  have h₁ := (@internal_provable_iff_internal_derivable V _ _ L _ _ T
    (Theory.Δ₁.sentential T d) _).mp hp
  have h₂ := @Derivable.of_ss V _ _ L _ _ T T
    (Theory.Δ₁.sentential T d) d (Theory.Δ₁.sentential_subset T d) _ h₁
  exact internal_provable_iff_internal_derivable.mpr h₂

end FFL.FirstOrder.Arithmetic.Bootstrapping
