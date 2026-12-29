module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Soundness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.SymbolRestriction
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import AlphaCentauri.FirstOrder.LK.Interpretation.LocallyFinitelySatisfiable
public import AlphaCentauri.FirstOrder.Incompleteness.Reflexive

/-!
# Consistency of interpreted finite theories

- [Lin97]
- [HP98]
-/

@[expose] public section

namespace FFL.FirstOrder

open _root_.FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ## Finite parts of a language -/

/-- The language of the codes of symbols of `L` listed with their arities in `F` and `R`, with a
constant and the equality symbol of `L` added. -/
def Language.finitePart (L : Language) [L.Encodable] [L.Eq] (F R : Finset (ℕ × ℕ)) : Language where
  Func k := {n : ℕ // (k, n) ∈ insert (0, 0) F}
  Rel k := {n : ℕ // (k, n) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R}

namespace Language.finitePart

variable {L : Language} [L.Encodable] [L.Eq] {F R : Finset (ℕ × ℕ)}

instance : (L.finitePart F R).Encodable where
  func k := inferInstanceAs (Encodable {n : ℕ // (k, n) ∈ insert (0, 0) F})
  rel k := inferInstanceAs (Encodable {n : ℕ // (k, n) ∈ insert (2, _) R})

/-- The function symbol with a listed code. -/
def func {k n : ℕ} (h : (k, n) ∈ insert (0, 0) F) : (L.finitePart F R).Func k := ⟨n, h⟩

/-- The relation symbol with a listed code. -/
def rel {k n : ℕ} (h : (k, n) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R) :
    (L.finitePart F R).Rel k := ⟨n, h⟩

instance : (L.finitePart F R).Eq := ⟨rel (Finset.mem_insert_self _ _)⟩

variable (L F R) in
/-- The constant added to a finite part of a language. -/
def const : (L.finitePart F R).Func 0 := func (Finset.mem_insert_self _ _)

/-- The formula that defines the finite set `s` of pairs. -/
noncomputable def pairDef (s : Finset (ℕ × ℕ)) : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (s.disj' fun p ↦ “k n. k = ↑p.1 ∧ n = ↑p.2”) (by simp)

instance pairDef_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (s : Finset (ℕ × ℕ)) :
    𝚺ᴬ₀-Relation[V] (fun k n ↦ ∃ p ∈ s, k = p.1 ∧ n = p.2) via pairDef s :=
  .mk fun v ↦ by simp [pairDef]

noncomputable instance : (L.finitePart F R).LORDefinable where
  func := pairDef (insert (0, 0) F)
  rel := pairDef (insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R)
  func_iff {k c} := by
    apply Iff.trans _ ((pairDef_defined _).iff (v := ![k, c])).symm
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨(k, f.val), f.prop, by simp, by simp [show Encodable.encode f = f.val from rfl]⟩
    · rintro ⟨⟨k, n⟩, h, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ : _ = k ∧ _ = n := by simpa using And.intro h₁ h₂
      exact ⟨func h, rfl⟩
  rel_iff {k c} := by
    apply Iff.trans _ ((pairDef_defined _).iff (v := ![k, c])).symm
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨(k, r.val), r.prop, by simp, by simp [show Encodable.encode r = r.val from rfl]⟩
    · rintro ⟨⟨k, n⟩, h, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ : _ = k ∧ _ = n := by simpa using And.intro h₁ h₂
      exact ⟨rel h, rfl⟩

noncomputable instance : (L.finitePart F R).Finite where
  func := Fintype.ofInjective
    (fun f ↦ (⟨(f.1, f.2.val), f.2.prop⟩ : {p // p ∈ insert (0, 0) F})) <| by
      rintro ⟨k, f, hf⟩ ⟨k', f', hf'⟩ h
      obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using h
      rfl
  rel := Fintype.ofInjective
    (fun r ↦ (⟨(r.1, r.2.val), r.2.prop⟩ :
      {p // p ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R})) <| by
      rintro ⟨k, f, hf⟩ ⟨k', f', hf'⟩ h
      obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using h
      rfl

open Arithmetic.Bootstrapping in
/-- Every symbol of a finite part of a language is standard in every model. -/
lemma symbolsStandard {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (L.finitePart F R).SymbolsStandard V := by
  constructor
  · intro k r h
    obtain ⟨⟨k, n⟩, h', rfl, rfl⟩ :=
      (pairDef_defined (insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R)).iff.mp h
    exact ⟨k, rel h', rfl, rfl⟩
  · intro k f h
    obtain ⟨⟨k, n⟩, h', rfl, rfl⟩ := (pairDef_defined (insert (0, 0) F)).iff.mp h
    exact ⟨k, func h', rfl, rfl⟩

end Language.finitePart

section restriction

variable {L : Language} [L.Encodable] [L.Eq] {ξ : Type*} {n : ℕ} (F R : Finset (ℕ × ℕ))

/-- The term `t` with every subterm whose function symbol is not in the finite part of the language
replaced by the added constant. -/
def Semiterm.toFinitePart : Semiterm L ξ n → Semiterm (L.finitePart F R) ξ n
  | #x => #x
  | &x => &x
  | func (arity := k) f v =>
    if h : (k, Encodable.encode f) ∈ insert (0, 0) F then
      func (Language.finitePart.func h) fun i ↦ (v i).toFinitePart
    else func (Language.finitePart.const L F R) ![]

/-- The formula `φ` with every atomic formula whose relation symbol is not in the finite part of the
language replaced by `⊥`, and its negation by `⊤`. -/
def Semiformula.toFinitePart {n : ℕ} : Semiformula L ξ n → Semiformula (L.finitePart F R) ξ n
  | rel (arity := k) r v =>
    if h : (k, Encodable.encode r) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R then
      rel (Language.finitePart.rel h) fun i ↦ (v i).toFinitePart F R
    else ⊥
  | nrel (arity := k) r v =>
    if h : (k, Encodable.encode r) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R then
      nrel (Language.finitePart.rel h) fun i ↦ (v i).toFinitePart F R
    else ⊤
  | ⊤ => ⊤
  | ⊥ => ⊥
  | φ ⋏ ψ => φ.toFinitePart ⋏ ψ.toFinitePart
  | φ ⋎ ψ => φ.toFinitePart ⋎ ψ.toFinitePart
  | ∀¹ φ => ∀¹ φ.toFinitePart
  | ∃¹ φ => ∃¹ φ.toFinitePart

lemma Semiterm.toFinitePart_emb (t : ClosedSemiterm L n) :
    (Rew.emb t : SyntacticSemiterm L n).toFinitePart F R = Rew.emb (t.toFinitePart F R) := by
  induction t with
  | bvar x => simp [toFinitePart]
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Rew.func, toFinitePart]
    split
    · simp only [Rew.func, Function.comp_def, ih]
    · rw [Rew.func, Matrix.empty_eq (_ ∘ _)]

lemma Semiformula.toFinitePart_emb (φ : Semisentence L n) :
    (Rewriting.emb φ : Semiproposition L n).toFinitePart F R =
      Rewriting.emb (φ.toFinitePart F R) := by
  induction φ using Semiformula.rec' with
  | hrel r v =>
    simp only [Semiformula.rew_rel, toFinitePart]
    split
    · simp only [Semiterm.toFinitePart_emb]
      exact (Semiformula.rew_rel _ _ _).symm
    · simp
  | hnrel r v =>
    simp only [Semiformula.rew_nrel, toFinitePart]
    split
    · simp only [Semiterm.toFinitePart_emb]
      exact (Semiformula.rew_nrel _ _ _).symm
    · simp
  | hverum => simp [toFinitePart]
  | hfalsum => simp [toFinitePart]
  | hand φ ψ ihφ ihψ => simp [toFinitePart, ihφ, ihψ]
  | hor φ ψ ihφ ihψ => simp [toFinitePart, ihφ, ihψ]
  | hall φ ih => simp [toFinitePart, ih]
  | hexs φ ih => simp [toFinitePart, ih]

end restriction

section translation

open DirectTranslation

variable {L : Language} [L.Encodable] [L.Eq] {T : ArithmeticTheory} [𝗣𝗔 ⪯ T]
  {F R : Finset (ℕ × ℕ)}

local instance : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) inferInstance

/-- The translation of the finite part of the language that interprets every symbol as `π`
interprets the symbol it is the code of, and the added constant, if it is not such a code, by the
least element of the domain. -/
noncomputable def DirectTranslation.finitePart (π : DirectTranslation T L) (F R : Finset (ℕ × ℕ)) :
    DirectTranslation T (L.finitePart F R) where
  domain := π.domain
  rel {k} r := match Encodable.decode₂ (L.Rel k) r.val with
    | some r => π.rel r
    | none => ⟨⊥⟩
  func {k} f := match Encodable.decode₂ (L.Func k) f.val with
    | some f => π.func f
    | none => ⟨“y. !π.domain.sentence y ∧ ∀ z < y, ¬!π.domain.sentence z”⟩
  domain_nonempty := π.domain_nonempty
  func_defined {k} f := by
    match Encodable.decode₂ (L.Func k) f.val with
    | some f => exact π.func_defined f
    | none =>
      apply Arithmetic.complete.{0}
      intro V _ _
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
      rw [models_funcDefined_iff]
      intro e _
      have h : ∃ x : V, π.domain.val ![x] :=
        (models_domainNonempty_iff _).mp (models_of_provable inferInstance π.domain_nonempty)
      have hD : ℒₒᵣ-predicate[V] fun x ↦ π.domain.val ![x] :=
        ⟨Rewriting.emb π.domain.sentence, fun v ↦ by
          obtain ⟨x, rfl⟩ : ∃ x, v = ![x] := ⟨v 0, Matrix.fun_eq_vec_one v⟩
          simp [Semiformula.Operator.val]⟩
      obtain ⟨x, hx, hx'⟩ := FFL.FirstOrder.Arithmetic.Peano.least_number hD h
      use x
      constructor
      · simpa [Semiformula.Operator.val] using And.intro hx hx'
      · rintro y ⟨hy, hy'⟩
        obtain ⟨_, hy'⟩ : π.domain.val ![y] ∧ ∀ z < y, ¬π.domain.val ![z] := by
          simpa [Semiformula.Operator.val] using hy'
        exact le_antisymm (not_lt.mp fun h ↦ hy' x h hx) (not_lt.mp fun h ↦ hx' y h hy)
  preserve_eq := by
    have h : Encodable.decode₂ (L.Rel 2)
        (Language.Eq.eq : (L.finitePart F R).Rel 2).val = some Language.Eq.eq :=
      Encodable.decode₂_eq_some.mpr rfl
    simpa [h] using π.preserve_eq

variable (π : DirectTranslation T L)

lemma DirectTranslation.finitePart_func {k : ℕ} (f : L.Func k)
    (h : (k, Encodable.encode f) ∈ insert (0, 0) F) :
    (π.finitePart F R).func (Language.finitePart.func h) = π.func f := by
  have h : Encodable.decode₂ (L.Func k)
      (Language.finitePart.func h : (L.finitePart F R).Func k).val = some f :=
    Encodable.decode₂_encode f
  simp [finitePart, h]

lemma DirectTranslation.finitePart_rel {k : ℕ} (r : L.Rel k)
    (h : (k, Encodable.encode r) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R) :
    (π.finitePart F R).rel (Language.finitePart.rel h) = π.rel r := by
  have h : Encodable.decode₂ (L.Rel k)
      (Language.finitePart.rel h : (L.finitePart F R).Rel k).val = some r :=
    Encodable.decode₂_encode r
  simp [finitePart, h]

lemma DirectTranslation.finitePart_varEqual {ξ : Type*} {n : ℕ} (t : Semiterm L ξ n)
    (h : ∀ s ∈ t.symbols, (s.1, Encodable.encode s.2) ∈ F) :
    (π.finitePart F R).varEqual (t.toFinitePart F R) = π.varEqual t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih =>
    have hf := Finset.mem_insert_of_mem (b := (0, 0)) (h ⟨_, f⟩ (by simp))
    have hv := fun i ↦ ih i fun s hs ↦ h s (Semiterm.lang_func_ss f v i hs)
    simp only [Semiterm.toFinitePart, hf, dite_true, varEqual, hv, finitePart_func]
    rfl

lemma DirectTranslation.finitePart_translate {ξ : Type*} {n : ℕ} (φ : Semiformula L ξ n)
    (hF : ∀ s ∈ φ.functionSymbols, (s.1, Encodable.encode s.2) ∈ F)
    (hR : ∀ s ∈ φ.relationSymbols, (s.1, Encodable.encode s.2) ∈ R) :
    (π.finitePart F R).translate (φ.toFinitePart F R) = π.translate φ := by
  induction φ using Semiformula.rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r v =>
    have hr := Finset.mem_insert_of_mem
      (b := (2, Encodable.encode (Language.Eq.eq : L.Rel 2))) (hR ⟨_, r⟩ (by
        simp [Semiformula.relationSymbols]))
    have hv := fun i ↦ π.finitePart_varEqual (R := R) (v i) fun s hs ↦
      hF s (Semiformula.functionSymbols_rel_ss r v i hs)
    simp only [Semiformula.toFinitePart, hr, dite_true, translate_rel, translateRel, hv,
      finitePart_rel]
    rfl
  | hnrel r v =>
    have hr := Finset.mem_insert_of_mem
      (b := (2, Encodable.encode (Language.Eq.eq : L.Rel 2))) (hR ⟨_, r⟩ (by
        simp [Semiformula.relationSymbols]))
    have hv := fun i ↦ π.finitePart_varEqual (R := R) (v i) fun s hs ↦
      hF s (Semiformula.functionSymbols_rel_ss r v i hs)
    simp only [Semiformula.toFinitePart, hr, dite_true, translate_nrel, translateRel, hv,
      finitePart_rel]
    rfl
  | hand φ ψ ihφ ihψ =>
    have hφ := ihφ (fun s hs ↦ hF s <| Multiset.mem_add.mpr <| .inl hs)
      fun s hs ↦ hR s <| Multiset.mem_add.mpr <| .inl hs
    have hψ := ihψ (fun s hs ↦ hF s <| Multiset.mem_add.mpr <| .inr hs)
      fun s hs ↦ hR s <| Multiset.mem_add.mpr <| .inr hs
    simp [Semiformula.toFinitePart, hφ, hψ]
  | hor φ ψ ihφ ihψ =>
    have hφ := ihφ (fun s hs ↦ hF s <| Multiset.mem_add.mpr <| .inl hs)
      fun s hs ↦ hR s <| Multiset.mem_add.mpr <| .inl hs
    have hψ := ihψ (fun s hs ↦ hF s <| Multiset.mem_add.mpr <| .inr hs)
      fun s hs ↦ hR s <| Multiset.mem_add.mpr <| .inr hs
    simp [Semiformula.toFinitePart, hφ, hψ]
  | hall φ ih =>
    simp only [Semiformula.toFinitePart, translate_all, ih hF hR]
    rfl
  | hexs φ ih =>
    simp only [Semiformula.toFinitePart, translate_ex, ih hF hR]
    rfl

end translation

namespace Arithmetic.Bootstrapping

/-! ## Codes of the restrictions -/

section quote

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L : Language} [L.Encodable]
  [L.LORDefinable] [L.Eq] {n : ℕ} (F R : Finset (ℕ × ℕ))

omit [L.LORDefinable] in
private lemma isFunc_finitePart_iff {k : ℕ} (f : L.Func k) :
    (L.finitePart F R).IsFunc (k : V) ⌜f⌝ ↔ (k, Encodable.encode f) ∈ insert (0, 0) F := by
  rw [quote_func_def, isFunc_quote_quote]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.prop, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

omit [L.LORDefinable] in
private lemma isRel_finitePart_iff {k : ℕ} (r : L.Rel k) :
    (L.finitePart F R).IsRel (k : V) ⌜r⌝ ↔
      (k, Encodable.encode r) ∈ insert (2, Encodable.encode (Language.Eq.eq : L.Rel 2)) R := by
  rw [quote_rel_def, isRel_quote_quote]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.prop, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

private lemma termRestrictVec_quote_of {k : ℕ} {v : Fin k → SyntacticSemiterm L n}
    (H : ∀ i, termRestrict L (Language.finitePart.const L F R) (⌜v i⌝ : V) =
      ⌜(v i).toFinitePart F R⌝) :
    termRestrictVec L (Language.finitePart.const L F R) (k : V) (matrixToVec fun i ↦ (⌜v i⌝ : V)) =
      matrixToVec fun i ↦ (⌜(v i).toFinitePart F R⌝ : V) := by
  have hv := isUTermVec_matrixToVec_quote (V := V) v
  rw [eq_matrixToVec_iff]
  constructor
  · exact (len_termRestrictVec _ hv).symm
  · intro i
    rw [nth_termRestrictVec _ hv (by simp), matrixToVec_nth, H]

lemma termRestrict_quote (t : SyntacticSemiterm L n) :
    termRestrict L (Language.finitePart.const L F R) (⌜t⌝ : V) = ⌜t.toFinitePart F R⌝ := by
  induction t with
  | bvar x => simp [Semiterm.toFinitePart]
  | fvar x => simp [Semiterm.toFinitePart]
  | func f v ih =>
    rename_i k
    change termRestrict L (Language.finitePart.const L F R)
      (^func (k : V) ⌜f⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    have hv := isUTermVec_matrixToVec_quote (V := V) v
    rw [Semiterm.toFinitePart]
    split
    next h =>
      rw [termRestrict_func _ (by simp) hv ((isFunc_finitePart_iff F R f).mpr h),
        termRestrictVec_quote_of F R ih]
      rfl
    next h =>
      rw [termRestrict_func_of_not_isFunc _ (by simp) hv
        fun h' ↦ h ((isFunc_finitePart_iff F R f).mp h')]
      simp

lemma restrict_quote (φ : Semiproposition L n) :
    restrict L (Language.finitePart.const L F R) (⌜φ⌝ : V) = ⌜φ.toFinitePart F R⌝ := by
  induction φ using Semiformula.rec' with
  | hrel r v =>
    rename_i k
    change restrict L (Language.finitePart.const L F R)
      (^rel (k : V) ⌜r⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    have hv := isUTermVec_matrixToVec_quote (V := V) v
    rw [Semiformula.toFinitePart]
    split
    next h =>
      rw [restrict_rel _ (by simp) hv ((isRel_finitePart_iff F R r).mpr h),
        termRestrictVec_quote_of F R fun i ↦ termRestrict_quote F R (v i)]
      rfl
    next h =>
      rw [restrict_rel_of_not_isRel _ (by simp) hv
        fun h' ↦ h ((isRel_finitePart_iff F R r).mp h')]
      simp
  | hnrel r v =>
    rename_i k
    change restrict L (Language.finitePart.const L F R)
      (^nrel (k : V) ⌜r⌝ (matrixToVec fun i ↦ (⌜v i⌝ : V))) = _
    have hv := isUTermVec_matrixToVec_quote (V := V) v
    rw [Semiformula.toFinitePart]
    split
    next h =>
      rw [restrict_nrel _ (by simp) hv ((isRel_finitePart_iff F R r).mpr h),
        termRestrictVec_quote_of F R fun i ↦ termRestrict_quote F R (v i)]
      rfl
    next h =>
      rw [restrict_nrel_of_not_isRel _ (by simp) hv
        fun h' ↦ h ((isRel_finitePart_iff F R r).mp h')]
      simp
  | hverum => simp [Semiformula.toFinitePart]
  | hfalsum => simp [Semiformula.toFinitePart]
  | hand φ ψ ihφ ihψ =>
    simp [Semiformula.toFinitePart, (Semiformula.quote_isSemiformula φ).isUFormula,
      (Semiformula.quote_isSemiformula ψ).isUFormula, ihφ, ihψ]
  | hor φ ψ ihφ ihψ =>
    simp [Semiformula.toFinitePart, (Semiformula.quote_isSemiformula φ).isUFormula,
      (Semiformula.quote_isSemiformula ψ).isUFormula, ihφ, ihψ]
  | hall φ ih =>
    simp [Semiformula.toFinitePart, (Semiformula.quote_isSemiformula φ).isUFormula, ih]
  | hexs φ ih =>
    simp [Semiformula.toFinitePart, (Semiformula.quote_isSemiformula φ).isUFormula, ih]

lemma restrict_quote_sentence (σ : Semisentence L n) :
    restrict L (Language.finitePart.const L F R) (⌜σ⌝ : V) = ⌜σ.toFinitePart F R⌝ := by
  rw [Sentence.quote_def, restrict_quote, Semiformula.toFinitePart_emb, Sentence.quote_def]

end quote

section table

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L₁ L₂ : Language} [L₁.Encodable]
  [L₁.LORDefinable] [L₁.Eq] [L₂.Encodable] [L₂.Eq] {T : Theory L₁} [𝗘𝗤 _ ⪯ T]
  {F R : Finset (ℕ × ℕ)}

/-- The translations of the finite part of a language have tables. -/
lemma exists_isTableOf (π : DirectTranslation T (L₂.finitePart F R)) :
    ∃ tbl : V, IsTableOf π tbl := by
  let R' := insert (2, Encodable.encode (Language.Eq.eq : L₂.Rel 2)) R
  let F' := insert (0, 0) F
  let N := (F' ∪ R').sup (fun p ↦ Nat.pair p.1 p.2) + 1
  have hN {p : ℕ × ℕ} (hp : p ∈ F' ∪ R') : Nat.pair p.1 p.2 < N :=
    Nat.lt_succ_of_le <| Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) hp
  let r (i : Fin N) : V := if h : ((i : ℕ).unpair.1, (i : ℕ).unpair.2) ∈ R' then
    ⌜(π.rel (Language.finitePart.rel h)).sentence⌝ else 0
  let f (i : Fin N) : V := if h : ((i : ℕ).unpair.1, (i : ℕ).unpair.2) ∈ F' then
    ⌜(π.func (Language.finitePart.func h)).sentence⌝ else 0
  have hr : (?[⌜π.domain.sentence⌝, matrixToVec r, matrixToVec f] : V).[1] = matrixToVec r := by
    simp
  have hf : (?[⌜π.domain.sentence⌝, matrixToVec r, matrixToVec f] : V).[2] = matrixToVec f := by
    simp [← one_add_one_eq_two]
  use ?[⌜π.domain.sentence⌝, matrixToVec r, matrixToVec f]
  constructor
  · simp [tableDomain]
  · rintro k ⟨n, h⟩
    have h₁ := matrixToVec_nth r ⟨Nat.pair k n, hN (Finset.mem_union_right _ h)⟩
    have h₂ : ∀ p : ℕ × ℕ, p = (k, n) →
        (if h : (p.1, p.2) ∈ R' then ⌜(π.rel (Language.finitePart.rel h)).sentence⌝ else 0 : V) =
          ⌜(π.rel ⟨n, h⟩).sentence⌝ := by
      rintro _ rfl
      exact dite_eq_left h
    rw [tableRel, hr]
    change _.[⟪(k : V), (n : V)⟫] = _
    rw [← coe_pair_eq_pair_coe]
    exact h₁.trans <| h₂ _ <| Nat.unpair_pair k n
  · rintro k ⟨n, h⟩
    have h₁ := matrixToVec_nth f ⟨Nat.pair k n, hN (Finset.mem_union_left _ h)⟩
    have h₂ : ∀ p : ℕ × ℕ, p = (k, n) →
        (if h : (p.1, p.2) ∈ F' then ⌜(π.func (Language.finitePart.func h)).sentence⌝ else 0 : V) =
          ⌜(π.func ⟨n, h⟩).sentence⌝ := by
      rintro _ rfl
      exact dite_eq_left h
    rw [tableFunc, hf]
    change _.[⟪(k : V), (n : V)⟫] = _
    rw [← coe_pair_eq_pair_coe]
    exact h₁.trans <| h₂ _ <| Nat.unpair_pair k n

end table

section consistency

variable {L : Language} [L.Encodable] [L.Eq] {T : ArithmeticTheory} [𝗣𝗔 ⪯ T]

private lemma provable_consistent_of_interpretable_finitePart {F R : Finset (ℕ × ℕ)}
    {W : Theory (L.finitePart F R)} (hW : W.Finite) (h : T ⊳ W) :
    let _ := Theory.Presentation.ofFinite W hW
    T ⊢ W.consistent.val := by
  intro _
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) inferInstance
  obtain ⟨π⟩ := h
  obtain ⟨T₀, hT₀, hfin, _, ⟨π₀⟩⟩ := π.exists_finite_subset ⟨W, hW, .refl _⟩
  let _ : T₀.Presentation 𝚺 1 := Theory.Presentation.ofFinite T₀ hfin
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
  have h₀ : T₀.Consistent V := (consistent.defined T₀).mp <|
    models_of_provable (M := V) inferInstance <| reflexive_of_Peano_le T₀ hT₀ hfin
  obtain ⟨tbl, htbl⟩ := exists_isTableOf (V := V) π₀.trln
  apply (consistent.defined W).mpr
  apply consistent_of_translate (htbl.isTranslationTable Language.finitePart.symbolsStandard)
    Language.finitePart.symbolsStandard _ h₀
  intro p hp _
  obtain ⟨σ, hσ, rfl⟩ := (mem_axiomClass_ofFinite_iff hW p).mp hp
  rw [htbl.translate_quote_sentence σ]
  exact internalize_provability (π₀.interpret_theory σ hσ)

/-- An extension of `𝗣𝗔` proves the consistency of the finite theories it interprets.
- [Lin97]
- [HP98] -/
theorem provable_consistent_of_interpretable [L.LORDefinable] {W : Theory L} (hW : W.Finite)
    (h : T ⊳ W) :
    let _ := Theory.Presentation.ofFinite W hW
    T ⊢ W.consistent.val := by
  intro _
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) inferInstance
  obtain ⟨π⟩ := h
  let F : Finset (ℕ × ℕ) := hW.toFinset.biUnion fun σ ↦
    (σ.functionSymbols.map fun s ↦ (s.1, Encodable.encode s.2)).toFinset
  let R : Finset (ℕ × ℕ) := hW.toFinset.biUnion fun σ ↦
    (σ.relationSymbols.map fun s ↦ (s.1, Encodable.encode s.2)).toFinset
  let W' : Theory (L.finitePart F R) := Semiformula.toFinitePart F R '' W
  have hW' : W'.Finite := hW.image _
  let _ : W'.Presentation 𝚺 1 := Theory.Presentation.ofFinite W' hW'
  have h₁ : T ⊢ W'.consistent.val := by
    apply provable_consistent_of_interpretable_finitePart hW'
    use π.trln.finitePart F R
    rintro _ ⟨σ, hσ, rfl⟩
    rw [DirectTranslation.finitePart_translate]
    · exact π.interpret_theory σ hσ
    · intro s hs
      exact Finset.mem_biUnion.mpr ⟨σ, by simpa using hσ,
        Multiset.mem_toFinset.mpr <| Multiset.mem_map_of_mem _ hs⟩
    · intro s hs
      exact Finset.mem_biUnion.mpr ⟨σ, by simpa using hσ,
        Multiset.mem_toFinset.mpr <| Multiset.mem_map_of_mem _ hs⟩
  apply Arithmetic.complete.{0}
  intro V _ _
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := ModelsTheory.of_provably_subtheory V 𝗣𝗔 T inferInstance
  apply (consistent.defined W).mpr
  intro hp
  apply (consistent.defined W').mp <| models_of_provable (M := V) inferInstance h₁
  have h₂ := hp.restrict (c := Language.finitePart.const L F R) (T₂ := W') <| by
    intro p hp _
    obtain ⟨σ, hσ, rfl⟩ := (mem_axiomClass_ofFinite_iff hW p).mp hp
    rw [restrict_quote_sentence]
    exact internalize_provability <| by_axm <| Set.mem_image_of_mem _ hσ
  rwa [restrict_quote_sentence] at h₂

end consistency

end Arithmetic.Bootstrapping

end FFL.FirstOrder
