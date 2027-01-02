module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.Logic.Entailment
public import AlphaCentauri.ToMathlib.Data.Vector.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D3
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Coding
public import Foundation.FirstOrder.Incompleteness.StandardProvability
public import Foundation.Vorspiel.Tactic.Disj

/-!
# Internal derivations and provability
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Bounding (HierarchySymbol)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Presentation 𝚺 1]

/-! ## Weakening and shift rules -/

lemma setShift_subset_setShift {s t : V} (h : s ⊆ t) : setShift L s ⊆ setShift L t := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_setShift_iff.mp hx
  exact shift_mem_setShift (h hy)

instance wkRule.definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (wkRule : V → V → V) :=
  .of_zero wkRule.defined.to_definable

instance shiftRule.definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (shiftRule : V → V → V) :=
  .of_zero shiftRule.defined.to_definable

/-! ## Equality in the internal calculus -/

lemma TProof.all_imp_subst (φ : Semiformula V L 1) (t : Term V L) :
    T.internalize V ⊢ ∀¹ φ 🡒 φ.subst ![t] := ⟨by
  rw [Semiformula.imp_def, Semiformula.neg_all]
  apply TDerivation.or
  apply TDerivation.exs t
  simpa using TDerivation.em (φ.subst ![t])⟩

section Equality

variable [L.Eq]
variable {n m k : ℕ}

/-- The formula saying that two terms are equal. -/
noncomputable def Semiformula.equal (s t : Semiterm V L n) : Semiformula V L n :=
  Semiformula.rel Language.Eq.eq ![s, t]

@[simp]
lemma quote_eqop (t u : ClosedSemiterm L n) :
    (⌜(op(=).operator ![t, u] : Semisentence L n)⌝ : Semiformula V L n) =
      Semiformula.equal ⌜t⌝ ⌜u⌝ := by
  simp only [Semiformula.Operator.operator, Semiformula.Operator.Eq.sentence_eq,
    Semiformula.rew_rel_eq_comp, Rew.emb_eq_id, Semiformula.equal]
  rw [Sentence.typed_quote_def]
  simp only [Semiformula.rew_rel_eq_comp, Semiformula.typed_quote_rel, Function.comp_apply,
    Rew.id_app, Rew.subst_bvar]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

omit [L.Eq] in
@[simp]
lemma quote_rel_sentence (R : L.Rel k) (v : Fin k → ClosedSemiterm L n) :
    (⌜(FirstOrder.Semiformula.rel R v : Semisentence L n)⌝ : Semiformula V L n) =
      Semiformula.rel R fun i ↦ ⌜v i⌝ := by
  rw [Sentence.typed_quote_def]
  simp
  rfl

omit [L.Eq] in
@[simp]
lemma quote_nrel_sentence (R : L.Rel k) (v : Fin k → ClosedSemiterm L n) :
    (⌜(FirstOrder.Semiformula.nrel R v : Semisentence L n)⌝ : Semiformula V L n) =
      Semiformula.nrel R fun i ↦ ⌜v i⌝ :=
  rfl

@[simp]
lemma Semiformula.substs_equal (w : SemitermVec V L n m) (s t : Semiterm V L n) :
    (Semiformula.equal s t).subst w = Semiformula.equal (s.subst w) (t.subst w) := by
  simp only [Semiformula.equal, Semiformula.substs_rel]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

@[simp]
lemma Semiformula.shift_equal (s t : Semiterm V L n) :
    (Semiformula.equal s t).shift = Semiformula.equal s.shift t.shift := by
  simp only [Semiformula.equal, Semiformula.shift_rel]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

@[simp]
lemma Semiformula.shift_iterate_equal (s t : Semiterm V L n) (j : ℕ) :
    Semiformula.shift^[j] (Semiformula.equal s t) =
      Semiformula.equal (Semiterm.shift^[j] s) (Semiterm.shift^[j] t) := by
  induction j generalizing s t with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Semiformula.shift_equal, ih]

lemma Matrix.conj_map {α β : Type*} [Top α] [Wedge α] [Top β] [Wedge β] (f : α → β)
    (htop : f ⊤ = ⊤) (hand : ∀ x y, f (x ⋏ y) = f x ⋏ f y) {m : ℕ} (v : Fin m → α) :
    f (Matrix.conj v) = Matrix.conj fun i ↦ f (v i) := by
  induction m with
  | zero => simpa using htop
  | succ m ih => simp [Matrix.conj, hand, ih]; rfl

omit [L.Eq] in
lemma Semiformula.substs_q_substs_single (φ : Semiformula V L (n + 1))
    (w : SemitermVec V L n 0) (t : Semiterm V L 0) :
    (φ.subst w.q).subst ![t] = φ.subst (t :> w) := by
  rw [Semiformula.substs_substs]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

omit [L.Eq] in
@[simp]
lemma Semiformula.substs_conj (w : SemitermVec V L n m)
    (v : Fin k → Semiformula V L n) :
    (Matrix.conj v).subst w = Matrix.conj fun i ↦ (v i).subst w :=
  Matrix.conj_map (·.subst w) (Semiformula.substs_verum w) (Semiformula.substs_and w) v

omit [L.Eq] in
@[simp]
lemma quote_conj (v : Fin k → Semisentence L n) :
    (⌜Matrix.conj v⌝ : Semiformula V L n) = Matrix.conj fun i ↦ ⌜v i⌝ :=
  Matrix.conj_map (fun φ : Semisentence L n ↦ (⌜φ⌝ : Semiformula V L n)) (by simp) (by simp) v

omit [L.Eq] in
private lemma subst_append_addCast (s u : SemitermVec V L k 0) :
    (Semiterm.subst (Fin.append s u))⨟ (fun i ↦ Semiterm.bvar (Fin.addCast k i)) = s := by
  funext i
  simp [Fin.append_addCast]

omit [L.Eq] in
private lemma subst_append_addNat (s u : SemitermVec V L k 0) :
    (Semiterm.subst (Fin.append s u))⨟ (fun i ↦ Semiterm.bvar (i.addNat k)) = u := by
  funext i
  simp [Fin.append_addNat]

variable (S : Theory L) [S.Presentation 𝚺 1]

omit [L.Eq] in
lemma tprovable_conj {v : Fin k → Formula V L}
    (h : ∀ i, S.internalize V ⊢ v i) : S.internalize V ⊢ Matrix.conj v := by
  induction k with
  | zero => simp
  | succ k ih => exact _root_.FFL.Entailment.K_intro (h 0) (ih fun i ↦ h i.succ)

omit [L.Eq] in
lemma tprovable_allClosure_imp_subst :
    ∀ {n : ℕ} {σ : Semisentence L n} (w : SemitermVec V L n 0),
      S.internalize V ⊢ (⌜∀¹* σ⌝ : Formula V L) 🡒 (⌜σ⌝ : Semiformula V L n).subst w
  | 0, σ, w => by simp
  | n + 1, σ, w => by
    have h₁ := tprovable_allClosure_imp_subst (σ := ∀¹ σ) (Matrix.vecTail w)
    simp only [LCWQIsoGödelQuote.all, Semiformula.substs_all] at h₁
    have h₂ := TProof.all_imp_subst (T := S)
      ((⌜σ⌝ : Semiformula V L (n + 1)).subst (SemitermVec.q (Matrix.vecTail w))) (w 0)
    rw [Semiformula.substs_q_substs_single,
      show (w 0 :> Matrix.vecTail w) = w from Matrix.cons_head_tail w] at h₂
    exact _root_.FFL.Entailment.C_trans h₁ h₂

omit [L.Eq] in
lemma tprovable_subst_of_allClosure {n : ℕ} {σ : Semisentence L n} (w : SemitermVec V L n 0)
    (h : S.internalize V ⊢ (⌜∀¹* σ⌝ : Formula V L)) :
    S.internalize V ⊢ (⌜σ⌝ : Semiformula V L n).subst w :=
  tprovable_allClosure_imp_subst S w ⨀ h

lemma tprovable_quote_eqAxiom [𝗘𝗤 L ⪯ S] {σ : Sentence L} (h : σ ∈ 𝗘𝗤 L) :
    S.internalize V ⊢ (⌜σ⌝ : Formula V L) := by
  have h₁ : S ⊢ σ :=
    _root_.FFL.Entailment.WeakerThan.pbl (𝓢 := 𝗘𝗤 L) (_root_.FFL.Entailment.by_axm h)
  exact tprovable_tquote_iff_provable_quote_sentence.mpr (internalize_provability h₁)

section eqAxiom

variable (s t u : Semiterm V L 0)

lemma tprovable_eqRefl_imp :
    S.internalize V ⊢ (⌜Theory.Eq.refl L⌝ : Formula V L) 🡒 Semiformula.equal t t := by
  have h₁ : S.internalize V ⊢ (⌜Theory.Eq.refl L⌝ : Formula V L) 🡒 _ :=
    tprovable_allClosure_imp_subst S
      (σ := (op(=).operator ![#0, #0] : Semisentence L 1)) ![t]
  simpa using h₁

lemma tprovable_equal_refl [𝗘𝗤 L ⪯ S] : S.internalize V ⊢ Semiformula.equal t t :=
  tprovable_eqRefl_imp S t ⨀ tprovable_quote_eqAxiom S Theory.IsEqAxiom.refl

lemma tprovable_eqSymm_imp : S.internalize V ⊢ (⌜Theory.Eq.symm L⌝ : Formula V L) 🡒
    Semiformula.equal s t 🡒 Semiformula.equal t s := by
  have h₁ : S.internalize V ⊢ (⌜Theory.Eq.symm L⌝ : Formula V L) 🡒 _ :=
    tprovable_allClosure_imp_subst S
      (σ := (op(=).operator ![#1, #0] 🡒 op(=).operator ![#0, #1] : Semisentence L 2)) ![t, s]
  simpa using h₁

lemma tprovable_equal_symm_imp [𝗘𝗤 L ⪯ S] :
    S.internalize V ⊢ Semiformula.equal s t 🡒 Semiformula.equal t s :=
  tprovable_eqSymm_imp S s t ⨀ tprovable_quote_eqAxiom S Theory.IsEqAxiom.symm

lemma tprovable_eqTrans_imp : S.internalize V ⊢ (⌜Theory.Eq.trans L⌝ : Formula V L) 🡒
    Semiformula.equal s t ⋏ Semiformula.equal t u 🡒 Semiformula.equal s u := by
  have h₁ : S.internalize V ⊢ (⌜Theory.Eq.trans L⌝ : Formula V L) 🡒 _ :=
    tprovable_allClosure_imp_subst S
      (σ := (op(=).operator ![#2, #1] 🡒 op(=).operator ![#1, #0] 🡒 op(=).operator ![#2, #0] :
        Semisentence L 3)) ![u, t, s]
  have h₂ : S.internalize V ⊢ (⌜Theory.Eq.trans L⌝ : Formula V L) 🡒
      Semiformula.equal s t 🡒 Semiformula.equal t u 🡒 Semiformula.equal s u := by
    simpa using h₁
  cl_prover [h₂]

lemma tprovable_equal_trans_imp [𝗘𝗤 L ⪯ S] :
    S.internalize V ⊢ Semiformula.equal s t ⋏ Semiformula.equal t u 🡒 Semiformula.equal s u :=
  tprovable_eqTrans_imp S s t u ⨀ tprovable_quote_eqAxiom S Theory.IsEqAxiom.trans

variable (s u : SemitermVec V L k 0)

lemma tprovable_eqFuncExt_imp (f : L.Func k) :
    S.internalize V ⊢ (⌜Theory.Eq.funcExt f⌝ : Formula V L) 🡒
      Matrix.conj (fun i ↦ Semiformula.equal (s i) (u i)) 🡒
        Semiformula.equal (Semiterm.func f s) (Semiterm.func f u) := by
  have h₁ := tprovable_allClosure_imp_subst S (n := k + k) (w := Fin.append s u)
    (σ := (Matrix.conj fun i : Fin k ↦ op(=).operator ![#(i.addCast k), #(i.addNat k)]) 🡒
      op(=).operator ![.func f fun i ↦ #(i.addCast k), .func f fun i ↦ #(i.addNat k)])
  simp only [LCWQIsoGödelQuote.imply, quote_conj, quote_eqop, Semiformula.substs_imp,
    Semiformula.substs_equal, Semiformula.substs_conj] at h₁
  simp only [Semiterm.empty_typed_quote_bvar, Semiterm.substs_bvar, Fin.append_addCast,
    Fin.append_addNat, Semiterm.empty_typed_quote_func, Semiterm.substs_func] at h₁
  rw [subst_append_addCast, subst_append_addNat] at h₁
  exact h₁

lemma tprovable_equal_func_imp [𝗘𝗤 L ⪯ S] (f : L.Func k) (s u : SemitermVec V L k 0) :
    S.internalize V ⊢ Matrix.conj (fun i ↦ Semiformula.equal (s i) (u i)) 🡒
      Semiformula.equal (Semiterm.func f s) (Semiterm.func f u) :=
  tprovable_eqFuncExt_imp S s u f ⨀ tprovable_quote_eqAxiom S (Theory.IsEqAxiom.funcExt f)

lemma tprovable_eqRelExt_imp (R : L.Rel k) :
    S.internalize V ⊢ (⌜Theory.Eq.relExt R⌝ : Formula V L) 🡒
      Matrix.conj (fun i ↦ Semiformula.equal (s i) (u i)) 🡒
        Semiformula.rel R s 🡒 Semiformula.rel R u := by
  have h₁ := tprovable_allClosure_imp_subst S (n := k + k) (w := Fin.append s u)
    (σ := (Matrix.conj fun i : Fin k ↦ op(=).operator ![#(i.addCast k), #(i.addNat k)]) 🡒
      .rel R (fun i ↦ #(i.addCast k)) 🡒 .rel R fun i ↦ #(i.addNat k))
  simp only [LCWQIsoGödelQuote.imply, quote_conj, quote_eqop, quote_rel_sentence,
    Semiformula.substs_imp, Semiformula.substs_equal, Semiformula.substs_conj,
    Semiformula.substs_rel] at h₁
  simp only [Semiterm.empty_typed_quote_bvar, Semiterm.substs_bvar, Fin.append_addCast,
    Fin.append_addNat] at h₁
  rw [subst_append_addCast, subst_append_addNat] at h₁
  exact h₁

lemma tprovable_rel_congr_imp [𝗘𝗤 L ⪯ S] (R : L.Rel k) (s u : SemitermVec V L k 0) :
    S.internalize V ⊢ Matrix.conj (fun i ↦ Semiformula.equal (s i) (u i)) 🡒
      (Semiformula.rel R s 🡒 Semiformula.rel R u) :=
  tprovable_eqRelExt_imp S s u R ⨀ tprovable_quote_eqAxiom S (Theory.IsEqAxiom.relExt R)

end eqAxiom

end Equality

/-! ## From typed proofs to derivability -/

section TypedDerivability

variable {s : V} {φ ψ : Formula V L}

lemma Derivable.of_tprovable (hs : IsFormulaSet L s)
    (h : T.internalize V ⊢ φ) : Derivable T (insert φ.val s) := by
  obtain ⟨b⟩ := h
  have := (TDerivation.wk (Γ := insert φ ⟨s, hs⟩) b (by intro x; simp; tauto)).toDerivable
  simpa using! this

lemma Derivable.modusPonens_typed (hφψ : Derivable T (insert (φ 🡒 ψ).val s))
    (hφ : Derivable T (insert φ.val s)) : Derivable T (insert ψ.val s) := by
  let Γ : Sequent V L := ⟨s, (IsFormulaSet.insert_iff.mp hφ.isFormulaSet).2⟩
  have d₁ : T.internalize V ⊢!ᵈᵉʳ insert (φ 🡒 ψ) Γ :=
    Derivable.toTDerivation _ (by simpa [Γ] using! hφψ)
  have d₂ : T.internalize V ⊢!ᵈᵉʳ insert φ Γ := Derivable.toTDerivation _ (by simpa [Γ] using! hφ)
  simpa [Γ] using! (TDerivation.modusPonens d₁ d₂).toDerivable

lemma Derivable.of_tprovable_imp (h : T.internalize V ⊢ φ 🡒 ψ)
    (hφ : Derivable T (insert φ.val s)) : Derivable T (insert ψ.val s) :=
  modusPonens_typed (of_tprovable (IsFormulaSet.insert_iff.mp hφ.isFormulaSet).2 h) hφ

lemma Derivable.of_tprovable_imp₂ {χ : Formula V L}
    (h : T.internalize V ⊢ φ 🡒 ψ 🡒 χ) (hφ : Derivable T (insert φ.val s))
    (hψ : Derivable T (insert ψ.val s)) : Derivable T (insert χ.val s) :=
  modusPonens_typed (of_tprovable_imp h hφ) hψ

lemma Derivable.conj_typed (hs : IsFormulaSet L s) :
    ∀ {k : ℕ} {φ : Fin k → Formula V L}, (∀ i, Derivable T (insert (φ i).val s)) →
      Derivable T (insert (Matrix.conj φ).val s)
  | 0, _, _ => Derivable.verum (by simpa using hs) (by simp)
  | k + 1, φ, h => by
    have := conj_typed hs (φ := Matrix.vecTail φ) fun i ↦ h i.succ
    simpa [Matrix.conj] using Derivable.and (h 0) this

lemma Derivable.insert_neg_of_imp (h : Derivable T (insert (φ 🡒 ψ).val s)) :
    Derivable T (insert (∼φ).val (insert ψ.val s)) := by
  have hs : IsFormulaSet L s := (IsFormulaSet.insert_iff.mp h.isFormulaSet).2
  have d : T.internalize V ⊢!ᵈᵉʳ insert (φ 🡒 ψ) ⟨s, hs⟩ :=
    Derivable.toTDerivation _ (by simpa using! h)
  have d' : T.internalize V ⊢!ᵈᵉʳ insert (∼φ) (insert ψ ⟨s, hs⟩) :=
    TDerivation.orInv (by simpa [Semiformula.imp_def] using d)
  simpa using! d'.toDerivable

lemma derivable_of_iff_mp (X Y : Formula V L)
    (hI : Derivable T (insert (X 🡘 Y).val s)) (hX : Derivable T (insert X.val s)) :
    Derivable T (insert Y.val s) :=
  Derivable.of_tprovable_imp₂ (by cl_prover) hI hX

lemma derivable_insert_or {nd tf : V} (hs : IsFormulaSet L s)
    (hnd : IsFormula L nd) (htf : IsFormula L tf) (h : Derivable T (insert nd (insert tf s))) :
    Derivable T (insert (nd ^⋎ tf) s) := by
  have hX : IsFormula L (nd ^⋎ tf) := IsSemiformula.or.mpr ⟨hnd, htf⟩
  have hsub : insert nd (insert tf s) ⊆ insert nd (insert tf (insert (nd ^⋎ tf) s)) := by
    intro x hx
    simp only [mem_bitInsert_iff] at hx ⊢
    tauto
  have hF : IsFormulaSet L (insert nd (insert tf (insert (nd ^⋎ tf) s))) :=
    IsFormulaSet.insert_iff.mpr ⟨hnd, IsFormulaSet.insert_iff.mpr ⟨htf,
      IsFormulaSet.insert_iff.mpr ⟨hX, hs⟩⟩⟩
  exact Derivable.or_m (mem_bitInsert_iff.mpr (Or.inl rfl)) (Derivable.wk hF hsub h)

lemma Semiformula.val_subst_fvar {φ : Semiformula V L 1} {u : V} :
    (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val = substs1 L ^&u φ.val := by
  simp [substs1]

end TypedDerivability

section Quantifiers

variable {n m k : ℕ} {φ ψ : Semiformula V L 1}

/-! ## Term vectors -/

@[simp high]
lemma Semiterm.shift_vecMap_bvar (f : Fin k → Fin n) :
    (Semiterm.shift ⨟ fun i ↦ (Semiterm.bvar (f i) : Semiterm V L n)) =
      fun i ↦ Semiterm.bvar (f i) := by
  funext i; simp

@[simp high]
lemma Semiterm.substs_vecMap_bvar (w : SemitermVec V L n m) (f : Fin k → Fin n) :
    ((Semiterm.subst w)⨟ fun i ↦ (Semiterm.bvar (f i) : Semiterm V L n)) = fun i ↦ w (f i) := by
  funext i; simp

@[simp high]
lemma Semiterm.shift_vecMap_fvar (f : Fin k → V) :
    (Semiterm.shift ⨟ fun i ↦ (Semiterm.fvar (f i) : Semiterm V L n)) =
      fun i ↦ Semiterm.fvar (f i + 1) := by
  funext i; simp

@[simp high]
lemma Semiterm.substs_vecMap_bvar_id (w : SemitermVec V L n m) :
    ((Semiterm.subst w)⨟ (Semiterm.bvar : Fin n → Semiterm V L n)) = w := by
  funext i; simp

@[simp high]
lemma Semiterm.substs_vecMap_fvar (w : SemitermVec V L n m) (f : Fin k → V) :
    ((Semiterm.subst w)⨟ fun i ↦ (Semiterm.fvar (f i) : Semiterm V L n)) =
      fun i ↦ Semiterm.fvar (f i) := by
  funext i; simp

lemma SemitermVec.q_eq_cons (w : Fin k → Term V L) :
    SemitermVec.q w = (Semiterm.bvar 0 :> fun i ↦ (w i).bShift) := by
  funext j
  cases j using Fin.cases <;> simp [SemitermVec.q]

@[simp]
lemma SemitermVec.q_one (w : SemitermVec V L 1 m) : w.q 1 = (w 0).bShift :=
  SemitermVec.q_succ w 0

lemma Semiterm.subst_nil_subst (t : Term V L) (w : SemitermVec V L n m) :
    (t.subst ![] : Semiterm V L n).subst w = t.subst ![] := by
  rw [Semiterm.substs_substs]
  congr 1
  funext i
  exact i.elim0

lemma Semiterm.shift_iterate_subst_nil (t : Term V L) (j : ℕ) :
    Semiterm.shift^[j] (t.subst ![] : Semiterm V L n) = (Semiterm.shift^[j] t).subst ![] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Semiterm.shift_substs]
    congr 1
    funext i
    exact i.elim0

/-! ## Blocks of universal quantifiers -/

@[simp]
lemma Semiterm.shift_iterate_bvar (z : Fin n) :
    Semiterm.shift^[k] (Semiterm.bvar z : Semiterm V L n) = Semiterm.bvar z :=
  Function.iterate_fixed (by simp) k

@[simp]
lemma Semiterm.shift_iterate_fvar (x : V) :
    Semiterm.shift^[k] (Semiterm.fvar x : Semiterm V L n) = Semiterm.fvar (x + k) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, add_assoc]

@[simp high]
lemma Semiterm.shift_iterate_vecMap_bvar (f : Fin k → Fin n) (a : ℕ) :
    (Semiterm.shift^[a] ⨟ fun i ↦ (Semiterm.bvar (f i) : Semiterm V L n)) =
      fun i ↦ Semiterm.bvar (f i) := by
  funext i; simp

@[simp high]
lemma Semiterm.shift_iterate_vecMap_fvar (f : Fin k → V) (a : ℕ) :
    (Semiterm.shift^[a] ⨟ fun i ↦ (Semiterm.fvar (f i) : Semiterm V L n)) =
      fun i ↦ Semiterm.fvar (f i + a) := by
  funext i; simp

namespace Semiformula

@[simp]
lemma shift_iterate_verum : shift^[k] (⊤ : Semiformula V L n) = ⊤ :=
  Function.iterate_fixed shift_verum k

@[simp]
lemma shift_iterate_and (φ ψ : Semiformula V L n) : shift^[k] (φ ⋏ ψ) = shift^[k] φ ⋏ shift^[k] ψ :=
  Function.Semiconj₂.iterate (op := (· ⋏ ·)) shift_and k φ ψ

@[simp]
lemma shift_iterate_imp (φ ψ : Semiformula V L n) : shift^[k] (φ 🡒 ψ) = shift^[k] φ 🡒 shift^[k] ψ :=
  Function.Semiconj₂.iterate (op := (· 🡒 ·)) shift_imp k φ ψ

@[simp]
lemma shift_iterate_iff (φ ψ : Semiformula V L n) : shift^[k] (φ 🡘 ψ) = shift^[k] φ 🡘 shift^[k] ψ :=
  Function.Semiconj₂.iterate (op := (· 🡘 ·)) shift_iff k φ ψ

@[simp]
lemma shift_iterate_all (φ : Semiformula V L (n + 1)) : shift^[k] (∀¹ φ) = ∀¹ shift^[k] φ :=
  ((Function.Semiconj.iterate_right (f := (∀¹ ·)) (fun φ ↦ (shift_all φ).symm) k) φ).symm

@[simp]
lemma shift_conj (v : Fin m → Semiformula V L n) :
    (Matrix.conj v).shift = Matrix.conj fun i ↦ (v i).shift :=
  Matrix.conj_map shift shift_verum shift_and v

@[simp]
lemma shift_iterate_conj (v : Fin m → Semiformula V L n) :
    shift^[k] (Matrix.conj v) = Matrix.conj fun i ↦ shift^[k] (v i) :=
  Matrix.conj_map shift^[k] shift_iterate_verum shift_iterate_and v

@[simp]
lemma shift_iterate_allItr (φ : Semiformula V L (n + m)) :
    shift^[k] (∀¹^[m] φ) = ∀¹^[m] shift^[k] φ := by
  induction m with
  | zero => rfl
  | succ m ih => simp [allItr_succ, ih (∀¹ φ)]

@[simp]
lemma shift_allItr (φ : Semiformula V L (n + m)) : (∀¹^[m] φ).shift = ∀¹^[m] φ.shift := by
  simpa using shift_iterate_allItr (k := 1) φ

/-- A semiformula without free variables. -/
def IsSemisentence (φ : Semiformula V L n) : Prop := φ.shift = φ

lemma IsSemisentence.shift_eq {φ : Semiformula V L n} (h : φ.IsSemisentence) : φ.shift = φ := h

lemma IsSemisentence.of_shift_eq {φ : Semiformula V L n} (h : φ.shift = φ) : φ.IsSemisentence := h

namespace IsSemisentence

variable {φ ψ : Semiformula V L n}

@[simp]
lemma verum : (⊤ : Semiformula V L n).IsSemisentence := shift_verum

@[simp]
lemma falsum : (⊥ : Semiformula V L n).IsSemisentence := shift_falsum

lemma and (hφ : φ.IsSemisentence) (hψ : ψ.IsSemisentence) : (φ ⋏ ψ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq, hψ.shift_eq]

lemma or (hφ : φ.IsSemisentence) (hψ : ψ.IsSemisentence) : (φ ⋎ ψ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq, hψ.shift_eq]

lemma neg (hφ : φ.IsSemisentence) : (∼φ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq]

lemma imp (hφ : φ.IsSemisentence) (hψ : ψ.IsSemisentence) : (φ 🡒 ψ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq, hψ.shift_eq]

lemma iff (hφ : φ.IsSemisentence) (hψ : ψ.IsSemisentence) : (φ 🡘 ψ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq, hψ.shift_eq]

lemma all {φ : Semiformula V L (n + 1)} (hφ : φ.IsSemisentence) : (∀¹ φ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq]

lemma exs {φ : Semiformula V L (n + 1)} (hφ : φ.IsSemisentence) : (∃¹ φ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq]

lemma allItr {m : ℕ} {φ : Semiformula V L (n + m)} (hφ : φ.IsSemisentence) :
    (∀¹^[m] φ).IsSemisentence := by
  simp [IsSemisentence, hφ.shift_eq]

lemma conj {m : ℕ} {v : Fin m → Semiformula V L n} (hv : ∀ i, (v i).IsSemisentence) :
    (Matrix.conj v).IsSemisentence := by
  simp [IsSemisentence, fun i ↦ (hv i).shift_eq]

end IsSemisentence

attribute [local simp] shift_substs in
@[simp]
lemma shift_iterate_subst (w : SemitermVec V L n m) (φ : Semiformula V L n) :
    shift^[k] (φ.subst w) = (shift^[k] φ).subst (Semiterm.shift^[k] ⨟ w) := by
  induction k generalizing φ w with
  | zero => rfl
  | succ k ih => simp [ih, Matrix.vecMap_vecMap_comp', Function.comp_def]

@[simp]
lemma free_and (φ ψ : Semiformula V L 1) : (φ ⋏ ψ).free = φ.free ⋏ ψ.free := by
  simp [free]

@[simp]
lemma free_neg (φ : Semiformula V L 1) : (∼φ).free = ∼φ.free := by simp [free]

@[simp]
lemma free_imp (φ ψ : Semiformula V L 1) : (φ 🡒 ψ).free = φ.free 🡒 ψ.free := by
  simp [free]

@[simp]
lemma free_iff (φ ψ : Semiformula V L 1) : (φ 🡘 ψ).free = φ.free 🡘 ψ.free := by
  simp [free]

end Semiformula

open _root_.FFL.Entailment

lemma TProof.subst_imp_exs (φ : Semiformula V L 1) (t : Term V L) :
    T.internalize V ⊢ φ.subst ![t] 🡒 ∃¹ φ := ⟨by
  rw [Semiformula.imp_def]
  apply TDerivation.or
  apply TDerivation.rotate₁
  apply TDerivation.exs t
  exact TDerivation.em (φ.subst ![t])⟩

/-- Specialisation of `k` universal quantifiers. -/
lemma TProof.allItr_specialize (φ : Semiformula V L (0 + k))
    (w : SemitermVec V L (0 + k) 0) : T.internalize V ⊢ (∀¹^[k] φ) 🡒 φ.subst w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := ih (∀¹ φ) (Matrix.vecTail w)
    have h₂ := all_imp_subst (T := T) (φ.subst (SemitermVec.q (Matrix.vecTail w))) (w 0)
    rw [Semiformula.substs_q_substs_single,
      show (w 0 :> Matrix.vecTail w) = w from Matrix.cons_head_tail w] at h₂
    rw [Semiformula.substs_all] at h₁
    exact C_trans h₁ h₂

private lemma free_subst_q_fvar (ψ : Semiformula V L (k + 1)) :
    (ψ.subst (SemitermVec.q fun i : Fin k ↦ Semiterm.fvar (i : V))).free =
      ψ.shift.subst fun i ↦ Semiterm.fvar (i : V) := by
  rw [Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Generalisation over `k` fresh free variables under a hypothesis. -/
lemma TProof.allItr_generalize_imp {C : Formula V L} {φ : Semiformula V L (0 + k)}
    (h : T.internalize V ⊢ Semiformula.shift^[k] C 🡒
      (Semiformula.shift^[k] φ).subst fun i ↦ Semiterm.fvar (i : V)) :
    T.internalize V ⊢ C 🡒 ∀¹^[k] φ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih (φ := ∀¹ φ)
    rw [Semiformula.shift_iterate_all, Semiformula.substs_all]
    apply Nonempty.map TProof.generalizeAux
    rw [free_subst_q_fvar (k := 0 + k), ← Function.iterate_succ_apply' Semiformula.shift,
      ← Function.iterate_succ_apply' Semiformula.shift]
    exact h

lemma TProof.generalize_imp {C : Formula V L} (h : T.internalize V ⊢ C.shift 🡒 φ.free) :
    T.internalize V ⊢ C 🡒 ∀¹ φ :=
  Nonempty.map TProof.generalizeAux h

lemma TProof.shift_iterate! {φ : Formula V L} (h : T.internalize V ⊢ φ) (k : ℕ) :
    T.internalize V ⊢ Semiformula.shift^[k] φ := by
  induction k with
  | zero => exact h
  | succ k ih => simpa [Function.iterate_succ_apply'] using TProof.shift! ih

lemma Semiformula.subst_shift_iterate_subst_bvar (χ : Semiformula V L 1) (j : Fin n)
    (w : SemitermVec V L n 0) :
    (Semiformula.shift^[k] (χ.subst ![Semiterm.bvar j])).subst w =
      (Semiformula.shift^[k] χ).subst ![w j] := by
  rw [Semiformula.shift_iterate_subst, Semiformula.substs_substs]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => exact i.elim0

lemma TProof.all_imp_all_of_free (h : T.internalize V ⊢ φ.free 🡒 ψ.free) :
    T.internalize V ⊢ ∀¹ φ 🡒 ∀¹ ψ :=
  FiniteContext.emptyPrf <| TProof.all_imp_all! (Γ := []) <| FiniteContext.of h

lemma TProof.exs_imp_of_free {R : Formula V L} (h : T.internalize V ⊢ φ.free 🡒 R.shift) :
    T.internalize V ⊢ ∃¹ φ 🡒 R := by
  have h₁ : [∼R] ⊢[T.internalize V] ∀¹ (∼φ) := by
    apply TProof.generalize!
    apply FiniteContext.provable_iff.mpr
    have h₄ : T.internalize V ⊢ ∼R.shift 🡒 ∼(φ.free) := by cl_prover [h]
    simpa [Semiformula.free] using h₄
  have h₂ : T.internalize V ⊢ ∀¹ (∼φ) 🡒 ∼(∃¹ φ) := by
    simp
  have h₃ : T.internalize V ⊢ ∼R 🡒 ∀¹ (∼φ) := by
    simpa using FiniteContext.provable_iff.mp h₁
  cl_prover [h₂, h₃]

lemma tprovable_all_imp_all (D φ : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ φ 🡒 ∀¹ (D 🡒 φ) :=
  TProof.all_imp_all_of_free <| by simp only [Semiformula.free_imp]; cl_prover

lemma tprovable_all_imp_imp_all (E F : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (E 🡒 F) 🡒 ∀¹ E 🡒 ∀¹ F := by
  have h₂ := TProof.all_imp_subst (T := T) (E.shift 🡒 F.shift) (Semiterm.fvar 0)
  have h₃ := TProof.all_imp_subst (T := T) E.shift (Semiterm.fvar 0)
  rw [Semiformula.substs_imp] at h₂
  have h₁ : T.internalize V ⊢ ((∀¹ (E 🡒 F)) ⋏ (∀¹ E)) 🡒 ∀¹ F := by
    apply TProof.generalize_imp
    simp only [Semiformula.shift_and, Semiformula.shift_all, Semiformula.shift_imp,
      Semiformula.free]
    cl_prover [h₂, h₃]
  cl_prover [h₁]

lemma all_iff_imp_all_imp_imp_left (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒 ∀¹ (D 🡒 B 🡒 A) :=
  TProof.all_imp_all_of_free <| by simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover

lemma all_iff_imp_all_imp_imp_right (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒 ∀¹ (D 🡒 A 🡒 B) :=
  TProof.all_imp_all_of_free <| by simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover

lemma tprovable_all_iff_all (E F : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (E 🡘 F) 🡒 (∀¹ E 🡘 ∀¹ F) := by
  have h₁ : T.internalize V ⊢ ∀¹ (E 🡘 F : Semiformula V L 1) 🡒 ∀¹ (E 🡒 F) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover
  have h₂ : T.internalize V ⊢ ∀¹ (E 🡘 F : Semiformula V L 1) 🡒 ∀¹ (F 🡒 E) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover
  cl_prover [h₁, h₂, tprovable_all_imp_imp_all (T := T) E F,
    tprovable_all_imp_imp_all (T := T) F E]

lemma tprovable_all_iff_all_domain (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (A 🡘 B) 🡒 (∀¹ (D 🡒 A) 🡘 ∀¹ (D 🡒 B)) := by
  have h₁ : T.internalize V ⊢ ∀¹ (A 🡘 B : Semiformula V L 1) 🡒
      ∀¹ ((D 🡒 A) 🡘 (D 🡒 B) : Semiformula V L 1) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover
  cl_prover [h₁, tprovable_all_iff_all (T := T) (D 🡒 A) (D 🡒 B)]

lemma tprovable_all_iff_exs_domain (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (A 🡘 B) 🡒 (∃¹ (D ⋏ A) 🡘 ∃¹ (D ⋏ B)) := by
  have h₁ : T.internalize V ⊢ ∀¹ (A 🡘 B : Semiformula V L 1) 🡒
      ∀¹ (∼(D ⋏ A) 🡘 ∼(D ⋏ B) : Semiformula V L 1) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_iff, Semiformula.free_neg, Semiformula.free_and]; cl_prover
  have h₂ : T.internalize V ⊢ ∀¹ (∼(D ⋏ A) 🡘 ∼(D ⋏ B)) 🡒 (∼(∃¹ (D ⋏ A)) 🡘 ∼(∃¹ (D ⋏ B))) := by
    simpa using tprovable_all_iff_all (T := T) (∼(D ⋏ A)) (∼(D ⋏ B))
  cl_prover [h₁, h₂]

/-- Equivalence on the domain `D` of the matrices of universal quantifiers relativized to `D`. -/
lemma tprovable_all_imp_iff_all_domain (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒 (∀¹ (D 🡒 A) 🡘 ∀¹ (D 🡒 B)) := by
  have h₁ : T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒
      ∀¹ ((D 🡒 A) 🡘 (D 🡒 B) : Semiformula V L 1) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_imp, Semiformula.free_iff]; cl_prover
  cl_prover [h₁, tprovable_all_iff_all (T := T) (D 🡒 A) (D 🡒 B)]

lemma tprovable_all_iff_exs (E F : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (E 🡘 F) 🡒 (∃¹ E 🡘 ∃¹ F) := by
  have h₁ : T.internalize V ⊢ ∀¹ (E 🡘 F : Semiformula V L 1) 🡒 ∀¹ (∼E 🡘 ∼F : Semiformula V L 1) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_iff, Semiformula.free_neg]; cl_prover
  have h₂ : T.internalize V ⊢ ∀¹ (∼E 🡘 ∼F) 🡒 (∼(∃¹ E) 🡘 ∼(∃¹ F)) := by
    simpa using tprovable_all_iff_all (T := T) (∼E) (∼F)
  cl_prover [h₁, h₂]

/-- Equivalence on the domain `D` of the matrices of existential quantifiers relativized to `D`. -/
lemma tprovable_all_imp_iff_exs_domain (D A B : Semiformula V L 1) :
    T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒 (∃¹ (D ⋏ A) 🡘 ∃¹ (D ⋏ B)) := by
  have h₁ : T.internalize V ⊢ ∀¹ (D 🡒 (A 🡘 B)) 🡒
      ∀¹ ((D ⋏ A) 🡘 (D ⋏ B) : Semiformula V L 1) :=
    TProof.all_imp_all_of_free <| by
      simp only [Semiformula.free_imp, Semiformula.free_iff, Semiformula.free_and]; cl_prover
  cl_prover [h₁, tprovable_all_iff_exs (T := T) (D ⋏ A) (D ⋏ B)]

/-- Transitivity of equivalence under a universal quantifier, the second equivalence holding on the
domain `D`. -/
lemma tprovable_all_iff_imp_all_imp_iff {D A B C : Semiformula V L 1}
    (h : T.internalize V ⊢ ∀¹ (D 🡒 (B 🡘 C))) :
    T.internalize V ⊢ ∀¹ (A 🡘 B) 🡒 ∀¹ (D 🡒 (A 🡘 C)) := by
  apply TProof.generalize_imp
  have h₁ := TProof.all_imp_subst (T := T) (A 🡘 B).shift (Semiterm.fvar 0)
  have h₂ := TProof.all_imp_subst (T := T) (D 🡒 (B 🡘 C)).shift (Semiterm.fvar 0)
  have h₃ : T.internalize V ⊢ ∀¹ (D 🡒 (B 🡘 C)).shift := by simpa using TProof.shift! h
  simp only [Semiformula.free, Semiformula.shift_all, Semiformula.shift_imp,
    Semiformula.shift_and, LogicalConnective.iff, Semiformula.substs_imp, Semiformula.substs_and]
    at h₁ h₂ h₃ ⊢
  cl_prover 256 [h₁, h₂, h₃]

lemma tprovable_all_iff_trans {A B C : Semiformula V L 1} (h₁ : T.internalize V ⊢ ∀¹ (A 🡘 B))
    (h₂ : T.internalize V ⊢ ∀¹ (B 🡘 C)) : T.internalize V ⊢ ∀¹ (A 🡘 C) := by
  have h₃ : T.internalize V ⊢ ∀¹ ((A 🡘 B) 🡒 (B 🡘 C) 🡒 (A 🡘 C)) := by
    apply TProof.all!
    simp only [Semiformula.free_imp, Semiformula.free_iff]
    cl_prover
  exact tprovable_all_imp_imp_all _ _ ⨀ (tprovable_all_imp_imp_all _ _ ⨀ h₃ ⨀ h₁) ⨀ h₂

lemma tprovable_all_of_all_imp_imp {E F G : Semiformula V L 1}
    (h : T.internalize V ⊢ ∀¹ (E 🡒 F 🡒 G)) (h₁ : T.internalize V ⊢ ∀¹ E)
    (h₂ : T.internalize V ⊢ ∀¹ F) : T.internalize V ⊢ ∀¹ G :=
  tprovable_all_imp_imp_all F G ⨀ (tprovable_all_imp_imp_all E (F 🡒 G) ⨀ h ⨀ h₁) ⨀ h₂

lemma tprovable_all_iff_symm {A B : Semiformula V L 1} (h : T.internalize V ⊢ ∀¹ (A 🡘 B)) :
    T.internalize V ⊢ ∀¹ (B 🡘 A) := by
  have h₁ : T.internalize V ⊢ ∀¹ ((A 🡘 B) 🡒 (B 🡘 A)) := by
    apply TProof.all!
    simp only [Semiformula.free_imp, Semiformula.free_iff]
    cl_prover
  exact tprovable_all_imp_imp_all _ _ ⨀ h₁ ⨀ h

lemma tprovable_all_iff_all_of_domain {D : Semiformula V L 1} (hd : T.internalize V ⊢ ∀¹ D)
    (A B : Semiformula V L 1) : T.internalize V ⊢ ∀¹ (A 🡘 B) 🡒 (∀¹ A 🡘 ∀¹ (D 🡒 B)) := by
  have h₁ := TProof.all_imp_subst (T := T) (A.shift 🡘 B.shift) (Semiterm.fvar 0)
  have h₂ := TProof.all_imp_subst (T := T) D.shift (Semiterm.fvar 0)
  rw [Semiformula.substs_imply] at h₁
  have h₃ : T.internalize V ⊢ ((∀¹ (A 🡘 B)) ⋏ (∀¹ D)) 🡒 ∀¹ (A 🡘 (D 🡒 B)) := by
    apply TProof.generalize_imp
    simp only [Semiformula.shift_and, Semiformula.shift_all, Semiformula.shift_iff,
      Semiformula.shift_imp, Semiformula.free, Semiformula.substs_imply, Semiformula.substs_imp]
    cl_prover [h₁, h₂]
  cl_prover [hd, h₃, tprovable_all_iff_all (T := T) A (D 🡒 B)]

lemma tprovable_exs_iff_exs_of_domain {D : Semiformula V L 1} (hd : T.internalize V ⊢ ∀¹ D)
    (A B : Semiformula V L 1) : T.internalize V ⊢ ∀¹ (A 🡘 B) 🡒 (∃¹ A 🡘 ∃¹ (D ⋏ B)) := by
  have h₁ := TProof.all_imp_subst (T := T) (A.shift 🡘 B.shift) (Semiterm.fvar 0)
  have h₂ := TProof.all_imp_subst (T := T) D.shift (Semiterm.fvar 0)
  rw [Semiformula.substs_imply] at h₁
  have h₃ : T.internalize V ⊢ ((∀¹ (A 🡘 B)) ⋏ (∀¹ D)) 🡒 ∀¹ (A 🡘 (D ⋏ B)) := by
    apply TProof.generalize_imp
    simp only [Semiformula.shift_and, Semiformula.shift_all, Semiformula.shift_iff,
      Semiformula.free, Semiformula.substs_imply, Semiformula.substs_and]
    cl_prover [h₁, h₂]
  cl_prover [hd, h₃, tprovable_all_iff_exs (T := T) A (D ⋏ B)]

/-! ## Provable equivalences of formula codes -/

variable {d d' p q X X' Y Y' : V}

lemma provable_iff_iff_tprovable (hp : IsFormula L p) (hq : IsFormula L q) :
    Provable T (iff L p q) ↔ T.internalize V ⊢ (⟨p, hp⟩ : Formula V L) 🡘 ⟨q, hq⟩ := by
  rw [tprovable_iff_provable, Semiformula.val_iff]

lemma provable_iff_and (hX : IsFormula L X) (hX' : IsFormula L X') (hY : IsFormula L Y)
    (hY' : IsFormula L Y') (h₁ : Provable T (iff L X X')) (h₂ : Provable T (iff L Y Y')) :
    Provable T (iff L (X ^⋏ Y) (X' ^⋏ Y')) := by
  replace h₁ := (provable_iff_iff_tprovable hX hX').mp h₁
  replace h₂ := (provable_iff_iff_tprovable hY hY').mp h₂
  have h₃ : T.internalize V ⊢ ((⟨X, hX⟩ : Formula V L) ⋏ ⟨Y, hY⟩) 🡘
      ((⟨X', hX'⟩ : Formula V L) ⋏ ⟨Y', hY'⟩) := by cl_prover [h₁, h₂]
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_and] using h₃

lemma provable_iff_or (hX : IsFormula L X) (hX' : IsFormula L X') (hY : IsFormula L Y)
    (hY' : IsFormula L Y') (h₁ : Provable T (iff L X X')) (h₂ : Provable T (iff L Y Y')) :
    Provable T (iff L (X ^⋎ Y) (X' ^⋎ Y')) := by
  replace h₁ := (provable_iff_iff_tprovable hX hX').mp h₁
  replace h₂ := (provable_iff_iff_tprovable hY hY').mp h₂
  have h₃ : T.internalize V ⊢ ((⟨X, hX⟩ : Formula V L) ⋎ ⟨Y, hY⟩) 🡘
      ((⟨X', hX'⟩ : Formula V L) ⋎ ⟨Y', hY'⟩) := by cl_prover [h₁, h₂]
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_or] using h₃

lemma provable_iff_neg (hX : IsFormula L X) (hX' : IsFormula L X') (h : Provable T (iff L X X')) :
    Provable T (iff L (neg L X) (neg L X')) := by
  replace h := (provable_iff_iff_tprovable hX hX').mp h
  have h₁ : T.internalize V ⊢ (∼(⟨X, hX⟩ : Formula V L)) 🡘 ∼⟨X', hX'⟩ := by cl_prover [h]
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_neg] using h₁

private lemma tprovable_all_iff_of_free (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) :
    T.internalize V ⊢ ∀¹ ((⟨p, by simpa using hp⟩ : Semiformula V L 1) 🡘 ⟨q, by simpa using hq⟩) :=
  TProof.all! (by
    simpa only [tprovable_iff_provable, Semiformula.free_iff, Semiformula.val_iff,
      Semiformula.free_val] using h :
    T.internalize V ⊢
      ((⟨p, by simpa using hp⟩ : Semiformula V L 1) 🡘 ⟨q, by simpa using hq⟩).free)

lemma provable_all_iff_all_of_domain (hd : IsSemiformula L 1 d) (hdp : Provable T (^∀ d))
    (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) : Provable T (iff L (^∀ p) (^∀ imp L d q)) := by
  have h₂ : T.internalize V ⊢ ∀¹ (⟨d, by simpa using hd⟩ : Semiformula V L 1) :=
    tprovable_iff_provable.mpr hdp
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_all,
    Semiformula.val_imp] using
    tprovable_all_iff_all_of_domain h₂ _ _ ⨀ tprovable_all_iff_of_free (V := V) hp hq h

lemma provable_exs_iff_exs_of_domain (hd : IsSemiformula L 1 d) (hdp : Provable T (^∀ d))
    (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) : Provable T (iff L (^∃ p) (^∃ (d ^⋏ q))) := by
  have h₂ : T.internalize V ⊢ ∀¹ (⟨d, by simpa using hd⟩ : Semiformula V L 1) :=
    tprovable_iff_provable.mpr hdp
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_exs,
    Semiformula.val_and] using
    tprovable_exs_iff_exs_of_domain h₂ _ _ ⨀ tprovable_all_iff_of_free (V := V) hp hq h

lemma provable_all_imp_iff_all_imp (hd : IsSemiformula L 1 d) (hd' : IsSemiformula L 1 d')
    (hdd : Provable T (^∀ iff L d d')) (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) :
    Provable T (iff L (^∀ imp L d p) (^∀ imp L d' q)) := by
  set P : Semiformula V L 1 := ⟨p, by simpa using hp⟩
  set Q : Semiformula V L 1 := ⟨q, by simpa using hq⟩
  set D : Semiformula V L 1 := ⟨d, by simpa using hd⟩
  set D' : Semiformula V L 1 := ⟨d', by simpa using hd'⟩
  have h₁ : T.internalize V ⊢ ∀¹ (P 🡘 Q) := tprovable_all_iff_of_free hp hq h
  have h₂ : T.internalize V ⊢ ∀¹ (D 🡘 D') := by
    simpa only [tprovable_iff_provable, Semiformula.val_all, Semiformula.val_iff] using hdd
  have h₃ : T.internalize V ⊢ ∀¹ ((D 🡘 D') 🡒 (P 🡘 Q) 🡒 ((D 🡒 P) 🡘 (D' 🡒 Q))) := by
    apply TProof.all!
    simp only [Semiformula.free_imp, Semiformula.free_iff]
    cl_prover
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_all,
    Semiformula.val_imp] using
      tprovable_all_iff_all _ _ ⨀ tprovable_all_of_all_imp_imp h₃ h₂ h₁

lemma provable_exs_and_iff_exs_and (hd : IsSemiformula L 1 d) (hd' : IsSemiformula L 1 d')
    (hdd : Provable T (^∀ iff L d d')) (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) :
    Provable T (iff L (^∃ (d ^⋏ p)) (^∃ (d' ^⋏ q))) := by
  set P : Semiformula V L 1 := ⟨p, by simpa using hp⟩
  set Q : Semiformula V L 1 := ⟨q, by simpa using hq⟩
  set D : Semiformula V L 1 := ⟨d, by simpa using hd⟩
  set D' : Semiformula V L 1 := ⟨d', by simpa using hd'⟩
  have h₁ : T.internalize V ⊢ ∀¹ (P 🡘 Q) := tprovable_all_iff_of_free hp hq h
  have h₂ : T.internalize V ⊢ ∀¹ (D 🡘 D') := by
    simpa only [tprovable_iff_provable, Semiformula.val_all, Semiformula.val_iff] using hdd
  have h₃ : T.internalize V ⊢ ∀¹ ((D 🡘 D') 🡒 (P 🡘 Q) 🡒 ((D ⋏ P) 🡘 (D' ⋏ Q))) := by
    apply TProof.all!
    simp only [Semiformula.free_imp, Semiformula.free_iff, Semiformula.free_and]
    cl_prover
  simpa only [tprovable_iff_provable, Semiformula.val_iff, Semiformula.val_exs,
    Semiformula.val_and] using tprovable_all_iff_exs _ _ ⨀ tprovable_all_of_all_imp_imp h₃ h₂ h₁

/-- A quantifier binding no variable can be dropped. -/
lemma provable_iff_qqQuant (hX : IsFormula L X) (Γ : Polarity) :
    Provable T (iff L X (qqQuant Γ X)) := by
  let φ : Formula V L := ⟨X, hX⟩
  let ψ : Semiformula V L 1 := φ.subst ![]
  have hψ : ψ.val = X := subst_eq_self (n := 0) hX (by simp) (by simp)
  have hsubst (t : Term V L) : ψ.subst ![t] = φ := by
    simp [ψ, Semiformula.substs_substs]
  have hfree : ψ.free = φ.shift := by
    simp [ψ, Semiformula.free, Semiformula.shift_substs, Semiformula.substs_substs]
  cases Γ
  · have h₁ := TProof.subst_imp_exs (T := T) ψ (Semiterm.fvar 0)
    have h₂ : T.internalize V ⊢ ∃¹ ψ 🡒 φ := TProof.exs_imp_of_free (by rw [hfree]; cl_prover)
    rw [hsubst] at h₁
    have h : T.internalize V ⊢ φ 🡘 ∃¹ ψ := by cl_prover [h₁, h₂]
    simpa [tprovable_iff_provable, hψ, φ] using h
  · have h₁ := TProof.all_imp_subst (T := T) ψ (Semiterm.fvar 0)
    have h₂ : T.internalize V ⊢ φ 🡒 ∀¹ ψ := TProof.generalize_imp (by rw [hfree]; cl_prover)
    rw [hsubst] at h₁
    have h : T.internalize V ⊢ φ 🡘 ∀¹ ψ := by cl_prover [h₁, h₂]
    simpa [tprovable_iff_provable, hψ, φ] using h

lemma provable_iff_qqQuant_qqQuant (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Provable T (iff L (free L p) (free L q))) (Γ : Polarity) :
    Provable T (iff L (qqQuant Γ p) (qqQuant Γ q)) := by
  have h₁ := tprovable_all_iff_of_free (V := V) hp hq h
  cases Γ
  · simpa [tprovable_iff_provable] using tprovable_all_iff_exs _ _ ⨀ h₁
  · simpa [tprovable_iff_provable] using tprovable_all_iff_all _ _ ⨀ h₁

end Quantifiers

section CutFree

open PeanoMinus ISigma0 ISigma1

namespace CutFreeDerivation

variable (T)

/-- The one-step unfolding of cut-free derivability: `d` is a coded axiom leaf, a
`⊤`-introduction, an and/or/all/exists-introduction whose immediate subderivation(s) lie in
`C`, a weakening or shift of a derivation in `C`, or a `T`-axiom leaf — the clauses of Foundation's
`Derivation.Phi` with the cut clause omitted. -/
def Phi (C : Set V) (d : V) : Prop :=
  IsFormulaSet L (fstIdx d) ∧
  ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
    (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
    (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
      (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
    (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
      fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
    (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
      fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
    (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
      fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
    (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
    (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
    (∃ s p w, d = axm s p w ∧ p ∈ s ∧ L.IsSentence p ∧ T.IsAxiomWitness w p) )

/-- A restatement of `Phi` in which each existential over `C` is bounded by `d`. -/
private lemma phi_iff (C d : V) :
    Phi T {x | x ∈ C} d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s < d, ∃ p < d, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s < d, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧ fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        d = allIntro s p dp ∧ ^∀ p ∈ s ∧
        fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d, d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d, d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ w < d,
        d = axm s p w ∧ p ∈ s ∧ L.IsSentence p ∧ T.IsAxiomWitness w p) ) := by
  constructor
  · rintro ⟨hs, H⟩
    use hs
    rcases H with (⟨s, p, rfl, h⟩ | ⟨s, rfl, h⟩ | ⟨s, p, q, dp, dq, rfl, h⟩ |
      ⟨s, p, q, dpq, rfl, h⟩ | ⟨s, p, dp, rfl, h⟩ | ⟨s, p, t, dp, rfl, h⟩ |
      ⟨s, d', rfl, h⟩ | ⟨s, d', rfl, h⟩ | ⟨s, p, w, rfl, h⟩)
    · disj 1; exact ⟨s, by simp, p, by simp, rfl, h⟩
    · disj 2; exact ⟨s, by simp, rfl, h⟩
    · disj 3
      exact ⟨s, by simp, p, by simp, q, by simp, dp, by simp, dq, by simp, rfl, h⟩
    · disj 4
      exact ⟨s, by simp, p, by simp, q, by simp, dpq, by simp, rfl, h⟩
    · disj 5
      exact ⟨s, by simp, p, by simp, dp, by simp, rfl, h⟩
    · disj 6
      exact ⟨s, by simp, p, by simp, t, by simp, dp, by simp, rfl, h⟩
    · disj 7
      exact ⟨s, by simp, d', by simp, rfl, h⟩
    · disj 8
      exact ⟨s, by simp, d', by simp, rfl, h⟩
    · disj 9
      exact ⟨s, by simp, p, by simp, w, by simp, rfl, h⟩
  · rintro ⟨hs, H⟩
    use hs
    rcases H with (⟨s, _, p, _, rfl, h⟩ | ⟨s, _, rfl, h⟩ |
      ⟨s, _, p, _, q, _, dp, _, dq, _, rfl, h⟩ | ⟨s, _, p, _, q, _, dpq, _, rfl, h⟩ |
      ⟨s, _, p, _, dp, _, rfl, h⟩ | ⟨s, _, p, _, t, _, dp, _, rfl, h⟩ |
      ⟨s, _, d', _, rfl, h⟩ | ⟨s, _, d', _, rfl, h⟩ | ⟨s, _, p, _, w, _, h⟩)
    · disj 1; exact ⟨s, p, rfl, h⟩
    · disj 2; exact ⟨s, rfl, h⟩
    · disj 3; exact ⟨s, p, q, dp, dq, rfl, h⟩
    · disj 4; exact ⟨s, p, q, dpq, rfl, h⟩
    · disj 5; exact ⟨s, p, dp, rfl, h⟩
    · disj 6; exact ⟨s, p, t, dp, rfl, h⟩
    · disj 7; exact ⟨s, d', rfl, h⟩
    · disj 8; exact ⟨s, d', rfl, h⟩
    · disj 9; exact ⟨s, p, w, h⟩

/-- The `𝚫ᴬ₁` fixpoint blueprint of `Phi`. -/
noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “d C.
    (∃ fst, !fstIdxDef fst d ∧ !(isFormulaSet L).sigma fst) ∧
    ( (∃ s < d, ∃ p < d, !axLGraph d s p ∧ p ∈ s ∧ ∃ np, !(negGraph L) np p ∧ np ∈ s) ∨
      (∃ s < d, !verumIntroGraph d s ∧ ∃ vrm, !qqVerumDef vrm ∧ vrm ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andIntroGraph d s p q dp dq ∧ (∃ and, !qqAndDef and p q ∧ and ∈ s) ∧
          (∃ c, !fstIdxDef c dp ∧ !insertDef c p s ∧ dp ∈ C) ∧
          (∃ c, !fstIdxDef c dq ∧ !insertDef c q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        !orIntroGraph d s p q dpq ∧ (∃ or, !qqOrDef or p q ∧ or ∈ s) ∧
        ∃ c, !fstIdxDef c dpq ∧ ∃ c', !insertDef c' q s ∧ !insertDef c p c' ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        !allIntroGraph d s p dp ∧ (∃ all, !qqAllDef all p ∧ all ∈ s) ∧
        ∃ c, !fstIdxDef c dp ∧ ∃ fp, !(freeGraph L) fp p ∧ ∃ ss, !(setShiftGraph L) ss s ∧
        !insertDef c fp ss ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        !exsIntroGraph d s p t dp ∧ (∃ ex, !qqExsDef ex p ∧ ex ∈ s) ∧
        !(isSemiterm L).sigma 0 t ∧ ∃ c, !fstIdxDef c dp ∧ ∃ pt, !(substs1Graph L) pt t p ∧
        !insertDef c pt s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !wkRuleGraph d s d' ∧ ∃ c, !fstIdxDef c d' ∧ !bitSubsetDef c s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !shiftRuleGraph d s d' ∧ ∃ c, !fstIdxDef c d' ∧ !(setShiftGraph L) s c ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ w < d,
        !axmGraph d s p w ∧ p ∈ s ∧ !(isSentence L).sigma p ∧ !T.isAxiomWitness w p) )”)
  (.mkPi “d C.
    (∀ fst, !fstIdxDef fst d → !(isFormulaSet L).pi fst) ∧
    ( (∃ s < d, ∃ p < d, !axLGraph d s p ∧ p ∈ s ∧ ∀ np, !(negGraph L) np p → np ∈ s) ∨
      (∃ s < d, !verumIntroGraph d s ∧ ∀ vrm, !qqVerumDef vrm → vrm ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andIntroGraph d s p q dp dq ∧ (∀ and, !qqAndDef and p q → and ∈ s) ∧
          (∀ c, !fstIdxDef c dp → !insertDef c p s ∧ dp ∈ C) ∧
          (∀ c, !fstIdxDef c dq → !insertDef c q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        !orIntroGraph d s p q dpq ∧ (∀ or, !qqOrDef or p q → or ∈ s) ∧
        ∀ c, !fstIdxDef c dpq → ∀ c', !insertDef c' q s → !insertDef c p c' ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        !allIntroGraph d s p dp ∧ (∀ all, !qqAllDef all p → all ∈ s) ∧
        ∀ c, !fstIdxDef c dp → ∀ fp, !(freeGraph L) fp p → ∀ ss, !(setShiftGraph L) ss s →
          !insertDef c fp ss ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        !exsIntroGraph d s p t dp ∧ (∀ ex, !qqExsDef ex p → ex ∈ s) ∧
        !(isSemiterm L).pi 0 t ∧
        ∀ c, !fstIdxDef c dp → ∀ pt, !(substs1Graph L) pt t p → !insertDef c pt s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !wkRuleGraph d s d' ∧ ∀ c, !fstIdxDef c d' → !bitSubsetDef c s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        !shiftRuleGraph d s d' ∧ ∀ c, !fstIdxDef c d' → ∀ ss, !(setShiftGraph L) ss c →
          s = ss ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ w < d,
        !axmGraph d s p w ∧ p ∈ s ∧ !(isSentence L).pi p ∧ !T.isAxiomWitness w p) )”)⟩

/-- `Phi` is `𝚫ᴬ₁`-defined by `blueprint`. -/
lemma Phi_definable :
    𝚫ᴬ₁.Defined (fun v : Fin 2 → V ↦ Phi T {x | x ∈ v 1} (v 0)) (blueprint T).core := .mk <| by
  constructor
  · intro v; simp [blueprint]
  · intro v; simp [phi_iff, blueprint]

/-- The fixpoint construction realizing `blueprint`, whose least fixpoint is `CutFreeDerivation`. -/
def construction : Fixpoint.Construction V (blueprint T) where
  Φ := fun _ ↦ Phi T
  defined := Phi_definable _
  monotone := by
    rintro C C' hC _ d ⟨hs, H⟩
    use hs
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ | ⟨s, p, dp, rfl, hp, h, hdC⟩ |
      ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, w, h⟩)
    · disj 1; exact h
    · disj 2; exact h
    · disj 3
      exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hC hpC⟩, ⟨hq, hC hqC⟩⟩
    · disj 4; exact ⟨s, p, q, dpq, rfl, hpq, h, hC hdC⟩
    · disj 5; exact ⟨s, p, dp, rfl, hp, h, hC hdC⟩
    · disj 6; exact ⟨s, p, t, dp, rfl, hp, ht, h, hC hdC⟩
    · disj 7; exact ⟨s, d', rfl, ss, hC hdC⟩
    · disj 8; exact ⟨s, d', rfl, ss, hC hdC⟩
    · disj 9; exact ⟨s, p, w, h⟩

instance : (construction T).StrongFinite V where
  strong_finite := by
    rintro C _ d ⟨hs, H⟩
    use hs
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ | ⟨s, p, dp, rfl, hp, h, hdC⟩ |
      ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, w, h⟩)
    · disj 1; exact h
    · disj 2; exact h
    · disj 3
      exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC, by simp⟩, ⟨hq, hqC, by simp⟩⟩
    · disj 4; exact ⟨s, p, q, dpq, rfl, hpq, h, hdC, by simp⟩
    · disj 5; exact ⟨s, p, dp, rfl, hp, h, hdC, by simp⟩
    · disj 6
      exact ⟨s, p, t, dp, rfl, hp, ht, h, hdC, by simp⟩
    · disj 7; exact ⟨s, d', rfl, ss, hdC, by simp⟩
    · disj 8
      exact ⟨s, d', rfl, ss, hdC, by simp⟩
    · disj 9; exact ⟨s, p, w, h⟩

end CutFreeDerivation

/-- `CutFreeDerivation T d`: `d` codes a derivation of the cut-free fragment of the internal
one-sided (Tait-style) sequent calculus over the theory `T`, i.e. a derivation using none of the
cut rule.
- [Bus98, Ch. I §2.4] -/
def CutFreeDerivation (T : Theory L) [T.Presentation 𝚺 1] (d : V) : Prop :=
  (CutFreeDerivation.construction T).Fixpoint ![] d

/-- `CutFreeDerivationOf T d s`: `d` codes a cut-free derivation of `T` whose end-sequent is `s`. -/
def CutFreeDerivationOf (T : Theory L) [T.Presentation 𝚺 1] (d s : V) : Prop :=
  fstIdx d = s ∧ CutFreeDerivation T d

/-- `CutFreeDerivable T s`: the sequent `s` has some cut-free derivation over `T`. -/
def CutFreeDerivable (T : Theory L) [T.Presentation 𝚺 1] (s : V) : Prop :=
    ∃ d, CutFreeDerivationOf T d s

/-- The `𝚫ᴬ₁` semisentence defining `CutFreeDerivation`. -/
noncomputable def cutFreeDerivation (T : Theory L) [T.Presentation 𝚺 1] : 𝚫ᴬ₁.Semisentence 1 :=
  (CutFreeDerivation.blueprint T).fixpointDefΔ₁

/-- The `𝚫ᴬ₁` semisentence defining `CutFreeDerivationOf`. -/
noncomputable def cutFreeDerivationOf (T : Theory L) [T.Presentation 𝚺 1] :
    𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “d s. !fstIdxDef s d ∧ !(cutFreeDerivation T).sigma d”)
  (.mkPi “d s. !fstIdxDef s d ∧ !(cutFreeDerivation T).pi d”)

/-- The `𝚺ᴬ₁` semisentence defining `CutFreeDerivable`. -/
noncomputable def cutFreeDerivable (T : Theory L) [T.Presentation 𝚺 1] :
    𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “Γ. ∃ d, !(cutFreeDerivationOf T).sigma d Γ”

section

variable {Γ : SigmaPiDelta} {m : ℕ}

instance CutFreeDerivation.defined :
    𝚫ᴬ₁-Predicate[V] CutFreeDerivation T via cutFreeDerivation T :=
  (CutFreeDerivation.construction T).fixpoint_definedΔ₁

instance CutFreeDerivation.definable : 𝚫ᴬ₁-Predicate[V] CutFreeDerivation T :=
  CutFreeDerivation.defined.to_definable

instance CutFreeDerivation.definable' : Γᴬ_[m + 1]-Predicate[V] CutFreeDerivation T :=
  CutFreeDerivation.definable.of_deltaOne

instance CutFreeDerivationOf.defined :
    𝚫ᴬ₁-Relation[V] CutFreeDerivationOf T via cutFreeDerivationOf T := .mk
  ⟨by intro v; simp [cutFreeDerivationOf],
   by intro v; simp [cutFreeDerivationOf, eq_comm (b := fstIdx (v 0))]; rfl⟩

instance CutFreeDerivationOf.definable : 𝚫ᴬ₁-Relation[V] CutFreeDerivationOf T :=
  CutFreeDerivationOf.defined.to_definable

instance CutFreeDerivationOf.definable' : Γᴬ_[m + 1]-Relation[V] CutFreeDerivationOf T :=
  CutFreeDerivationOf.definable.of_deltaOne

instance CutFreeDerivable.defined :
    𝚺ᴬ₁-Predicate[V] CutFreeDerivable T via cutFreeDerivable T := .mk fun v ↦ by
  simp [cutFreeDerivable, CutFreeDerivable]

instance CutFreeDerivable.definable : 𝚺ᴬ₁-Predicate[V] CutFreeDerivable T :=
  CutFreeDerivable.defined.to_definable

instance CutFreeDerivable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] CutFreeDerivable T :=
  CutFreeDerivable.definable

end

namespace CutFreeDerivation

/-- `CutFreeDerivation T d` unfolds one step: `d` is one of the cut-free rule applications (axiom
leaf, `⊤`-introduction, and/or/all/exists-introduction, weakening, shift, or a `T`-axiom leaf),
with its immediate subderivation(s) again cut-free. -/
lemma case_iff {d : V} :
    CutFreeDerivation T d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        CutFreeDerivationOf T dp (insert p s) ∧ CutFreeDerivationOf T dq (insert q s)) ∨
      (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
        CutFreeDerivationOf T dpq (insert p (insert q s))) ∨
      (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
        CutFreeDerivationOf T dp (insert (free L p) (setShift L s))) ∨
      (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        CutFreeDerivationOf T dp (insert (substs1 L t p) s)) ∨
      (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ CutFreeDerivation T d') ∨
      (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ CutFreeDerivation T d') ∨
      (∃ s p w, d = axm s p w ∧ p ∈ s ∧ L.IsSentence p ∧ T.IsAxiomWitness w p) ) :=
  (construction T).case

alias ⟨case, _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.CutFreeDerivation.mk⟩ := case_iff

/-- The end-sequent of a cut-free derivation is a coded formula set. -/
lemma isFormulaSet {d : V} (h : CutFreeDerivation T d) : IsFormulaSet L (fstIdx d) := h.case.1

/-- The sequent of a `CutFreeDerivationOf` witness is a coded formula set. -/
lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.CutFreeDerivationOf.isFormulaSet {d s : V}
    (h : CutFreeDerivationOf T d s) : IsFormulaSet L s := by
  simpa [h.1] using h.2.case.1

/-- An axiom leaf `axL s p` is a cut-free derivation of `s` whenever `s` contains both `p` and its
negation. -/
lemma axL {s p : V} (hs : IsFormulaSet L s) (h : p ∈ s) (hn : neg L p ∈ s) :
    CutFreeDerivation T (axL s p) :=
  CutFreeDerivation.mk ⟨by simpa using hs, Or.inl ⟨s, p, rfl, h, hn⟩⟩

/-- A `⊤`-introduction leaf `verumIntro s` is a cut-free derivation of `s` whenever `s` contains
`⊤`. -/
lemma verumIntro {s : V} (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) :
    CutFreeDerivation T (verumIntro s) :=
  CutFreeDerivation.mk ⟨by simpa using hs, by disj 2; exact ⟨s, rfl, h⟩⟩

/-- An and-introduction `andIntro s p q dp dq` is a cut-free derivation of `s` whenever `s`
contains `p ^⋏ q` and `dp`, `dq` cut-free derive `s` extended by `p`, respectively `q`. -/
lemma andIntro {s p q dp dq : V} (h : p ^⋏ q ∈ s)
    (hdp : CutFreeDerivationOf T dp (insert p s)) (hdq : CutFreeDerivationOf T dq (insert q s)) :
    CutFreeDerivation T (andIntro s p q dp dq) :=
  CutFreeDerivation.mk
    ⟨by rw [fstIdx_andIntro]; intro r hr; exact hdp.isFormulaSet r (by simp [hr]),
      by disj 3; exact ⟨s, p, q, dp, dq, rfl, h, hdp, hdq⟩⟩

/-- An or-introduction `orIntro s p q dpq` is a cut-free derivation of `s` whenever `s` contains
`p ^⋎ q` and `dpq` cut-free derives `s` extended by both `p` and `q`. -/
lemma orIntro {s p q dpq : V} (h : p ^⋎ q ∈ s)
    (hdpq : CutFreeDerivationOf T dpq (insert p (insert q s))) :
    CutFreeDerivation T (orIntro s p q dpq) :=
  CutFreeDerivation.mk
    ⟨by rw [fstIdx_orIntro]; intro r hr; exact hdpq.isFormulaSet r (by simp [hr]),
      by disj 4; exact ⟨s, p, q, dpq, rfl, h, hdpq⟩⟩

/-- An all-introduction `allIntro s p dp` is a cut-free derivation of `s` whenever `s` contains
`^∀ p` and `dp` cut-free derives the shifted sequent extended by the free instance of `p`. -/
lemma allIntro {s p dp : V} (h : ^∀ p ∈ s)
    (hdp : CutFreeDerivationOf T dp (insert (free L p) (setShift L s))) :
    CutFreeDerivation T (allIntro s p dp) :=
  CutFreeDerivation.mk
    ⟨by rw [fstIdx_allIntro]; intro q hq
        simpa using hdp.isFormulaSet (shift L q) (by simp [shift_mem_setShift hq]),
      by disj 5; exact ⟨s, p, dp, rfl, h, hdp⟩⟩

/-- An exists-introduction `exsIntro s p t dp` is a cut-free derivation of `s` whenever `s`
contains `^∃ p`, `t` is a term, and `dp` cut-free derives `s` extended by the instance of `p` at
`t`. -/
lemma exsIntro {s p t dp : V} (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hdp : CutFreeDerivationOf T dp (insert (substs1 L t p) s)) :
    CutFreeDerivation T (exsIntro s p t dp) :=
  CutFreeDerivation.mk
    ⟨by rw [fstIdx_exsIntro]; intro q hq; exact hdp.isFormulaSet q (by simp [hq]),
      by disj 6; exact ⟨s, p, t, dp, rfl, h, ht, hdp⟩⟩

/-- A weakening `wkRule s d` is a cut-free derivation of `s` whenever `d` cut-free derives some
subset `s'` of `s`. -/
lemma wkRule {s s' d : V} (hs : IsFormulaSet L s) (h : s' ⊆ s)
    (hd : CutFreeDerivationOf T d s') : CutFreeDerivation T (wkRule s d) :=
  CutFreeDerivation.mk
    ⟨by simpa using hs,
      by disj 7; exact ⟨s, d, rfl, by simp [hd.1, h], hd.2⟩⟩

/-- A shift `shiftRule (setShift L s) d` is a cut-free derivation of the shifted sequent whenever
`d` cut-free derives `s`. -/
lemma shiftRule {s d : V} (hd : CutFreeDerivationOf T d s) :
    CutFreeDerivation T (shiftRule (setShift L s) d) :=
  CutFreeDerivation.mk
    ⟨by simp [hd.isFormulaSet],
      by disj 8; exact ⟨setShift L s, d, rfl, by simp [hd.1], hd.2⟩⟩

/-- An axiom-set leaf `axm s p w` is a cut-free derivation of `s` whenever `s` contains the sentence
`p` and `w` witnesses that `p` is (the code of) an axiom of `T`. -/
lemma axm {s p w : V} (hs : IsFormulaSet L s) (hp : p ∈ s) (hσ : L.IsSentence p)
    (hw : T.IsAxiomWitness w p) : CutFreeDerivation T (axm s p w) :=
  CutFreeDerivation.mk
    ⟨by simpa using hs,
      by disj 9; exact ⟨s, p, w, rfl, hp, hσ, hw⟩⟩

/-- Structural induction on cut-free derivations: to prove `motive d h` for every
`h : CutFreeDerivation T d`, it suffices to prove it for each rule of the cut-free calculus (axiom
leaf, `⊤`-introduction, and/or/all/exists-introduction, weakening, shift, `T`-axiom leaf),
assuming `motive` for the immediate subderivation(s).
- [Bus98, Ch. I §2.4] -/
@[elab_as_elim]
lemma induction1 (Γ : Polarity) {motive : (d : V) → CutFreeDerivation T d → Prop}
    (definable : Γᴬ_[1]-Predicate fun d ↦ ∀ h : CutFreeDerivation T d, motive d h)
    (hAxL : ∀ s (hs : IsFormulaSet L s) p (hp : p ∈ s) (hn : neg L p ∈ s),
      motive (Bootstrapping.axL s p) (.axL hs hp hn))
    (hVerumIntro : ∀ s (hs : IsFormulaSet L s) (h : ^⊤ ∈ s),
      motive (Bootstrapping.verumIntro s) (.verumIntro hs h))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq (h : p ^⋏ q ∈ s)
      (hdp : CutFreeDerivationOf T dp (insert p s)) (hdq : CutFreeDerivationOf T dq (insert q s)),
      motive dp hdp.2 → motive dq hdq.2 →
        motive (Bootstrapping.andIntro s p q dp dq) (.andIntro h hdp hdq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d (h : p ^⋎ q ∈ s)
      (hd : CutFreeDerivationOf T d (insert p (insert q s))),
      motive d hd.2 → motive (Bootstrapping.orIntro s p q d) (.orIntro h hd))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d (h : ^∀ p ∈ s)
      (hd : CutFreeDerivationOf T d (insert (free L p) (setShift L s))),
      motive d hd.2 → motive (Bootstrapping.allIntro s p d) (.allIntro h hd))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d (h : ^∃ p ∈ s) (ht : IsTerm L t)
      (hd : CutFreeDerivationOf T d (insert (substs1 L t p) s)),
      motive d hd.2 → motive (Bootstrapping.exsIntro s p t d) (.exsIntro h ht hd))
    (hWk : ∀ s (hs : IsFormulaSet L s) d (h : fstIdx d ⊆ s) (hd : CutFreeDerivation T d),
      motive d hd → motive (Bootstrapping.wkRule s d) (.wkRule hs h ⟨rfl, hd⟩))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d (h : s = setShift L (fstIdx d))
      (hd : CutFreeDerivation T d),
      motive d hd →
        motive (Bootstrapping.shiftRule s d) (by subst h; exact .shiftRule ⟨rfl, hd⟩))
    (hRoot : ∀ s (hs : IsFormulaSet L s) p w (hp : p ∈ s) (hσ : L.IsSentence p)
      (hw : T.IsAxiomWitness w p), motive (Bootstrapping.axm s p w) (.axm hs hp hσ hw))
    {d : V} (hd : CutFreeDerivation T d) : motive d hd :=
  (construction T).induction (P := fun d ↦ ∀ h, motive d h) (v := ![]) definable (by
    intro C ih d hd _
    rcases hd with ⟨hds,
      (⟨s, p, rfl, hps, hnps⟩ | ⟨s, rfl, hs⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, h₁, h₂⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h, hC⟩ | ⟨s, p, t, d, rfl, hp, ht, h, hC⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ | ⟨s, p, w, rfl, hs, hσ, hw⟩)⟩
    · exact hAxL s (by simpa using hds) p hps hnps
    · exact hVerumIntro s (by simpa using hds) hs
    · exact hAnd s (by simpa using hds) p q dp dq hpq
        ⟨h₁.1, (ih dp h₁.2).1⟩ ⟨h₂.1, (ih dq h₂.2).1⟩ ((ih dp h₁.2).2 _) ((ih dq h₂.2).2 _)
    · exact hOr s (by simpa using hds) p q d hpq ⟨h.1, (ih d h.2).1⟩ ((ih d h.2).2 _)
    · exact hAll s (by simpa using hds) p d hp ⟨h, (ih d hC).1⟩ ((ih d hC).2 _)
    · exact hExs s (by simpa using hds) p t d hp ht ⟨h, (ih d hC).1⟩ ((ih d hC).2 _)
    · exact hWk s (by simpa using hds) d h (ih d hC).1 ((ih d hC).2 _)
    · exact hShift s (by simpa using hds) d h (ih d hC).1 ((ih d hC).2 _)
    · exact hRoot s (by simpa using hds) p w hs hσ hw) d hd hd

variable {U : Theory L} [U.Presentation 𝚺 1]

/-- Cut-free derivations are preserved by a theory with at least the same axiom witnesses. -/
lemma of_ss (h : ∀ w p : V, T.IsAxiomWitness w p → U.IsAxiomWitness w p) {d : V} :
    CutFreeDerivation T d → CutFreeDerivation U d := by
  intro hd
  induction hd using CutFreeDerivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn => exact CutFreeDerivation.axL hs hp hn
  | hVerumIntro s hs hv => exact CutFreeDerivation.verumIntro hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    exact CutFreeDerivation.andIntro hpq ⟨hdp.1, ihp⟩ ⟨hdq.1, ihq⟩
  | hOr s _ p q d hpq hd ih => exact CutFreeDerivation.orIntro hpq ⟨hd.1, ih⟩
  | hAll s _ p d hp hd ih => exact CutFreeDerivation.allIntro hp ⟨hd.1, ih⟩
  | hExs s _ p t d hp ht hd ih => exact CutFreeDerivation.exsIntro hp ht ⟨hd.1, ih⟩
  | hWk s hs d h _ ih => exact CutFreeDerivation.wkRule hs h ⟨rfl, ih⟩
  | hShift s _ d h _ ih => subst h; exact CutFreeDerivation.shiftRule ⟨rfl, ih⟩
  | hRoot s hs p w hp hσ hw => exact CutFreeDerivation.axm hs hp hσ (h w p hw)

/-- Every cut-free derivation is in particular a derivation of Foundation's full calculus, which
additionally allows the cut rule. -/
lemma toDerivation {d : V} : CutFreeDerivation T d → Derivation T d := by
  intro hd
  induction hd using CutFreeDerivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn => exact Derivation.axL hs hp hn
  | hVerumIntro s hs hv => exact Derivation.verumIntro hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    exact Derivation.andIntro hpq ⟨hdp.1, ihp⟩ ⟨hdq.1, ihq⟩
  | hOr s _ p q d hpq hd ih => exact Derivation.orIntro hpq ⟨hd.1, ih⟩
  | hAll s _ p d hp hd ih => exact Derivation.allIntro hp ⟨hd.1, ih⟩
  | hExs s _ p t d hp ht hd ih => exact Derivation.exsIntro hp ht ⟨hd.1, ih⟩
  | hWk s hs d h _ ih => exact Derivation.wkRule hs h ⟨rfl, ih⟩
  | hShift s _ d h _ ih => subst h; exact Derivation.shiftRule ⟨rfl, ih⟩
  | hRoot s hs p w hp hσ hw => exact Derivation.axm hs hp hσ hw

end CutFreeDerivation

namespace CutFreeDerivable

/-- A cut-free-derivable sequent is a coded formula set. -/
lemma isFormulaSet {s : V} (h : CutFreeDerivable T s) : IsFormulaSet L s := by
  rcases h with ⟨d, hd⟩
  exact hd.isFormulaSet

/-- Cut-free derivability is closed under weakening. -/
lemma wk {s s' : V} (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : CutFreeDerivable T s') :
    CutFreeDerivable T s := by
  obtain ⟨d, hd⟩ := hd
  exact ⟨_, by simp, CutFreeDerivation.wkRule hs h hd⟩

lemma em {s : V} (hs : IsFormulaSet L s) (p : V) (h : p ∈ s) (hn : neg L p ∈ s) :
    CutFreeDerivable T s :=
  ⟨_, by simp, CutFreeDerivation.axL hs h hn⟩

lemma verum {s : V} (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) : CutFreeDerivable T s :=
  ⟨_, by simp, CutFreeDerivation.verumIntro hs h⟩

lemma and_m {s p q : V} (h : p ^⋏ q ∈ s) (hp : CutFreeDerivable T (insert p s))
    (hq : CutFreeDerivable T (insert q s)) : CutFreeDerivable T s := by
  obtain ⟨dp, hdp⟩ := hp
  obtain ⟨dq, hdq⟩ := hq
  exact ⟨_, by simp, CutFreeDerivation.andIntro h hdp hdq⟩

lemma or_m {s p q : V} (h : p ^⋎ q ∈ s) (hpq : CutFreeDerivable T (insert p (insert q s))) :
    CutFreeDerivable T s := by
  obtain ⟨d, hd⟩ := hpq
  exact ⟨_, by simp, CutFreeDerivation.orIntro h hd⟩

lemma all_m {s p : V} (h : ^∀ p ∈ s)
    (hp : CutFreeDerivable T (insert (free L p) (setShift L s))) : CutFreeDerivable T s := by
  obtain ⟨d, hd⟩ := hp
  exact ⟨_, by simp, CutFreeDerivation.allIntro h hd⟩

lemma ex_m {s p t : V} (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hp : CutFreeDerivable T (insert (substs1 L t p) s)) : CutFreeDerivable T s := by
  obtain ⟨d, hd⟩ := hp
  exact ⟨_, by simp, CutFreeDerivation.exsIntro h ht hd⟩

lemma shift_m {s : V} (hd : CutFreeDerivable T s) : CutFreeDerivable T (setShift L s) := by
  obtain ⟨d, hd⟩ := hd
  exact ⟨_, by simp, CutFreeDerivation.shiftRule hd⟩

/-- A cut-free-derivable sequent is derivable in Foundation's full calculus. -/
lemma toDerivable {s : V} : CutFreeDerivable T s → Derivable T s := by
  rintro ⟨d, hd⟩
  exact ⟨d, hd.1, hd.2.toDerivation⟩

end CutFreeDerivable

end CutFree

section DeductionTheorem

open PeanoMinus ISigma0 ISigma1

namespace Derivation

variable {U : Theory L} [U.Presentation 𝚺 1]

/-- Given a coded formula set `a` closed under the external-variable shift such that every axiom
of `T` is an axiom of `U` or has its negation in `a`, every derivation from `T` yields a derivation
from `U` of the same end-sequent with `a` adjoined. -/
lemma deductionAux {a d : V} (ha : IsFormulaSet L a) (hsa : setShift L a = a)
    (hax : ∀ p, p ∈ T.axiomClass → p ∈ U.axiomClass ∨ neg L p ∈ a) (hd : Derivation T d) :
    ∃ d', Derivation U d' ∧ fstIdx d' = fstIdx d ∪ a := by
  have insert_union (x s : V) : insert x s ∪ a = insert x (s ∪ a) := by
    apply mem_ext
    intro z
    grind [mem_cup_iff, mem_bitInsert_iff]
  induction hd using Derivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hnp =>
    exact ⟨Bootstrapping.axL (s ∪ a) p,
      Derivation.axL (by simp [hs, ha]) (by simp [hp]) (by simp [hnp]), by simp⟩
  | hVerumIntro s hs hv =>
    exact ⟨Bootstrapping.verumIntro (s ∪ a),
      Derivation.verumIntro (by simp [hs, ha]) (by simp [hv]), by simp⟩
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    obtain ⟨dp', hdp', edp⟩ := ihp
    obtain ⟨dq', hdq', edq⟩ := ihq
    exact ⟨Bootstrapping.andIntro (s ∪ a) p q dp' dq',
      Derivation.andIntro (by simp [hpq]) ⟨by rw [edp, hdp.1, insert_union], hdp'⟩
        ⟨by rw [edq, hdq.1, insert_union], hdq'⟩, by simp⟩
  | hOr s _ p q dp hpq hdp ih =>
    obtain ⟨dp', hdp', edp⟩ := ih
    exact ⟨Bootstrapping.orIntro (s ∪ a) p q dp',
      Derivation.orIntro (by simp [hpq])
        ⟨by rw [edp, hdp.1, insert_union, insert_union], hdp'⟩, by simp⟩
  | hAll s _ p dp hp hdp ih =>
    obtain ⟨dp', hdp', edp⟩ := ih
    exact ⟨Bootstrapping.allIntro (s ∪ a) p dp',
      Derivation.allIntro (by simp [hp])
        ⟨by rw [edp, hdp.1, insert_union, mem_setShift_union, hsa], hdp'⟩, by simp⟩
  | hExs s _ p t dp hp ht hdp ih =>
    obtain ⟨dp', hdp', edp⟩ := ih
    exact ⟨Bootstrapping.exsIntro (s ∪ a) p t dp',
      Derivation.exsIntro (by simp [hp]) ht ⟨by rw [edp, hdp.1, insert_union], hdp'⟩, by simp⟩
  | hWk s hs d hsd _ ih =>
    obtain ⟨d', hd', ed⟩ := ih
    have hsub : fstIdx d' ⊆ s ∪ a := by
      rw [ed]
      intro p hp
      rcases mem_cup_iff.mp hp with hp | hp
      · exact mem_cup_iff.mpr (Or.inl (hsd hp))
      · exact mem_cup_iff.mpr (Or.inr hp)
    exact ⟨Bootstrapping.wkRule (s ∪ a) d',
      Derivation.wkRule (by simp [hs, ha]) hsub ⟨rfl, hd'⟩,
      by simp⟩
  | hShift _ _ d h _ ih =>
    subst h
    obtain ⟨d', hd', ed⟩ := ih
    exact ⟨Bootstrapping.shiftRule (setShift L (fstIdx d ∪ a)) d', Derivation.shiftRule ⟨ed, hd'⟩,
      by simp [mem_setShift_union, hsa]⟩
  | hCut s _ p d₁ d₂ hd₁ hd₂ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁', ed₁⟩ := ih₁
    obtain ⟨d₂', hd₂', ed₂⟩ := ih₂
    exact ⟨Bootstrapping.cutRule (s ∪ a) p d₁' d₂',
      Derivation.cutRule ⟨by rw [ed₁, hd₁.1, insert_union], hd₁'⟩
        ⟨by rw [ed₂, hd₂.1, insert_union], hd₂'⟩, by simp⟩
  | hRoot s hs p w hp hσ hw =>
    rcases hax p (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩) with hU | hn
    · obtain ⟨w', hw'⟩ := Theory.mem_axiomClass_iff.mp hU
      exact ⟨Bootstrapping.axm (s ∪ a) p w',
        Derivation.axm (by simp [hs, ha]) (by simp [hp]) hσ hw', by simp⟩
    · exact ⟨Bootstrapping.axL (s ∪ a) p,
        Derivation.axL (by simp [hs, ha]) (by simp [hp]) (by simp [hn]), by simp⟩

/-- Given a coded formula set `a` closed under the external-variable shift such that every axiom
`p ≤ d` of `T` follows in pure logic from the negation of some member of `a`, a derivation `d`
from `T` yields a pure derivation of its end-sequent with `a` adjoined.
- [HP98, Section I.4(a)] -/
lemma derivable_union_of_replacement {a d : V} (ha : IsFormulaSet L a) (hsa : setShift L a = a)
    (hax : ∀ p ≤ d, L.IsSentence p → p ∈ T.axiomClass →
      ∃ q, neg L q ∈ a ∧ Derivable (∅ : Theory L) (insert (neg L q) ({p} : V)))
    (hd : Derivation T d) : Derivable (∅ : Theory L) (fstIdx d ∪ a) := by
  have insert_union (x s : V) : insert x s ∪ a = insert x (s ∪ a) :=
    mem_ext fun z ↦ by grind [mem_cup_iff, mem_bitInsert_iff]
  suffices ∀ e, Derivation T e → e ≤ d → Derivable (∅ : Theory L) (fstIdx e ∪ a) from
    this d hd le_rfl
  intro e hd
  induction hd using Derivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hnp =>
    intro _
    rw [fstIdx_axL]
    exact Derivable.em (by simp [hs, ha]) p (by simp [hp]) (by simp [hnp])
  | hVerumIntro s hs hv =>
    intro _
    rw [fstIdx_verumIntro]
    exact Derivable.verum (by simp [hs, ha]) (by simp [hv])
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    intro hle
    have h₁ := ihp ((dp_lt_andIntro _ _ _ _ _).le.trans hle)
    have h₂ := ihq ((dq_lt_andIntro _ _ _ _ _).le.trans hle)
    rw [hdp.1, insert_union] at h₁
    rw [hdq.1, insert_union] at h₂
    rw [fstIdx_andIntro]
    exact Derivable.and_m (mem_cup_iff.mpr <| Or.inl hpq) h₁ h₂
  | hOr s _ p q dp hpq hdp ih =>
    intro hle
    have h := ih ((d_lt_orIntro _ _ _ _).le.trans hle)
    rw [hdp.1, insert_union, insert_union] at h
    rw [fstIdx_orIntro]
    exact Derivable.or_m (mem_cup_iff.mpr <| Or.inl hpq) h
  | hAll s _ p dp hp hdp ih =>
    intro hle
    have h := ih ((s_lt_allIntro _ _ _).le.trans hle)
    rw [hdp.1, insert_union, ← hsa, ← mem_setShift_union] at h
    rw [fstIdx_allIntro]
    exact Derivable.all_m (mem_cup_iff.mpr <| Or.inl hp) h
  | hExs s _ p t dp hp ht hdp ih =>
    intro hle
    have h := ih ((d_lt_exsIntro _ _ _ _).le.trans hle)
    rw [hdp.1, insert_union] at h
    rw [fstIdx_exsIntro]
    exact Derivable.ex_m (mem_cup_iff.mpr <| Or.inl hp) ht h
  | hWk s hs e hse _ ih =>
    intro hle
    rw [fstIdx_wkRule]
    apply Derivable.wk (by simp [hs, ha]) _ (ih ((d_lt_wkRule _ _).le.trans hle))
    intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · exact mem_cup_iff.mpr <| Or.inl <| hse hx
    · exact mem_cup_iff.mpr <| Or.inr hx
  | hShift _ _ e h _ ih =>
    subst h
    intro hle
    have h := (ih ((d_lt_shiftRule _ _).le.trans hle)).shift
    rwa [mem_setShift_union, hsa, ← fstIdx_shiftRule (setShift L (fstIdx e)) e] at h
  | hCut s _ p d₁ d₂ hd₁ hd₂ ih₁ ih₂ =>
    intro hle
    have h₁ := ih₁ ((d₁_lt_cutRule _ _ _ _).le.trans hle)
    have h₂ := ih₂ ((d₂_lt_cutRule _ _ _ _).le.trans hle)
    rw [hd₁.1, insert_union] at h₁
    rw [hd₂.1, insert_union] at h₂
    rw [fstIdx_cutRule]
    exact Derivable.cut p h₁ h₂
  | hRoot s hs p w hp hσ hw =>
    intro hle
    obtain ⟨q, hq, hqp⟩ :=
      hax p ((p_lt_axm _ _ _).le.trans hle) hσ (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩)
    rw [fstIdx_axm]
    apply Derivable.wk (by simp [hs, ha]) _ hqp
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact mem_cup_iff.mpr <| Or.inr hq
    · exact mem_cup_iff.mpr <| Or.inl <| (mem_singleton_iff.mp hx) ▸ hp

/-- If every axiom of `U` is an axiom of `T` or the sentence `σ`, every derivation from `U` yields
a derivation from `T` of the same end-sequent with `¬σ` adjoined.
- [HP98, Section I.4(a)] -/
lemma deduction_insert {σ : Sentence L} {d : V}
    (hU : ∀ p : V, p ∈ U.axiomClass → p ∈ T.axiomClass ∨ p = ⌜σ⌝) (hd : Derivation U d) :
    ∃ d', Derivation T d' ∧ fstIdx d' = insert (neg L ⌜σ⌝) (fstIdx d) := by
  have hax (p : V) (hp : p ∈ U.axiomClass) :
      p ∈ T.axiomClass ∨ neg L p ∈ insert (neg L ⌜σ⌝) (∅ : V) := by
    rcases hU p hp with hp | rfl
    · exact Or.inl hp
    · exact Or.inr <| by simp
  have hs : shift L (neg L (⌜σ⌝ : V)) = neg L ⌜σ⌝ := by
    rw [shift_neg (n := 0) (by simp), Semisentence.shift_quote]
  obtain ⟨d', hd', e⟩ :=
    deductionAux (by simp) (by rw [mem_setShift_insert, setShift_empty, hs]) hax hd
  use d', hd'
  rw [e]
  apply mem_ext
  intro x
  simp [or_comm]

/-- If `U` contains the axioms of `T` and the sentence `σ`, a sequent derivable from `T` with
`¬σ` adjoined is derivable from `U`. -/
lemma derivable_of_derivable_insert_neg {σ : Sentence L} {s : V}
    (hU : T.axiomClass (V := V) ⊆ U.axiomClass) (hσ : (⌜σ⌝ : V) ∈ U.axiomClass)
    (hd : Derivable T (insert (neg L ⌜σ⌝) s)) : Derivable U s := by
  have hs : IsFormulaSet L s := (IsFormulaSet.insert_iff.mp hd.isFormulaSet).2
  have h : Derivable U (insert (⌜σ⌝ : V) s) := 
    Derivable.by_axm (by simp [hs]) _ (by simp) (.quote σ) hσ
  exact Derivable.cut _ h <| Derivable.of_ss hU hd

/-- A formula is provable from a theory whose axioms are those of `T` together with `σ` iff the
sequent consisting of it and `¬σ` is derivable from `T`.
- [HP98, Section I.4(a)] -/
lemma provable_iff_derivable_insert_neg {σ : Sentence L} {p : V}
    (hU : ∀ p : V, p ∈ U.axiomClass → p ∈ T.axiomClass ∨ p = ⌜σ⌝)
    (hU' : T.axiomClass (V := V) ⊆ U.axiomClass) (hσ : (⌜σ⌝ : V) ∈ U.axiomClass) :
    Provable U p ↔ Derivable T (insert (neg L ⌜σ⌝) ({p} : V)) := by
  constructor
  · rintro ⟨d, e, hd⟩
    obtain ⟨d', hd', e'⟩ := deduction_insert hU hd
    exact ⟨d', by rw [e', e], hd'⟩
  · exact derivable_of_derivable_insert_neg hU' hσ

/-- A formula is provable from a theory whose axioms are those of `T` together with `σ` iff
`σ → p` is provable from `T`.
- [HP98, Section I.4(a)] -/
lemma provable_iff_provable_imp {σ : Sentence L} {p : V}
    (hU : ∀ p : V, p ∈ U.axiomClass → p ∈ T.axiomClass ∨ p = ⌜σ⌝)
    (hU' : T.axiomClass (V := V) ⊆ U.axiomClass) (hσ : (⌜σ⌝ : V) ∈ U.axiomClass) :
    Provable U p ↔ Provable T (imp L ⌜σ⌝ p) := by
  rw [provable_iff_derivable_insert_neg hU hU' hσ]
  constructor
  · intro h
    exact Derivable.toProvable <| Derivable.or <| h.ofSetEq <| by intro x; simp
  · intro h
    have hd := h.toDerivable
    have hp : IsFormula L p := by simpa [Bootstrapping.imp] using hd.isFormulaSet
    have h₁ : Derivable T (insert (imp L ⌜σ⌝ p) (insert (neg L ⌜σ⌝) ({p} : V))) :=
      hd.wk (by simp [hp]) (by intro x; simp +contextual)
    have h₂ : Derivable T (insert (⌜σ⌝ ^⋏ neg L p) (insert (neg L ⌜σ⌝) ({p} : V))) :=
      Derivable.and (Derivable.em (by simp [hp]) ⌜σ⌝ (by simp) (by simp))
        (Derivable.em (by simp [hp]) p (by simp) (by simp))
    apply Derivable.cut _ h₁
    simpa [Bootstrapping.imp, hp.isUFormula] using h₂

/-- The internal deduction theorem: `p` is provable from `T ∪ {σ}` iff `σ → p` is provable
from `T`.
- [HP98, Section I.4(a)] -/
theorem provable_union_singleton_iff (σ : Sentence L) {p : V} :
    Provable (T ∪ {σ}) p ↔ Provable T (imp L ⌜σ⌝ p) := by
  apply provable_iff_provable_imp
  · intro q hq
    simpa using hq
  · intro q hq
    simp [hq]
  · simp

section Deduction

variable [L.DecidableEq]

/-- The finite sequent consisting of the negations of the listed axioms.
- [HP98, Section I.4(a)] -/
noncomputable def negatedAxioms (l : List (Sentence L)) : Finset (Proposition L) :=
  l.toFinset.image fun σ : Sentence L ↦ ∼(↑σ : Proposition L)

/-- The internal deduction transform replaces every axiom leaf by an excluded-middle leaf and
adjoins the negations of the finite list of axioms to every sequent.
- [HP98, Section I.4(a)] -/
lemma deduction (l : List (Sentence L)) {d : V} :
    let _ : Theory.Presentation {p | p ∈ l} 𝚺 1 := Theory.Presentation.ofList l
    Derivation {p | p ∈ l} d →
      ∃ d', Derivation (∅ : Theory L) d' ∧
        fstIdx d' = fstIdx d ∪ (⌜negatedAxioms l⌝ : V) := by
  let _ : Theory.Presentation {p | p ∈ l} 𝚺 1 := Theory.Presentation.ofList l
  dsimp only
  intro hd
  apply deductionAux (T := {p | p ∈ l}) (a := (⌜negatedAxioms l⌝ : V))
  · exact LK2.Derivation.formulaSet_quote_finset _
  · rw [LK2.Derivation.setShift_quote]
    congr 1
    ext p
    have hshift (σ : Sentence L) :
        Rewriting.shift (↑σ : Proposition L) = (↑σ : Proposition L) := by simp
    simp [negatedAxioms, hshift]
  · intro p hp
    right
    rw [mem_axiomClass_ofList_iff l p] at hp
    obtain ⟨σ, hσ, rfl⟩ := hp
    have hneg : neg L (⌜σ⌝ : V) = (⌜∼(↑σ : Proposition L)⌝ : V) := by
      exact congrArg (fun q : Bootstrapping.Formula V L ↦ q.val)
        (Semiformula.typedQuote_neg (V := V) (↑σ : Proposition L)).symm
    rw [hneg]
    exact (LK2.Derivation.Sequent.mem_quote_iff (V := V)).mpr
      (show ∼(↑σ : Proposition L) ∈ negatedAxioms l by simp [negatedAxioms, hσ])
  · exact hd

/-- Provability from a finite list of axioms yields a pure derivation after adjoining their
negations to the end sequent.
- [HP98, Section I.4(a)] -/
lemma provable_deduction (l : List (Sentence L)) {p : V} :
    let _ : Theory.Presentation {q | q ∈ l} 𝚺 1 := Theory.Presentation.ofList l
    Provable {q | q ∈ l} p →
      Derivable (∅ : Theory L) (insert p (⌜negatedAxioms l⌝ : V)) := by
  let _ : Theory.Presentation {q | q ∈ l} 𝚺 1 := Theory.Presentation.ofList l
  dsimp only
  rintro ⟨d, hd⟩
  obtain ⟨d', hd', heq⟩ := deduction l hd.2
  have heq' : fstIdx d' = insert p (⌜negatedAxioms l⌝ : V) := by
    rw [heq, hd.1]
    apply mem_ext
    intro x
    simp only [mem_cup_iff, mem_singleton_iff, mem_bitInsert_iff]
  exact ⟨d', heq', hd'⟩

end Deduction

end Derivation

variable {U : Theory L} [U.Presentation 𝚺 1]

/-- If every axiom of `T` is provable from `U`, every sequent derivable from `T` is derivable from
`U`. -/
lemma Derivable.of_forall_provable (h : ∀ p ∈ T.axiomClass (V := V), L.IsSentence p → Provable U p)
    {s : V} (hs : Derivable T s) : Derivable U s := by
  obtain ⟨d, rfl, hd⟩ := hs
  induction hd using Derivation.induction1 𝚺 with
  | definable => definability
  | hAxL s hs p hp hn =>
    simpa using Derivable.em hs p hp hn
  | hVerumIntro s hs hv =>
    simpa using Derivable.verum hs hv
  | hAnd s _ p q dp dq hpq hdp hdq ihp ihq =>
    simpa using Derivable.and_m hpq (hdp.1 ▸ ihp) (hdq.1 ▸ ihq)
  | hOr s _ p q d hpq hd ih =>
    simpa using Derivable.or_m hpq (hd.1 ▸ ih)
  | hAll s _ p d hp hd ih =>
    simpa using Derivable.all_m hp (hd.1 ▸ ih)
  | hExs s _ p t d hp ht hd ih =>
    simpa using Derivable.ex_m hp ht (hd.1 ▸ ih)
  | hWk s hs d hds _ ih =>
    simpa using Derivable.wk hs hds ih
  | hShift _ _ d h _ ih =>
    subst h
    simpa using Derivable.shift ih
  | hCut s _ p d₁ d₂ hd₁ hd₂ ih₁ ih₂ =>
    simpa using Derivable.cut p (hd₁.1 ▸ ih₁) (hd₂.1 ▸ ih₂)
  | hRoot s hs p w hps hσ hw =>
    simpa using Derivable.wk hs (by intro x hx; rwa [mem_singleton_iff.mp hx])
      (h p (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩) hσ)

lemma Derivable.of_empty {s : V} (h : Derivable (∅ : Theory L) s) : Derivable T s :=
  h.of_ss (by simp)

section

variable {φ s : V}

lemma Derivable.cut_bitRemove {a t u : V} (ha : neg L a ∈ t) (ht : Derivable T t)
    (hu : Derivable T u) : Derivable T (bitRemove (neg L a) t ∪ bitRemove a u) := by
  have hfa : IsFormula L a := by simpa using ht.isFormulaSet _ ha
  have hf : IsFormulaSet L (bitRemove (neg L a) t ∪ bitRemove a u) := by
    intro y hy
    rcases mem_cup_iff.mp hy with hy | hy
    · exact ht.isFormulaSet y (mem_bitRemove_iff.mp hy).2
    · exact hu.isFormulaSet y (mem_bitRemove_iff.mp hy).2
  apply Derivable.cut a
  · apply hu.wk (by simp [hf, hfa])
    intro y hy
    by_cases hya : y = a <;> simp [hya, hy]
  · apply ht.wk (by simp [hf, hfa])
    intro y hy
    by_cases hya : y = neg L a <;> simp [hya, hy]

/-- If every formula of a derivable sequent other than `φ` is the negation of a formula derivable
together with side formulas satisfying `P`, then `φ` is derivable together with side formulas
satisfying `P`. -/
lemma Derivable.exists_of_forall_neg {m : ℕ} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺(m + 1)] {P : V → Prop}
    (hP : 𝚺ᴬ_[m + 1]-Predicate P) (hs : Derivable T s)
    (H : ∀ x ∈ s, x = φ ∨ ∃ a, x = neg L a ∧ ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = a ∨ P y) :
    ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = φ ∨ P y := by
  have hD : 𝚺ᴬ_[m + 1]-Predicate (Derivable T : V → Prop) := by
    apply Bounding.HierarchySymbol.Definable.exs
    exact DerivationOf.definable' (Γ := 𝚺) (m := m)
  have hQ {D : V → Prop} (hD : 𝚺ᴬ_[m + 1]-Predicate D) : 𝚺ᴬ_[m + 1]-Predicate fun k : V ↦
      ∃ t : V, D t ∧ ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k ≤ y) ∨ P y := by
    clear hs H
    definability
  have h₁ : ∀ k : V, ∃ t : V, Derivable T t ∧ ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k ≤ y) ∨ P y := by
    apply InductionOnHierarchy.succ_induction 𝚺 (m + 1) (hQ hD)
    · use s, hs
      intro y hy
      simp [hy]
    · rintro k ⟨t, hd, ht⟩
      by_cases hk : ∀ y ∈ t, y = φ ∨ (y ∈ s ∧ k + 1 ≤ y) ∨ P y
      · exact ⟨t, hd, hk⟩
      have h₂ : k ∈ t ∧ k ∈ s ∧ k ≠ φ := by
        push Not at hk
        obtain ⟨y, hyt, hyφ, hys, hyP⟩ := hk
        obtain ⟨hy, hky⟩ := ((ht y hyt).resolve_left hyφ).resolve_right hyP
        obtain rfl : k = y := le_antisymm hky (le_iff_lt_succ.mpr (hys hy))
        exact ⟨hyt, hy, hyφ⟩
      obtain ⟨a, rfl, u, hu, ha⟩ := (H k h₂.2.1).resolve_left h₂.2.2
      refine ⟨_, hd.cut_bitRemove h₂.1 hu, ?_⟩
      intro y hy
      rcases mem_cup_iff.mp hy with hy | hy
      · obtain ⟨hne, hy⟩ := mem_bitRemove_iff.mp hy
        rcases ht y hy with h | ⟨hys, hky⟩ | h
        · exact Or.inl h
        · disj 2
          exact ⟨hys, succ_le_iff_lt.mpr (lt_of_le_of_ne hky hne.symm)⟩
        · disj 3
          exact h
      · obtain ⟨hne, hy⟩ := mem_bitRemove_iff.mp hy
        disj 3
        exact (ha y hy).resolve_left hne
  obtain ⟨t, hd, ht⟩ := h₁ s
  use t, hd
  intro y hy
  rcases ht y hy with h | ⟨hys, hsy⟩ | h
  · exact Or.inl h
  · exact absurd (lt_of_mem hys) hsy.not_gt
  · exact Or.inr h

lemma setShift_eq_self (h : ∀ x ∈ s, shift L x = x) : setShift L s = s := by
  apply mem_ext
  intro x
  rw [mem_setShift_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h y hy]
  · intro hx
    exact ⟨x, hx, (h x hx).symm⟩

/-- If every formula of a derivable sequent other than `φ` is the negation of a provable formula,
then `φ` is provable. -/
lemma Derivable.toProvable_of_forall_neg (hφ : IsFormula L φ) (hs : Derivable T s)
    (H : ∀ x ∈ s, x = φ ∨ ∃ a, x = neg L a ∧ Provable T a) : Provable T φ := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 (0 + 1) := inferInstanceAs (V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  obtain ⟨t, ht, h⟩ := hs.exists_of_forall_neg (m := 0) (P := fun _ ↦ False) (by definability) <| by
    intro x hx
    refine (H x hx).imp_right ?_
    rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, _, hp.toDerivable, by simp⟩
  apply Derivable.toProvable
  apply ht.wk (by simp [hφ])
  intro x hx
  simpa using h x hx

end

end DeductionTheorem

section ProofByCases

open _root_.FFL.Entailment

lemma tprovable_union_singleton (σ : Sentence L) : (T ∪ {σ}).internalize V ⊢ ⌜σ⌝ := by
  have h₁ : T.internalize V ⊢ (⌜σ⌝ : Formula V L) 🡒 ⌜σ⌝ := by cl_prover
  rw [tprovable_iff_provable, Semiformula.val_imp, ← Sentence.quote_eq] at h₁
  exact tprovable_iff_provable.mpr <| (Derivation.provable_union_singleton_iff σ).mpr h₁

section ArithmeticTheory

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {φ ψ : ArithmeticSentence}

lemma provable_union_or {X : V} (h₁ : Provable (T ∪ {φ}) X) (h₂ : Provable (T ∪ {ψ} ∪ {∼φ}) X) :
    Provable (T ∪ {φ ⋎ ψ}) X := by
  rw [Derivation.provable_union_singleton_iff] at h₁ h₂ ⊢
  rw [Derivation.provable_union_singleton_iff] at h₂
  have hX : IsFormula ℒₒᵣ X := by
    simpa [Bootstrapping.imp] using h₁.toDerivable.isFormulaSet
  have h₁' : T.internalize V ⊢ (⌜φ⌝ : Formula V ℒₒᵣ) 🡒 ⟨X, hX⟩ := by
    rwa [tprovable_iff_provable, Semiformula.val_imp, ← Sentence.quote_eq]
  have h₂' : T.internalize V ⊢ (⌜ψ⌝ : Formula V ℒₒᵣ) 🡒 ∼⌜φ⌝ 🡒 ⟨X, hX⟩ := by
    rwa [tprovable_iff_provable, Semiformula.val_imp, Semiformula.val_imp, Semiformula.val_neg,
      ← Sentence.quote_eq, ← Sentence.quote_eq, ← quote_neg_sentence]
  have h₃ : T.internalize V ⊢ (⌜φ⌝ : Formula V ℒₒᵣ) ⋎ ⌜ψ⌝ 🡒 ⟨X, hX⟩ := by
    cl_prover [h₁', h₂']
  rwa [tprovable_iff_provable, Semiformula.val_imp, Semiformula.val_or, ← Sentence.quote_eq,
    ← Sentence.quote_eq, ← Sentence.quote_or] at h₃

/-- The formalized deduction theorem: `𝗜𝚺₁` proves that `ψ` is provable from `T ∪ {σ}` iff
`σ → ψ` is provable from `T`. -/
lemma _root_.FFL.FirstOrder.Arithmetic.provable_standardProvability_union_singleton_iff
    (σ ψ : ArithmeticSentence) :
    𝗜𝚺₁ ⊢ (T ∪ {σ}).standardProvability ψ 🡘 T.standardProvability (σ 🡒 ψ) :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    simp [models_iff, standardProvability_def, Sentence.quote_eq,
      Bootstrapping.Derivation.provable_union_singleton_iff]

end ArithmeticTheory

end ProofByCases

/-! ## Universal closures -/

/-- If the free instance of `p` follows from that of `q`, then `^∀ p` follows from `^∀ q`. -/
private lemma Derivable.neg_all_all {p q : V} (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Derivable T (insert (neg L (free L q)) ({free L p} : V))) :
    Derivable T (insert (neg L (^∀ q)) ({^∀ p} : V)) := by
  have he : substs1 L ^&0 (neg L (Bootstrapping.shift L q)) = neg L (free L q) :=
    substs_neg hq.shift (m := 0) (by simp)
  rw [neg_all hq.isUFormula]
  apply Derivable.all_m (p := p) (by simp)
  apply Derivable.ex_m (p := neg L (Bootstrapping.shift L q)) (t := ^&0) ?_ (by simp)
  · rw [he]
    apply Derivable.wk ?_ ?_ h
    · simp [hp, hq]
    · intro x hx
      grind [mem_bitInsert_iff, mem_singleton_iff]
  · simp [shift_neg hq, shift_exs hq.neg.isUFormula]

private lemma isSemitermVec_of_bvar_fvar {m i v : V} (hvl : len v = m)
    (hv : ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i))) :
    IsSemitermVec L m i v :=
  IsSemitermVec.iff.mpr ⟨hvl, fun x hx ↦ by
    rcases lt_or_ge x i with h | h
    · simp [(hv x hx).1 h, h]
    · simp [(hv x hx).2 h]⟩

private lemma exists_vec_bvar_fvar (m i : V) :
    ∃ v : V, len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)) := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : V ↦ (x < i → y = ^#x) ∧ (i ≤ x → y = ^&(x - i))) (by definability) (l := m)
    (fun x _ ↦ by
      by_cases hx : x < i
      · exact ⟨^#x, fun _ ↦ rfl, fun h ↦ absurd hx (not_lt.mpr h)⟩
      · exact ⟨^&(x - i), fun h ↦ absurd h hx, fun _ ↦ rfl⟩)
  exact ⟨v, hvl, hv⟩

/-- Opening the outermost quantifier of `qqAlls (subst L v' r) i`, where `v'` keeps the innermost
`i + 1` bound variables of `r` and replaces the others by free variables, with the eigenvariable
`^&0`. -/
private lemma free_qqAlls_subst {m i v v' r : V} (hr : L.IsSemisentence m r) (hvl : len v = m)
    (hv : ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i))) (hv'l : len v' = m)
    (hv' : ∀ x < m, (x < i + 1 → v'.[x] = ^#x) ∧ (i + 1 ≤ x → v'.[x] = ^&(x - (i + 1)))) :
    free L (qqAlls (subst L v' r) i) = qqAlls (subst L v r) i := by
  have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
  obtain ⟨u, hul, hu₁, hu₂⟩ := exists_vec_bvar_term i (^&0 : V)
  have hus : IsSemitermVec L (i + 1) i u := IsSemitermVec.iff.mpr ⟨hul, fun x hx ↦ by
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with h | rfl
    · simp [hu₁ x h, h]
    · simp [hu₂]⟩
  rw [free_qqAlls (hr.isSemiformula.subst hv's).isUFormula hul hu₁ hu₂,
    shift_substs hr.isSemiformula hv's, hr.shift_eq,
    substs_substs hr.isSemiformula hus hv's.termShiftVec]
  congr 2
  apply nth_ext' m (by simp [hv's.termShiftVec.isUTerm]) hvl
  intro x hx
  rw [nth_termSubstVec hv's.termShiftVec.isUTerm hx, nth_termShiftVec hv's.isUTerm hx]
  rcases lt_trichotomy x i with hxi | rfl | hxi
  · rw [(hv' x hx).1 (lt_trans hxi (by simp)), termShift_bvar, termSubst_bvar, hu₁ x hxi,
      (hv x hx).1 hxi]
  · rw [(hv' x hx).1 (by simp), termShift_bvar, termSubst_bvar, hu₂, (hv x hx).2 le_rfl,
      tsub_self]
  · obtain ⟨j, rfl⟩ := exists_add_of_le (succ_le_iff_lt.mpr hxi)
    rw [(hv' _ hx).2 (by simp), termShift_fvar, termSubst_fvar, (hv _ hx).2 (by simp)]
    congr 1
    rw [add_tsub_cancel_left, add_assoc, add_tsub_cancel_left, add_comm]

/-- If `p` follows from `q` once their `m` bound variables are replaced by the free variables
`^&0, …, ^&(m - 1)`, then `qqAlls p m` follows from `qqAlls q m`. -/
lemma Derivable.neg_qqAlls_qqAlls {m p q : V} (hp : L.IsSemisentence m p)
    (hq : L.IsSemisentence m q)
    (h : Derivable T (insert (neg L (subst L (fvarVec m) q)) ({subst L (fvarVec m) p} : V))) :
    Derivable T (insert (neg L (qqAlls q m)) ({qqAlls p m} : V)) := by
  suffices ∀ i ≤ m, ∃ v, (len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)))
      ∧ Derivable T (insert (neg L (qqAlls (subst L v q) i)) ({qqAlls (subst L v p) i} : V)) by
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := this m le_rfl
    have hvm : IsSemitermVec L m m v := isSemitermVec_of_bvar_fvar hvl hv
    rwa [subst_eq_self hp.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx,
      subst_eq_self hq.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    exact ⟨fvarVec m, ⟨len_fvarVec m, fun x hx ↦ ⟨by simp, fun _ ↦ by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := ih (le_trans (by simp) hi)
    obtain ⟨v', hv'l, hv'⟩ := exists_vec_bvar_fvar m (i + 1)
    have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
    have hs (r : V) (hr : IsSemiformula L m r) : IsSemiformula L 1 (qqAlls (subst L v' r) i) :=
      IsSemiformula.qqAlls (by simpa [add_comm] using hr.subst hv's)
    use v'
    and_intros
    · exact hv'l
    · exact hv'
    rw [qqAlls_succ, qqAlls_succ]
    apply Derivable.neg_all_all (hs p hp.isSemiformula) (hs q hq.isSemiformula)
    rwa [free_qqAlls_subst hp hvl hv hv'l hv', free_qqAlls_subst hq hvl hv hv'l hv']

/-- If `p` is provable once its `m` bound variables are replaced by the free variables
`^&0, …, ^&(m - 1)`, then `qqAlls p m` is provable. -/
lemma Provable.qqAlls_of_subst_fvarVec {m p : V} (hp : L.IsSemisentence m p)
    (h : Provable T (subst L (fvarVec m) p)) : Provable T (qqAlls p m) := by
  suffices ∀ i ≤ m, ∃ v, (len v = m ∧ ∀ x < m, (x < i → v.[x] = ^#x) ∧ (i ≤ x → v.[x] = ^&(x - i)))
      ∧ Provable T (qqAlls (subst L v p) i) by
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := this m le_rfl
    have hvm : IsSemitermVec L m m v := isSemitermVec_of_bvar_fvar hvl hv
    rwa [subst_eq_self hp.isSemiformula hvm fun x hx ↦ (hv x hx).1 hx] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    exact ⟨fvarVec m, ⟨len_fvarVec m, fun x hx ↦ ⟨by simp, fun _ ↦ by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v, ⟨hvl, hv⟩, hd⟩ := ih (le_trans (by simp) hi)
    obtain ⟨v', hv'l, hv'⟩ := exists_vec_bvar_fvar m (i + 1)
    have hv's : IsSemitermVec L m (i + 1) v' := isSemitermVec_of_bvar_fvar hv'l hv'
    use v'
    and_intros
    · exact hv'l
    · exact hv'
    rw [qqAlls_succ]
    apply Derivable.toProvable
    apply Derivable.all <| IsSemiformula.qqAlls <| by
      simpa [add_comm] using hp.isSemiformula.subst hv's
    rw [free_qqAlls_subst hp hvl hv hv'l hv']
    simpa using hd.toDerivable

/-- A provable sentence remains provable under a block of `k` vacuous universal quantifiers. -/
lemma Provable.qqAlls_of_isSentence {p : V} (hp : L.IsSentence p) (h : Provable T p) (k : V) :
    Provable T (qqAlls p k) := by
  apply Provable.qqAlls_of_subst_fvarVec
    (.of_shift_eq (isSemiformula_iff.mpr ⟨hp.isSemiformula.isUFormula,
      hp.isSemiformula.bv_le.trans zero_le⟩) hp.shift_eq)
  rwa [subst_congr hp.isSemiformula (isSemitermVec_fvarVec k 0).isUTerm (w' := 0) (k' := 0)
    (by simp) zero_le le_rfl (by simp), subst_eq_self (n := 0) hp.isSemiformula (by simp)
    (by simp)]

/-! ## Modus ponens and instantiation -/

/-- Modus ponens for internal provability of arbitrary codes, not necessarily quotes of standard
propositions. -/
lemma provable_of_provable_imp_of_provable {a b : V}
    (hab : Provable T (imp L a b)) (ha : Provable T a) : Provable T b := by
  have hab' : IsFormula L (imp L a b) := by simpa using hab.toDerivable.isFormulaSet
  have ha' : IsFormula L a := by simpa using ha.toDerivable.isFormulaSet
  have hb' : IsFormula L b := (IsSemiformula.imp.mp hab').2
  set φ : Formula V L := ⟨a, ha'⟩
  set ψ : Formula V L := ⟨b, hb'⟩
  have hφψ : T.internalize V ⊢ φ 🡒 ψ := tprovable_iff_provable.mpr (by simpa [φ, ψ] using hab)
  have hφ : T.internalize V ⊢ φ := tprovable_iff_provable.mpr (by simpa [φ] using ha)
  simpa [φ, ψ] using tprovable_iff_provable.mp (hφψ ⨀ hφ)

lemma provable_qqVerums (k : V) : Provable T (qqVerums k) := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [← Semiformula.val_verums (L := L) (n := 0), ← tprovable_iff_provable]
    simp
  case succ k ih =>
    rw [← Semiformula.val_verums (L := L) (n := 0), ← tprovable_iff_provable] at ih ⊢
    simpa using Entailment.K_intro Entailment.verum ih

/-- An instance of a conjunction internally implies the same instance of each conjunct. -/
lemma provable_imp_subst_qqConj_nth {n w : V} (hw : IsSemitermVec L n 0 w) (ps : V)
    (hps : ∀ i < len ps, IsSemiformula L n ps.[i]) :
    ∀ i < len ps, Provable T (imp L (subst L w (^⋀ ps)) (subst L w ps.[i])) := by
  revert hps
  induction ps using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin p ps ih =>
    intro hps i hi
    have h₁ : IsSemiformula L n p := by simpa using hps 0 (by simp)
    have h₂ : ∀ i < len ps, IsSemiformula L n ps.[i] := by
      intro i hi
      simpa using hps (i + 1) (by simpa using hi)
    have h₃ := qqConj_semiformula.mpr h₂
    let P : Formula V L := ⟨subst L w p, h₁.subst hw⟩
    let Q : Formula V L := ⟨subst L w (^⋀ ps), h₃.subst hw⟩
    have e : subst L w (^⋀ (p ∷ ps)) = (P ⋏ Q).val := by
      rw [qqConj_cons, substs_and h₁.isUFormula h₃.isUFormula]; rfl
    rw [e]
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · have h : T.internalize V ⊢ P ⋏ Q 🡒 P := by cl_prover
      simpa using tprovable_iff_provable.mp h
    · have hi' : i < len ps := by simpa using hi
      let R : Formula V L := ⟨subst L w ps.[i], (h₂ i hi').subst hw⟩
      have hQR : T.internalize V ⊢ Q 🡒 R := tprovable_iff_provable.mpr (by simpa using ih h₂ i hi')
      have h : T.internalize V ⊢ P ⋏ Q 🡒 R := by cl_prover [hQR]
      simpa using tprovable_iff_provable.mp h

/-- If a closed instance of `θ` is refutable, so is the instance of `^∀ θ`. -/
lemma provable_neg_subst_qqAll {k w t θ : V} (hθ : L.IsSemisentence (k + 1) θ)
    (hw : IsSemitermVec L k 0 w) (ht : IsSemiterm L 0 t)
    (h : Provable T (neg L (subst L (t ∷ w) θ))) : Provable T (neg L (subst L w (^∀ θ))) := by
  have hq : IsSemiformula L 1 (subst L (qVec L w) θ) := by
    simpa using hθ.isSemiformula.subst hw.qVec
  rw [substs_all hθ.isSemiformula.isUFormula, neg_all hq.isUFormula]
  apply Derivable.toProvable
  apply Derivable.exs hq.neg ht
  rw [substs1, substs_neg hq (m := 0) (by simpa using ht), ← substs1,
    substs1_subst_qVec hw hθ.isSemiformula ht]
  exact h.toDerivable

section Arithmetic

open FirstOrder Bootstrapping.Arithmetic

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {k m n : ℕ} {φ : ArithmeticSemisentence k}

@[simp]
lemma substNumerals_quote_of_isEmpty (σ : ArithmeticSentence) (v : Fin 0 → V) :
    substNumerals (⌜σ⌝ : V) v = ⌜σ⌝ := by
  simpa [Matrix.empty_eq] using substNumerals_app_quote (V := V) σ ![]

/-- Instantiating an internally-provable instance by numerals of `∀¹ φ` at one more numeral. -/
lemma provable_substNumerals_of_provable_substNumerals_all {m : ℕ}
    (φ : ArithmeticSemisentence (m + 1)) {v : Fin m → V}
    (h : Provable T (substNumerals (⌜∀¹ φ⌝ : V) v)) (x : V) :
    Provable T (substNumerals (⌜φ⌝ : V) (x :> v)) := by
  let w : V := matrixToVec fun i ↦ numeral (v i)
  have hw : IsSemitermVec ℒₒᵣ (m : V) 0 w :=
    SemitermVec.isSemitermVec (V := V) (L := ℒₒᵣ) (k := m) (n := 0) fun i ↦ 𝕹 (v i)
  have hφ : IsSemiformula ℒₒᵣ (m + 1 : V) (⌜φ⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) φ
  let ψ : Semiformula V ℒₒᵣ 1 :=
    ⟨subst ℒₒᵣ (qVec ℒₒᵣ w) ⌜φ⌝, by simpa using hφ.subst hw.qVec⟩
  have h₁ : T.internalize V ⊢ ∀¹ ψ :=
    tprovable_iff_provable.mpr (by simpa [ψ, w, substNumerals] using h)
  have h₂ : Provable T (subst ℒₒᵣ (numeral x ∷ 0) (subst ℒₒᵣ (qVec ℒₒᵣ w) ⌜φ⌝)) :=
    tprovable_iff_provable.mp (TProof.specialize! h₁ (𝕹 x))
  have e : subst ℒₒᵣ (numeral x ∷ 0) (subst ℒₒᵣ (qVec ℒₒᵣ w) ⌜φ⌝) =
      subst ℒₒᵣ (numeral x ∷ w) ⌜φ⌝ := substs1_subst_qVec hw hφ (t := numeral x) (by simp)
  simpa [e, w, substNumerals, Matrix.vecHead, Matrix.vecTail, Function.comp_def] using h₂

/-- Instantiating an internally-provable universal closure at numerals. -/
lemma provable_substNumerals_of_provable_allClosure (φ : ArithmeticSemisentence k)
    (h : Provable T (⌜∀¹* φ⌝ : V)) (v : Fin k → V) : Provable T (substNumerals (⌜φ⌝ : V) v) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← Matrix.cons_head_tail v]
    exact provable_substNumerals_of_provable_substNumerals_all φ (ih (∀¹ φ) h _) _

section Specialization

variable [𝗜𝚺₁ ⪯ T]

/-- A theorem of `𝗜𝚺₁`, given by its truth in every model, is internally provable at every
vector of terms. -/
lemma tprovable_subst_of_models
    (h : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin k → W), W ⊧/e φ)
    (w : SemitermVec V ℒₒᵣ k 0) :
    T.internalize V ⊢ (⌜φ⌝ : Semiformula V ℒₒᵣ k).subst w :=
  tprovable_subst_of_allClosure T w <| internal_provable_of_outer_provable <|
    Entailment.WeakerThan.pbl <| complete 𝗜𝚺₁ _ fun W _ _ ↦ by simpa [models_iff] using h W

/-- A theorem of `𝗜𝚺₁`, given by its truth in every model, is internally provable at numerals. -/
lemma tprovable_subst_numeral_of_models
    (h : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : Fin k → W), W ⊧/e φ)
    (w : Fin k → V) :
    T.internalize V ⊢ (⌜φ⌝ : Semiformula V ℒₒᵣ k).subst (fun i ↦ 𝕹 (w i)) :=
  tprovable_subst_of_allClosure T _ <| internal_provable_of_outer_provable <|
    Entailment.WeakerThan.pbl <| complete 𝗜𝚺₁ _ fun W _ _ ↦ by simpa [models_iff] using h W

/-- A `𝚺ᴬ₁` formula true at `w` is internally provable at the numerals of `w`. -/
lemma tprovable_subst_numeral_of_sigma1 (φ : 𝚺ᴬ₁.Semisentence k) {w : Fin k → V}
    (h : V ⊧/w φ.val) :
    T.internalize V ⊢ (⌜φ.val⌝ : Semiformula V ℒₒᵣ k).subst (fun i ↦ 𝕹 (w i)) :=
  bold_sigma_one_complete T φ.sigma_prop h

end Specialization

section Induction

variable [𝗣𝗔⁻ ⪯ T]

lemma substNumerals_eq_subst (φ : ArithmeticSemisentence k) (v : Fin k → V) :
    substNumerals (⌜φ⌝ : V) v =
      ((⌜φ⌝ : Semiformula V ℒₒᵣ k).subst fun i ↦ (𝕹 (v i) : Term V ℒₒᵣ)).val := by
  simp [substNumerals, Sentence.quote_eq]
  rfl

lemma typed_quote_shift (σ : ArithmeticSemisentence n) :
    (⌜σ⌝ : Semiformula V ℒₒᵣ n).shift = ⌜σ⌝ := by
  ext
  change shift ℒₒᵣ (⌜σ⌝ : V) = ⌜σ⌝
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  simp [Rewriting.shift, Rewriting.emb, ← TransitiveRewriting.comp_app]

lemma Semiformula.IsSemisentence.quote (σ : ArithmeticSemisentence n) :
    (⌜σ⌝ : Semiformula V ℒₒᵣ n).IsSemisentence :=
  typed_quote_shift σ

/-- If `T` proves the base case `∀ p⃗, φ(0, p⃗)` and the induction step
`∀ x p⃗, φ(x, p⃗) 🡒 φ(x + 1, p⃗)`, then every instance of `φ` by numerals is internally provable. -/
lemma provable_substNumerals_of_provable_zero_of_provable_succ {m : ℕ}
    (φ : ArithmeticSemisentence (m + 1)) (h₀ : T ⊢ ∀¹* (Rew.subst (‘0’ :> fun i ↦ #i) ▹ φ))
    (hs : T ⊢ ∀¹* (φ 🡒 Rew.subst (‘#0 + 1’ :> fun i ↦ #i.succ) ▹ φ)) (x : V) (p : Fin m → V) :
    Provable T (substNumerals (⌜φ⌝ : V) (x :> p)) := by
  let Φ : Semiformula V ℒₒᵣ 1 :=
    (⌜φ⌝ : Semiformula V ℒₒᵣ (m + 1)).subst (Semiterm.bvar 0 :> fun i ↦ 𝕹 (p i))
  have hΦ (t : Term V ℒₒᵣ) :
      Φ.subst ![t] = (⌜φ⌝ : Semiformula V ℒₒᵣ (m + 1)).subst (t :> fun i ↦ 𝕹 (p i)) := by
    unfold Φ
    rw [Semiformula.substs_substs]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  have hnum (y : V) : substNumeral Φ.val y = (Φ.subst ![(𝕹 y : Term V ℒₒᵣ)]).val := by
    simp [substNumeral]
  have key (y : V) : substNumerals (⌜φ⌝ : V) (y :> p) = substNumeral Φ.val y := by
    rw [substNumerals_eq_subst, hnum, hΦ]
    congr 2
    funext i
    cases i using Fin.cases <;> simp
  rw [key]
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    have h :=
      provable_substNumerals_of_provable_allClosure _ (internalize_provability (V := V) h₀) p
    rw [substNumerals_eq_subst, typed_quote_rew_subst, Semiformula.substs_substs] at h
    rw [hnum, hΦ]
    convert h using 3
    funext i
    cases i using Fin.cases <;> simp
  case succ y ih =>
    have h := provable_substNumerals_of_provable_allClosure _ (internalize_provability (V := V) hs)
      (y :> p)
    rw [substNumerals_eq_subst] at h
    have h₁ : T.internalize V ⊢ Φ.subst ![(𝕹 y : Term V ℒₒᵣ)] 🡒 Φ.subst ![𝕹 y + 𝕹 1] := by
      apply tprovable_iff_provable.mpr
      convert h using 2
      rw [hΦ, hΦ, LCWQIsoGödelQuote.imply, Semiformula.substs_imp, typed_quote_rew_subst,
        Semiformula.substs_substs]
      congr 2 <;> funext i <;> cases i using Fin.cases <;> simp
    have h₂ : T.internalize V ⊢ Φ.subst ![(𝕹 y : Term V ℒₒᵣ)] :=
      tprovable_iff_provable.mpr (by simpa [hnum] using ih)
    have h₃ := Arithmetic.replace T Φ (𝕹 y + 𝕹 1) (𝕹 (y + 1)) ⨀ Arithmetic.numeral_add T y 1 ⨀
      (h₁ ⨀ h₂)
    simpa [hnum] using tprovable_iff_provable.mp h₃

end Induction

open FFL.Entailment

/-- If `T` proves `∀ x⃗, φ(x⃗) 🡒 ψ(x⃗)`, then the instance of `ψ` by the numerals of `v` is
internally provable whenever that of `φ` is. -/
lemma provable_substNumerals_of_provable_imp {φ ψ : ArithmeticSemisentence k}
    (h : T ⊢ ∀¹* (φ 🡒 ψ)) {v : Fin k → V} (hφ : Provable T (substNumerals (⌜φ⌝ : V) v)) :
    Provable T (substNumerals (⌜ψ⌝ : V) v) := by
  have h₁ := tprovable_subst_of_allClosure T (fun i ↦ 𝕹 (v i))
    (internal_provable_of_outer_provable h)
  rw [LCWQIsoGödelQuote.imply, Semiformula.substs_imp] at h₁
  rw [substNumerals_eq_subst] at hφ ⊢
  exact tprovable_iff_provable.mp (h₁ ⨀ tprovable_iff_provable.mpr hφ)

/-- `∀¹ (∀u < #0 + 1, A u ⋎ ∀x < #0 + 1, B x)`. -/
noncomputable abbrev allBallOrBall (A B : Semiformula V ℒₒᵣ 1) : Formula V ℒₒᵣ :=
  ∀¹ ((A.subst ![Semiterm.bvar 0]).ball (Semiterm.bvar 0 + 𝕹 1) ⋎
    (B.subst ![Semiterm.bvar 0]).ball (Semiterm.bvar 0 + 𝕹 1))

lemma shift_allBallOrBall {A B : Semiformula V ℒₒᵣ 1} (hA : A.IsSemisentence)
    (hB : B.IsSemisentence) : (allBallOrBall A B).IsSemisentence := by
  simp [Semiformula.IsSemisentence, Semiformula.shift_substs, hA.shift_eq, hB.shift_eq]

lemma tprovable_ball_imp (φ : Semiformula V ℒₒᵣ 1) (t u : Term V ℒₒᵣ) :
    T.internalize V ⊢ φ.ball t 🡒 Semiterm.notLessThan u t ⋎ φ.subst ![u] := by
  have := TProof.all_imp_subst (T := T)
    (Semiterm.notLessThan (Semiterm.bvar 0) t.bShift ⋎ φ) u
  simpa [Semiformula.ball] using this

lemma tprovable_allBallOrBall_imp_subst (A B : Semiformula V ℒₒᵣ 1) (w : Term V ℒₒᵣ) :
    T.internalize V ⊢ allBallOrBall A B 🡒 A.ball (w + 𝕹 1) ⋎ B.ball (w + 𝕹 1) := by
  have := TProof.all_imp_subst (T := T)
    ((A.subst ![Semiterm.bvar 0]).ball (Semiterm.bvar 0 + 𝕹 1) ⋎
      (B.subst ![Semiterm.bvar 0]).ball (Semiterm.bvar 0 + 𝕹 1)) w
  simpa [Semiformula.substs_substs, SemitermVec.q] using this

lemma tprovable_all_or_all_imp_allBallOrBall (A B : Semiformula V ℒₒᵣ 1) :
    T.internalize V ⊢ (∀¹ A) ⋎ (∀¹ B) 🡒 allBallOrBall A B := by
  have e (φ : Semiformula V ℒₒᵣ 1) :
      (((Semiterm.bvar 0 : Semiterm V ℒₒᵣ 1) <' Semiterm.fvar 0 + 𝕹 1) 🡒 φ) =
        (Semiterm.notLessThan (Semiterm.bvar 0 : Semiterm V ℒₒᵣ 1) (Semiterm.fvar 0 + 𝕹 1) ⋎
          φ) := by
    simp [Semiformula.imp_def]
  have hA := tprovable_all_imp_all (T := T)
    ((Semiterm.bvar 0 : Semiterm V ℒₒᵣ 1) <' Semiterm.fvar 0 + 𝕹 1) A.shift
  have hB := tprovable_all_imp_all (T := T)
    ((Semiterm.bvar 0 : Semiterm V ℒₒᵣ 1) <' Semiterm.fvar 0 + 𝕹 1) B.shift
  rw [e] at hA hB
  apply TProof.generalize_imp
  suffices T.internalize V ⊢ (∀¹ A.shift) ⋎ (∀¹ B.shift) 🡒
      (∀¹ (Semiterm.notLessThan (Semiterm.bvar 0) (Semiterm.fvar 0 + 𝕹 1) ⋎ A.shift)) ⋎
        (∀¹ (Semiterm.notLessThan (Semiterm.bvar 0) (Semiterm.fvar 0 + 𝕹 1) ⋎ B.shift)) by
    simpa [Semiformula.free, Semiformula.ball, Semiformula.shift_substs,
      Semiformula.substs_substs, SemitermVec.q] using this
  cl_prover [hA, hB]

variable [𝗜𝚺₁ ⪯ T]

lemma tprovable_lt_add_add_one (t u : Term V ℒₒᵣ) : T.internalize V ⊢ t <' t + u + 𝕹 1 := by
  have h : T ⊢ (“∀ x y, x < x + y + 1” : ArithmeticSentence) :=
    complete.{0} T _ fun (M : Type) _ (hM : M↓[ℒₒᵣ] ⊧* T) ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hM
      simp
  have h' : T.internalize V ⊢ ∀¹ ∀¹ ((Semiterm.bvar 1 : Semiterm V ℒₒᵣ 2) <'
      Semiterm.bvar 1 + Semiterm.bvar 0 + 𝕹 1) := by
    simpa using internal_provable_of_outer_provable (V := V) h
  simpa using TProof.specialize₂! h' u t

lemma tprovable_lt_add_add_one' (t u : Term V ℒₒᵣ) : T.internalize V ⊢ u <' t + u + 𝕹 1 := by
  have h : T ⊢ (“∀ x y, y < x + y + 1” : ArithmeticSentence) :=
    complete.{0} T _ fun (M : Type) _ (hM : M↓[ℒₒᵣ] ⊧* T) ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory hM
      simp
  have h' : T.internalize V ⊢ ∀¹ ∀¹ ((Semiterm.bvar 0 : Semiterm V ℒₒᵣ 2) <'
      Semiterm.bvar 1 + Semiterm.bvar 0 + 𝕹 1) := by
    simpa using internal_provable_of_outer_provable (V := V) h
  simpa using TProof.specialize₂! h' u t

lemma tprovable_allBallOrBall_imp {A B : Semiformula V ℒₒᵣ 1} (hA : A.IsSemisentence)
    (hB : B.IsSemisentence) : T.internalize V ⊢ allBallOrBall A B 🡒 (∀¹ A) ⋎ (∀¹ B) := by
  have hHs := (shift_allBallOrBall hA hB).shift_eq
  replace hA := hA.shift_eq
  replace hB := hB.shift_eq
  have key : T.internalize V ⊢ ∃¹ (∼A) 🡒 allBallOrBall A B 🡒 ∀¹ B := by
    apply TProof.exs_imp_of_free
    rw [Semiformula.shift_imp, hHs, Semiformula.shift_all, hB]
    suffices T.internalize V ⊢ (∼A).free ⋏ allBallOrBall A B 🡒 ∀¹ B by cl_prover [this]
    apply TProof.generalize_imp
    suffices T.internalize V ⊢ ∼(A.subst ![Semiterm.fvar 1]) ⋏ allBallOrBall A B 🡒
        B.subst ![Semiterm.fvar 0] by
      simpa [Semiformula.free, Semiformula.shift_substs, hA, hB, hHs] using this
    have h₁ := tprovable_allBallOrBall_imp_subst (T := T) A B
      (Semiterm.fvar 1 + Semiterm.fvar 0)
    have h₂ := tprovable_ball_imp (T := T) A
      (Semiterm.fvar 1 + Semiterm.fvar 0 + 𝕹 1) (Semiterm.fvar 1)
    have h₃ := tprovable_ball_imp (T := T) B
      (Semiterm.fvar 1 + Semiterm.fvar 0 + 𝕹 1) (Semiterm.fvar 0)
    have h₄ : T.internalize V ⊢ ∼(Semiterm.notLessThan (Semiterm.fvar 1)
        (Semiterm.fvar 1 + Semiterm.fvar 0 + 𝕹 1)) := by
      simpa using tprovable_lt_add_add_one (T := T) (Semiterm.fvar 1) (Semiterm.fvar 0)
    have h₅ : T.internalize V ⊢ ∼(Semiterm.notLessThan (Semiterm.fvar 0)
        (Semiterm.fvar 1 + Semiterm.fvar 0 + 𝕹 1)) := by
      simpa using tprovable_lt_add_add_one' (T := T) (Semiterm.fvar 1) (Semiterm.fvar 0)
    cl_prover [h₁, h₂, h₃, h₄, h₅]
  have key' : T.internalize V ⊢ ∼(∀¹ A) 🡒 allBallOrBall A B 🡒 ∀¹ B := by simpa using key
  cl_prover [key']

end Arithmetic

end FFL.FirstOrder.Arithmetic.Bootstrapping
