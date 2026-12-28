module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Henkin
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.InternalTSchema
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.PeanoMinus

/-!
# Arithmetized completeness theorem

Models of a theory `T` built inside a model of `𝗣𝗔` from a completion of `T`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-- A complete extension of `T` in `V` with Henkin witnesses, `𝚺ᴬ₂`-definable with parameters.

- [Kay91, Theorem 13.13] -/
structure Completion {L : Language} [L.Encodable] [L.LORDefinable] (T : Theory L)
    [T.Presentation 𝚺 1] (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  Mem : V → Prop
  definable : 𝚺ᴬ₂-Predicate[V] Mem
  isFormula : ∀ x : V, Mem x → IsFormula L x
  complete : ∀ x : V, IsFormula L x → Mem x ∨ Mem (neg L x)
  consistent : ∀ s : V, (∀ x ∈ s, Mem (neg L x)) → ¬Derivable T s
  exists_witness : ∀ α : V, IsSemiformula L 1 α → Mem (^∃ α) → ∃ u, Mem (substs1 L ^&u α)

namespace Completion

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Presentation 𝚺 1]
  {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (C : Completion T V)

instance : Membership V (Completion T V) := ⟨fun C x ↦ C.Mem x⟩

@[simp, grind =]
lemma mem_def {x : V} : x ∈ C ↔ C.Mem x := Iff.rfl

section closure

lemma mem_of_derivable {s ψ : V} (hψ : IsFormula L ψ) (hs : ∀ p ∈ s, neg L p ∈ C)
    (h : Derivable T (insert ψ s)) : ψ ∈ C := by
  by_contra hM
  apply C.consistent (insert ψ s) _ h
  intro x hx
  obtain rfl | hx : x = ψ ∨ x ∈ s := by simpa using hx
  · exact (C.complete x hψ).resolve_left hM
  · exact hs x hx

lemma mem_neg_iff {φ : V} (hφ : IsFormula L φ) : neg L φ ∈ C ↔ φ ∉ C := by
  constructor
  · intro h₁ h₂
    apply C.consistent {φ, neg L φ} _ (.em (by simp [hφ]) φ (by simp) (by simp))
    intro x hx
    obtain rfl | rfl : x = φ ∨ x = neg L φ := by simpa using hx
    · exact h₁
    · simpa [IsUFormula.neg_neg hφ.isUFormula] using h₂
  · exact fun h ↦ (C.complete φ hφ).resolve_left h

lemma mem_of_provable {φ : V} (hφ : IsFormula L φ) (h : Provable T φ) : φ ∈ C :=
  C.mem_of_derivable hφ (s := ∅) (by simp) (by simpa using h.toDerivable)

variable {φ ψ : Formula V L}

lemma mem_of_tprovable (h : T.internalize V ⊢ φ) : φ.val ∈ C :=
  C.mem_of_provable (Semiformula.isSemiformula_zero φ) (tprovable_iff_provable.mp h)

lemma mem_modus_ponens (hφ : φ.val ∈ C) (h : (φ 🡒 ψ).val ∈ C) :
    ψ.val ∈ C := by
  have hφ' : IsFormula L φ.val := Semiformula.isSemiformula_zero φ
  have hχ : IsFormula L (φ 🡒 ψ).val := Semiformula.isSemiformula_zero _
  apply C.mem_of_derivable (Semiformula.isSemiformula_zero ψ)
    (s := {neg L φ.val, neg L (φ 🡒 ψ).val})
  · intro p hp
    obtain rfl | rfl : p = neg L φ.val ∨ p = neg L (φ 🡒 ψ).val := by simpa using hp
    · simpa [IsUFormula.neg_neg hφ'.isUFormula] using hφ
    · simpa [IsUFormula.neg_neg hχ.isUFormula] using h
  · apply Derivable.modusPonens_typed (φ := φ)
    · exact .em (by simp [hφ']) (φ 🡒 ψ).val (by simp) (by simp)
    · exact .em (by simp [hφ']) φ.val (by simp) (by simp)

lemma mem_of_tprovable_imp (h : T.internalize V ⊢ φ 🡒 ψ)
    (hφ : φ.val ∈ C) : ψ.val ∈ C :=
  C.mem_modus_ponens hφ (C.mem_of_tprovable h)

@[simp, grind =]
lemma mem_not_iff : (∼φ).val ∈ C ↔ φ.val ∉ C :=
  C.mem_neg_iff (Semiformula.isSemiformula_zero φ)

@[simp, grind .]
lemma not_mem_falsum : (⊥ : Formula V L).val ∉ C :=
  C.mem_not_iff.mp <| C.mem_of_tprovable <| by simp [Entailment.verum]

@[simp, grind =]
lemma mem_and_iff : (φ ⋏ ψ).val ∈ C ↔ φ.val ∈ C ∧ ψ.val ∈ C := by
  constructor
  · intro h
    exact ⟨C.mem_of_tprovable_imp Entailment.and₁ h, C.mem_of_tprovable_imp Entailment.and₂ h⟩
  · rintro ⟨h₁, h₂⟩
    exact C.mem_modus_ponens h₂ (C.mem_of_tprovable_imp Entailment.and₃ h₁)

@[simp, grind =]
lemma mem_or_iff : (φ ⋎ ψ).val ∈ C ↔ φ.val ∈ C ∨ ψ.val ∈ C := by
  have e : φ ⋎ ψ = ∼(∼φ ⋏ ∼ψ) := by simp
  rw [e]
  grind

@[simp, grind =]
lemma mem_exs_iff {φ : Semiformula V L 1} :
    (∃¹ φ).val ∈ C ↔ ∃ u : V, (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := C.exists_witness φ.val (Semiformula.isSemiformula_one φ) h
    use u
    simpa [substs1] using hu
  · rintro ⟨u, hu⟩
    exact C.mem_of_tprovable_imp (TProof.subst_imp_exs (T := T) φ _) hu

@[simp, grind =]
lemma mem_all_iff {φ : Semiformula V L 1} :
    (∀¹ φ).val ∈ C ↔ ∀ u : V, (φ.subst ![(Semiterm.fvar u : Semiterm V L 0)]).val ∈ C := by
  constructor
  · intro h u
    exact C.mem_of_tprovable_imp (TProof.all_imp_subst (T := T) φ _) h
  · intro h
    by_contra hn
    have h₁ : (∼(∀¹ φ)).val ∈ C := C.mem_not_iff.mpr hn
    rw [Semiformula.neg_all] at h₁
    obtain ⟨u, hu⟩ := C.mem_exs_iff.mp h₁
    rw [Semiformula.substs_neg, C.mem_not_iff] at hu
    exact hu (h u)

@[simp, grind =]
lemma mem_conj_iff {k : ℕ} (v : Fin k → Formula V L) :
    (Matrix.conj v).val ∈ C ↔ ∀ i, (v i).val ∈ C := by
  induction k with
  | zero => simpa using C.mem_of_tprovable (φ := (⊤ : Formula V L)) (by simp)
  | succ k ih =>
    rw [Matrix.conj, C.mem_and_iff, ih, Fin.forall_fin_succ]
    exact Iff.rfl

end closure

section equality

variable [L.Eq]

/-- The completion contains the axioms of equality. -/
class HasEqAxioms : Prop where
  eqAxiom_mem : ∀ σ ∈ 𝗘𝗤 L, (⌜σ⌝ : Formula V L).val ∈ C

instance [𝗘𝗤 L ⪯ T] : C.HasEqAxioms :=
  ⟨fun _ hσ ↦ C.mem_of_tprovable (tprovable_quote_eqAxiom T hσ)⟩

variable [C.HasEqAxioms]

/-- The free variables `^&u` and `^&v` are provably equal in the completion. -/
def Equal (u v : V) : Prop :=
  (Semiformula.equal (Semiterm.fvar u) (Semiterm.fvar v) : Formula V L).val ∈ C

/-- The free variable `^&a` is the least of the free variables provably equal to it. -/
def IsRepresentative (a : V) : Prop := ∀ y < a, ¬C.Equal y a

lemma mem_equal_refl (t : Semiterm V L 0) : (Semiformula.equal t t).val ∈ C :=
  C.mem_of_tprovable_imp (tprovable_eqRefl_imp T t) (HasEqAxioms.eqAxiom_mem _ .refl)

variable {s t u : Semiterm V L 0}

lemma mem_equal_symm (h : (Semiformula.equal s t).val ∈ C) :
    (Semiformula.equal t s).val ∈ C :=
  C.mem_modus_ponens h <|
    C.mem_of_tprovable_imp (tprovable_eqSymm_imp T s t) (HasEqAxioms.eqAxiom_mem _ .symm)

lemma mem_equal_trans (h₁ : (Semiformula.equal s t).val ∈ C)
    (h₂ : (Semiformula.equal t u).val ∈ C) : (Semiformula.equal s u).val ∈ C :=
  C.mem_modus_ponens (C.mem_and_iff.mpr ⟨h₁, h₂⟩) <|
    C.mem_of_tprovable_imp (tprovable_eqTrans_imp T s t u) (HasEqAxioms.eqAxiom_mem _ .trans)

variable {k : ℕ} {s u : SemitermVec V L k 0}

lemma mem_equal_func (f : L.Func k)
    (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C) :
    (Semiformula.equal (Semiterm.func f s) (Semiterm.func f u)).val ∈ C :=
  C.mem_modus_ponens ((C.mem_conj_iff _).mpr h) <|
    C.mem_of_tprovable_imp (tprovable_eqFuncExt_imp T s u f) <|
      HasEqAxioms.eqAxiom_mem _ (.funcExt f)

lemma mem_rel_iff (R : L.Rel k) (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C) :
    (Semiformula.rel R s).val ∈ C ↔ (Semiformula.rel R u).val ∈ C := by
  have h₁ {s u : SemitermVec V L k 0} (h : ∀ i, (Semiformula.equal (s i) (u i)).val ∈ C)
      (hs : (Semiformula.rel R s).val ∈ C) : (Semiformula.rel R u).val ∈ C :=
    C.mem_modus_ponens hs <| C.mem_modus_ponens ((C.mem_conj_iff _).mpr h) <|
      C.mem_of_tprovable_imp (tprovable_eqRelExt_imp T s u R) <|
        HasEqAxioms.eqAxiom_mem _ (.relExt R)
  exact ⟨h₁ h, h₁ fun i ↦ C.mem_equal_symm (h i)⟩

lemma Equal.refl (u : V) : C.Equal u u := C.mem_equal_refl (Semiterm.fvar u)

variable {C} {u v w a b : V}

lemma Equal.symm (h : C.Equal u v) : C.Equal v u := C.mem_equal_symm h

lemma Equal.trans (h₁ : C.Equal u v) (h₂ : C.Equal v w) : C.Equal u w :=
  C.mem_equal_trans h₁ h₂

omit [C.HasEqAxioms] in
variable (C) in
private lemma equal_definable (u : V) : 𝚺ᴬ₂-Predicate[V] fun a ↦ C.Equal a u := by
  have hf : 𝚺ᴬ₁-Function₁[V] fun a ↦
      (Semiformula.equal (Semiterm.fvar a) (Semiterm.fvar u) : Formula V L).val := by
    simp only [Semiformula.equal, Semiformula.rel_val, Nat.cast_ofNat, SemitermVec.val_succ,
      Matrix.head_cons, Semiterm.fvar_val, Matrix.tail_cons, SemitermVec.val_nil]
    definability
  exact C.definable.comp₁ (hf.of_lt (by simp))

variable (C) in
lemma exists_isRepresentative (u : V) : ∃ a, C.IsRepresentative a ∧ C.Equal a u := by
  obtain ⟨a, ha, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 2
    (P := fun a ↦ C.Equal a u) (C.equal_definable u) (x := u) (Equal.refl C u)
  use a
  exact ⟨fun y hy hya ↦ hmin y hy (hya.trans ha), ha⟩

lemma IsRepresentative.eq_of_equal (ha : C.IsRepresentative a)
    (hb : C.IsRepresentative b) (h : C.Equal a b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hb a hab h).elim
  · exact hab
  · exact (ha b hab h.symm).elim

lemma Equal.iff_eq (ha : C.IsRepresentative a) (hb : C.IsRepresentative b) :
    C.Equal a b ↔ a = b :=
  ⟨ha.eq_of_equal hb, by rintro rfl; exact Equal.refl C a⟩

variable (C) in
lemma exists_isRepresentative_equal (t : Semiterm V L 0) :
    ∃ y, C.IsRepresentative y ∧ (Semiformula.equal t (Semiterm.fvar y)).val ∈ C := by
  have h₁ : (∃¹ (Semiformula.equal t.bShift (Semiterm.bvar 0))).val ∈ C :=
    C.mem_of_tprovable_imp (TProof.subst_imp_exs (T := T) _ t) <| by
      simpa [Semiformula.equal] using C.mem_equal_refl t
  obtain ⟨u, hu⟩ := C.mem_exs_iff.mp h₁
  obtain ⟨a, ha, hau⟩ := C.exists_isRepresentative u
  have h₂ : (Semiformula.equal t (Semiterm.fvar u)).val ∈ C := by
    simpa [Semiformula.equal] using hu
  use a
  exact ⟨ha, C.mem_equal_trans h₂ hau.symm⟩

end equality

section truth

variable [L.Eq] [C.HasEqAxioms] {k : ℕ}

omit [L.Eq] in
private lemma subst_fvar_cons (x : V) (u : Fin k → V) (φ : Semiformula V L (k + 1)) :
    (φ.subst (SemitermVec.q fun i ↦ Semiterm.fvar (u i) : SemitermVec V L (k + 1) 1)).subst
      ![Semiterm.fvar x] =
      φ.subst (fun i ↦ Semiterm.fvar ((x :> u) i) : SemitermVec V L (k + 1) 0) := by
  rw [Semiformula.substs_q_substs_single]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

variable {C} {N : Type*} [Tarski.Structure L N] {ρ : N → V}
  (hf : ∀ {k} (f : L.Func k) (z : Fin k → N),
    (Semiformula.equal (Semiterm.func f fun i ↦ Semiterm.fvar (ρ (z i)) : Semiterm V L 0)
      (Semiterm.fvar (ρ (Tarski.Structure.func f z)))).val ∈ C)
  (hr : ∀ {k} (R : L.Rel k) (z : Fin k → N), Tarski.Structure.rel R z ↔
    (Semiformula.rel R (fun i ↦ Semiterm.fvar (ρ (z i)) : SemitermVec V L k 0)).val ∈ C)
  (hρ : ∀ x : V, ∃ a : N, C.Equal (ρ a) x) {e : Fin k → N} {u : Fin k → V}

include hf in
/-- Let the elements of the structure `N` be named by free variables, so that the completion
contains the values of the functions. Then a closed term with `k` bound variables evaluated at `e`
equals, in the completion, its instance by the free variables `u`. -/
lemma mem_equal_val (t : ClosedSemiterm L k) (h : ∀ i, C.Equal (ρ (e i)) (u i)) :
    (Semiformula.equal
      ((⌜t⌝ : Semiterm V L k).subst (fun i ↦ Semiterm.fvar (u i) : SemitermVec V L k 0))
      (Semiterm.fvar (ρ (t.val e Empty.elim)))).val ∈ C := by
  induction t with
  | bvar i =>
    rw [Semiterm.empty_typed_quote_bvar, Semiterm.substs_bvar, FirstOrder.Semiterm.val_bvar]
    exact (h i).symm
  | fvar x => exact x.elim
  | func f v ih =>
    rw [Semiterm.empty_typed_quote_func, Semiterm.substs_func, FirstOrder.Semiterm.val_func]
    exact C.mem_equal_trans (C.mem_equal_func f ih) (hf f _)

omit [C.HasEqAxioms] [Tarski.Structure L N] in
private lemma equal_cons {a : N} {x : V} (ha : C.Equal (ρ a) x) (h : ∀ i, C.Equal (ρ (e i)) (u i)) :
    ∀ i, C.Equal (ρ ((a :> e) i)) ((x :> u) i) :=
  Fin.cases ha h

include hf hr hρ in
/-- Let the elements of the structure `N` be named by free variables, every free variable being
provably equal to a name, so that the completion contains the values of the functions and exactly
the atomic formulas true in `N`. Then a formula with `k` bound variables holds at `e` if and only if
its instance by the free variables `u` is in the completion.

- [Kay91, Theorem 13.13] -/
lemma eval_iff_mem (φ : Semisentence L k) (h : ∀ i, C.Equal (ρ (e i)) (u i)) :
    N ⊧/e φ ↔ ((⌜φ⌝ : Semiformula V L k).subst
      (fun i ↦ Semiterm.fvar (u i) : SemitermVec V L k 0)).val ∈ C := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hrel R v =>
    rw [quote_rel_sentence, Semiformula.substs_rel, FirstOrder.Semiformula.eval_rel]
    exact (hr R _).trans (C.mem_rel_iff R fun i ↦ mem_equal_val hf (v i) h).symm
  | hnrel R v =>
    rw [quote_nrel_sentence, Semiformula.substs_nrel, FirstOrder.Semiformula.eval_nrel,
      ← Semiformula.neg_rel, C.mem_not_iff]
    exact not_congr <| (hr R _).trans (C.mem_rel_iff R fun i ↦ mem_equal_val hf (v i) h).symm
  | hverum =>
    simp only [LogicalConnective.HomClass.map_top, «Prop».top_eq_true, LCWQIsoGödelQuote.top,
      Semiformula.substs_verum, true_iff]
    exact C.mem_of_tprovable (φ := (⊤ : Formula V L)) (by simp)
  | hfalsum =>
    simp only [LogicalConnective.HomClass.map_bot, «Prop».bot_eq_false, LCWQIsoGödelQuote.bot,
      Semiformula.substs_falsum, false_iff]
    exact C.not_mem_falsum
  | hand φ ψ ihφ ihψ =>
    rw [LCWQIsoGödelQuote.and, Semiformula.substs_and, C.mem_and_iff,
      LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact and_congr (ihφ h) (ihψ h)
  | hor φ ψ ihφ ihψ =>
    rw [LCWQIsoGödelQuote.or, Semiformula.substs_or, C.mem_or_iff,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
    exact or_congr (ihφ h) (ihψ h)
  | hall φ ih =>
    rw [LCWQIsoGödelQuote.all, Semiformula.substs_all, C.mem_all_iff,
      FirstOrder.Semiformula.eval_all]
    simp only [subst_fvar_cons]
    constructor
    · intro hφ x
      obtain ⟨a, ha⟩ := hρ x
      exact (ih (equal_cons ha h)).mp (hφ a)
    · intro hφ a
      exact (ih (equal_cons (e := e) (Equal.refl C (ρ a)) h)).mpr (hφ (ρ a))
  | hexs φ ih =>
    rw [LCWQIsoGödelQuote.exs, Semiformula.substs_ex, C.mem_exs_iff,
      FirstOrder.Semiformula.eval_ex]
    simp only [subst_fvar_cons]
    constructor
    · rintro ⟨a, hφ⟩
      use ρ a
      exact (ih (equal_cons (e := e) (Equal.refl C (ρ a)) h)).mp hφ
    · rintro ⟨x, hφ⟩
      obtain ⟨a, ha⟩ := hρ x
      use a
      exact (ih (equal_cons ha h)).mpr hφ

end truth

section model

variable [L.Eq] [C.HasEqAxioms]

/-- The elements of the model of `T` built from the completion: the representatives of the free
variables up to provable equality. -/
@[ext]
structure Model where
  val : V
  isRepresentative : C.IsRepresentative val

lemma exists_equal (x : V) : ∃ a : C.Model, C.Equal a.val x := by
  obtain ⟨r, hr, hrx⟩ := C.exists_isRepresentative x
  use ⟨r, hr⟩

variable {C} {k : ℕ}

/-- The value of the function symbol `f` at `z`: the representative of the free variable
provably equal to `f(^&z₀, …)`. -/
noncomputable def Model.func (f : L.Func k) (z : Fin k → C.Model) : C.Model :=
  let h := C.exists_isRepresentative_equal (Semiterm.func f fun i ↦ Semiterm.fvar (z i).val)
  ⟨h.choose, h.choose_spec.1⟩

lemma Model.mem_equal_func (f : L.Func k) (z : Fin k → C.Model) :
    (Semiformula.equal (Semiterm.func f fun i ↦ Semiterm.fvar (z i).val : Semiterm V L 0)
      (Semiterm.fvar (Model.func f z).val)).val ∈ C :=
  (C.exists_isRepresentative_equal (Semiterm.func f fun i ↦ Semiterm.fvar (z i).val)).choose_spec.2

end model

end Completion

/-! ## Models of arithmetic -/

namespace Completion

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {C : Completion T V}

section model

variable [C.HasEqAxioms] {k : ℕ} {e : Fin k → C.Model} {u : Fin k → V}

noncomputable instance : Zero C.Model := ⟨Model.func Language.Zero.zero ![]⟩

noncomputable instance : One C.Model := ⟨Model.func Language.One.one ![]⟩

noncomputable instance : Add C.Model := ⟨fun a b ↦ Model.func Language.Add.add ![a, b]⟩

noncomputable instance : Mul C.Model := ⟨fun a b ↦ Model.func Language.Mul.mul ![a, b]⟩

instance : LT C.Model :=
  ⟨fun a b ↦ (Semiformula.rel Language.LT.lt
    (fun i ↦ Semiterm.fvar (![a, b] i).val : SemitermVec V ℒₒᵣ 2 0)).val ∈ C⟩

private lemma Model.func_eq (f : (ℒₒᵣ).Func k) (z : Fin k → C.Model) :
    Tarski.Structure.func f z = Model.func f z := by
  cases f
  · exact congrArg (Model.func _) (Subsingleton.elim _ _)
  · exact congrArg (Model.func _) (Subsingleton.elim _ _)
  · exact congrArg (Model.func _) (funext fun | 0 => rfl | 1 => rfl)
  · exact congrArg (Model.func _) (funext fun | 0 => rfl | 1 => rfl)

lemma Model.rel_iff (R : (ℒₒᵣ).Rel k) (z : Fin k → C.Model) :
    Tarski.Structure.rel R z ↔
      (Semiformula.rel R (fun i ↦ Semiterm.fvar (z i).val : SemitermVec V ℒₒᵣ k 0)).val ∈ C := by
  cases R
  · have e : (fun i ↦ Semiterm.fvar (z i).val : SemitermVec V ℒₒᵣ 2 0) =
        ![Semiterm.fvar (z 0).val, Semiterm.fvar (z 1).val] := funext fun | 0 => rfl | 1 => rfl
    rw [e]
    exact Model.ext_iff.trans (Equal.iff_eq (z 0).isRepresentative (z 1).isRepresentative).symm
  · exact Iff.rfl

/-- A formula with `k` bound variables holds at `e` in the model if and only if its instance by
the free variables `u` is in the completion.

- [Kay91, Theorem 13.13] -/
lemma Model.truth (φ : Semisentence ℒₒᵣ k)
    (h : ∀ i, C.Equal (e i).val (u i)) :
    C.Model ⊧/e φ ↔
      ((⌜φ⌝ : Semiformula V ℒₒᵣ k).subst
        (fun i ↦ Semiterm.fvar (u i) : SemitermVec V ℒₒᵣ k 0)).val ∈ C :=
  eval_iff_mem (fun f z ↦ by simpa [Model.func_eq] using Model.mem_equal_func f z) Model.rel_iff
    C.exists_equal φ h

variable (C) in
/-- A sentence holds in the model built from the completion if and only if it is in the
completion.

- [Kay91, Theorem 13.13] -/
theorem models_iff (σ : ArithmeticSentence) :
    C.Model↓[ℒₒᵣ] ⊧ σ ↔ (⌜σ⌝ : Formula V ℒₒᵣ).val ∈ C := by
  have h := Model.truth (C := C) σ (e := ![]) (u := ![]) fun i ↦ i.elim0
  rw [Semiformula.subst_nil_eq_self] at h
  exact (FirstOrder.models_iff).trans h

instance : C.Model↓[ℒₒᵣ] ⊧* T :=
  ⟨fun {σ} hσ ↦ (C.models_iff σ).mpr <| C.mem_of_tprovable <| tprovable_iff_provable.mpr <|
    internalize_provability <| Entailment.by_axm hσ⟩

section endExtension

/-- The element of the model built from the completion that is the representative of the
numeral of `a`. -/
noncomputable def numeral (a : V) : C.Model :=
  let h := C.exists_isRepresentative_equal (𝕹 a : Semiterm V ℒₒᵣ 0)
  ⟨h.choose, h.choose_spec.1⟩

lemma mem_equal_numeral (a : V) :
    (Semiformula.equal (𝕹 a : Semiterm V ℒₒᵣ 0) (Semiterm.fvar (C.numeral a).val)).val ∈ C :=
  (C.exists_isRepresentative_equal (𝕹 a : Semiterm V ℒₒᵣ 0)).choose_spec.2

lemma numeral_func (f : (ℒₒᵣ).Func k) (v : Fin k → V) (c : V)
    (h : (Semiformula.equal (Semiterm.func f fun i ↦ 𝕹(v i) : Semiterm V ℒₒᵣ 0) (𝕹 c)).val ∈ C) :
    C.numeral c = Model.func f fun i ↦ C.numeral (v i) := by
  apply Model.ext
  apply (C.numeral c).isRepresentative.eq_of_equal (Model.func f _).isRepresentative
  exact C.mem_equal_trans (C.mem_equal_symm (C.mem_equal_numeral c)) <|
    C.mem_equal_trans (C.mem_equal_symm h) <| C.mem_equal_trans
      (C.mem_equal_func f fun i ↦ C.mem_equal_numeral (v i)) (Model.mem_equal_func f _)

@[simp, grind =]
lemma numeral_zero : C.numeral 0 = 0 := by
  rw [C.numeral_func Language.Zero.zero ![] 0
    (by rw [Bootstrapping.Arithmetic.zero_eq]; exact C.mem_equal_refl _)]
  exact congrArg _ (Subsingleton.elim _ _)

@[simp, grind =]
lemma numeral_one : C.numeral 1 = 1 := by
  rw [C.numeral_func Language.One.one ![] 1
    (by rw [Bootstrapping.Arithmetic.one_eq]; exact C.mem_equal_refl _)]
  exact congrArg _ (Subsingleton.elim _ _)

variable [𝗣𝗔⁻ ⪯ T]

@[simp, grind =]
lemma numeral_add (a b : V) : C.numeral (a + b) = C.numeral a + C.numeral b := by
  rw [C.numeral_func Language.Add.add ![a, b] (a + b) (by
    simpa [equal_eq_equals] using C.mem_of_tprovable (Arithmetic.numeral_add T a b))]
  exact congrArg _ (funext fun | 0 => rfl | 1 => rfl)

@[simp, grind =]
lemma numeral_mul (a b : V) : C.numeral (a * b) = C.numeral a * C.numeral b := by
  rw [C.numeral_func Language.Mul.mul ![a, b] (a * b) (by
    simpa [equal_eq_equals] using C.mem_of_tprovable (Arithmetic.numeral_mul T a b))]
  exact congrArg _ (funext fun | 0 => rfl | 1 => rfl)

@[simp, grind =]
lemma numeral_lt_iff {a b : V} : C.numeral a < C.numeral b ↔ a < b := by
  have e : C.numeral a < C.numeral b ↔ (𝕹 a <' 𝕹 b : Semiformula V ℒₒᵣ 0).val ∈ C := by
    have e : (𝕹 a <' 𝕹 b : Semiformula V ℒₒᵣ 0) =
        Semiformula.rel Language.LT.lt ![(𝕹 a : Semiterm V ℒₒᵣ 0), 𝕹 b] :=
      by simp
    rw [e]
    exact C.mem_rel_iff Language.LT.lt
      (s := fun i ↦ Semiterm.fvar (![C.numeral a, C.numeral b] i).val)
      (u := ![(𝕹 a : Semiterm V ℒₒᵣ 0), 𝕹 b])
      (Fin.forall_fin_two.mpr ⟨C.mem_equal_symm (C.mem_equal_numeral a),
        C.mem_equal_symm (C.mem_equal_numeral b)⟩)
  rw [e]
  constructor
  · intro h
    by_contra hab
    have h₁ := C.mem_of_tprovable (Arithmetic.numeral_nlt T (not_lt.mp hab))
    rw [← Bootstrapping.Arithmetic.neg_lessThan] at h₁
    grind
  · exact fun h ↦ C.mem_of_tprovable (Arithmetic.numeral_lt T h)

lemma numeral_injective : Function.Injective C.numeral := by
  intro a b h
  by_contra hab
  have h₁ := C.mem_of_tprovable (Arithmetic.numeral_ne T hab)
  rw [← Bootstrapping.Arithmetic.neg_equals, C.mem_not_iff, ← equal_eq_equals] at h₁
  apply h₁
  exact C.mem_equal_trans (h ▸ C.mem_equal_numeral a) (C.mem_equal_symm (C.mem_equal_numeral b))

/-- The embedding of `V` into the model built from the completion sending `a` to the
representative of the numeral of `a`. -/
noncomputable def numeralEmbedding : V ↪ₛ[ℒₒᵣ] C.Model where
  toFun := C.numeral
  func' f v := by
    cases f
    · exact C.numeral_zero
    · exact C.numeral_one
    · exact C.numeral_add _ _
    · exact C.numeral_mul _ _
  rel' r _ := by cases r; exacts [congrArg _, C.numeral_lt_iff.mpr]
  toFun_inj := C.numeral_injective
  rel_inv' r _ := by cases r; exacts [fun h ↦ C.numeral_injective h, C.numeral_lt_iff.mp]

omit [C.HasEqAxioms] [𝗣𝗔⁻ ⪯ T] in
lemma exists_lt_of_mem_substItrDisj (y m : V)
    (h : ((Semiterm.bvar 1 ≐ Semiterm.bvar 0 : Semiformula V ℒₒᵣ 2).substItrDisj
      ![(Semiterm.fvar y : Semiterm V ℒₒᵣ 0)] m).val ∈ C) :
    ∃ i < m, (Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 i)).val ∈ C := by
  have hMem : 𝚺ᴬ₃-Predicate[V] C.Mem := C.definable.of_lt (by simp)
  have hf : 𝚺ᴬ₁-Function₁[V] fun m ↦
      ((Semiterm.bvar 1 ≐ Semiterm.bvar 0 : Semiformula V ℒₒᵣ 2).substItrDisj
        ![(Semiterm.fvar y : Semiterm V ℒₒᵣ 0)] m).val := by
    simp only [Semiformula.substItrDisj_val]
    definability
  have hg : 𝚺ᴬ₁-Function₁[V] fun i ↦
      (Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 i)).val := by
    simp only [Semiformula.equal, Semiformula.rel_val, Nat.cast_ofNat, SemitermVec.val_succ,
      Matrix.head_cons, Semiterm.fvar_val, Matrix.tail_cons, SemitermVec.val_nil,
      Bootstrapping.Arithmetic.val_numeral]
    definability
  have hP : 𝚷ᴬ₃-Predicate[V] fun m ↦
      ((Semiterm.bvar 1 ≐ Semiterm.bvar 0 : Semiformula V ℒₒᵣ 2).substItrDisj
        ![(Semiterm.fvar y : Semiterm V ℒₒᵣ 0)] m).val ∈ C :=
    (C.definable.of_lt (by simp) : 𝚷ᴬ₃-Predicate[V] C.Mem).comp₁ (hf.of_lt (by simp))
  have hQ : 𝚺ᴬ₃-Predicate[V] fun i ↦
      (Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 i)).val ∈ C :=
    hMem.comp₁ (hg.of_lt (by simp))
  revert h
  induction m using InductionOnHierarchy.succ_induction_sigma' (V := V) 𝚺 3 with
  | definable =>
    have h₁ : 𝚺ᴬ₃-Predicate[V] fun m ↦
        ∃ i < m, (Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 i)).val ∈ C :=
      Bounding.HierarchySymbol.Definable.arithmetic_bexs_blt
        (P := fun _ i ↦ (Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 i)).val ∈ C)
        (f := fun v ↦ v 0) (.var 0) (hQ.retraction fun _ ↦ 0)
    exact Bounding.HierarchySymbol.Definable.imp (Γ := 𝚺) hP h₁
  | zero =>
    intro h
    rw [Semiformula.substItrDisj_zero] at h
    exact (C.not_mem_falsum h).elim
  | succ m ih =>
    intro h
    rw [Semiformula.substItrDisj_succ, C.mem_or_iff] at h
    rcases h with h | h
    · use m
      and_intros
      · exact lt_add_one m
      · have e : (Semiterm.bvar 1 ≐ Semiterm.bvar 0 : Semiformula V ℒₒᵣ 2).subst
            (𝕹 m :> ![(Semiterm.fvar y : Semiterm V ℒₒᵣ 0)]) =
            Semiformula.equal (Semiterm.fvar y : Semiterm V ℒₒᵣ 0) (𝕹 m) := by
          simp [equal_eq_equals]
        rwa [e] at h
    · obtain ⟨i, hi, hQ⟩ := ih h
      use i
      exact ⟨hi.trans (lt_add_one m), hQ⟩

/-- The map sending `a` to the representative of the numeral of `a` embeds `V` onto an initial
segment of the model built from the completion.

- [Kay91, Exercise 13.12] -/
noncomputable def endExtension : V ⊆ₑ C.Model :=
  EndExtension.ofInitial C.numeralEmbedding fun a y hy ↦ by
    have h₁ : (Semiterm.fvar y.val <' 𝕹 a : Semiformula V ℒₒᵣ 0).val ∈ C := by
      have e : (Semiterm.fvar y.val <' 𝕹 a : Semiformula V ℒₒᵣ 0) =
          Semiformula.rel Language.LT.lt ![(Semiterm.fvar y.val : Semiterm V ℒₒᵣ 0), 𝕹 a] := by
        simp
      rw [e]
      exact (C.mem_rel_iff Language.LT.lt
        (s := fun i ↦ Semiterm.fvar (![y, C.numeral a] i).val)
        (u := ![(Semiterm.fvar y.val : Semiterm V ℒₒᵣ 0), 𝕹 a])
        (Fin.forall_fin_two.mpr
          ⟨C.mem_equal_refl _, C.mem_equal_symm (C.mem_equal_numeral a)⟩)).mp hy
    have h₂ : T.internalize V ⊢ (Semiterm.fvar y.val <' 𝕹 a : Semiformula V ℒₒᵣ 0) 🡒
        Semiformula.substItrDisj ![(Semiterm.fvar y.val : Semiterm V ℒₒᵣ 0)]
          (Semiterm.bvar 1 ≐ Semiterm.bvar 0) a := by
      have := Arithmetic.lt_iff_substItrDisj T (Semiterm.fvar y.val : Semiterm V ℒₒᵣ 0) a
      cl_prover [this]
    obtain ⟨i, -, hi⟩ := C.exists_lt_of_mem_substItrDisj y.val a (C.mem_of_tprovable_imp h₂ h₁)
    use i
    exact (Model.ext <| (Equal.iff_eq y.isRepresentative (C.numeral i).isRepresentative).mp <|
      C.mem_equal_trans hi (C.mem_equal_numeral i)).symm

@[simp, grind =]
lemma endExtension_apply (a : V) : C.endExtension a = C.numeral a := rfl

end endExtension

end model
end Completion

section existence

variable {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Presentation 𝚺 1]
  {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {c : V}

/-- The completion of `T` given by the Henkin set of a sequent `c` not derivable from `T`. -/
def Completion.ofHenkinSet (hc : IsFormulaSet L c) (hcons : ¬Derivable T c) : Completion T V where
  Mem := HenkinSet T c
  definable := by
    have := henkinSet_definable (V := V) T
    definability
  isFormula _ h := h.isFormula
  complete x hx := by
    by_cases h : HenkinSet T c x
    · exact Or.inl h
    · exact Or.inr ((HenkinSet.neg_iff hc hcons hx).mpr h)
  consistent s hs hd := by
    have h₁ : HenkinSet T c ^⊥ :=
      HenkinSet.of_derivable hc hcons (s := s) (by simp) hs
        (hd.wk (by simp [hd.isFormulaSet]) (by intro x hx; simp [hx]))
    have h₂ : HenkinSet T c (neg L ^⊥) :=
      HenkinSet.of_provable T hc (by simp)
        (by simpa using (Derivable.verum (by simp) (by simp)).toProvable)
    exact (HenkinSet.neg_iff hc hcons (by simp)).mp h₂ h₁
  exists_witness α hα h := HenkinSet.exists_substs1 hc hcons hα h

@[simp]
lemma Completion.mem_ofHenkinSet {hc : IsFormulaSet L c} {hcons : ¬Derivable T c} {x : V} :
    x ∈ Completion.ofHenkinSet hc hcons ↔ HenkinSet T c x := Iff.rfl

/-- A sequent not derivable from `T` extends to a `𝚺ᴬ₂`-definable completion of `T` in which
the negations of its formulas hold.

- [Kay91, Theorem 13.13] -/
theorem exists_completion (hc : IsFormulaSet L c) (hcons : ¬Derivable T c) :
    ∃ C : Completion T V, ∀ x ∈ c, neg L x ∈ C :=
  ⟨.ofHenkinSet hc hcons, fun _ hx ↦ HenkinSet.neg_of_mem hc hcons hx⟩

end existence

end FFL.FirstOrder.Arithmetic.Bootstrapping
