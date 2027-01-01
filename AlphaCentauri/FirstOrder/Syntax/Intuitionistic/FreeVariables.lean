module

public import Foundation.FirstOrder.Syntax.Classical.Rew
public import Foundation.FirstOrder.Syntax.Intuitionistic.Rew
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
/-!
# Free variables of intuitionistic formulas
-/

namespace FFL.FirstOrder

namespace Semiterm

variable {L : Language} {ξ : Type*} {n : ℕ}

@[simp, grind =]
lemma fvarList_bvar (x : Fin n) : (#x : Semiterm L ξ n).fvarList = [] := rfl

@[simp, grind =]
lemma fvarList_fvar (x : ξ) : (&x : Semiterm L ξ n).fvarList = [x] := rfl

@[grind =]
lemma coe_fvarList_func {k} (f : L.Func k) (v : Fin k → Semiterm L ξ n) :
    ((func f v).fvarList : Multiset ξ) = ∑ i, ((v i).fvarList : Multiset ξ) := by
  have : ∀ {k} (w : Fin k → List ξ),
      ((Matrix.toList w).flatten : Multiset ξ) = ∑ i, (w i : Multiset ξ) := by
    intro k w
    induction k with
    | zero => simp
    | succ k ih => simp [Fin.sum_univ_succ, ← Multiset.coe_add, ih, Function.comp_def]
  exact this _

@[simp, grind =]
lemma mem_fvarList_func {k} {f : L.Func k} {v : Fin k → Semiterm L ξ n} {x : ξ} :
    x ∈ (func f v).fvarList ↔ ∃ i, x ∈ (v i).fvarList := by
  rw [← Multiset.mem_coe, coe_fvarList_func]
  simp [Multiset.mem_sum]

end Semiterm

namespace Semiformulaᵢ

variable {L : Language} {ξ : Type*} {n : ℕ}

/-- The free variables of a formula, counted with their number of occurrences. -/
def freeVariables {n} : Semiformulaᵢ L ξ n → Multiset ξ
  | .rel _ v => ∑ i, ((v i).fvarList : Multiset ξ)
  |        ⊥ => 0
  |    φ ⋏ ψ => freeVariables φ + freeVariables ψ
  |    φ ⋎ ψ => freeVariables φ + freeVariables ψ
  |    φ 🡒 ψ => freeVariables φ + freeVariables ψ
  |     ∀¹ φ => freeVariables φ
  |     ∃¹ φ => freeVariables φ

@[grind =]
lemma freeVariables_rel {k} (R : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel R v).freeVariables = ∑ i, ((v i).fvarList : Multiset ξ) := rfl

@[simp, grind =]
lemma mem_freeVariables_rel {k} {R : L.Rel k} {v : Fin k → Semiterm L ξ n} {x : ξ} :
    x ∈ (rel R v).freeVariables ↔ ∃ i, x ∈ (v i).fvarList := by
  simp [freeVariables_rel, Multiset.mem_sum]

@[simp, grind =]
lemma freeVariables_falsum : (⊥ : Semiformulaᵢ L ξ n).freeVariables = 0 := rfl

@[simp, grind =]
lemma freeVariables_and (φ ψ : Semiformulaᵢ L ξ n) :
    (φ ⋏ ψ).freeVariables = φ.freeVariables + ψ.freeVariables := rfl

@[simp, grind =]
lemma freeVariables_or (φ ψ : Semiformulaᵢ L ξ n) :
    (φ ⋎ ψ).freeVariables = φ.freeVariables + ψ.freeVariables := rfl

@[simp, grind =]
lemma freeVariables_imp (φ ψ : Semiformulaᵢ L ξ n) :
    (φ 🡒 ψ).freeVariables = φ.freeVariables + ψ.freeVariables := rfl

@[simp, grind =]
lemma freeVariables_all (φ : Semiformulaᵢ L ξ (n + 1)) :
    (∀¹ φ).freeVariables = φ.freeVariables := rfl

@[simp, grind =]
lemma freeVariables_exs (φ : Semiformulaᵢ L ξ (n + 1)) :
    (∃¹ φ).freeVariables = φ.freeVariables := rfl

@[simp, grind =]
lemma freeVariables_neg (φ : Semiformulaᵢ L ξ n) : (∼φ).freeVariables = φ.freeVariables := by
  simp [neg_def]

@[simp, grind =]
lemma freeVariables_verum : (⊤ : Semiformulaᵢ L ξ n).freeVariables = 0 := by simp [verum_def]

private lemma fvarList_emb_term (t : Semiterm L Empty n) :
    (Rew.emb t : Semiterm L ξ n).fvarList = [] := by
  rw [← Multiset.coe_eq_zero]
  induction t with
  | bvar i => simp
  | fvar x => exact x.elim
  | func f v ih => simp [Rew.func, Semiterm.coe_fvarList_func, ih]

@[simp, grind =]
lemma freeVariables_emb (σ : Semisentenceᵢ L n) :
    (Rewriting.emb σ : Semiformulaᵢ L ξ n).freeVariables = 0 := by
  induction σ using rec' <;> simp [rew_rel, freeVariables_rel, fvarList_emb_term, *]

private lemma coe_fvarList_shift_term (t : Semiterm L ℕ n) :
    ((Rew.shift t).fvarList : Multiset ℕ) = (t.fvarList : Multiset ℕ).map (· + 1) := by
  induction t with
  | bvar i => simp
  | fvar x => simp
  | func f v ih =>
    simp only [Rew.func, Semiterm.coe_fvarList_func, Function.comp_apply, ih]
    exact (map_sum (Multiset.mapAddMonoidHom (· + 1))
      (fun i ↦ ((v i).fvarList : Multiset ℕ)) _).symm

@[simp, grind =]
lemma freeVariables_shift (φ : Semipropositionᵢ L n) :
    (Rewriting.shift φ).freeVariables = φ.freeVariables.map (· + 1) := by
  induction φ using rec' with
  | hRel R v =>
    simp only [rew_rel, freeVariables_rel, coe_fvarList_shift_term]
    exact (map_sum (Multiset.mapAddMonoidHom (· + 1))
      (fun i ↦ ((v i).fvarList : Multiset ℕ)) _).symm
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hAll φ ih => simpa [Rewriting.shift, Rewriting.app_all] using ih
  | hExs φ ih => simpa [Rewriting.shift, Rewriting.app_exs] using ih

section Rew

variable {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}

/-- Two rewritings agreeing on the bound variables and on the free variables of `φ` rewrite `φ`
to the same formula. -/
lemma rew_eq_of_funEqOn {ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformulaᵢ L ξ₁ n₁}
    (hb : ∀ x, ω₁ #x = ω₂ #x) (hf : ∀ x ∈ φ.freeVariables, ω₁ &x = ω₂ &x) : ω₁ ▹ φ = ω₂ ▹ φ := by
  classical
  induction φ using rec' generalizing n₂ with
  | hRel R v =>
    simp only [rew_rel]
    congr 1
    funext i
    exact Semiterm.rew_eq_of_funEqOn _ _ _ hb fun x hx ↦
      hf x <| mem_freeVariables_rel.mpr ⟨i, Semiterm.mem_fvarList_iff_fvar?.mpr hx⟩
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and,
      ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])]
  | hOr φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or,
      ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])]
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply,
      ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])]
  | hAll φ ih =>
    simp only [Rewriting.app_all]
    exact congrArg _ <| ih (Fin.cases (by simp) fun i ↦ by simp [hb]) fun x hx ↦ by
      simp [hf x (by simpa using hx)]
  | hExs φ ih =>
    simp only [Rewriting.app_exs]
    exact congrArg _ <| ih (Fin.cases (by simp) fun i ↦ by simp [hb]) fun x hx ↦ by
      simp [hf x (by simpa using hx)]

private lemma mem_of_mem_fvarList_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {s : Set ξ₂}
    (t : Semiterm L ξ₁ n₁) (hb : ∀ i, ∀ y ∈ (ω #i).fvarList, y ∈ s)
    (hf : ∀ x ∈ t.fvarList, ∀ y ∈ (ω &x).fvarList, y ∈ s) : ∀ y ∈ (ω t).fvarList, y ∈ s := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x (by simp)
  | func f v ih =>
    intro y hy
    rw [Rew.func, Semiterm.mem_fvarList_func] at hy
    obtain ⟨i, hy⟩ := hy
    exact ih i (fun x hx ↦ hf x <| Semiterm.mem_fvarList_func.mpr ⟨i, hx⟩) y hy

private lemma mem_of_mem_fvarList_bShift (t : Semiterm L ξ₂ n) :
    ∀ y ∈ (Rew.bShift t).fvarList, y ∈ t.fvarList := by
  induction t with
  | bvar i => simp
  | fvar x => simp
  | func f v ih =>
    intro y hy
    rw [Rew.func, Semiterm.mem_fvarList_func] at hy
    obtain ⟨i, hy⟩ := hy
    exact Semiterm.mem_fvarList_func.mpr ⟨i, ih i y hy⟩

/-- The free variables of a rewritten formula lie in any set containing those of the terms
substituted for the bound variables and for the free variables of the formula. -/
lemma mem_of_mem_freeVariables_rew {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformulaᵢ L ξ₁ n₁}
    {s : Set ξ₂} (hb : ∀ i, ∀ y ∈ (ω #i).fvarList, y ∈ s)
    (hf : ∀ x ∈ φ.freeVariables, ∀ y ∈ (ω &x).fvarList, y ∈ s) :
    ∀ y ∈ (ω ▹ φ).freeVariables, y ∈ s := by
  induction φ using rec' generalizing n₂ with
  | hRel R v =>
    intro y hy
    rw [rew_rel, mem_freeVariables_rel] at hy
    obtain ⟨i, hy⟩ := hy
    exact mem_of_mem_fvarList_rew _ hb
      (fun x hx ↦ hf x <| mem_freeVariables_rel.mpr ⟨i, hx⟩) y hy
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_and, freeVariables_and, Multiset.mem_add, or_imp,
      forall_and]
    exact ⟨ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])⟩
  | hOr φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or, freeVariables_or, Multiset.mem_add, or_imp,
      forall_and]
    exact ⟨ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])⟩
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply, freeVariables_imp, Multiset.mem_add, or_imp,
      forall_and]
    exact ⟨ihφ hb fun x hx ↦ hf x (by simp [hx]), ihψ hb fun x hx ↦ hf x (by simp [hx])⟩
  | hAll φ ih =>
    simp only [Rewriting.app_all, freeVariables_all]
    exact ih (Fin.cases (by simp) fun i y hy ↦ by
        rw [Rew.q_bvar_succ] at hy
        exact hb i y (mem_of_mem_fvarList_bShift _ y hy)) fun x hx y hy ↦ by
      rw [Rew.q_fvar] at hy
      exact hf x (by simpa using hx) y (mem_of_mem_fvarList_bShift _ y hy)
  | hExs φ ih =>
    simp only [Rewriting.app_exs, freeVariables_exs]
    exact ih (Fin.cases (by simp) fun i y hy ↦ by
        rw [Rew.q_bvar_succ] at hy
        exact hb i y (mem_of_mem_fvarList_bShift _ y hy)) fun x hx y hy ↦ by
      rw [Rew.q_fvar] at hy
      exact hf x (by simpa using hx) y (mem_of_mem_fvarList_bShift _ y hy)

@[grind .]
lemma freeVariables_rew_subset (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L ξ₁ n₁) :
    (ω ▹ φ).freeVariables ⊆ (∑ i, ((ω #i).fvarList : Multiset ξ₂)) +
      φ.freeVariables.bind fun x ↦ ((ω &x).fvarList : Multiset ξ₂) := fun y hy ↦
  mem_of_mem_freeVariables_rew (s := {y | y ∈ (∑ i, ((ω #i).fvarList : Multiset ξ₂)) +
      φ.freeVariables.bind fun x ↦ ((ω &x).fvarList : Multiset ξ₂)})
    (fun i _ hz ↦ Multiset.mem_add.mpr <| .inl <|
      Multiset.mem_sum.mpr ⟨i, Finset.mem_univ i, hz⟩)
    (fun x hx _ hz ↦ Multiset.mem_add.mpr <| .inr <| Multiset.mem_bind.mpr ⟨x, hx, hz⟩) y hy

end Rew

@[grind .]
lemma freeVariables_subst₁ (φ : Semiformulaᵢ L ξ 1) (t : Semiterm L ξ n) :
    (φ/[t]).freeVariables ⊆ φ.freeVariables + (t.fvarList : Multiset ξ) := fun y hy ↦
  mem_of_mem_freeVariables_rew (s := {y | y ∈ φ.freeVariables + (t.fvarList : Multiset ξ)})
    (fun i _ hz ↦ Multiset.mem_add.mpr <| .inr <| by simpa using hz)
    (fun x hx z hz ↦ Multiset.mem_add.mpr <| .inl <| by
      obtain rfl : z = x := by simpa using hz
      exact hx) y hy

@[simp]
lemma freeVariables_allClosure (φ : Semiformulaᵢ L ξ n) :
    (∀¹* φ).freeVariables = φ.freeVariables := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (∀¹ φ)

@[simp]
lemma shift_eq_self_iff {φ : Semipropositionᵢ L n} :
    Rewriting.shift φ = φ ↔ φ.freeVariables = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun ψ : Semipropositionᵢ L n ↦ ψ.freeVariables.sum) h
    simpa [Multiset.sum_map_add] using h₁
  · intro h
    conv_rhs => rw [← ReflectiveRewriting.id_app φ]
    exact rew_eq_of_funEqOn (by simp) (by simp [h])

lemma exists_emb_eq_of_freeVariables_eq_zero {φ : Semipropositionᵢ L n}
    (h : φ.freeVariables = 0) : ∃ σ : Semisentenceᵢ L n, Rewriting.emb σ = φ := by
  induction φ using rec' with
  | hRel R v =>
    have h₁ : ∀ i, (v i).freeVariables = ∅ := by
      intro i
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have : x ∈ (rel R v).freeVariables :=
        mem_freeVariables_rel.mpr ⟨i, Semiterm.mem_fvarList_iff_fvar?.mpr hx⟩
      simp [h] at this
    exact ⟨rel R fun i ↦ (v i).toEmpty (h₁ i), by simp [rew_rel]⟩
  | hFalsum => exact ⟨⊥, by simp⟩
  | hAnd φ ψ ihφ ihψ =>
    obtain ⟨hφ, hψ⟩ : φ.freeVariables = 0 ∧ ψ.freeVariables = 0 := by
      simpa [← Multiset.card_eq_zero] using h
    obtain ⟨σ, rfl⟩ := ihφ hφ
    obtain ⟨π, rfl⟩ := ihψ hψ
    exact ⟨σ ⋏ π, by simp⟩
  | hOr φ ψ ihφ ihψ =>
    obtain ⟨hφ, hψ⟩ : φ.freeVariables = 0 ∧ ψ.freeVariables = 0 := by
      simpa [← Multiset.card_eq_zero] using h
    obtain ⟨σ, rfl⟩ := ihφ hφ
    obtain ⟨π, rfl⟩ := ihψ hψ
    exact ⟨σ ⋎ π, by simp⟩
  | hImp φ ψ ihφ ihψ =>
    obtain ⟨hφ, hψ⟩ : φ.freeVariables = 0 ∧ ψ.freeVariables = 0 := by
      simpa [← Multiset.card_eq_zero] using h
    obtain ⟨σ, rfl⟩ := ihφ hφ
    obtain ⟨π, rfl⟩ := ihψ hψ
    exact ⟨σ 🡒 π, by simp⟩
  | hAll φ ih =>
    obtain ⟨σ, rfl⟩ := ih (by simpa using h)
    exact ⟨∀¹ σ, by simp [Rewriting.app_all]⟩
  | hExs φ ih =>
    obtain ⟨σ, rfl⟩ := ih (by simpa using h)
    exact ⟨∃¹ σ, by simp [Rewriting.app_exs]⟩

/-- A strict upper bound of the free variables of a formula. -/
def fvSup (φ : Semipropositionᵢ L n) : ℕ := (φ.freeVariables.map Nat.succ).sup

@[grind →]
lemma lt_fvSup_of_mem {φ : Semipropositionᵢ L n} {x : ℕ} (h : x ∈ φ.freeVariables) :
    x < φ.fvSup :=
  Multiset.le_sup <| Multiset.mem_map_of_mem Nat.succ h

lemma allClosure_eq_allItr : ∀ {k} (φ : Semiformulaᵢ L ξ (0 + k)), ∀¹* φ = ∀¹^[k] φ
  | 0, _ => rfl
  | _ + 1, φ => allClosure_eq_allItr (∀¹ φ)

/-- The universal closure of a proposition, binding the free variables below `φ.fvSup` and one
further, possibly vacuous, variable. -/
def univCl (φ : Propositionᵢ L) : Sentenceᵢ L :=
  ∀¹* (Rew.bind ![] (fun x ↦ #(if h : x < φ.fvSup + 1 then ⟨x, h⟩ else 0)) ▹ φ :
    Semisentenceᵢ L (φ.fvSup + 1))

@[grind =]
lemma emb_univCl (φ : Propositionᵢ L) :
    (Rewriting.emb φ.univCl : Propositionᵢ L) = ∀¹* (Rew.fixitr 0 (φ.fvSup + 1) ▹ φ) := by
  have : ∀ k (ω : SyntacticRew L 0 k), k = φ.fvSup + 1 →
      (∀ x (h : x < k), x ∈ φ.freeVariables → ω &x = #⟨x, h⟩) →
      (Rewriting.emb φ.univCl : Propositionᵢ L) = ∀¹* (ω ▹ φ) := by
    rintro _ ω rfl hω
    rw [univCl, Rewriting.emb_allClosure, ← TransitiveRewriting.comp_app]
    apply congrArg
    apply rew_eq_of_funEqOn (fun x ↦ x.elim0)
    intro x hx
    have h : x < φ.fvSup + 1 := Nat.lt_succ_of_lt (lt_fvSup_of_mem hx)
    simp [Rew.comp_app, h, hω x h hx]
  apply this _ _ (Nat.zero_add _)
  intro x h hx
  have h' : x < φ.fvSup + 1 := Nat.lt_succ_of_lt (lt_fvSup_of_mem hx)
  rw [Rew.fixitr_fvar, dite_eq_left h']
  exact congrArg _ <| Fin.ext <| by simp

@[grind =]
lemma subst_fixitr_fvar (φ : Propositionᵢ L) {m : ℕ} (hm : φ.fvSup ≤ m) :
    (Rew.fixitr 0 m ▹ φ) ⇜ (fun i ↦ &(i : ℕ)) = φ := by
  change Rew.subst _ ▹ _ = φ
  rw [← TransitiveRewriting.comp_app]
  conv_rhs => rw [← ReflectiveRewriting.id_app φ]
  apply rew_eq_of_funEqOn (fun x ↦ x.elim0)
  intro x hx
  have h : x < m := (lt_fvSup_of_mem hx).trans_le hm
  simp [Rew.comp_app, Rew.fixitr_fvar, h]

/-- Freeing the last variable of the instance at `&0`, …, `&(k - 1)` of the other variables gives
the instance at `&0`, …, `&k`. -/
@[grind =]
lemma free_q_subst_fvar_emb {k : ℕ} (φ : Semisentenceᵢ L (k + 1)) :
    Rewriting.free ((Rew.subst fun i : Fin k ↦ (&(i : ℕ) : SyntacticTerm L)).q ▹
        (Rewriting.emb φ : Semipropositionᵢ L (k + 1))) =
      (Rewriting.emb φ : Semipropositionᵢ L (k + 1)) ⇜ fun i : Fin (k + 1) ↦ &(i : ℕ) := by
  have e : (Rew.free.comp (Rew.subst fun i : Fin k ↦ (&(i : ℕ) : SyntacticTerm L)).q).comp
      Rew.emb = (Rew.subst fun i : Fin (k + 1) ↦ &(i : ℕ)).comp
        (Rew.emb : Rew L Empty (k + 1) ℕ (k + 1)) := by
    ext x
    · cases x using Fin.cases
      · simp [Rew.comp_app]
      · simp [Rew.comp_app]
    · exact x.elim
  have e' := congrArg (fun ω : Rew L Empty (k + 1) ℕ 0 ↦ ω ▹ φ) e
  simp only [TransitiveRewriting.comp_app] at e'
  exact e'

end Semiformulaᵢ

namespace Rew

variable {L : Language}

/-- The substitution of free variables sending `c` to `0` and every other `x` to `x + 1`. -/
def freshen (c : ℕ) : ℕ → SyntacticTerm L := fun x ↦ if x = c then &0 else &(x + 1)

@[simp, grind =]
lemma freshen_self (c : ℕ) : freshen (L := L) c c = &0 := by simp [freshen]

@[grind =]
lemma freshen_of_ne {c x : ℕ} (h : x ≠ c) : freshen (L := L) c x = &(x + 1) := by simp [freshen, h]

end Rew

namespace Semiformulaᵢ

variable {L : Language}

@[grind =]
lemma rewrite_freshen_eq_shift {c : ℕ} {φ : Propositionᵢ L} (h : c ∉ φ.freeVariables) :
    Rew.rewrite (Rew.freshen c) ▹ φ = Rewriting.shift φ :=
  rew_eq_of_funEqOn (fun x ↦ by simp) fun x hx ↦ by
    simp [Rew.freshen_of_ne (ne_of_mem_of_not_mem hx h)]

@[grind =]
lemma rewrite_freshen_subst {c : ℕ} {φ : Semipropositionᵢ L 1} (h : c ∉ φ.freeVariables) :
    Rew.rewrite (Rew.freshen c) ▹ (φ/[&c]) = Rewriting.free φ := by
  rw [← TransitiveRewriting.comp_app]
  apply rew_eq_of_funEqOn
  · intro x
    obtain rfl : x = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [Rew.free_bvar_last]
    simp [Rew.comp_app]
  · intro x hx
    simp [Rew.comp_app, Rew.freshen_of_ne (ne_of_mem_of_not_mem hx h)]

end Semiformulaᵢ

end FFL.FirstOrder
