module

public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Translation
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Elementary arithmetic in `𝗣𝗥𝗔`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Language Semiterm Semiformula

namespace PrimitiveRecursiveArithmetic

variable {V : Type*} [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
  [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

local notation:max "𝒻[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) e

@[simp]
lemma func_proj {k} (i : Fin k) (v : Fin k → V) : 𝒻[PrimrecCode.proj i] v = v i := by
  revert v
  simpa [models_iff, Function.comp_def] using
    Theory.models V 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inl (.inl ⟨k, i, rfl⟩))))))

lemma func_comp {m k} (g : PrimrecCode m) (h : Fin m → PrimrecCode k) (v : Fin k → V) :
    𝒻[PrimrecCode.comp g h] v = 𝒻[g] fun j ↦ 𝒻[h j] v := by
  revert v
  simpa [models_iff, Function.comp_def] using
    Theory.models V 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inl (.inr ⟨m, k, g, h, rfl⟩))))))

@[simp]
lemma func_comp₀ {k} (g : PrimrecCode 0) (v : Fin k → V) :
    𝒻[PrimrecCode.comp g ![]] v = 𝒻[g] ![] := by
  simp [func_comp, Matrix.empty_eq]

@[simp]
lemma func_comp₁ {k} (g : PrimrecCode 1) (h₀ : PrimrecCode k) (v : Fin k → V) :
    𝒻[PrimrecCode.comp g ![h₀]] v = 𝒻[g] ![𝒻[h₀] v] := by
  simp [func_comp, Matrix.vec_single_eq_const]

@[simp]
lemma func_comp₂ {k} (g : PrimrecCode 2) (h₀ h₁ : PrimrecCode k) (v : Fin k → V) :
    𝒻[PrimrecCode.comp g ![h₀, h₁]] v = 𝒻[g] ![𝒻[h₀] v, 𝒻[h₁] v] := by
  simp [func_comp, Matrix.fun_eq_vec_two (fun j ↦ 𝒻[![h₀, h₁] j] v)]

@[simp]
lemma func_comp₃ {k} (g : PrimrecCode 3) (h₀ h₁ h₂ : PrimrecCode k) (v : Fin k → V) :
    𝒻[PrimrecCode.comp g ![h₀, h₁, h₂]] v = 𝒻[g] ![𝒻[h₀] v, 𝒻[h₁] v, 𝒻[h₂] v] := by
  simp [func_comp, Matrix.fun_eq_vec_three (fun j ↦ 𝒻[![h₀, h₁, h₂] j] v)]

@[simp]
lemma func_prec_zero {k} (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (v : Fin k → V) :
    𝒻[PrimrecCode.prec g h] (𝒻[PrimrecCode.zero] ![] :> v) = 𝒻[g] v := by
  have H := Theory.models V 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inr ⟨k, g, h, rfl⟩)))))
  simp [models_iff, Function.comp_def, Matrix.comp_vecCons'] at H
  simpa [Matrix.empty_eq] using H v

@[simp]
lemma func_prec_succ {k} (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (x : V) (v : Fin k → V) :
    𝒻[PrimrecCode.prec g h] (𝒻[PrimrecCode.succ] ![x] :> v) =
      𝒻[h] (x :> 𝒻[PrimrecCode.prec g h] (x :> v) :> v) := by
  have H := Theory.models V 𝗣𝗥𝗔 (.inl (.inl (.inr (.inr ⟨k, g, h, rfl⟩))))
  simp [models_iff, Function.comp_def, Matrix.comp_vecCons'] at H
  simpa [Matrix.vec_single_eq_const] using H (x :> v)

lemma succ_ne_zero (x : V) : 𝒻[PrimrecCode.succ] ![x] ≠ 𝒻[PrimrecCode.zero] ![] := by
  revert x
  simpa [models_iff] using Theory.models V 𝗣𝗥𝗔 (.inl (.inr (.inl rfl)))

section definable

variable {V : Type*} [Tarski.Structure ℒₚᵣ V]

/-- `f` is the value of an `ℒₚᵣ`-term with parameters. -/
def TermDefinable (f : V → V) : Prop := ∃ t : Semiterm ℒₚᵣ V 1, ∀ x, f x = t.val ![x] id

/-- `P` is defined by an open `ℒₚᵣ`-formula with parameters. -/
def OpenDefinable (P : V → Prop) : Prop :=
  ∃ φ : Semiformula ℒₚᵣ V 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id

namespace TermDefinable

lemma var : TermDefinable fun x : V ↦ x := by
  use #0
  simp

lemma const (c : V) : TermDefinable fun _ : V ↦ c := by
  use &c
  simp

lemma func {k} (e : PrimrecCode k) {f : Fin k → V → V} (hf : ∀ i, TermDefinable (f i)) :
    TermDefinable fun x ↦ 𝒻[e] fun i ↦ f i x := by
  choose t ht using hf
  use .func e t
  simp [Function.comp_def, ← ht]

lemma func₁ (e : PrimrecCode 1) {f : V → V} (hf : TermDefinable f) :
    TermDefinable fun x ↦ 𝒻[e] ![f x] := by
  simpa [Matrix.vec_single_eq_const] using func e (f := ![f]) (by simpa)

lemma func₂ (e : PrimrecCode 2) {f g : V → V} (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ 𝒻[e] ![f x, g x] := by
  convert func e (f := ![f, g]) (by simp [Fin.forall_fin_two, hf, hg]) using 2 with x
  exact congrArg _ (funext fun i ↦ by cases i using Fin.cases <;> simp)

lemma funcCons {k} (e : PrimrecCode (k + 1)) {f : V → V} (hf : TermDefinable f) (v : Fin k → V) :
    TermDefinable fun x ↦ 𝒻[e] (f x :> v) := by
  convert func e (f := fun i x ↦ (f x :> v) i) (fun i ↦ ?_) using 3 with x i
  cases i using Fin.cases
  · simpa
  · simpa using const _

end TermDefinable

namespace OpenDefinable

lemma eq [Tarski.Structure.Eq ℒₚᵣ V] {f g : V → V} (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x = g x := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  use “!!t = !!u”
  and_intros
  · simp
  · simp [ht, hu]

lemma not {P : V → Prop} (hP : OpenDefinable P) : OpenDefinable fun x ↦ ¬P x := by
  obtain ⟨φ, hφ, h⟩ := hP
  use ∼φ
  and_intros
  · simpa
  · simp [h]

lemma and {P Q : V → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x ∧ Q x := by
  obtain ⟨φ, hφ, h⟩ := hP
  obtain ⟨ψ, hψ, h'⟩ := hQ
  use φ ⋏ ψ
  and_intros
  · simp [hφ, hψ]
  · simp [h, h']

lemma or {P Q : V → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x ∨ Q x := by
  obtain ⟨φ, hφ, h⟩ := hP
  obtain ⟨ψ, hψ, h'⟩ := hQ
  use φ ⋎ ψ
  and_intros
  · simp [hφ, hψ]
  · simp [h, h']

lemma imp {P Q : V → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x → Q x := by
  simpa [imp_iff_not_or] using hP.not.or hQ

end OpenDefinable

end definable

omit [Tarski.Structure.Eq ℒₚᵣ V] in
/-- Induction in a model of `𝗣𝗥𝗔` for an open formula whose free variables have any type. -/
lemma succ_induction {ξ} {φ : Semiformula ℒₚᵣ ξ 1} (hφ : φ.Open) (ε : ξ → V)
    (zero : φ.Eval ![𝒻[PrimrecCode.zero] ![]] ε)
    (succ : ∀ x, φ.Eval ![x] ε → φ.Eval ![𝒻[PrimrecCode.succ] ![x]] ε) (x : V) :
    φ.Eval ![x] ε := by
  classical
  let l := φ.fvarList
  let ε' : ℕ → V := fun i ↦ if h : i < l.length then ε l[i] else Classical.arbitrary V
  have hε (e : Fin 1 → V) : (Rew.rewriteMap l.idxOf ▹ φ).Eval e ε' ↔ φ.Eval e ε := by
    rw [eval_rewriteMap]
    apply eval_iff_of_funEqOn
    intro y hy
    have hy : y ∈ l := mem_fvarList_iff_fvar?.mpr hy
    simp [ε', List.idxOf_lt_length_iff.mpr hy]
  have H := Theory.models V 𝗣𝗥𝗔 (.inr ⟨Rew.rewriteMap l.idxOf ▹ φ, by simpa using hφ, rfl⟩)
  simp only [models_iff, primrecSuccInd, Semiformula.eval_univCl] at H
  suffices φ.Eval ![𝒻[PrimrecCode.zero] ![]] ε →
      (∀ x, φ.Eval ![x] ε → φ.Eval ![𝒻[PrimrecCode.succ] ![x]] ε) → ∀ x, φ.Eval ![x] ε from
    this zero succ x
  simpa [hε] using H ε'

omit [Tarski.Structure.Eq ℒₚᵣ V] in
lemma OpenDefinable.succ_induction {P : V → Prop} (hP : OpenDefinable P)
    (zero : P (𝒻[PrimrecCode.zero] ![])) (succ : ∀ x, P x → P (𝒻[PrimrecCode.succ] ![x])) (x : V) :
    P x := by
  obtain ⟨φ, hφ, h⟩ := hP
  simp only [h] at zero succ ⊢
  exact PrimitiveRecursiveArithmetic.succ_induction hφ id zero succ x

end PrimitiveRecursiveArithmetic

namespace PrimrecORing

open PrimitiveRecursiveArithmetic

variable {V : Type*} [Tarski.Structure ℒₚᵣ V]

local notation:max "𝒻[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) (M := PrimrecORing V) e

local notation:65 a:65 " ∸ " b:66 => 𝒻[PrimrecCode.tsub] ![a, b]

section basic

variable {k : ℕ} (a b : PrimrecORing V)

@[simp]
lemma func_zero : 𝒻[PrimrecCode.zero] ![] = 0 := rfl

lemma func_add : 𝒻[PrimrecCode.add] ![a, b] = a + b := rfl

lemma func_mul : 𝒻[PrimrecCode.mul] ![a, b] = a * b := rfl

lemma lt_def : a < b ↔ 𝒻[PrimrecCode.tsub] ![𝒻[PrimrecCode.succ] ![a], b] = 0 := Iff.rfl

end basic

section definable

variable {f g : PrimrecORing V → PrimrecORing V}

lemma termDefinable_add (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ f x + g x := TermDefinable.func₂ PrimrecCode.add hf hg

lemma termDefinable_mul (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ f x * g x := TermDefinable.func₂ PrimrecCode.mul hf hg

variable [Tarski.Structure.Eq ℒₚᵣ V]

lemma openDefinable_lt (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x < g x :=
  OpenDefinable.eq (.func₂ _ (.func₁ _ hf) hg) (.const _)

lemma openDefinable_le (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x ≤ g x :=
  (OpenDefinable.eq hf hg).or (openDefinable_lt hf hg)

end definable

variable [Nonempty V] [Tarski.Structure.Eq ℒₚᵣ V] [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

section basic

variable {k : ℕ} (a b : PrimrecORing V)

@[simp]
lemma func_prec_zero' (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (v : Fin k → PrimrecORing V) :
    𝒻[PrimrecCode.prec g h] (0 :> v) = 𝒻[g] v :=
  func_prec_zero g h v

@[simp]
lemma add_zero' : a + 0 = a := by
  simp [← func_add, PrimrecCode.add]

lemma add_succ : a + 𝒻[PrimrecCode.succ] ![b] = 𝒻[PrimrecCode.succ] ![a + b] := by
  simp [← func_add, PrimrecCode.add]

@[simp]
lemma succ_eq_add_one : 𝒻[PrimrecCode.succ] ![a] = a + 1 := by
  have := add_succ a 0
  rw [add_zero'] at this
  exact this.symm

@[simp]
lemma func_prec_add_one (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (x : PrimrecORing V)
    (v : Fin k → PrimrecORing V) :
    𝒻[PrimrecCode.prec g h] ((x + 1) :> v) = 𝒻[h] (x :> 𝒻[PrimrecCode.prec g h] (x :> v) :> v) := by
  simpa using func_prec_succ g h x v

lemma add_add_one : a + (b + 1) = a + b + 1 := by
  simpa using add_succ a b

@[simp]
lemma mul_zero' : a * 0 = 0 := by
  simp [← func_mul, PrimrecCode.mul]

lemma mul_add_one : a * (b + 1) = a * b + a := by
  simp [← func_mul, PrimrecCode.mul]
  rfl

@[simp]
lemma pred_zero : 𝒻[PrimrecCode.pred] ![0] = 0 := by
  simp [PrimrecCode.pred]

@[simp]
lemma pred_add_one : 𝒻[PrimrecCode.pred] ![a + 1] = a := by
  simp [PrimrecCode.pred]

@[simp]
lemma tsub_zero : a ∸ 0 = a := by
  simp [PrimrecCode.tsub]

lemma tsub_add_one : a ∸ (b + 1) = 𝒻[PrimrecCode.pred] ![a ∸ b] := by
  simp [PrimrecCode.tsub]

end basic

/-- Proves `OpenDefinable P` and `TermDefinable f` for explicitly written `P` and `f`. -/
local macro "open_definability" : tactic =>
  `(tactic| apply_rules [OpenDefinable.eq, OpenDefinable.not, OpenDefinable.and,
    OpenDefinable.or, OpenDefinable.imp, openDefinable_lt, openDefinable_le, TermDefinable.var,
    TermDefinable.const, termDefinable_add, termDefinable_mul, TermDefinable.func₁,
    TermDefinable.func₂, TermDefinable.funcCons])

lemma induction {P : PrimrecORing V → Prop} (hP : OpenDefinable P) (zero : P 0)
    (succ : ∀ x, P x → P (x + 1)) (x : PrimrecORing V) : P x :=
  hP.succ_induction zero (by simpa using succ) x

section bootstrap

variable (a b c : PrimrecORing V)

lemma zero_add' : 0 + a = a := by
  induction a using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [add_add_one, ih]

lemma add_one_add : (a + 1) + b = (a + b) + 1 := by
  induction b using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [add_add_one, ih, add_add_one]

lemma add_comm' : a + b = b + a := by
  induction b using induction with
  | hP => open_definability
  | zero => simp [zero_add']
  | succ x ih => rw [add_add_one, ih, add_one_add]

lemma add_assoc' : a + b + c = a + (b + c) := by
  induction c using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [add_add_one, ih, add_add_one, add_add_one]

local instance : AddCommMonoid (PrimrecORing V) where
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  nsmul := nsmulRec

lemma zero_mul' : 0 * a = 0 := by
  induction a using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => simp [mul_add_one, ih]

lemma add_one_mul : (a + 1) * b = a * b + b := by
  induction b using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih =>
    simp only [mul_add_one, ih]
    simp only [add_assoc, add_comm, add_left_comm]

lemma mul_comm' : a * b = b * a := by
  induction b using induction with
  | hP => open_definability
  | zero => simp [zero_mul']
  | succ x ih => rw [mul_add_one, ih, add_one_mul]

lemma mul_add' : a * (b + c) = a * b + a * c := by
  induction c using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [← add_assoc, mul_add_one, ih, mul_add_one, add_assoc]

lemma mul_assoc' : a * b * c = a * (b * c) := by
  induction c using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [mul_add_one, ih, mul_add_one, mul_add']

lemma mul_one' : a * 1 = a := by
  simpa [zero_add'] using mul_add_one a 0

local instance : CommSemiring (PrimrecORing V) where
  mul_assoc := mul_assoc'
  one_mul a := by rw [mul_comm', mul_one']
  mul_one := mul_one'
  mul_comm := mul_comm'
  left_distrib := mul_add'
  right_distrib a b c := by rw [mul_comm', mul_add', mul_comm' a, mul_comm' b]
  zero_mul := zero_mul'
  mul_zero := mul_zero'

lemma add_one_ne_zero : a + 1 ≠ 0 := by
  simpa using succ_ne_zero a

lemma eq_zero_or_eq_pred_add_one : a = 0 ∨ a = 𝒻[PrimrecCode.pred] ![a] + 1 := by
  induction a using induction with
  | hP => open_definability
  | zero => simp
  | succ x _ => simp

lemma tsub_one : a ∸ 1 = 𝒻[PrimrecCode.pred] ![a] := by
  simpa using tsub_add_one a 0

lemma add_one_tsub_add_one : (a + 1) ∸ (b + 1) = a ∸ b := by
  induction b using induction with
  | hP => open_definability
  | zero => simp [tsub_one]
  | succ x ih => rw [tsub_add_one, ih, ← tsub_add_one]

lemma add_tsub_cancel_left' : (a + b) ∸ a = b := by
  induction a using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih => rw [add_one_add, add_one_tsub_add_one, ih]

lemma tsub_add_eq_zero : a ∸ (a + b) = 0 := by
  induction b using induction with
  | hP => open_definability
  | zero => simpa using add_tsub_cancel_left' a 0
  | succ x ih => rw [add_add_one, tsub_add_one, ih, pred_zero]

lemma eq_add_tsub_or_eq_add_tsub : b = a + (b ∸ a) ∨ a = b + (a ∸ b) := by
  induction b using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih =>
    rcases ih with h | h
    · left
      have e : (x + 1) ∸ a = (x ∸ a) + 1 := by
        calc (x + 1) ∸ a = (a + ((x ∸ a) + 1)) ∸ a := by rw [← add_assoc, ← h]
          _ = (x ∸ a) + 1 := add_tsub_cancel_left' _ _
      rw [e, ← add_assoc, ← h]
    · rcases eq_zero_or_eq_pred_add_one (a ∸ x) with h0 | h1
      · have ha : a = x := by simpa [h0] using h
        subst ha
        left
        rw [add_tsub_cancel_left']
      · have ha : a = (x + 1) + 𝒻[PrimrecCode.pred] ![a ∸ x] := by
          calc a = x + (a ∸ x) := h
            _ = x + (𝒻[PrimrecCode.pred] ![a ∸ x] + 1) := congrArg (x + ·) h1
            _ = (x + 1) + 𝒻[PrimrecCode.pred] ![a ∸ x] := by ring
        right
        generalize 𝒻[PrimrecCode.pred] ![a ∸ x] = d at ha
        subst ha
        rw [add_tsub_cancel_left']

lemma lt_iff_exists_eq_add_add_one {x y : PrimrecORing V} : x < y ↔ ∃ d, y = x + (d + 1) := by
  rw [lt_def, succ_eq_add_one]
  constructor
  · intro h
    rcases eq_add_tsub_or_eq_add_tsub (x + 1) y with h' | h'
    · use y ∸ (x + 1)
      nth_rewrite 1 [h']
      ring
    · use 0
      simpa [h] using h'.symm
  · rintro ⟨d, rfl⟩
    rw [show x + (d + 1) = x + 1 + d by ring, tsub_add_eq_zero]

instance models_PeanoMinus : (PrimrecORing V)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := ⟨by
  intro σ h
  rcases h
  case equal σ h =>
    have : (PrimrecORing V)↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp this σ h
  case addZero => simp [models_iff]
  case addAssoc => simpa [models_iff] using add_assoc'
  case addComm => simpa [models_iff] using add_comm'
  case mulZero => simp [models_iff]
  case mulOne => simp [models_iff]
  case mulAssoc => simpa [models_iff] using mul_assoc'
  case mulComm => simpa [models_iff] using mul_comm'
  case distr => simpa [models_iff] using mul_add'
  case addEqOfLt =>
    suffices ∀ x y : PrimrecORing V, x < y → ∃ z, z < y + 1 ∧ x + z = y by
      simpa [models_iff, Semiformula.eval_bexsLTSucc]
    intro x y h
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    use d + 1
    exact ⟨lt_iff_exists_eq_add_add_one.mpr ⟨x, by ring⟩, rfl⟩
  case zeroLe =>
    suffices ∀ x : PrimrecORing V, 0 = x ∨ 0 < x by
      simpa [models_iff, Tarski.Structure.le_iff_of_eq_of_lt]
    intro x
    rcases eq_zero_or_eq_pred_add_one x with h | h
    · exact .inl h.symm
    · exact .inr (lt_iff_exists_eq_add_add_one.mpr ⟨_, by rw [h, zero_add]⟩)
  case zeroLtOne =>
    suffices (0 : PrimrecORing V) < 1 by simpa [models_iff]
    exact lt_iff_exists_eq_add_add_one.mpr ⟨0, by simp⟩
  case oneLeOfZeroLt =>
    suffices ∀ x : PrimrecORing V, 0 < x → 1 = x ∨ 1 < x by
      simpa [models_iff, Tarski.Structure.le_iff_of_eq_of_lt]
    intro x h
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    rcases eq_zero_or_eq_pred_add_one d with hd | hd
    · exact .inl (by simp [hd])
    · rw [hd]
      exact .inr (lt_iff_exists_eq_add_add_one.mpr ⟨_, by ring⟩)
  case addLtAdd =>
    suffices ∀ x y z : PrimrecORing V, x < y → x + z < y + z by simpa [models_iff]
    intro x y z h
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    exact lt_iff_exists_eq_add_add_one.mpr ⟨d, by ring⟩
  case mulLtMul =>
    suffices ∀ x y z : PrimrecORing V, x < y → 0 < z → x * z < y * z by simpa [models_iff]
    intro x y z h hz
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    obtain ⟨e, rfl⟩ := lt_iff_exists_eq_add_add_one.mp hz
    exact lt_iff_exists_eq_add_add_one.mpr ⟨(d + 1) * e + d, by ring⟩
  case ltIrrefl =>
    suffices ∀ x : PrimrecORing V, ¬x < x by simpa [models_iff]
    intro x h
    obtain ⟨d, hd⟩ := lt_iff_exists_eq_add_add_one.mp h
    have := congrArg (· ∸ x) hd
    simp only [add_tsub_cancel_left'] at this
    exact add_one_ne_zero d (this.symm.trans (by simpa using add_tsub_cancel_left' x 0))
  case ltTrans =>
    suffices ∀ x y z : PrimrecORing V, x < y → y < z → x < z by simpa [models_iff]
    intro x y z h h'
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    obtain ⟨e, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h'
    exact lt_iff_exists_eq_add_add_one.mpr ⟨d + 1 + e, by ring⟩
  case ltTri =>
    suffices ∀ x y : PrimrecORing V, x < y ∨ x = y ∨ y < x by simpa [models_iff]
    intro x y
    rcases eq_add_tsub_or_eq_add_tsub x y with h | h
    · rcases eq_zero_or_eq_pred_add_one (y ∸ x) with h0 | h1
      · exact .inr (.inl (by simpa [h0] using h.symm))
      · exact .inl (lt_iff_exists_eq_add_add_one.mpr ⟨_, h.trans (congrArg (x + ·) h1)⟩)
    · rcases eq_zero_or_eq_pred_add_one (x ∸ y) with h0 | h1
      · exact .inr (.inl (by simpa [h0] using h))
      · exact .inr (.inr (lt_iff_exists_eq_add_add_one.mpr ⟨_, h.trans (congrArg (y + ·) h1)⟩))⟩

end bootstrap

section search

variable {a b c : PrimrecORing V} {k : ℕ}

lemma tsub_eq_sub (a b : PrimrecORing V) : a ∸ b = a - b := by
  apply sub_eq_iff.mpr
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := exists_add_of_le h
    rw [add_tsub_cancel_left']
  · intro h
    obtain ⟨d, rfl⟩ := lt_iff_exists_eq_add_add_one.mp h
    exact tsub_add_eq_zero a (d + 1)

@[simp]
lemma ifZero_zero : 𝒻[PrimrecCode.ifZero] ![0, a, b] = a := by
  simp [PrimrecCode.ifZero]

@[simp]
lemma ifZero_add_one : 𝒻[PrimrecCode.ifZero] ![c + 1, a, b] = b := by
  simp [PrimrecCode.ifZero]

lemma ifZero_eq : 𝒻[PrimrecCode.ifZero] ![c, a, b] = if c = 0 then a else b := by
  rcases eq_zero_or_eq_pred_add_one c with h | h
  · simp [h]
  · rw [h]
    simp

variable (e : PrimrecCode (k + 1)) (p : Fin k → PrimrecORing V)

@[simp]
lemma boundedSearch_zero : 𝒻[PrimrecCode.boundedSearch e] (0 :> p) = 0 := by
  simp [PrimrecCode.boundedSearch]

lemma boundedSearch_add_one (w : PrimrecORing V) :
    𝒻[PrimrecCode.boundedSearch e] ((w + 1) :> p) =
      if 𝒻[e] (𝒻[PrimrecCode.boundedSearch e] (w :> p) :> p) = 0 then
        𝒻[PrimrecCode.boundedSearch e] (w :> p) else w + 1 := by
  have key (x : PrimrecORing V) :
      𝒻[PrimrecCode.comp e (PrimrecCode.proj 1 :> fun i ↦ PrimrecCode.proj i.succ.succ)]
        (w :> x :> p) = 𝒻[e] (x :> p) := by
    rw [func_comp]
    congr 1
    funext j
    cases j using Fin.cases <;> simp
  rw [PrimrecCode.boundedSearch, func_prec_add_one, func_comp₃, key, ifZero_eq]
  simp

lemma boundedSearch_spec (z w : PrimrecORing V) :
    𝒻[PrimrecCode.boundedSearch e] (w :> p) ≤ w ∧
      (𝒻[PrimrecCode.boundedSearch e] (w :> p) < w →
        𝒻[e] (𝒻[PrimrecCode.boundedSearch e] (w :> p) :> p) = 0) ∧
      (z < 𝒻[PrimrecCode.boundedSearch e] (w :> p) → 𝒻[e] (z :> p) ≠ 0) := by
  induction w using induction with
  | hP => open_definability
  | zero => simp
  | succ x ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    rw [boundedSearch_add_one]
    split_ifs with h
    · exact ⟨le_add_right h₁, fun _ ↦ h, h₃⟩
    · and_intros
      · exact le_rfl
      · exact fun h' ↦ absurd h' (lt_irrefl _)
      intro hz
      have hM : 𝒻[PrimrecCode.boundedSearch e] (x :> p) = x := by
        rcases h₁.lt_or_eq with h₁ | h₁
        · exact absurd (h₂ h₁) h
        · exact h₁
      rcases (le_iff_lt_succ.mpr hz).lt_or_eq with hz | rfl
      · exact h₃ (by rwa [hM])
      · rwa [hM] at h

lemma exists_lt_iff_boundedSearch_lt (w : PrimrecORing V) :
    (∃ z < w, 𝒻[e] (z :> p) = 0) ↔ 𝒻[PrimrecCode.boundedSearch e] (w :> p) < w := by
  constructor
  · rintro ⟨z, hz, h⟩
    by_contra hM
    have hM' := ((boundedSearch_spec e p z w).1.lt_or_eq).resolve_left hM
    exact (boundedSearch_spec e p z w).2.2 (by rwa [hM']) h
  · intro h
    exact ⟨_, h, (boundedSearch_spec e p 0 w).2.1 h⟩

lemma eq_iff_tsub_add_tsub_eq_zero (a b : PrimrecORing V) : a = b ↔ (a ∸ b) + (b ∸ a) = 0 := by
  rw [tsub_eq_sub, tsub_eq_sub, add_eq_zero, tsub_eq_zero_iff_le, tsub_eq_zero_iff_le,
    le_antisymm_iff]

lemma ne_zero_iff_one_tsub_eq_zero (a : PrimrecORing V) : a ≠ 0 ↔ 1 ∸ a = 0 := by
  rw [tsub_eq_sub, tsub_eq_zero_iff_le, ← pos_iff_ne_zero, lt_iff_succ_le, zero_add]

lemma mul_eq_zero_iff (a b : PrimrecORing V) : a * b = 0 ↔ a = 0 ∨ b = 0 := mul_eq_zero

lemma add_eq_zero_iff (a b : PrimrecORing V) : a + b = 0 ↔ a = 0 ∧ b = 0 := add_eq_zero

end search

end PrimrecORing

namespace PrimitiveRecursiveArithmetic

local notation:max "𝒻[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) e

variable {ξ : Type*} {n : ℕ}

/-- Every `ℒₚᵣ`-term is, in models of `𝗣𝗥𝗔`, a function symbol applied to its variables. -/
lemma exists_code_val_eq (t : Semiterm ℒₚᵣ ξ n) :
    ∃ m, ∃ e : PrimrecCode (n + m), ∃ u : Fin m → ξ,
      ∀ (V : Type*) [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
        [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] (v : Fin n → V) (ε : ξ → V),
        t.val v ε = 𝒻[e] (Fin.append v (ε ∘ u)) := by
  induction t with
  | bvar i =>
    exact ⟨0, .proj (Fin.castAdd 0 i), Fin.elim0, fun V _ _ _ _ v ε ↦ by
      simp only [Semiterm.val_bvar, func_proj, Fin.append_left]⟩
  | fvar x =>
    exact ⟨1, .proj (Fin.natAdd n 0), ![x], fun V _ _ _ _ v ε ↦ by
      simp only [Semiterm.val_fvar, func_proj, Fin.append_right]
      rfl⟩
  | @func k c w ih =>
    choose m e u h using ih
    use ∑ i, m i,
      .comp c fun i ↦ .comp (e i) (Fin.append (fun j ↦ .proj (Fin.castAdd _ j))
        fun l ↦ .proj (Fin.natAdd n (finSigmaFinEquiv ⟨i, l⟩))),
      fun j ↦ u (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2
    intro V _ _ _ _ v ε
    simp only [Semiterm.val_func, func_comp]
    congr 1
    funext i
    rw [Function.comp_apply, h i V v ε]
    congr 1
    funext j
    refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) j
    · simp
    · simp only [Fin.append_right, func_proj, Function.comp_apply]
      erw [Equiv.symm_apply_apply]

lemma exists_term_iff_exists_lt (s : Semiterm ℒₚᵣ ξ (n + 1)) (t : Semiterm ℒₚᵣ ξ n) :
    ∃ r : Semiterm ℒₚᵣ ξ n, ∀ (V : Type*) [Nonempty V] [Tarski.Structure ℒₚᵣ V]
      [Tarski.Structure.Eq ℒₚᵣ V] [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] (v : Fin n → V) (ε : ξ → V),
      (∃ z, 𝒻[PrimrecCode.tsub] ![𝒻[PrimrecCode.succ] ![z], t.val v ε] = 𝒻[PrimrecCode.zero] ![] ∧
        s.val (z :> v) ε = 𝒻[PrimrecCode.zero] ![]) ↔ r.val v ε = 𝒻[PrimrecCode.zero] ![] := by
  obtain ⟨m, e, u, he⟩ := exists_code_val_eq s
  let e' : PrimrecCode (n + m + 1) :=
    .comp e fun i ↦ .proj (Fin.cast (Nat.add_right_comm n 1 m) i)
  let vars : Fin (n + m) → Semiterm ℒₚᵣ ξ n := Fin.append (fun i ↦ #i) fun l ↦ &(u l)
  use .func .tsub ![.func .succ ![.func e'.boundedSearch (t :> vars)], t]
  intro V _ _ _ _ v ε
  have hvars : Semiterm.val v ε ∘ vars = Fin.append v (ε ∘ u) := by
    funext j
    refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) j <;> simp [vars]
  have key (z : V) : s.val (z :> v) ε = 𝒻[e'] (z :> Fin.append v (ε ∘ u)) := by
    rw [he V, func_comp]
    erw [Fin.append_cons]
    simp only [func_proj, Function.comp_def]
    rfl
  simp only [key, Semiterm.val_func, Matrix.comp_vecCons'', Matrix.comp₀, hvars]
  exact PrimrecORing.exists_lt_iff_boundedSearch_lt (V := V) e' (Fin.append v (ε ∘ u)) (t.val v ε)

lemma exists_term_iff_of_bounded {φ : Semiformula ℒₚᵣ ξ n} (hφ : Bounding.primrecLT.Closure φ) :
    ∃ t : Semiterm ℒₚᵣ ξ n, ∀ (V : Type*) [Nonempty V] [Tarski.Structure ℒₚᵣ V]
      [Tarski.Structure.Eq ℒₚᵣ V] [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] (v : Fin n → V) (ε : ξ → V),
      φ.Eval v ε ↔ t.val v ε = 𝒻[PrimrecCode.zero] ![] := by
  induction hφ with
  | verum n =>
    use .func .zero ![]
    intro V _ _ _ _ v ε
    simp [Matrix.empty_eq]
  | falsum n =>
    use .func .succ ![.func .zero ![]]
    intro V _ _ _ _ v ε
    simpa [Matrix.empty_eq] using succ_ne_zero _
  | rel r v =>
    cases r
    use .func .add ![.func .tsub ![v 0, v 1], .func .tsub ![v 1, v 0]]
    intro V _ _ _ _ w ε
    have h := Tarski.Structure.eq_lang (L := ℒₚᵣ) (M := V) (v := fun i ↦ (v i).val w ε)
    simp only [Semiformula.eval_rel, Semiterm.val_func, Matrix.comp_vecCons'', Matrix.comp₀]
    exact h.trans <| PrimrecORing.eq_iff_tsub_add_tsub_eq_zero (V := V) _ _
  | nrel r v =>
    cases r
    use .func .tsub ![.func .succ ![.func .zero ![]],
      .func .add ![.func .tsub ![v 0, v 1], .func .tsub ![v 1, v 0]]]
    intro V _ _ _ _ w ε
    have h := Tarski.Structure.eq_lang (L := ℒₚᵣ) (M := V) (v := fun i ↦ (v i).val w ε)
    simp only [Semiformula.eval_nrel, Semiterm.val_func, Matrix.comp_vecCons'', Matrix.comp₀]
    exact (not_congr <| h.trans <| PrimrecORing.eq_iff_tsub_add_tsub_eq_zero (V := V) _ _).trans
      (PrimrecORing.ne_zero_iff_one_tsub_eq_zero (V := V) _)
  | and _ _ ih₁ ih₂ =>
    obtain ⟨t₁, h₁⟩ := ih₁
    obtain ⟨t₂, h₂⟩ := ih₂
    use .func .add ![t₁, t₂]
    intro V _ _ _ _ v ε
    simp only [LogicalConnective.HomClass.map_and, h₁ V, h₂ V, Semiterm.val_func,
      Matrix.comp_vecCons'', Matrix.comp₀]
    exact (PrimrecORing.add_eq_zero_iff (V := V) _ _).symm
  | or _ _ ih₁ ih₂ =>
    obtain ⟨t₁, h₁⟩ := ih₁
    obtain ⟨t₂, h₂⟩ := ih₂
    use .func .mul ![t₁, t₂]
    intro V _ _ _ _ v ε
    simp only [LogicalConnective.HomClass.map_or, h₁ V, h₂ V, Semiterm.val_func,
      Matrix.comp_vecCons'', Matrix.comp₀]
    exact (PrimrecORing.mul_eq_zero_iff (V := V) _ _).symm
  | ball hR ht _ ih =>
    simp only [Bounding.primrecLT] at hR
    subst hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := exists_term_iff_exists_lt (.func .tsub ![.func .succ ![.func .zero ![]], s]) u
    use .func .tsub ![.func .succ ![.func .zero ![]], r]
    intro V _ _ _ _ v ε
    have key := (not_congr (hr V v ε)).trans
      (PrimrecORing.ne_zero_iff_one_tsub_eq_zero (V := V) _)
    simp only [Semiterm.val_func, Matrix.comp_vecCons'', Matrix.comp₀, not_exists, not_and] at key
    simp only [Operator.primrec_lt_def, eval_ball, eval_rel, Matrix.comp₂, val_func, Matrix.comp₁,
      val_bvar, Matrix.cons_val_zero, val_bShift, Matrix.comp₀, Tarski.Structure.eq_lang,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hs V]
    refine Iff.trans (forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_) key
    exact not_not.symm.trans (not_congr (PrimrecORing.ne_zero_iff_one_tsub_eq_zero (V := V) _))
  | bexs hR ht _ ih =>
    simp only [Bounding.primrecLT] at hR
    subst hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := exists_term_iff_exists_lt s u
    use r
    intro V _ _ _ _ v ε
    rw [← hr V]
    simp [Semiformula.Operator.primrec_lt_def, hs V]

/-- In models of `𝗣𝗥𝗔`, a bounded `ℒₚᵣ`-formula is equivalent to an atomic formula
`f_e(x⃗) = 0` whose code `e` depends only on the formula. -/
theorem exists_code_iff_of_bounded {φ : Semiformula ℒₚᵣ ξ n}
    (hφ : Bounding.primrecLT.Closure φ) :
    ∃ m, ∃ e : PrimrecCode (n + m), ∃ u : Fin m → ξ,
      ∀ (V : Type*) [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
        [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] (v : Fin n → V) (ε : ξ → V),
        φ.Eval v ε ↔ 𝒻[e] (Fin.append v (ε ∘ u)) = 𝒻[PrimrecCode.zero] ![] := by
  obtain ⟨t, ht⟩ := exists_term_iff_of_bounded hφ
  obtain ⟨m, e, u, he⟩ := exists_code_val_eq t
  use m, e, u
  intro V _ _ _ _ v ε
  rw [ht V, he V]

theorem exists_prenexHierarchy_iff_toPrimrec {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₒᵣ ξ n}
    (hφ : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ) :
    ∃ ψ : Semiformula ℒₚᵣ ξ n, ℬ[ℒₚᵣ].PrenexHierarchy Γ s ψ ∧
      ∀ (V : Type*) [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
        [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] (v : Fin n → V) (ε : ξ → V), φᴾᴿ.Eval v ε ↔ ψ.Eval v ε := by
  induction s generalizing Γ n with
  | zero =>
    obtain ⟨t, ht⟩ := exists_term_iff_of_bounded
      (closure_toPrimrec (Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ))
    use .rel Language.Eq.eq ![t, .func .zero ![]]
    constructor
    · simp [Bounding.PrenexHierarchy.zero_iff_bounded]
    · intro V _ _ _ _ v ε
      rw [ht V]
      simp [Matrix.empty_eq]
  | succ s ih =>
    rcases Γ with _ | _
    · obtain ⟨φ, hφ', rfl⟩ := Bounding.PrenexHierarchy.sigma_succ_iff.mp hφ
      obtain ⟨ψ, hψ, h⟩ := ih hφ'
      use ∃¹ ψ, hψ.exs
      intro V _ _ _ _ v ε
      simp [h V]
    · obtain ⟨φ, hφ', rfl⟩ := Bounding.PrenexHierarchy.pi_succ_iff.mp hφ
      obtain ⟨ψ, hψ, h⟩ := ih hφ'
      use ∀¹ ψ, hψ.all
      intro V _ _ _ _ v ε
      simp [h V]

end PrimitiveRecursiveArithmetic

namespace PrimrecORing

variable {V : Type*} [Nonempty V] [Tarski.Structure ℒₚᵣ V] [Tarski.Structure.Eq ℒₚᵣ V]
  [V↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

instance models_ISigma0 : (PrimrecORing V)↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  suffices (PrimrecORing V)↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0) from
    models_theory_sup _ _
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, h⟩ := PrimitiveRecursiveArithmetic.exists_prenexHierarchy_iff_toPrimrec hφ
  replace hψ : ψ.Open := by simpa [Bounding.PrenexHierarchy.zero_iff_bounded] using hψ
  suffices ∀ f : ℕ → PrimrecORing V, φ.Eval ![0] f →
      (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) → ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd]
  intro f h0 hs x
  have hP (y : PrimrecORing V) : Semiformula.Eval ![y] f φ ↔ ψ.Eval (M := V) ![y] f :=
    (eval_toPrimrec (V := V) φ ![y] f).symm.trans (h V ![y] f)
  apply (hP x).mpr
  apply PrimitiveRecursiveArithmetic.succ_induction (V := V) hψ f ((hP 0).mp h0)
  intro y hy
  have e : Tarski.Structure.func (L := ℒₚᵣ) (M := V) PrimrecCode.succ ![y] =
      HAdd.hAdd (α := PrimrecORing V) (β := PrimrecORing V) y 1 := succ_eq_add_one (V := V) y
  rw [e]
  exact (hP _).mp (hs y ((hP y).mpr hy))

end PrimrecORing

end FFL.FirstOrder.Arithmetic
