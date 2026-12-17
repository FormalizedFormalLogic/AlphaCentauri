module

public import AlphaCentauri.FirstOrder.Arithmetic.PRA.Translation
public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Elementary arithmetic in `𝗣𝗥𝗔`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Language Semiterm Semiformula

namespace PrimitiveRecursiveArithmetic

variable {W : Type*} [Nonempty W] [Tarski.Structure ℒₚᵣ W] [Tarski.Structure.Eq ℒₚᵣ W]
  [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

local notation:max "𝗳[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) e

@[simp]
lemma func_proj {k} (i : Fin k) (v : Fin k → W) : 𝗳[PrimrecCode.proj i] v = v i := by
  have h := Theory.models W 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inl (.inl ⟨k, i, rfl⟩))))))
  simp [models_iff, Function.comp_def] at h
  exact h v

lemma func_comp {m k} (g : PrimrecCode m) (h : Fin m → PrimrecCode k) (v : Fin k → W) :
    𝗳[PrimrecCode.comp g h] v = 𝗳[g] fun j ↦ 𝗳[h j] v := by
  have H := Theory.models W 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inl (.inr ⟨m, k, g, h, rfl⟩))))))
  simp [models_iff, Function.comp_def] at H
  exact H v

@[simp]
lemma func_comp₀ {k} (g : PrimrecCode 0) (v : Fin k → W) :
    𝗳[PrimrecCode.comp g ![]] v = 𝗳[g] ![] := by
  simp [func_comp, Matrix.empty_eq]

@[simp]
lemma func_comp₁ {k} (g : PrimrecCode 1) (h₀ : PrimrecCode k) (v : Fin k → W) :
    𝗳[PrimrecCode.comp g ![h₀]] v = 𝗳[g] ![𝗳[h₀] v] := by
  simp [func_comp, Matrix.vec_single_eq_const]

@[simp]
lemma func_comp₂ {k} (g : PrimrecCode 2) (h₀ h₁ : PrimrecCode k) (v : Fin k → W) :
    𝗳[PrimrecCode.comp g ![h₀, h₁]] v = 𝗳[g] ![𝗳[h₀] v, 𝗳[h₁] v] := by
  simp [func_comp, Matrix.fun_eq_vec_two (fun j ↦ 𝗳[![h₀, h₁] j] v)]

@[simp]
lemma func_comp₃ {k} (g : PrimrecCode 3) (h₀ h₁ h₂ : PrimrecCode k) (v : Fin k → W) :
    𝗳[PrimrecCode.comp g ![h₀, h₁, h₂]] v = 𝗳[g] ![𝗳[h₀] v, 𝗳[h₁] v, 𝗳[h₂] v] := by
  simp [func_comp, Matrix.fun_eq_vec_three (fun j ↦ 𝗳[![h₀, h₁, h₂] j] v)]

@[simp]
lemma func_prec_zero {k} (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (v : Fin k → W) :
    𝗳[PrimrecCode.prec g h] (𝗳[PrimrecCode.zero] ![] :> v) = 𝗳[g] v := by
  have H := Theory.models W 𝗣𝗥𝗔 (.inl (.inl (.inr (.inl (.inr ⟨k, g, h, rfl⟩)))))
  simp [models_iff, Function.comp_def, Matrix.comp_vecCons'] at H
  simpa [Matrix.empty_eq] using H v

@[simp]
lemma func_prec_succ {k} (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (x : W) (v : Fin k → W) :
    𝗳[PrimrecCode.prec g h] (𝗳[PrimrecCode.succ] ![x] :> v) =
      𝗳[h] (x :> 𝗳[PrimrecCode.prec g h] (x :> v) :> v) := by
  have H := Theory.models W 𝗣𝗥𝗔 (.inl (.inl (.inr (.inr ⟨k, g, h, rfl⟩))))
  simp [models_iff, Function.comp_def, Matrix.comp_vecCons'] at H
  simpa [Matrix.vec_single_eq_const] using H (x :> v)

lemma succ_ne_zero (x : W) : 𝗳[PrimrecCode.succ] ![x] ≠ 𝗳[PrimrecCode.zero] ![] := by
  have h := Theory.models W 𝗣𝗥𝗔 (.inl (.inr (.inl rfl)))
  simp [models_iff] at h
  exact h x

lemma succ_injective {x y : W} (h : 𝗳[PrimrecCode.succ] ![x] = 𝗳[PrimrecCode.succ] ![y]) : x = y := by
  have H := Theory.models W 𝗣𝗥𝗔 (.inl (.inr (.inr rfl)))
  simp [models_iff] at H
  exact H x y h

section definable

variable {W : Type*} [Tarski.Structure ℒₚᵣ W]

/-- `f` is the value of an `ℒₚᵣ`-term with parameters. -/
def TermDefinable (f : W → W) : Prop := ∃ t : Semiterm ℒₚᵣ W 1, ∀ x, f x = t.val ![x] id

/-- `P` is defined by an open `ℒₚᵣ`-formula with parameters. -/
def OpenDefinable (P : W → Prop) : Prop :=
  ∃ φ : Semiformula ℒₚᵣ W 1, φ.Open ∧ ∀ x, P x ↔ φ.Eval ![x] id

namespace TermDefinable

lemma var : TermDefinable fun x : W ↦ x := ⟨#0, by simp⟩

lemma const (c : W) : TermDefinable fun _ : W ↦ c := ⟨&c, by simp⟩

lemma func {k} (e : PrimrecCode k) {f : Fin k → W → W} (hf : ∀ i, TermDefinable (f i)) :
    TermDefinable fun x ↦ 𝗳[e] fun i ↦ f i x := by
  choose t ht using hf
  exact ⟨.func e t, fun x ↦ by simp [Function.comp_def, ← ht]⟩

lemma func₀ (e : PrimrecCode 0) : TermDefinable fun _ : W ↦ 𝗳[e] ![] := const _

lemma func₁ (e : PrimrecCode 1) {f : W → W} (hf : TermDefinable f) :
    TermDefinable fun x ↦ 𝗳[e] ![f x] := by
  simpa [Matrix.vec_single_eq_const] using func e (f := ![f]) (by simpa)

lemma func₂ (e : PrimrecCode 2) {f g : W → W} (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ 𝗳[e] ![f x, g x] := by
  convert func e (f := ![f, g]) (by simp [Fin.forall_fin_two, hf, hg]) using 2 with x
  exact congrArg _ (funext fun i ↦ by cases i using Fin.cases <;> simp)

lemma funcCons {k} (e : PrimrecCode (k + 1)) {f : W → W} (hf : TermDefinable f) (v : Fin k → W) :
    TermDefinable fun x ↦ 𝗳[e] (f x :> v) := by
  convert func e (f := fun i x ↦ (f x :> v) i) (fun i ↦ ?_) using 3 with x i
  cases i using Fin.cases
  · simpa
  · simpa using const _

end TermDefinable

namespace OpenDefinable

lemma eq [Tarski.Structure.Eq ℒₚᵣ W] {f g : W → W} (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x = g x := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨“!!t = !!u”, by simp, fun x ↦ by simp [ht, hu]⟩

lemma not {P : W → Prop} (hP : OpenDefinable P) : OpenDefinable fun x ↦ ¬P x := by
  obtain ⟨φ, hφ, h⟩ := hP
  exact ⟨∼φ, by simpa, fun x ↦ by simp [h]⟩

lemma and {P Q : W → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x ∧ Q x := by
  obtain ⟨φ, hφ, h⟩ := hP
  obtain ⟨ψ, hψ, h'⟩ := hQ
  exact ⟨φ ⋏ ψ, by simp [hφ, hψ], fun x ↦ by simp [h, h']⟩

lemma or {P Q : W → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x ∨ Q x := by
  obtain ⟨φ, hφ, h⟩ := hP
  obtain ⟨ψ, hψ, h'⟩ := hQ
  exact ⟨φ ⋎ ψ, by simp [hφ, hψ], fun x ↦ by simp [h, h']⟩

lemma imp {P Q : W → Prop} (hP : OpenDefinable P) (hQ : OpenDefinable Q) :
    OpenDefinable fun x ↦ P x → Q x := by
  simpa [imp_iff_not_or] using hP.not.or hQ

end OpenDefinable

end definable

omit [Tarski.Structure.Eq ℒₚᵣ W] in
/-- Induction in a model of `𝗣𝗥𝗔` for an open formula whose free variables have any type. -/
lemma succ_induction {ξ} {φ : Semiformula ℒₚᵣ ξ 1} (hφ : φ.Open) (ε : ξ → W)
    (zero : φ.Eval ![𝗳[PrimrecCode.zero] ![]] ε)
    (succ : ∀ x, φ.Eval ![x] ε → φ.Eval ![𝗳[PrimrecCode.succ] ![x]] ε) (x : W) :
    φ.Eval ![x] ε := by
  classical
  let l := φ.fvarList
  let ε' : ℕ → W := fun i ↦ if h : i < l.length then ε l[i] else Classical.arbitrary W
  have hε (e : Fin 1 → W) : (Rew.rewriteMap l.idxOf ▹ φ).Eval e ε' ↔ φ.Eval e ε := by
    rw [eval_rewriteMap]
    apply eval_iff_of_funEqOn
    intro y hy
    have hy : y ∈ l := mem_fvarList_iff_fvar?.mpr hy
    simp [ε', List.idxOf_lt_length_iff.mpr hy]
  have H := Theory.models W 𝗣𝗥𝗔 (.inr ⟨Rew.rewriteMap l.idxOf ▹ φ, by simpa using hφ, rfl⟩)
  simp only [models_iff, primrecSuccInd, Semiformula.eval_univCl] at H
  have H' := H ε'
  simp [hε] at H'
  exact H' zero succ x

omit [Tarski.Structure.Eq ℒₚᵣ W] in
lemma OpenDefinable.succ_induction {P : W → Prop} (hP : OpenDefinable P)
    (zero : P (𝗳[PrimrecCode.zero] ![])) (succ : ∀ x, P x → P (𝗳[PrimrecCode.succ] ![x])) (x : W) :
    P x := by
  obtain ⟨φ, hφ, h⟩ := hP
  simp only [h] at zero succ ⊢
  exact PrimitiveRecursiveArithmetic.succ_induction hφ id zero succ x

end PrimitiveRecursiveArithmetic

namespace PrimrecORing

open PrimitiveRecursiveArithmetic

variable {W : Type*} [Nonempty W] [Tarski.Structure ℒₚᵣ W] [Tarski.Structure.Eq ℒₚᵣ W]
  [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔]

local notation:max "𝗳[" e "]" => Tarski.Structure.func (L := ℒₚᵣ) (M := PrimrecORing W) e

local notation:65 a:65 " ∸ " b:66 => 𝗳[PrimrecCode.tsub] ![a, b]

section basic

variable {k : ℕ} (a b : PrimrecORing W)

@[simp]
lemma func_zero : 𝗳[PrimrecCode.zero] ![] = 0 := rfl

lemma func_add : 𝗳[PrimrecCode.add] ![a, b] = a + b := rfl

lemma func_mul : 𝗳[PrimrecCode.mul] ![a, b] = a * b := rfl

lemma lt_def : a < b ↔ 𝗳[PrimrecCode.tsub] ![𝗳[PrimrecCode.succ] ![a], b] = 0 := Iff.rfl

@[simp]
lemma func_prec_zero' (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (v : Fin k → PrimrecORing W) :
    𝗳[PrimrecCode.prec g h] (0 :> v) = 𝗳[g] v :=
  func_prec_zero g h v

@[simp]
lemma add_zero' : a + 0 = a := by
  simp [← func_add, PrimrecCode.add]

lemma add_succ : a + 𝗳[PrimrecCode.succ] ![b] = 𝗳[PrimrecCode.succ] ![a + b] := by
  simp [← func_add, PrimrecCode.add]

lemma add_one' : a + 1 = 𝗳[PrimrecCode.succ] ![a] := by
  have := add_succ a 0
  rwa [add_zero'] at this

@[simp]
lemma succ_eq_add_one : 𝗳[PrimrecCode.succ] ![a] = a + 1 := (add_one' a).symm

@[simp]
lemma func_prec_add_one (g : PrimrecCode k) (h : PrimrecCode (k + 2)) (x : PrimrecORing W)
    (v : Fin k → PrimrecORing W) :
    𝗳[PrimrecCode.prec g h] ((x + 1) :> v) = 𝗳[h] (x :> 𝗳[PrimrecCode.prec g h] (x :> v) :> v) := by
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
lemma pred_zero : 𝗳[PrimrecCode.pred] ![0] = 0 := by
  simp [PrimrecCode.pred]

@[simp]
lemma pred_add_one : 𝗳[PrimrecCode.pred] ![a + 1] = a := by
  simp [PrimrecCode.pred]

@[simp]
lemma tsub_zero : a ∸ 0 = a := by
  simp [PrimrecCode.tsub]

lemma tsub_add_one : a ∸ (b + 1) = 𝗳[PrimrecCode.pred] ![a ∸ b] := by
  simp [PrimrecCode.tsub]

end basic

section definable

variable {f g : PrimrecORing W → PrimrecORing W}

omit [Nonempty W] [Tarski.Structure.Eq ℒₚᵣ W] [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] in
lemma termDefinable_add (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ f x + g x := TermDefinable.func₂ PrimrecCode.add hf hg

omit [Nonempty W] [Tarski.Structure.Eq ℒₚᵣ W] [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] in
lemma termDefinable_mul (hf : TermDefinable f) (hg : TermDefinable g) :
    TermDefinable fun x ↦ f x * g x := TermDefinable.func₂ PrimrecCode.mul hf hg

omit [Nonempty W] [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] in
lemma openDefinable_lt (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x < g x :=
  OpenDefinable.eq (.func₂ _ (.func₁ _ hf) hg) (.const _)

omit [Nonempty W] [W↓[ℒₚᵣ] ⊧* 𝗣𝗥𝗔] in
lemma openDefinable_le (hf : TermDefinable f) (hg : TermDefinable g) :
    OpenDefinable fun x ↦ f x ≤ g x :=
  (OpenDefinable.eq hf hg).or (openDefinable_lt hf hg)

end definable

/-- Proves `OpenDefinable P` and `TermDefinable f` for explicitly written `P` and `f`. -/
local macro "open_definability" : tactic =>
  `(tactic| apply_rules [OpenDefinable.eq, OpenDefinable.not, OpenDefinable.and,
    OpenDefinable.or, OpenDefinable.imp, openDefinable_lt, openDefinable_le, TermDefinable.var,
    TermDefinable.const, termDefinable_add, termDefinable_mul, TermDefinable.func₁,
    TermDefinable.func₂, TermDefinable.funcCons])

lemma induction {P : PrimrecORing W → Prop} (hP : OpenDefinable P) (zero : P 0)
    (succ : ∀ x, P x → P (x + 1)) (x : PrimrecORing W) : P x :=
  hP.succ_induction zero (by simpa using succ) x

section bootstrap

variable (a b c : PrimrecORing W)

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

end bootstrap

end PrimrecORing

end FFL.FirstOrder.Arithmetic
