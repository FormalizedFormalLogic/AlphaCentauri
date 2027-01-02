module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.Numeral
public import AlphaCentauri.FirstOrder.LJ.Eq
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Harrop
public import Foundation.Logic.Disjunctive

@[expose] public section
/-!
# The Kleene–Aczel slash and the disjunction and existence properties of Heyting arithmetic

`T ∣[b|f] φ` is the Kleene–Aczel slash of a formula `φ` under the assignment `b`, `f` of natural
numbers to its variables, relative to provability in `T`. A theory containing `𝗶𝗣𝗔⁻` whose axioms
are slashed is sound for the slash. Hence `𝗶𝗣𝗔⁻` with the induction scheme of any class of
formulas, and in particular `𝗛𝗔`, has the disjunction property and the existence property.
-/

namespace FFL.FirstOrder

open Semiformulaᵢ Rewriting

namespace Arithmetic

variable {ξ : Type*} {n : ℕ} {b : Fin n → ℕ} {f : ξ → ℕ}

/-! ## Instances at numerals -/

/-- The rewriting which replaces the bound variables and the free variables by the numerals of
their values. -/
def numeralRew (b : Fin n → ℕ) (f : ξ → ℕ) : Rew ℒₒᵣ ξ n Empty 0 :=
  Rew.bind (fun i ↦ ↑(b i)) (fun x ↦ ↑(f x))

@[simp, grind =]
lemma numeralRew_bvar (i : Fin n) : numeralRew b f #i = ↑(b i) := by simp [numeralRew]

@[simp, grind =]
lemma numeralRew_fvar (x : ξ) : numeralRew b f &x = ↑(f x) := by simp [numeralRew]

@[simp, grind =]
lemma val_numeralRew (t : Semiterm ℒₒᵣ ξ n) :
    (numeralRew b f t).val (M := ℕ) ![] Empty.elim = t.val b f := by
  simp [numeralRew, Semiterm.val_rew, Function.comp_def, Matrix.empty_eq,
    Tarski.Structure.numeral_eq_numeral]

@[simp, grind =]
lemma models_toClassical_numeralRew (φ : Semiformulaᵢ ℒₒᵣ ξ n) :
    ℕ↓[ℒₒᵣ] ⊧ (numeralRew b f ▹ φ)ᶜ ↔ φᶜ.Eval b f := by
  rw [models_iff, toClassical_rew, Semiformula.eval_rew]
  apply iff_of_eq
  congr 2 <;> funext i <;> exact val_numeralRew _

lemma numeralRew_nil (f : ℕ → ℕ) :
    numeralRew ![] f = Rew.bind ![] fun x ↦ (↑(f x) : ClosedSemiterm ℒₒᵣ 0) := by
  ext x
  · exact x.elim0
  · simp

@[simp, grind =]
lemma numeralRew_emb {b : Fin 0 → ℕ} {f : ℕ → ℕ} (σ : Sentenceᵢ ℒₒᵣ) :
    numeralRew b f ▹ (Rewriting.emb σ : Propositionᵢ ℒₒᵣ) = σ := by
  unfold Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  have : (numeralRew b f).comp Rew.emb = (Rew.id : Rew ℒₒᵣ Empty 0 Empty 0) := by
    ext x
    · exact x.elim0
    · exact x.elim
  rw [this, ReflectiveRewriting.id_app]

@[simp, grind =]
lemma numeralRew_nil_empty (σ : Sentenceᵢ ℒₒᵣ) : numeralRew ![] Empty.elim ▹ σ = σ := by
  have : numeralRew ![] Empty.elim = (Rew.id : Rew ℒₒᵣ Empty 0 Empty 0) := by
    ext x
    · exact x.elim0
    · exact x.elim
  rw [this, ReflectiveRewriting.id_app]

@[simp, grind =]
lemma subst_numeralRew_q (m : ℕ) (φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)) :
    ((numeralRew b f).q ▹ φ)/[(↑m : ClosedSemiterm ℒₒᵣ 0)] = numeralRew (m :> b) f ▹ φ := by
  rw [Rewriting.subst, ← TransitiveRewriting.comp_app]
  congr 2
  ext x
  · cases x using Fin.cases <;> simp [numeralRew, Rew.comp_app]
  · simp [numeralRew, Rew.comp_app]

end Arithmetic

namespace Theoryᵢ

open Arithmetic

variable {T : ArithmeticTheoryᵢ} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {b : Fin n → ℕ} {f : ξ → ℕ}

/-! ## The slash -/

/-- The Kleene–Aczel slash of a formula under an assignment of natural numbers to its variables,
relative to provability in `T`.
- [TvD88] -/
def Slash (T : ArithmeticTheoryᵢ) {ξ : Type*} :
    {n : ℕ} → (Fin n → ℕ) → (ξ → ℕ) → Semiformulaᵢ ℒₒᵣ ξ n → Prop
  | _, _, _, .falsum => False
  | _, b, f, .rel r v => T ⊢ numeralRew b f ▹ rel r v
  | _, b, f, .and φ ψ => Slash T b f φ ∧ Slash T b f ψ
  | _, b, f, .or φ ψ => Slash T b f φ ∨ Slash T b f ψ
  | _, b, f, .imp φ ψ => (Slash T b f φ → Slash T b f ψ) ∧ T ⊢ numeralRew b f ▹ (φ 🡒 ψ)
  | _, b, f, .all φ => (∀ m : ℕ, Slash T (m :> b) f φ) ∧ T ⊢ numeralRew b f ▹ (∀¹ φ)
  | _, b, f, .exs φ => ∃ m : ℕ, Slash T (m :> b) f φ

@[inherit_doc]
scoped[FFL.FirstOrder.Arithmetic]
  notation:45 T:46 " ∣[" b "|" f "] " φ:46 =>
  FFL.FirstOrder.Theoryᵢ.Slash T b f φ

@[simp, grind .]
lemma slash_falsum : ¬T ∣[b|f] ⊥ := id

@[simp, grind =]
lemma slash_rel {k : ℕ} {r : (ℒₒᵣ).Rel k} {v : Fin k → Semiterm ℒₒᵣ ξ n} :
    T ∣[b|f] (rel r v) ↔ T ⊢ numeralRew b f ▹ rel r v := Iff.rfl

@[simp, grind =]
lemma slash_and {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    T ∣[b|f] (φ ⋏ ψ) ↔ T ∣[b|f] φ ∧ T ∣[b|f] ψ := Iff.rfl

@[simp, grind =]
lemma slash_or {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    T ∣[b|f] (φ ⋎ ψ) ↔ T ∣[b|f] φ ∨ T ∣[b|f] ψ := Iff.rfl

@[simp, grind =]
lemma slash_imply {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    T ∣[b|f] (φ 🡒 ψ) ↔
      (T ∣[b|f] φ → T ∣[b|f] ψ) ∧ T ⊢ numeralRew b f ▹ (φ 🡒 ψ) := Iff.rfl

@[simp, grind =]
lemma slash_all {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    T ∣[b|f] (∀¹ φ) ↔
      (∀ m : ℕ, T ∣[m :> b|f] φ) ∧ T ⊢ numeralRew b f ▹ (∀¹ φ) := Iff.rfl

@[simp, grind =]
lemma slash_exs {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    T ∣[b|f] (∃¹ φ) ↔ ∃ m : ℕ, T ∣[m :> b|f] φ := Iff.rfl

/-- A slashed formula has a provable instance. -/
@[grind →]
lemma provable_of_slash {φ : Semiformulaᵢ ℒₒᵣ ξ n} (h : T ∣[b|f] φ) :
    T ⊢ numeralRew b f ▹ φ := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel => exact h
  | hFalsum => exact h.elim
  | hAnd φ ψ ihφ ihψ =>
    simpa only [LogicalConnective.HomClass.map_and] using
      Entailment.K_intro (ihφ h.1) (ihψ h.2)
  | hOr φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_or]
    rcases h with h | h
    · exact Entailment.A_intro_left (ihφ h)
    · exact Entailment.A_intro_right (ihψ h)
  | hImp => exact h.2
  | hAll => exact h.2
  | hExs φ ih =>
    obtain ⟨m, hm⟩ := h
    rw [Rewriting.app_exs]
    exact Theoryᵢ.provable_exs_of_provable_subst ↑m (by simpa using ih hm)

section

variable (hT : 𝗶𝗣𝗔⁻ ⊆ T) (hc : T ⊬ ⊥)

include hT hc

/-- In a consistent theory containing `𝗶𝗣𝗔⁻` an instance of an open formula is provable if and only
if the classical reading of the formula is true in `ℕ`. -/
@[grind =]
lemma provable_numeralRew_iff_eval_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open) :
    T ⊢ numeralRew b f ▹ φ ↔ φᶜ.Eval (M := ℕ) b f := by
  have : 𝗶𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.ofSubset hT
  constructor
  · intro h
    by_contra h'
    have : T ⊢ ∼(numeralRew b f ▹ φ) :=
      Entailment.WeakerThan.pbl <| IntuitionisticPeanoMinus.provable_neg_of_open_of_not_models
        (by simpa using hφ) (mt (models_toClassical_numeralRew φ).mp h')
    exact hc (this ⨀ h)
  · intro h
    exact Entailment.WeakerThan.pbl <| IntuitionisticPeanoMinus.provable_of_open_of_models
      (by simpa using hφ) ((models_toClassical_numeralRew φ).mpr h)

/-- The slash of an open formula is the truth of its classical reading in `ℕ`. -/
@[grind =]
lemma slash_iff_eval_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open) :
    T ∣[b|f] φ ↔ φᶜ.Eval (M := ℕ) b f := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel r v => exact provable_numeralRew_iff_eval_of_open hT hc hφ
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ hφ.1, ihψ hφ.2]
  | hOr φ ψ ihφ ihψ => simp [ihφ hφ.1, ihψ hφ.2]
  | hImp φ ψ ihφ ihψ =>
    rw [slash_imply, ihφ hφ.1, ihψ hφ.2, provable_numeralRew_iff_eval_of_open hT hc hφ,
      Semiformula.eval_toClassical_imp,
      and_self]
  | hAll => simp at hφ
  | hExs => simp at hφ

/-- An open formula with a provable instance is slashed. -/
@[grind .]
lemma slash_of_provable_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open)
    (h : T ⊢ numeralRew b f ▹ φ) : T ∣[b|f] φ :=
  (slash_iff_eval_of_open hT hc hφ).mpr <| (provable_numeralRew_iff_eval_of_open hT hc hφ).mp h

end

/-- A universal formula with a provable instance is slashed, provided that its body is slashed
whenever it has a provable instance. -/
@[grind .]
lemma slash_all_of_provable {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)}
    (H : ∀ b : Fin (n + 1) → ℕ, T ⊢ numeralRew b f ▹ φ → T ∣[b|f] φ)
    (h : T ⊢ numeralRew b f ▹ (∀¹ φ)) : T ∣[b|f] (∀¹ φ) := by
  constructor
  · intro m
    apply H
    rw [Rewriting.app_all] at h
    simpa using Theoryᵢ.provable_subst_of_provable_all h ↑m
  · exact h

/-- A universal closure with a provable instance is slashed, provided that its body is slashed
whenever it has a provable instance. -/
@[grind .]
lemma slash_allClosure_of_provable {k : ℕ} {φ : Semiformulaᵢ ℒₒᵣ ξ k} {b : Fin 0 → ℕ}
    (H : ∀ b : Fin k → ℕ, T ⊢ numeralRew b f ▹ φ → T ∣[b|f] φ)
    (h : T ⊢ numeralRew b f ▹ (∀¹* φ)) : T ∣[b|f] (∀¹* φ) := by
  induction k with
  | zero => exact H b h
  | succ k ih => exact ih (φ := ∀¹ φ) (fun _ ↦ slash_all_of_provable H) h

/-- In a consistent `T` a Harrop formula with a provable instance is slashed.
- [TvD88] -/
theorem slash_of_isHarrop (hc : T ⊬ ⊥) {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.IsHarrop)
    (h : T ⊢ numeralRew b f ▹ φ) : T ∣[b|f] φ := by
  induction hφ with
  | falsum => exact (hc (by simpa using h)).elim
  | rel => exact h
  | and _ _ ihφ ihψ =>
    rw [LogicalConnective.HomClass.map_and] at h
    exact ⟨ihφ (Entailment.K_left h), ihψ (Entailment.K_right h)⟩
  | imply _ _ ih =>
    constructor
    · intro hφ
      rw [LogicalConnective.HomClass.map_imply] at h
      exact ih (h ⨀ provable_of_slash hφ)
    · exact h
  | all _ ih => exact slash_all_of_provable (fun _ ↦ ih) h

/-! ## Invariance and substitution -/

section

variable (hT : 𝗶𝗣𝗔⁻ ⊆ T)

include hT

/-- Instances of a formula at closed terms of equal values are equiprovable. -/
@[grind .]
lemma provable_rew_iff_of_val_eq {τ₁ τ₂ : Rew ℒₒᵣ ξ n Empty 0}
    (hb : ∀ i, (τ₁ #i).val (M := ℕ) ![] Empty.elim = (τ₂ #i).val ![] Empty.elim)
    (hf : ∀ x, (τ₁ &x).val (M := ℕ) ![] Empty.elim = (τ₂ &x).val ![] Empty.elim)
    (φ : Semiformulaᵢ ℒₒᵣ ξ n) :
    T ⊢ τ₁ ▹ φ ↔ T ⊢ τ₂ ▹ φ := by
  have : 𝗶𝗣𝗔⁻ ⪯ T := Entailment.WeakerThan.ofSubset hT
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ T := fun σ h ↦ hT (.equal σ h)
  have key {t u : ClosedSemiterm ℒₒᵣ 0}
      (h : t.val (M := ℕ) ![] Empty.elim = u.val ![] Empty.elim) : T ⊢ ᵢ“!!t = !!u” :=
    Entailment.WeakerThan.pbl <| IntuitionisticPeanoMinus.provable_eq_trans
      (IntuitionisticPeanoMinus.provable_eq_numeral t) <|
      IntuitionisticPeanoMinus.provable_eq_symm <|
        h ▸ IntuitionisticPeanoMinus.provable_eq_numeral u
  exact ⟨Theoryᵢ.provable_replace hEQ (fun i ↦ key (hb i)) (fun x ↦ key (hf x)) φ,
    Theoryᵢ.provable_replace hEQ (fun i ↦ key (hb i).symm) (fun x ↦ key (hf x).symm) φ⟩

/-- A rewritten formula is slashed if and only if the formula is slashed under the values of the
rewriting. -/
@[grind =]
lemma slash_rew {n₁ n₂ : ℕ} {b₂ : Fin n₂ → ℕ} {f₂ : ξ₂ → ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (φ : Semiformulaᵢ ℒₒᵣ ξ₁ n₁) :
    T ∣[b₂|f₂] (ω ▹ φ) ↔
      T ∣[Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.bvar|
        Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.fvar] φ := by
  have key {m₁ m₂ : ℕ} {b₂ : Fin m₂ → ℕ} (ω : Rew ℒₒᵣ ξ₁ m₁ ξ₂ m₂)
      (φ : Semiformulaᵢ ℒₒᵣ ξ₁ m₁) :
      T ⊢ numeralRew b₂ f₂ ▹ (ω ▹ φ) ↔
        T ⊢ numeralRew (Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.bvar)
          (Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.fvar) ▹ φ := by
    rw [← TransitiveRewriting.comp_app]
    exact provable_rew_iff_of_val_eq hT (by simp [Rew.comp_app]) (by simp [Rew.comp_app]) φ
  match φ with
  | .rel r v => simpa only [rew_rel, slash_rel] using key ω (rel r v)
  | .falsum => exact Iff.rfl
  | .and φ ψ => exact and_congr (slash_rew ω φ) (slash_rew ω ψ)
  | .or φ ψ => exact or_congr (slash_rew ω φ) (slash_rew ω ψ)
  | .imp φ ψ =>
    exact and_congr (imp_congr (slash_rew ω φ) (slash_rew ω ψ)) (key ω (φ 🡒 ψ))
  | .all φ =>
    apply and_congr
    · apply forall_congr'
      intro m
      apply (slash_rew ω.q φ).trans
      apply iff_of_eq; congr 1 <;> funext i
      · cases i using Fin.cases <;> simp
      · simp
    · exact key ω (∀¹ φ)
  | .exs φ =>
    apply exists_congr; intro m
    apply (slash_rew ω.q φ).trans
    apply iff_of_eq; congr 1 <;> funext i
    · cases i using Fin.cases <;> simp
    · simp

@[simp, grind =]
lemma slash_substs {k : ℕ} (w : Fin k → Semiterm ℒₒᵣ ξ n) (φ : Semiformulaᵢ ℒₒᵣ ξ k) :
    T ∣[b|f] (φ ⇜ w) ↔
      T ∣[Semiterm.val (M := ℕ) b f ∘ w|f] φ := by
  simp [Rewriting.subst, slash_rew hT, Function.comp_def]

@[simp, grind =]
lemma slash_emb (φ : Semiformulaᵢ ℒₒᵣ Empty n) :
    T ∣[b|f] (Rewriting.emb (ξ := ξ) φ) ↔
      T ∣[b|Empty.elim] φ := by
  simp [Rewriting.emb, slash_rew hT, Function.comp_def, Empty.eq_elim]

@[simp, grind =]
lemma slash_free (a : ℕ) (f : ℕ → ℕ) (φ : Semipropositionᵢ ℒₒᵣ (n + 1)) :
    T ∣[b|a :>ₙ f] (Rewriting.free φ) ↔
      T ∣[b <: a|f] φ := by
  simp only [Rewriting.free, slash_rew hT, Function.comp_def, Rew.free_fvar, Semiterm.val_fvar,
    Nat.cases_succ]
  apply iff_of_eq; congr; funext x; cases x using Fin.lastCases <;> simp

@[simp, grind =]
lemma slash_shift (a : ℕ) (f : ℕ → ℕ) (φ : Semipropositionᵢ ℒₒᵣ n) :
    T ∣[b|a :>ₙ f] (Rewriting.shift φ) ↔ T ∣[b|f] φ := by
  simp [Rewriting.shift, slash_rew hT, Function.comp_def]

end

/-! ## Soundness -/

section

variable (hT : 𝗶𝗣𝗔⁻ ⊆ T)

include hT

/-- The axioms of `𝗶𝗣𝗔⁻` are slashed in a consistent theory containing `𝗶𝗣𝗔⁻`. -/
@[grind .]
lemma slash_of_mem_iPeanoMinus (hc : T ⊬ ⊥) {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) :
    T ∣[![]|Empty.elim] σ := by
  have hp : T ⊢ numeralRew ![] Empty.elim ▹ σ := by
    rw [numeralRew_nil_empty]
    exact Entailment.by_axm (hT hσ)
  cases hσ with
  | equal σ hσ =>
    cases hσ with
    | refl =>
      exact slash_all_of_provable (fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp
    | symm =>
      exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
        slash_of_provable_of_open hT hc (by simp)) hp
    | trans =>
      exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
        slash_all_of_provable fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp
    | funcExt g =>
      exact slash_allClosure_of_provable (fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp
    | relExt r =>
      exact slash_allClosure_of_provable (fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp
  | addEqOfLt =>
    apply slash_all_of_provable _ hp
    intro _ hp
    apply slash_all_of_provable _ hp
    intro c h
    constructor
    · intro hlt
      have hlt : c 1 < c 0 := by simpa using (slash_iff_eval_of_open hT hc (by simp)).mp hlt
      use c 0 - c 1
      apply (slash_iff_eval_of_open hT hc (by simp)).mpr
      simpa [-lt_succ_iff_le, Nat.add_sub_of_le hlt.le] using Nat.lt_succ_of_le (Nat.sub_le _ _)
    · exact h
  | zeroLtOne => exact slash_of_provable_of_open hT hc (by simp) hp
  | addZero | zeroLe | oneLeOfZeroLt | mulZero | mulOne | ltIrrefl =>
    exact slash_all_of_provable (fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp
  | addComm | mulComm | ltTri =>
    exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
      slash_of_provable_of_open hT hc (by simp)) hp
  | addAssoc | addLtAdd | mulAssoc | mulLtMul | distr | ltTrans =>
    exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
      slash_all_of_provable fun _ ↦ slash_of_provable_of_open hT hc (by simp)) hp

/-- A theory containing `𝗶𝗣𝗔⁻` is sound for the slash with respect to `LJ`.
- [TvD88] -/
theorem slash_sound {Γ Ξ} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (f : ℕ → ℕ) → (∀ φ ∈ Γ, T ∣[![]|f] φ) → Ξ.elim False (T ∣[![]|f] ·)
  | .identity R v, f, hΓ => hΓ _ (by simp)
  | .cut dφ d, f, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact slash_sound d f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using slash_sound dφ f hΓ⟩
  | .contraction d, f, hΓ =>
      slash_sound d f (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, f, hΓ =>
      slash_sound d f fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | .weakeningRight d, f, hΓ => (slash_sound d f hΓ).elim
  | .verum, f, _ => ⟨id, by simp⟩
  | .falsum, _, hΓ => hΓ (⊥ : Propositionᵢ ℒₒᵣ) (by simp)
  | .positiveImply d, f, hΓ => by
      constructor
      · intro hφ
        exact slash_sound d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · rw [numeralRew_nil]
        exact Theoryᵢ.provable_of_derivable _ (.of_lj d.positiveImply) fun γ hγ ↦
          numeralRew_nil f ▸ provable_of_slash (hΓ γ hγ)
  | .negativeImply dφ dψ, f, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact slash_sound dψ f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using hi.1 (slash_sound dφ f hΓ)⟩
  | .positiveAnd dφ dψ, f, hΓ => ⟨slash_sound dφ f hΓ, slash_sound dψ f hΓ⟩
  | .negativeAnd d, f, hΓ =>
      slash_sound d f (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom,
        Multiset.insert_eq_cons, Multiset.forall_mem_cons, slash_and, and_assoc] using hΓ)
  | .positiveOrLeft d, f, hΓ => Or.inl <| slash_sound d f hΓ
  | .positiveOrRight d, f, hΓ => Or.inr <| slash_sound d f hΓ
  | .negativeOr dφ dψ, f, hΓ => by
      obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      · exact slash_sound dφ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · exact slash_sound dψ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | .positiveForall (φ := φ) d, f, hΓ => by
      constructor
      · intro m
        have := slash_sound d (m :>ₙ f) fun χ hχ ↦ by
          rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa [slash_shift hT] using hΓ ψ hψ
        simpa [slash_free hT, Matrix.empty_eq, Matrix.constant_eq_singleton] using this
      · rw [numeralRew_nil]
        exact Theoryᵢ.provable_of_derivable _ (.of_lj d.positiveForall) fun γ hγ ↦
          numeralRew_nil f ▸ provable_of_slash (hΓ γ hγ)
  | .negativeForall (t := t) d, f, hΓ => by
      obtain ⟨hΓ, hAll⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact slash_sound d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by
        simpa [slash_substs hT, Matrix.constant_eq_singleton] using hAll.1 (t.val ![] f)⟩
  | .positiveExists (t := t) d, f, hΓ =>
      ⟨t.val ![] f, by
        simpa [slash_substs hT, Matrix.constant_eq_singleton] using slash_sound d f hΓ⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, f, hΓ => by
      obtain ⟨hΓ, m, hm⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      have hd := slash_sound d (m :>ₙ f) (fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with hχ | hχ
        · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa [slash_shift hT] using hΓ ψ hψ
        · have : χ = free φ := by simpa using hχ
          simpa [this, slash_free hT, Matrix.empty_eq, Matrix.constant_eq_singleton] using hm)
      cases Ξ with
      | none => exact hd
      | some ψ => simpa [slash_shift hT, LJ.Head.shift] using hd

/-- A theory containing `𝗶𝗣𝗔⁻` whose axioms are slashed slashes every theorem.
- [TvD88] -/
theorem slash_of_provable (hax : ∀ σ ∈ T, T ∣[![]|Empty.elim] σ) {σ : Sentenceᵢ ℒₒᵣ}
    (h : T ⊢ σ) : T ∣[![]|Empty.elim] σ := by
  obtain ⟨⟨Δ, hΔ, d⟩⟩ := h
  apply (slash_emb hT (f := fun _ : ℕ ↦ 0) σ).mp
  apply slash_sound hT d
  intro φ hφ
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hφ
  exact (slash_emb hT π).mpr <| hax π (hΔ π hπ)

/-! ## The disjunction and existence properties -/

section

variable (hax : T ⊬ ⊥ → ∀ σ ∈ T, T ∣[![]|Empty.elim] σ)

include hax

/-- The disjunction property of a theory containing `𝗶𝗣𝗔⁻` whose axioms are slashed if it is
consistent.
- [TvD88] -/
theorem provable_or_of_slash_axioms {φ ψ : Sentenceᵢ ℒₒᵣ} (h : T ⊢ φ ⋎ ψ) : T ⊢ φ ∨ T ⊢ ψ := by
  by_cases hc : T ⊢ ⊥
  · exact .inl <| Entailment.of_O hc
  · exact (slash_of_provable hT (hax hc) h).imp
      (fun h ↦ by simpa using provable_of_slash h)
      (fun h ↦ by simpa using provable_of_slash h)

/-- The existence property of a theory containing `𝗶𝗣𝗔⁻` whose axioms are slashed if it is
consistent.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_slash_axioms {φ : Semisentenceᵢ ℒₒᵣ 1} (h : T ⊢ ∃¹ φ) :
    ∃ n : ℕ, T ⊢ φ/[↑n] := by
  by_cases hc : T ⊢ ⊥
  · exact ⟨0, Entailment.of_O hc⟩
  obtain ⟨n, hn⟩ := slash_of_provable hT (hax hc) h
  use n
  have e : numeralRew (n :> ![]) Empty.elim ▹ φ = φ/[(↑n : ClosedSemiterm ℒₒᵣ 0)] := by
    unfold Rewriting.subst
    congr 2
    ext x
    · cases x using Fin.cases with
      | zero => simp
      | succ i => exact i.elim0
    · exact x.elim
  exact e ▸ provable_of_slash hn

end

/-! ## Induction axioms -/

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop} (hD : InductionSchemeᵢ ℒₒᵣ D ⊆ T)

include hD

private lemma slash_succIndᵢ {φ : Semiformulaᵢ ℒₒᵣ ℕ 1} (hφ : D φ) (f : ℕ → ℕ) :
    T ∣[![]|f] (succIndᵢ φ) := by
  have hp : T ⊢ numeralRew ![] f ▹ succIndᵢ φ := by
    rw [numeralRew_nil]
    exact provable_of_derivable _ (derivable_succInd hD hφ) (by simp)
  rw [succIndᵢ_eq] at hp ⊢
  apply And.intro _ hp
  intro h
  constructor
  · intro m
    induction m with
    | zero => simpa [slash_substs hT, Matrix.constant_eq_singleton] using h.1
    | succ m ih =>
      simpa [slash_substs hT, Matrix.constant_eq_singleton] using (h.2.1 m).1 ih
  · rw [LogicalConnective.HomClass.map_imply] at hp
    exact hp ⨀ provable_of_slash h

/-- The induction axioms of a theory containing `𝗶𝗣𝗔⁻` are slashed. -/
lemma slash_of_mem_inductionScheme {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ InductionSchemeᵢ ℒₒᵣ D) :
    T ∣[![]|Empty.elim] σ := by
  have hp : T ⊢ σ := Entailment.by_axm (hD hσ)
  obtain ⟨φ, hφ, rfl⟩ := hσ
  apply (slash_emb hT (f := fun _ : ℕ ↦ 0) _).mp
  rw [emb_univCl]
  apply slash_allClosure_of_provable
  · intro b _
    rw [slash_rew hT, Matrix.empty_eq (_ ∘ _ ∘ Semiterm.bvar)]
    exact slash_succIndᵢ hT hD hφ _
  · rwa [← emb_univCl, numeralRew_emb]

end

end Theoryᵢ

namespace Arithmetic

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop}

/-! ## `𝗶𝗣𝗔⁻` with an induction scheme -/

/-- The classical readings of the theorems of `𝗶𝗣𝗔⁻` with an induction scheme are true in `ℕ`. -/
@[grind →]
lemma models_nat_of_provable {σ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ) : ℕ↓[ℒₒᵣ] ⊧ σᶜ := by
  have : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⪯ 𝗛𝗔 := Entailment.WeakerThan.ofSubset <|
    Set.union_subset_union_right _ fun _ ⟨φ, _, e⟩ ↦ ⟨φ, trivial, e⟩
  exact HeytingArithmetic.models_toClassical_of_provable (Entailment.WeakerThan.pbl h) inferInstance

private lemma slash_axioms (hc : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊬ ⊥) :
    ∀ σ ∈ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D, (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D) ∣[![]|Empty.elim] σ :=
  fun _ hσ ↦ hσ.elim (Theoryᵢ.slash_of_mem_iPeanoMinus Set.subset_union_left hc)
    (Theoryᵢ.slash_of_mem_inductionScheme Set.subset_union_left Set.subset_union_right)

/-- The disjunction property of `𝗶𝗣𝗔⁻` with an induction scheme.
- [TvD88] -/
instance : Entailment.Disjunctive (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D) where
  disjunctive := Theoryᵢ.provable_or_of_slash_axioms Set.subset_union_left slash_axioms

/-- The existence property of `𝗶𝗣𝗔⁻` with an induction scheme.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_provable_exs {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ∃¹ φ) :
    ∃ n : ℕ, 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ φ/[↑n] :=
  Theoryᵢ.exists_provable_subst_numeral_of_slash_axioms Set.subset_union_left slash_axioms h

/-! ### Harrop hypotheses -/

section

variable {Γ : ArithmeticTheoryᵢ} (hΓ : ∀ σ ∈ Γ, σ.IsHarrop)

include hΓ

private lemma slash_axioms_of_isHarrop (hc : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊬ ⊥) :
    ∀ σ ∈ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ,
      (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ) ∣[![]|Empty.elim] σ := by
  have h₁ : 𝗶𝗣𝗔⁻ ⊆ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ :=
    Set.subset_union_left.trans Set.subset_union_left
  have h₂ : InductionSchemeᵢ ℒₒᵣ D ⊆ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ :=
    fun _ h ↦ .inl (.inr h)
  rintro σ ((hσ | hσ) | hσ)
  · exact Theoryᵢ.slash_of_mem_iPeanoMinus h₁ hc hσ
  · exact Theoryᵢ.slash_of_mem_inductionScheme h₁ h₂ hσ
  · exact Theoryᵢ.slash_of_isHarrop hc (hΓ σ hσ) <| by
      simpa using Entailment.by_axm (𝓢 := 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ)
        (Set.mem_union_right _ hσ)

/-- The disjunction property of `𝗶𝗣𝗔⁻` with an induction scheme under Harrop hypotheses. -/
theorem provable_or_of_isHarrop {φ ψ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊢ φ ⋎ ψ) :
    𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊢ φ ∨ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊢ ψ :=
  Theoryᵢ.provable_or_of_slash_axioms (Set.subset_union_left.trans Set.subset_union_left)
    (slash_axioms_of_isHarrop hΓ) h

/-- The existence property of `𝗶𝗣𝗔⁻` with an induction scheme under Harrop hypotheses. -/
theorem exists_provable_subst_numeral_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊢ ∃¹ φ) :
    ∃ n : ℕ, 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ Γ ⊢ φ/[↑n] :=
  Theoryᵢ.exists_provable_subst_numeral_of_slash_axioms
    (Set.subset_union_left.trans Set.subset_union_left) (slash_axioms_of_isHarrop hΓ) h

end

section

variable {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ.IsHarrop)

include hσ

/-- The disjunction property of `𝗶𝗣𝗔⁻` with an induction scheme under a Harrop hypothesis. -/
theorem provable_imp_or_of_isHarrop {φ ψ : Sentenceᵢ ℒₒᵣ}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 φ ⋎ ψ) :
    𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 φ ∨ 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 ψ := by
  have hΓ : ∀ τ ∈ ({σ} : ArithmeticTheoryᵢ), τ.IsHarrop := by simpa
  have e : adjoin σ (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D) = 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ {σ} :=
    Set.union_singleton.symm
  have h₁ : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ {σ} ⊢ φ ⋎ ψ := e ▸ Entailment.Deduction.inv h
  exact (provable_or_of_isHarrop hΓ h₁).imp
    (fun h ↦ Entailment.deduction (e ▸ h))
    (fun h ↦ Entailment.deduction (e ▸ h))

/-- The existence property of `𝗶𝗣𝗔⁻` with an induction scheme under a Harrop hypothesis. -/
theorem exists_provable_imp_subst_numeral_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 ∃¹ φ) :
    ∃ n : ℕ, 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 φ/[↑n] := by
  have hΓ : ∀ τ ∈ ({σ} : ArithmeticTheoryᵢ), τ.IsHarrop := by simpa
  have e : adjoin σ (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D) = 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ {σ} :=
    Set.union_singleton.symm
  have h₁ : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ∪ {σ} ⊢ ∃¹ φ := e ▸ Entailment.Deduction.inv h
  exact (exists_provable_subst_numeral_of_isHarrop hΓ h₁).imp
    fun _ h ↦ Entailment.deduction (e ▸ h)

/-- The independence of premise rule of `𝗶𝗣𝗔⁻` with an induction scheme, for a Harrop premise. -/
theorem provable_exs_imp_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ σ 🡒 ∃¹ φ) :
    𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ D ⊢ ∃¹ ((σ/[] : Semisentenceᵢ ℒₒᵣ 1) 🡒 φ) := by
  obtain ⟨n, hn⟩ := exists_provable_imp_subst_numeral_of_isHarrop hσ h
  apply Theoryᵢ.provable_exs_of_provable_subst ↑n
  simpa [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst] using hn

end

end Arithmetic

namespace Arithmetic.HeytingArithmetic

instance (F : ArithmeticSentence → Prop) : 𝗛𝗔.ClassicalSoundOn F where
  sound h _ := by simpa using models_nat_of_provable h

/-- The disjunction property of `𝗛𝗔`.
- [TvD88] -/
instance : Entailment.Disjunctive 𝗛𝗔 :=
  inferInstanceAs <| Entailment.Disjunctive (𝗶𝗣𝗔⁻ ∪ InductionSchemeᵢ ℒₒᵣ fun _ ↦ True)

/-- The existence property of `𝗛𝗔`.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_provable_exs {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔 ⊢ ∃¹ φ) : ∃ n : ℕ, 𝗛𝗔 ⊢ φ/[↑n] :=
  Arithmetic.exists_provable_subst_numeral_of_provable_exs h

/-! ### Harrop hypotheses -/

section

variable {Γ : ArithmeticTheoryᵢ} (hΓ : ∀ σ ∈ Γ, σ.IsHarrop)

include hΓ

/-- The disjunction property of `𝗛𝗔` under Harrop hypotheses.
- [TvD88] -/
theorem provable_or_of_isHarrop {φ ψ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ∪ Γ ⊢ φ ⋎ ψ) :
    𝗛𝗔 ∪ Γ ⊢ φ ∨ 𝗛𝗔 ∪ Γ ⊢ ψ :=
  Arithmetic.provable_or_of_isHarrop hΓ h

/-- The existence property of `𝗛𝗔` under Harrop hypotheses.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔 ∪ Γ ⊢ ∃¹ φ) : ∃ n : ℕ, 𝗛𝗔 ∪ Γ ⊢ φ/[↑n] :=
  Arithmetic.exists_provable_subst_numeral_of_isHarrop hΓ h

end

section

variable {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ.IsHarrop)

include hσ

/-- The disjunction property of `𝗛𝗔` under a Harrop hypothesis.
- [TvD88] -/
theorem provable_imp_or_of_isHarrop {φ ψ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ 🡒 φ ⋎ ψ) :
    𝗛𝗔 ⊢ σ 🡒 φ ∨ 𝗛𝗔 ⊢ σ 🡒 ψ :=
  Arithmetic.provable_imp_or_of_isHarrop hσ h

/-- The existence property of `𝗛𝗔` under a Harrop hypothesis.
- [TvD88] -/
theorem exists_provable_imp_subst_numeral_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔 ⊢ σ 🡒 ∃¹ φ) : ∃ n : ℕ, 𝗛𝗔 ⊢ σ 🡒 φ/[↑n] :=
  Arithmetic.exists_provable_imp_subst_numeral_of_isHarrop hσ h

/-- The independence of premise rule of `𝗛𝗔`, for a Harrop premise such as a negation.
- [TvD88] -/
theorem provable_exs_imp_of_isHarrop {φ : Semisentenceᵢ ℒₒᵣ 1} (h : 𝗛𝗔 ⊢ σ 🡒 ∃¹ φ) :
    𝗛𝗔 ⊢ ∃¹ ((σ/[] : Semisentenceᵢ ℒₒᵣ 1) 🡒 φ) :=
  Arithmetic.provable_exs_imp_of_isHarrop hσ h

end

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
