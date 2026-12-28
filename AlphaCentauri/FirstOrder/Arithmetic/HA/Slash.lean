module

public import AlphaCentauri.FirstOrder.Arithmetic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Numeral
public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Eq
public import Foundation.Logic.Disjunctive

@[expose] public section
/-!
# The Kleene–Aczel slash and the disjunction and existence properties of Heyting arithmetic

`𝓢 ∣[b|f] φ` is the Kleene–Aczel slash of a formula `φ` under the assignment `b`, `f` of natural
numbers to its variables, relative to provability in `𝓢`. The systems `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]` with `D`
closed under rewriting of free variables are sound for the slash, and have the disjunction property
and the existence property; in particular, so does `𝗛𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting

namespace InductionCalculus

variable {𝓢 : InductionCalculus} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ : ℕ} {b : Fin n → ℕ} {f : ξ → ℕ}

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

/-! ## The slash -/

/-- The Kleene–Aczel slash of a formula under an assignment of natural numbers to its variables,
relative to provability in `𝓢`.
- [TvD88] -/
def Slash (𝓢 : InductionCalculus) {ξ : Type*} :
    {n : ℕ} → (Fin n → ℕ) → (ξ → ℕ) → Semiformulaᵢ ℒₒᵣ ξ n → Prop
  | _, _, _, .falsum => False
  | _, b, f, .rel r v => 𝓢 ⊢ numeralRew b f ▹ rel r v
  | _, b, f, .and φ ψ => Slash 𝓢 b f φ ∧ Slash 𝓢 b f ψ
  | _, b, f, .or φ ψ => Slash 𝓢 b f φ ∨ Slash 𝓢 b f ψ
  | _, b, f, .imp φ ψ => (Slash 𝓢 b f φ → Slash 𝓢 b f ψ) ∧ 𝓢 ⊢ numeralRew b f ▹ (φ 🡒 ψ)
  | _, b, f, .all φ => (∀ m : ℕ, Slash 𝓢 (m :> b) f φ) ∧ 𝓢 ⊢ numeralRew b f ▹ (∀¹ φ)
  | _, b, f, .exs φ => ∃ m : ℕ, Slash 𝓢 (m :> b) f φ

@[inherit_doc]
scoped[FFL.FirstOrder.Arithmetic]
  notation:45 𝓢:46 " ∣[" b "|" f "] " φ:46 =>
  FFL.FirstOrder.Arithmetic.InductionCalculus.Slash 𝓢 b f φ

@[simp, grind .]
lemma slash_falsum : ¬𝓢 ∣[b|f] ⊥ := id

@[simp, grind =]
lemma slash_rel {k : ℕ} {r : (ℒₒᵣ).Rel k} {v : Fin k → Semiterm ℒₒᵣ ξ n} :
    𝓢 ∣[b|f] (rel r v) ↔ 𝓢 ⊢ numeralRew b f ▹ rel r v := Iff.rfl

@[simp, grind =]
lemma slash_and {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    𝓢 ∣[b|f] (φ ⋏ ψ) ↔ 𝓢 ∣[b|f] φ ∧ 𝓢 ∣[b|f] ψ := Iff.rfl

@[simp, grind =]
lemma slash_or {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    𝓢 ∣[b|f] (φ ⋎ ψ) ↔ 𝓢 ∣[b|f] φ ∨ 𝓢 ∣[b|f] ψ := Iff.rfl

@[simp, grind =]
lemma slash_imply {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} :
    𝓢 ∣[b|f] (φ 🡒 ψ) ↔
      (𝓢 ∣[b|f] φ → 𝓢 ∣[b|f] ψ) ∧ 𝓢 ⊢ numeralRew b f ▹ (φ 🡒 ψ) := Iff.rfl

@[simp, grind =]
lemma slash_all {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    𝓢 ∣[b|f] (∀¹ φ) ↔
      (∀ m : ℕ, 𝓢 ∣[m :> b|f] φ) ∧ 𝓢 ⊢ numeralRew b f ▹ (∀¹ φ) := Iff.rfl

@[simp, grind =]
lemma slash_exs {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} :
    𝓢 ∣[b|f] (∃¹ φ) ↔ ∃ m : ℕ, 𝓢 ∣[m :> b|f] φ := Iff.rfl

/-- A slashed formula has a provable instance. -/
@[grind →]
lemma provable_of_slash {φ : Semiformulaᵢ ℒₒᵣ ξ n} (h : 𝓢 ∣[b|f] φ) :
    𝓢 ⊢ numeralRew b f ▹ φ := by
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
    exact provable_exs_of_provable_subst ↑m (by simpa using ih hm)

section

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop}

/-- The classical readings of the theorems of `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]` are true in `ℕ`. -/
@[grind →]
lemma models_nat_of_provable {σ : Sentenceᵢ ℒₒᵣ} (h : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ σ) :
    ℕ↓[ℒₒᵣ] ⊧ σᶜ := by
  obtain ⟨d⟩ := h
  have := d.sound (M := ℕ) (PeanoMinus.models_iff_toClassical.mp inferInstance)
    (fun φ _ ↦ models_succInd φᶜ) (fun _ ↦ 0) (by simp)
  simpa using this

/-- An instance of an open formula is provable if and only if the classical reading of the
formula is true in `ℕ`. -/
@[grind =]
lemma provable_numeralRew_iff_eval_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ numeralRew b f ▹ φ ↔ φᶜ.Eval (M := ℕ) b f := by
  constructor
  · intro h
    exact (models_toClassical_numeralRew φ).mp (models_nat_of_provable h)
  · intro h
    exact provable_of_open_of_models (fun _ h ↦ h) (by simpa using hφ)
      ((models_toClassical_numeralRew φ).mpr h)

/-- The slash of an open formula is the truth of its classical reading in `ℕ`. -/
@[grind =]
lemma slash_iff_eval_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|f] φ ↔ φᶜ.Eval (M := ℕ) b f := by
  induction φ using Semiformulaᵢ.rec' with
  | hRel r v => exact provable_numeralRew_iff_eval_of_open hφ
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ hφ.1, ihψ hφ.2]
  | hOr φ ψ ihφ ihψ => simp [ihφ hφ.1, ihψ hφ.2]
  | hImp φ ψ ihφ ihψ =>
    rw [slash_imply, ihφ hφ.1, ihψ hφ.2, provable_numeralRew_iff_eval_of_open hφ,
      Semiformula.eval_toClassical_imp,
      and_self]
  | hAll => simp at hφ
  | hExs => simp at hφ

/-- An open formula with a provable instance is slashed. -/
@[grind .]
lemma slash_of_provable_of_open {φ : Semiformulaᵢ ℒₒᵣ ξ n} (hφ : φ.Open)
    (h : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ numeralRew b f ▹ φ) : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|f] φ :=
  (slash_iff_eval_of_open hφ).mpr <| (provable_numeralRew_iff_eval_of_open hφ).mp h

end

/-- A universal formula with a provable instance is slashed, provided that its body is slashed
whenever it has a provable instance. -/
@[grind .]
lemma slash_all_of_provable {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)}
    (H : ∀ b : Fin (n + 1) → ℕ, 𝓢 ⊢ numeralRew b f ▹ φ → 𝓢 ∣[b|f] φ)
    (h : 𝓢 ⊢ numeralRew b f ▹ (∀¹ φ)) : 𝓢 ∣[b|f] (∀¹ φ) := by
  constructor
  · intro m
    apply H
    rw [Rewriting.app_all] at h
    simpa using provable_subst_of_provable_all h ↑m
  · exact h

/-- A universal closure with a provable instance is slashed, provided that its body is slashed
whenever it has a provable instance. -/
@[grind .]
lemma slash_allClosure_of_provable {k : ℕ} {φ : Semiformulaᵢ ℒₒᵣ ξ k} {b : Fin 0 → ℕ}
    (H : ∀ b : Fin k → ℕ, 𝓢 ⊢ numeralRew b f ▹ φ → 𝓢 ∣[b|f] φ)
    (h : 𝓢 ⊢ numeralRew b f ▹ (∀¹* φ)) : 𝓢 ∣[b|f] (∀¹* φ) := by
  induction k with
  | zero => exact H b h
  | succ k ih => exact ih (φ := ∀¹ φ) (fun _ ↦ slash_all_of_provable H) h

/-! ## Invariance and substitution -/

section

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop} [RewriteClosedᵢ D]

/-- Instances of a formula at closed terms of equal values are equiprovable. -/
@[grind .]
lemma provable_rew_iff_of_val_eq {τ₁ τ₂ : Rew ℒₒᵣ ξ n Empty 0}
    (hb : ∀ i, (τ₁ #i).val (M := ℕ) ![] Empty.elim = (τ₂ #i).val ![] Empty.elim)
    (hf : ∀ x, (τ₁ &x).val (M := ℕ) ![] Empty.elim = (τ₂ &x).val ![] Empty.elim)
    (φ : Semiformulaᵢ ℒₒᵣ ξ n) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ τ₁ ▹ φ ↔ 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ τ₂ ▹ φ := by
  have h𝓢 : 𝗶𝗣𝗔⁻ ⊆ (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]).theory := fun _ h ↦ h
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]).theory := fun σ h ↦ .equal σ h
  have key {t u : ClosedSemiterm ℒₒᵣ 0}
      (h : t.val (M := ℕ) ![] Empty.elim = u.val ![] Empty.elim) :
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ ᵢ“!!t = !!u” :=
    provable_eq_trans h𝓢 (provable_eq_numeral h𝓢 t) <|
      provable_eq_symm h𝓢 <| h ▸ provable_eq_numeral h𝓢 u
  exact ⟨provable_replace hEQ (fun i ↦ key (hb i)) (fun x ↦ key (hf x)) φ,
    provable_replace hEQ (fun i ↦ key (hb i).symm) (fun x ↦ key (hf x).symm) φ⟩

/-- A rewritten formula is slashed if and only if the formula is slashed under the values of the
rewriting. -/
@[grind =]
lemma slash_rew {n₁ n₂ : ℕ} {b₂ : Fin n₂ → ℕ} {f₂ : ξ₂ → ℕ} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (φ : Semiformulaᵢ ℒₒᵣ ξ₁ n₁) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b₂|f₂] (ω ▹ φ) ↔
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.bvar|
        Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.fvar] φ := by
  have key {m₁ m₂ : ℕ} {b₂ : Fin m₂ → ℕ} (ω : Rew ℒₒᵣ ξ₁ m₁ ξ₂ m₂)
      (φ : Semiformulaᵢ ℒₒᵣ ξ₁ m₁) :
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ numeralRew b₂ f₂ ▹ (ω ▹ φ) ↔
        𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ numeralRew (Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.bvar)
          (Semiterm.val (M := ℕ) b₂ f₂ ∘ ω ∘ Semiterm.fvar) ▹ φ := by
    rw [← TransitiveRewriting.comp_app]
    exact provable_rew_iff_of_val_eq (by simp [Rew.comp_app]) (by simp [Rew.comp_app]) φ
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
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|f] (φ ⇜ w) ↔
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[Semiterm.val (M := ℕ) b f ∘ w|f] φ := by
  simp [Rewriting.subst, slash_rew, Function.comp_def]

@[simp, grind =]
lemma slash_emb (φ : Semiformulaᵢ ℒₒᵣ Empty n) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|f] (Rewriting.emb (ξ := ξ) φ) ↔
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|Empty.elim] φ := by
  simp [Rewriting.emb, slash_rew, Function.comp_def, Empty.eq_elim]

@[simp, grind =]
lemma slash_free (a : ℕ) (f : ℕ → ℕ) (φ : Semipropositionᵢ ℒₒᵣ (n + 1)) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|a :>ₙ f] (Rewriting.free φ) ↔
      𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b <: a|f] φ := by
  simp only [Rewriting.free, slash_rew, Function.comp_def, Rew.free_fvar, Semiterm.val_fvar,
    Nat.cases_succ]
  apply iff_of_eq; congr; funext x; cases x using Fin.lastCases <;> simp

@[simp, grind =]
lemma slash_shift (a : ℕ) (f : ℕ → ℕ) (φ : Semipropositionᵢ ℒₒᵣ n) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|a :>ₙ f] (Rewriting.shift φ) ↔ 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[b|f] φ := by
  simp [Rewriting.shift, slash_rew, Function.comp_def]

end

/-! ## Soundness -/

section

variable {D : Semiformulaᵢ ℒₒᵣ ℕ 1 → Prop}

/-- The axioms of `𝗶𝗣𝗔⁻` are slashed. -/
@[grind .]
lemma slash_of_mem_iPeanoMinus {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[![]|Empty.elim] σ := by
  have hp : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ numeralRew ![] Empty.elim ▹ σ := by
    rw [numeralRew_nil_empty]
    exact provable_of_mem hσ
  cases hσ with
  | equal σ hσ =>
    cases hσ with
    | refl =>
      exact slash_all_of_provable (fun _ ↦ slash_of_provable_of_open (by simp)) hp
    | symm =>
      exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
        slash_of_provable_of_open (by simp)) hp
    | trans =>
      exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
        slash_all_of_provable fun _ ↦ slash_of_provable_of_open (by simp)) hp
    | funcExt g =>
      exact slash_allClosure_of_provable (fun _ ↦ slash_of_provable_of_open (by simp)) hp
    | relExt r =>
      exact slash_allClosure_of_provable (fun _ ↦ slash_of_provable_of_open (by simp)) hp
  | addEqOfLt =>
    apply slash_all_of_provable _ hp
    intro _ hp
    apply slash_all_of_provable _ hp
    intro c h
    constructor
    · intro hlt
      have hlt : c 1 < c 0 := by simpa using (slash_iff_eval_of_open (by simp)).mp hlt
      use c 0 - c 1
      apply (slash_iff_eval_of_open (by simp)).mpr
      simpa [-lt_succ_iff_le, Nat.add_sub_of_le hlt.le] using Nat.lt_succ_of_le (Nat.sub_le _ _)
    · exact h
  | zeroLtOne => exact slash_of_provable_of_open (by simp) hp
  | addZero | zeroLe | oneLeOfZeroLt | mulZero | mulOne | ltIrrefl =>
    exact slash_all_of_provable (fun _ ↦ slash_of_provable_of_open (by simp)) hp
  | addComm | mulComm | ltTri =>
    exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
      slash_of_provable_of_open (by simp)) hp
  | addAssoc | addLtAdd | mulAssoc | mulLtMul | distr | ltTrans =>
    exact slash_all_of_provable (fun _ ↦ slash_all_of_provable fun _ ↦
      slash_all_of_provable fun _ ↦ slash_of_provable_of_open (by simp)) hp

variable [RewriteClosedᵢ D]

/-- `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]` is sound for the slash.
- [TvD88] -/
theorem Derivation.slash_sound {Γ Ξ} :
    (d : Γ ⊢ᴵ[𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]]! Ξ) → (f : ℕ → ℕ) → (∀ φ ∈ Γ, 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[![]|f] φ) →
      Ξ.elim False (𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[![]|f] ·)
  | .axm h, f, _ => (slash_emb _).mpr <| slash_of_mem_iPeanoMinus h
  | .ind (Γ := Γ) φ hφ t d₀ d, f, hΓ => by
      suffices ∀ m, 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[![m]|f] φ by
        simpa [Matrix.constant_eq_singleton] using this (t.val ![] f)
      intro m
      induction m with
      | zero => simpa [Matrix.constant_eq_singleton] using slash_sound d₀ f hΓ
      | succ m ih =>
        have := slash_sound d (m :>ₙ f) fun χ hχ ↦ by
          rcases Multiset.mem_add.mp hχ with hχ | hχ
          · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
            simpa using hΓ ψ hψ
          · obtain rfl : χ = free φ := by simpa using hχ
            simpa [Matrix.empty_eq, Matrix.constant_eq_singleton] using ih
        simpa [Semiterm.val_operator, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton,
          Matrix.empty_eq] using this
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
  | .verum, f, _ => slash_of_provable_of_open (by simp) <| by
      simp
  | .falsum, _, hΓ => hΓ (⊥ : Propositionᵢ ℒₒᵣ) (by simp)
  | .positiveImply d, f, hΓ => by
      constructor
      · intro hφ
        exact slash_sound d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · rw [numeralRew_nil]
        exact provable_of_derivable _ ⟨d.positiveImply⟩ fun γ hγ ↦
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
          simpa using hΓ ψ hψ
        simpa [Matrix.empty_eq, Matrix.constant_eq_singleton] using this
      · rw [numeralRew_nil]
        exact provable_of_derivable _ ⟨d.positiveForall⟩ fun γ hγ ↦
          numeralRew_nil f ▸ provable_of_slash (hΓ γ hγ)
  | .negativeForall (t := t) d, f, hΓ => by
      obtain ⟨hΓ, hAll⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact slash_sound d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by
        simpa [Matrix.constant_eq_singleton] using hAll.1 (t.val ![] f)⟩
  | .positiveExists (t := t) d, f, hΓ =>
      ⟨t.val ![] f, by simpa [Matrix.constant_eq_singleton] using slash_sound d f hΓ⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, f, hΓ => by
      obtain ⟨hΓ, m, hm⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      have hd := slash_sound d (m :>ₙ f) (fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with hχ | hχ
        · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa using hΓ ψ hψ
        · have : χ = free φ := by simpa using hχ
          simpa [this, Matrix.empty_eq, Matrix.constant_eq_singleton] using hm)
      cases Ξ with
      | none => exact hd
      | some ψ => simpa [LJ.Head.shift] using hd

/-- Every theorem of `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]` is slashed. -/
@[grind →]
theorem slash_of_provable {σ : Sentenceᵢ ℒₒᵣ} (h : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ σ) :
    𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ∣[![]|Empty.elim] σ := by
  obtain ⟨d⟩ := h
  exact (slash_emb (f := fun _ : ℕ ↦ 0) σ).mp <| d.slash_sound (fun _ ↦ 0) (by simp)

/-! ## The disjunction and existence properties -/

/-- The disjunction property of `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]`.
- [TvD88] -/
instance : Entailment.Disjunctive 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] where
  disjunctive h := (slash_of_provable h).imp
    (fun h ↦ by simpa using provable_of_slash h)
    (fun h ↦ by simpa using provable_of_slash h)

/-- The existence property of `𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D]`.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_provable_exs {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ ∃¹ φ) : ∃ n : ℕ, 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, D] ⊢ φ/[↑n] := by
  obtain ⟨n, hn⟩ := slash_of_provable h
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

end InductionCalculus

namespace HeytingArithmetic

instance (F : ArithmeticSentence → Prop) : 𝗛𝗔.ClassicalSoundOn F where
  sound h _ := by
    simpa using InductionCalculus.models_nat_of_provable (provable_iff.mp h)

/-- The disjunction property of `𝗛𝗔`.
- [TvD88] -/
instance : Entailment.Disjunctive 𝗛𝗔 where
  disjunctive h := (Entailment.disjunctive (provable_iff.mp h)).imp
    provable_iff.mpr provable_iff.mpr

/-- The existence property of `𝗛𝗔`.
- [TvD88] -/
theorem exists_provable_subst_numeral_of_provable_exs {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : 𝗛𝗔 ⊢ ∃¹ φ) : ∃ n : ℕ, 𝗛𝗔 ⊢ φ/[↑n] :=
  (InductionCalculus.exists_provable_subst_numeral_of_provable_exs (provable_iff.mp h)).imp
    fun _ ↦ provable_iff.mpr

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
