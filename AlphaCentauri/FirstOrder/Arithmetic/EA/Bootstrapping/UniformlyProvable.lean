module

public import AlphaCentauri.FirstOrder.Arithmetic.EA.Bootstrapping.Provable
/-! # Internal provability with proofs bounded on bounded arguments in models of `𝗘𝗔` -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic
namespace EA

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] {k m : ℕ}

lemma matrixToVec_locallyDelta0 {f : Fin m → (Fin k → V) → V}
    (hf : ∀ i, LocallyDelta0Function (f i)) :
    LocallyDelta0Function fun v ↦ matrixToVec fun i ↦ f i v := by
  induction m with
  | zero => simpa using LocallyDelta0Function.const (k := k) (0 : V)
  | succ m ih =>
    simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def] using
      LocallyDelta0Function.adjoin.comp₂ (hf 0) (ih fun i ↦ hf i.succ)

namespace Bootstrapping

open FFL.FirstOrder Arithmetic Theory.ElementaryPresented

lemma substNumerals_locallyDelta0 (c : V) {f : Fin m → (Fin k → V) → V}
    (hf : ∀ i, LocallyDelta0Function (f i)) :
    LocallyDelta0Function fun v ↦ substNumerals c fun i ↦ f i v :=
  (subst_locallyDelta0 (L := ℒₒᵣ)).comp₂
    (matrixToVec_locallyDelta0 fun i ↦ numeral_locallyDelta0.comp₁ (hf i))
    (LocallyDelta0Function.const c)

lemma modusPonensSize_locallyDelta0 {A B : (Fin k → V) → V} (hA : LocallyDelta0Function A)
    (hB : LocallyDelta0Function B) :
    LocallyDelta0Function fun v ↦ modusPonensSize ℒₒᵣ (A v) (B v) := by
  have hmax := LocallyDelta0Function.max (V := V)
  have hnb := (neg_locallyDelta0 (L := ℒₒᵣ)).comp₁ hB
  exact hmax.comp₂ ((imp_locallyDelta0 (L := ℒₒᵣ)).comp₂ hA hB) <| hmax.comp₂ hA <|
    hmax.comp₂ hB <| hmax.comp₂ (qqAnd_locallyDelta0.comp₂ hA hnb) hnb

variable {T : ArithmeticTheory} [T.ElementaryPresented]

lemma proof_locallyDelta0 : LocallyDelta0Rel (Proof (V := V) T) :=
  ((LocallyDelta0.eq (fstIdx_locallyDelta0.comp₁ (LocallyDelta0Function.var 0))
    (LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.var 1))).and
      ((derivation_locallyDelta0 (T := T)).pred_comp (LocallyDelta0Function.var 0))).of_iff
      fun v ↦ by
    simp [Proof, DerivationOf, singleton_def]

variable (T) in
/-- For each bound on the arguments, the formulas `A v` with `P v` have proofs in `T` below a
common bound. -/
def UniformlyProvable (P : (Fin k → V) → Prop) (A : (Fin k → V) → V) : Prop :=
  ∀ X : V, ∃ N : V, ∀ v, (∀ i, v i ≤ X) → P v → ∃ d ≤ N, Proof T d (A v)

private lemma exists_le_all (v : Fin k → V) : ∃ X, ∀ i, v i ≤ X := by
  induction k with
  | zero =>
    use 0
    exact finZeroElim
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih (Matrix.vecTail v)
    use v 0 + X
    intro i
    cases i using Fin.cases with
    | zero => exact le_self_add
    | succ i => exact le_trans (hX i) le_add_self

namespace UniformlyProvable

variable {P P' : (Fin k → V) → Prop} {A B : (Fin k → V) → V}

lemma provable (h : UniformlyProvable T P A) {v : Fin k → V} (hv : P v) : Provable T (A v) := by
  obtain ⟨X, hX⟩ := exists_le_all v
  obtain ⟨N, hN⟩ := h X
  obtain ⟨d, -, hd⟩ := hN v hX hv
  use d

lemma of_provable {σ : V} (h : Provable T σ) : UniformlyProvable T P fun _ ↦ σ := by
  obtain ⟨d, hd⟩ := h
  intro X
  use d
  intro v _ _
  use d

lemma mono (h : UniformlyProvable T P A) (hP : ∀ v, P' v → P v) : UniformlyProvable T P' A := by
  intro X
  obtain ⟨N, hN⟩ := h X
  use N
  intro v hv hPv
  exact hN v hv (hP v hPv)

lemma congr (h : UniformlyProvable T P A) (e : ∀ v, P v → A v = B v) :
    UniformlyProvable T P B := by
  intro X
  obtain ⟨N, hN⟩ := h X
  use N
  intro v hv hPv
  rw [← e v hPv]
  exact hN v hv hPv

lemma cases (Q : (Fin k → V) → Prop) (h₁ : UniformlyProvable T (fun v ↦ P v ∧ Q v) A)
    (h₂ : UniformlyProvable T (fun v ↦ P v ∧ ¬Q v) A) : UniformlyProvable T P A := by
  intro X
  obtain ⟨N₁, hN₁⟩ := h₁ X
  obtain ⟨N₂, hN₂⟩ := h₂ X
  use max N₁ N₂
  intro v hv hPv
  by_cases hQ : Q v
  · obtain ⟨d, hdN, hd⟩ := hN₁ v hv ⟨hPv, hQ⟩
    exact ⟨d, le_max_of_le_left hdN, hd⟩
  · obtain ⟨d, hdN, hd⟩ := hN₂ v hv ⟨hPv, hQ⟩
    exact ⟨d, le_max_of_le_right hdN, hd⟩

lemma comp {l : ℕ} {P : (Fin l → V) → Prop} {A : (Fin l → V) → V}
    (h : UniformlyProvable T P A) {f : Fin l → (Fin k → V) → V}
    (hf : ∀ i, LocallyDelta0Function (f i)) :
    UniformlyProvable T (fun v ↦ P fun i ↦ f i v) fun v ↦ A fun i ↦ f i v := by
  intro X
  choose Y hY using fun i ↦ (hf i).bounded X
  obtain ⟨Z, hZ⟩ := exists_le_all Y
  obtain ⟨N, hN⟩ := h Z
  use N
  intro v hv hPv
  exact hN _ (fun i ↦ le_trans (hY i v hv) (hZ i)) hPv

lemma modusPonens (hS : ∀ X, ∃ Y, ∀ v, (∀ i, v i ≤ X) → modusPonensSize ℒₒᵣ (A v) (B v) ≤ Y)
    (hA : ∀ v, P v → IsFormula ℒₒᵣ (A v)) (hB : ∀ v, P v → IsFormula ℒₒᵣ (B v))
    (h₁ : UniformlyProvable T P fun v ↦ imp ℒₒᵣ (A v) (B v)) (h₂ : UniformlyProvable T P A) :
    UniformlyProvable T P B := by
  intro X
  obtain ⟨N₁, hN₁⟩ := h₁ X
  obtain ⟨N₂, hN₂⟩ := h₂ X
  obtain ⟨S, hS⟩ := hS X
  set n := max (max N₁ N₂) (max S 2)
  use Exp.exp (Exp.exp (n + 22))
  intro v hv hPv
  obtain ⟨d₁, hd₁N, hd₁⟩ := hN₁ v hv hPv
  obtain ⟨d₂, hd₂N, hd₂⟩ := hN₂ v hv hPv
  use modusPonensCode ℒₒᵣ d₁ d₂ (A v) (B v)
  constructor
  · apply modusPonensCode_le_exp_exp (le_max_of_le_right (le_max_right S 2))
      (le_max_of_le_right (le_max_of_le_left (hS v hv)))
    · exact le_exp_exp (le_max_of_le_left (le_max_of_le_left hd₁N))
    · exact le_exp_exp (le_max_of_le_left (le_max_of_le_right hd₂N))
  · exact derivationOf_modusPonensCode (hA v hPv) (hB v hPv) hd₁ hd₂

lemma specialize {p t : (Fin k → V) → V}
    (hS : ∀ X, ∃ Y, ∀ v, (∀ i, v i ≤ X) → specializeSize ℒₒᵣ (p v) (t v) ≤ Y)
    (hp : ∀ v, P v → IsSemiformula ℒₒᵣ 1 (p v)) (ht : ∀ v, P v → IsTerm ℒₒᵣ (t v))
    (h : UniformlyProvable T P fun v ↦ ^∀ p v) :
    UniformlyProvable T P fun v ↦ substs1 ℒₒᵣ (t v) (p v) := by
  intro X
  obtain ⟨N, hN⟩ := h X
  obtain ⟨S, hS⟩ := hS X
  set n := max N (max S 2)
  use Exp.exp (Exp.exp (n + 20))
  intro v hv hPv
  obtain ⟨d, hdN, hd⟩ := hN v hv hPv
  use specializeCode ℒₒᵣ d (p v) (t v)
  constructor
  · exact specializeCode_le_exp_exp (le_max_of_le_right (le_max_right S 2))
      (le_max_of_le_right (le_max_of_le_left (hS v hv))) (le_exp_exp (le_max_of_le_left hdN))
  · exact derivationOf_specializeCode (hp v hPv) (ht v hPv) hd

/-- The instances by numerals of a theorem of `T`. -/
lemma substNumerals_of_provable (φ : ArithmeticSemisentence m) (h : T ⊢ ∀¹* φ)
    {f : Fin m → (Fin k → V) → V} (hf : ∀ i, LocallyDelta0Function (f i)) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ f i v := by
  induction m with
  | zero =>
    have (v : Fin k → V) : substNumerals ((⌜φ⌝ : ℕ) : V) (fun i ↦ f i v) = ((⌜φ⌝ : ℕ) : V) := by
      rw [substNumerals, matrixToVec_nil,
        subst_eq_self (by simpa using isSemiformula_natCast_quote (V := V) φ) (by simp) (by simp)]
    simp only [this]
    exact of_provable (provable_natCast_quote_of_provable h)
  | succ m ih =>
    set p : (Fin k → V) → V := fun v ↦
      subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (f i.succ v))) ((⌜φ⌝ : ℕ) : V)
    have hall := ih (∀¹ φ) h (f := fun i ↦ f i.succ) fun i ↦ hf i.succ
    simp only [substNumerals_natCast_quote_all] at hall
    have hp (v) : IsSemiformula ℒₒᵣ 1 (p v) := isSemiformula_subst_qVec_numerals φ _
    have e (v) : substs1 ℒₒᵣ (numeral (f 0 v)) (p v) =
        substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ f i v := by
      rw [substs1_subst_qVec_numerals]
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
    simp only [← e]
    apply specialize _ (fun v _ ↦ hp v) (fun v _ ↦ numeral_semiterm 0 _) hall
    -- The codes in the specialization are bounded by locally `𝚺ᴬ₀` functions.
    have h₁ := substNumerals_locallyDelta0 (V := V) ((⌜φ⌝ : ℕ) : V) hf
    have h₂ := substNumerals_locallyDelta0 (V := V) ((⌜∀¹ φ⌝ : ℕ) : V) fun i ↦ hf i.succ
    have h₃ := (neg_locallyDelta0 (L := ℒₒᵣ)).comp₁ h₂
    have h₄ := (neg_locallyDelta0 (L := ℒₒᵣ)).comp₁ h₁
    have h₅ := numeral_locallyDelta0.comp₁ (hf 0)
    intro X
    obtain ⟨Y₁, hY₁⟩ := h₁.bounded X
    obtain ⟨Y₂, hY₂⟩ := h₂.bounded X
    obtain ⟨Y₃, hY₃⟩ := h₃.bounded X
    obtain ⟨Y₄, hY₄⟩ := h₄.bounded X
    obtain ⟨Y₅, hY₅⟩ := h₅.bounded X
    use max Y₁ (max Y₂ (max Y₃ (max Y₃ (max Y₄ Y₅))))
    intro v hv
    have hall' : ^∀ p v = substNumerals ((⌜∀¹ φ⌝ : ℕ) : V) fun i ↦ f i.succ v :=
      (substNumerals_natCast_quote_all φ _).symm
    have hb₃ : ^∃ neg ℒₒᵣ (p v) ≤ Y₃ := by
      rw [← neg_all (hp v).isUFormula, hall']
      exact hY₃ v hv
    have hb₃' : neg ℒₒᵣ (p v) ≤ Y₃ := le_trans (le_iff_lt_succ.mp (le_pair_right _ _)).le hb₃
    have hb₄ : neg ℒₒᵣ (substs1 ℒₒᵣ (numeral (f 0 v)) (p v)) ≤ Y₄ := by
      rw [e]
      exact hY₄ v hv
    exact max_le_max (e v ▸ hY₁ v hv) <| max_le_max (hall' ▸ hY₂ v hv) <| max_le_max hb₃ <|
      max_le_max hb₃' <| max_le_max hb₄ (hY₅ v hv)

lemma modusPonens_substNumerals {φ ψ : ArithmeticSemisentence m}
    {f : Fin m → (Fin k → V) → V} (hf : ∀ i, LocallyDelta0Function (f i))
    (h₁ : UniformlyProvable T P fun v ↦ substNumerals ((⌜φ 🡒 ψ⌝ : ℕ) : V) fun i ↦ f i v)
    (h₂ : UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ f i v) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜ψ⌝ : ℕ) : V) fun i ↦ f i v := by
  simp only [substNumerals_natCast_quote_imply] at h₁
  exact modusPonens (modusPonensSize_locallyDelta0 (substNumerals_locallyDelta0 _ hf)
    (substNumerals_locallyDelta0 _ hf)).bounded
    (fun _ _ ↦ isFormula_substNumerals_natCast_quote φ _)
    (fun _ _ ↦ isFormula_substNumerals_natCast_quote ψ _) h₁ h₂

lemma of_provable_imp {φ ψ : ArithmeticSemisentence m} (h : T ⊢ ∀¹* (φ 🡒 ψ))
    {f : Fin m → (Fin k → V) → V} (hf : ∀ i, LocallyDelta0Function (f i))
    (hφ : UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ f i v) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜ψ⌝ : ℕ) : V) fun i ↦ f i v :=
  modusPonens_substNumerals hf (substNumerals_of_provable _ h hf) hφ

lemma of_provable_imp₂ {φ ψ χ : ArithmeticSemisentence m} (h : T ⊢ ∀¹* (φ 🡒 ψ 🡒 χ))
    {f : Fin m → (Fin k → V) → V} (hf : ∀ i, LocallyDelta0Function (f i))
    (hφ : UniformlyProvable T P fun v ↦ substNumerals ((⌜φ⌝ : ℕ) : V) fun i ↦ f i v)
    (hψ : UniformlyProvable T P fun v ↦ substNumerals ((⌜ψ⌝ : ℕ) : V) fun i ↦ f i v) :
    UniformlyProvable T P fun v ↦ substNumerals ((⌜χ⌝ : ℕ) : V) fun i ↦ f i v :=
  modusPonens_substNumerals hf (of_provable_imp h hf hφ) hψ

/-- If `A (0, p⃗)` is uniformly provable when `Q p⃗`, and so is `A (y, p⃗) → A (y + 1, p⃗)` when
`P (y, p⃗)`, then so is `A (y, p⃗)` when `Q p⃗` and `P (z, p⃗)` for all `z < y`. -/
lemma chain {Q : (Fin k → V) → Prop} {P : (Fin (k + 1) → V) → Prop} {A : (Fin (k + 1) → V) → V}
    (hA : LocallyDelta0Function A) (hAf : ∀ v, IsFormula ℒₒᵣ (A v))
    (h₀ : UniformlyProvable T Q fun p ↦ A (0 :> p))
    (hs : UniformlyProvable T P fun v ↦ imp ℒₒᵣ (A v) (A ((v 0 + 1) :> (v ·.succ)))) :
    UniformlyProvable T (fun v ↦ Q (v ·.succ) ∧ ∀ y < v 0, P (y :> (v ·.succ))) A := by
  have hA' : LocallyDelta0Function fun v : Fin (k + 1) → V ↦ A ((v 0 + 1) :> (v ·.succ)) :=
    hA.comp_cons (LocallyDelta0Function.add_one (LocallyDelta0Function.var 0))
      fun j ↦ LocallyDelta0Function.var j.succ
  intro X
  obtain ⟨N₀, hN₀⟩ := h₀ X
  obtain ⟨Nₛ, hNₛ⟩ := hs X
  obtain ⟨S, hS⟩ := (modusPonensSize_locallyDelta0 hA hA').bounded X
  set n₀ := max (max N₀ Nₛ) (max S 2)
  use Exp.exp (Exp.exp (22 * X + n₀))
  intro v hv hP
  set p : Fin k → V := fun i ↦ v i.succ
  have hp : ∀ i, p i ≤ X := fun i ↦ hv i.succ
  -- Induction on `y ≤ v 0`, the bound growing by `22` in the double exponent at each step.
  have key : ∀ y, y ≤ v 0 → ∃ d ≤ Exp.exp (Exp.exp (22 * y + n₀)), Proof T d (A (y :> p)) := by
    intro y
    induction y using LocallyDelta0Pred.succ_induction with
    | definable =>
      have hB := LocallyDelta0Function.exp_exp_mul_add (V := V) (k := 1) 22
        (LocallyDelta0Function.var 0) (LocallyDelta0Function.const n₀)
      have hAp : LocallyDelta0Function fun u : Fin 2 → V ↦ A (u 1 :> p) :=
        hA.comp_cons (LocallyDelta0Function.var 1) fun j ↦ LocallyDelta0Function.const (p j)
      have hprf := proof_locallyDelta0 (T := T).comp₂ (LocallyDelta0Function.var 0) hAp
      exact (LocallyDelta0.imp (LocallyDelta0.le (LocallyDelta0Function.var 0)
        (LocallyDelta0Function.const (v 0))) (LocallyDelta0.bexs_le_function hB hprf)).of_iff
        fun w ↦ by simp
    | zero =>
      intro _
      obtain ⟨d, hdN, hd⟩ := hN₀ p hp hP.1
      use d
      constructor
      · apply le_exp_exp
        simp only [mul_zero, zero_add]
        exact le_trans hdN (le_trans (le_max_left N₀ Nₛ) (le_max_left _ _))
      · exact hd
    | succ y ih =>
      intro hy
      have hyv : y < v 0 := lt_of_lt_of_le (lt_add_one y) hy
      obtain ⟨d, hdB, hd⟩ := ih hyv.le
      have hyX : ∀ i, (y :> p) i ≤ X := by
        intro i
        cases i using Fin.cases with
        | zero => exact le_trans hyv.le (hv 0)
        | succ i => exact hp i
      obtain ⟨e, heN, he⟩ := hNₛ (y :> p) hyX (hP.2 y hyv)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at he
      have hn : n₀ ≤ 22 * y + n₀ := le_add_self
      use modusPonensCode ℒₒᵣ e d (A (y :> p)) (A ((y + 1) :> p))
      constructor
      · have hS' := hS (y :> p) hyX
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hS'
        apply le_trans (modusPonensCode_le_exp_exp (n := 22 * y + n₀)
          (le_trans (le_max_of_le_right (le_max_right S 2)) hn)
          (le_trans hS' (le_trans (le_max_of_le_right (le_max_left S 2)) hn))
          (le_exp_exp (le_trans heN (le_trans (le_max_of_le_left (le_max_right N₀ Nₛ)) hn))) hdB)
        exact exp_exp_le_of_le (le_of_eq (by rw [mul_add, mul_one, add_right_comm]))
      · exact derivationOf_modusPonensCode (hAf _) (hAf _) he hd
  have hvp : (v 0 :> p) = v := by
    funext i
    cases i using Fin.cases <;> rfl
  obtain ⟨d, hdB, hd⟩ := key (v 0) le_rfl
  rw [hvp] at hd
  have h22 : 22 * v 0 ≤ 22 * X := mul_le_mul_of_nonneg_left (hv 0) (by simp)
  exact ⟨d, le_trans hdB (exp_exp_le_of_le (add_le_add h22 le_rfl)), hd⟩

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
private lemma fun_cons_apply {l : ℕ} (F : (Fin l → V) → V) (G : Fin k → (Fin l → V) → V)
    (v : Fin l → V) : (fun i ↦ (Fin.cons F G : Fin (k + 1) → (Fin l → V) → V) i v) =
      (F v :> fun j ↦ G j v) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- If `A (0, p⃗)` is uniformly provable, so is `A (1, p⃗)` when `P (0, p⃗)`, and so is
`A (y, p⃗) → A (y + 1, p⃗)` when `0 < y` and `P (y, p⃗)`, then so is `A (y, p⃗)` when
`P (z, p⃗)` for all `z < y`. -/
lemma chain_of_pos {P : (Fin (k + 1) → V) → Prop} {A : (Fin (k + 1) → V) → V}
    (hA : LocallyDelta0Function A) (hAf : ∀ v, IsFormula ℒₒᵣ (A v))
    (h₀ : UniformlyProvable T (fun _ ↦ True) fun p ↦ A (0 :> p))
    (h₁ : UniformlyProvable T (fun p ↦ P (0 :> p)) fun p ↦ A (1 :> p))
    (hs : UniformlyProvable T (fun v ↦ 0 < v 0 ∧ P v) fun v ↦
      imp ℒₒᵣ (A v) (A ((v 0 + 1) :> (v ·.succ)))) :
    UniformlyProvable T (fun v ↦ ∀ y < v 0, P (y :> (v ·.succ))) A := by
  have htail : ∀ j : Fin k, LocallyDelta0Function fun v : Fin (k + 1) → V ↦ v j.succ :=
    fun j ↦ LocallyDelta0Function.var j.succ
  have hA' : LocallyDelta0Function fun v : Fin (k + 1) → V ↦ A ((v 0 + 1) :> (v ·.succ)) :=
    hA.comp_cons (LocallyDelta0Function.add_one (LocallyDelta0Function.var 0)) htail
  have hs' := (hs.comp (f := Fin.cons (fun v ↦ v 0 + 1) fun j v ↦ v j.succ) (Fin.cases
    (LocallyDelta0Function.add_one (LocallyDelta0Function.var 0)) htail)).mono
    (P' := fun v ↦ P ((v 0 + 1) :> (v ·.succ))) fun v h ↦ by
      rw [fun_cons_apply]
      exact ⟨by simp, h⟩
  have hchain := chain hA' (fun _ ↦ hAf _) (h₁.congr fun p _ ↦ by simp)
    (hs'.congr fun v _ ↦ by rw [fun_cons_apply])
  apply cases fun v ↦ v 0 = 0
  · apply (h₀.comp (f := fun j v ↦ v j.succ) htail).mono (fun _ _ ↦ trivial) |>.congr
    intro v hv
    congr 1
    funext i
    cases i using Fin.cases <;> simp [hv.2]
  · have hsub : LocallyDelta0Function fun v : Fin (k + 1) → V ↦ v 0 - 1 :=
      LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.var 0) (LocallyDelta0Function.const 1)
    apply (hchain.comp (f := Fin.cons (fun v ↦ v 0 - 1) fun j v ↦ v j.succ)
      (Fin.cases hsub htail)).mono (fun v hv ↦ ?_) |>.congr
    · intro v hv
      have : v 0 - 1 + 1 = v 0 := sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hv.2))
      rw [fun_cons_apply]
      congr 1
      funext i
      cases i using Fin.cases <;> simp [this]
    · have : v 0 - 1 + 1 = v 0 := sub_add_self_of_le (pos_iff_one_le.mp (pos_iff_ne_zero.mpr hv.2))
      rw [fun_cons_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
      constructor
      · exact hv.1 0 (pos_iff_ne_zero.mpr hv.2)
      · intro y hy
        exact hv.1 (y + 1) (this ▸ add_lt_add_left hy 1)

lemma exists_le {P : (Fin (k + 1) → V) → Prop} {A : (Fin k → V) → V} {b : (Fin k → V) → V}
    (hb : LocallyDelta0Function b) (h : UniformlyProvable T P fun w ↦ A (w ·.succ)) :
    UniformlyProvable T (fun v ↦ ∃ x ≤ b v, P (x :> v)) A := by
  intro X
  obtain ⟨Y, hY⟩ := hb.bounded X
  obtain ⟨N, hN⟩ := h (max X Y)
  use N
  intro v hv hP
  obtain ⟨x, hx, hP⟩ := hP
  have hxv : ∀ i, (x :> v) i ≤ max X Y := by
    intro i
    cases i using Fin.cases with
    | zero => exact le_max_of_le_right (le_trans hx (hY v hv))
    | succ i => exact le_max_of_le_left (hv i)
  simpa using hN (x :> v) hxv hP

end UniformlyProvable

end Bootstrapping

end EA
end FFL.FirstOrder.Arithmetic
