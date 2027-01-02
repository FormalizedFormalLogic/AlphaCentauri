module

public import Foundation.FirstOrder.Arithmetic.IOpen.Basic
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex

/-!
# Prenex sentences of arithmetic

Prenex normal forms of arithmetic sentences in models of fragments of arithmetic, and the closure
of `PrenexDefinable` under the logical operations.
-/

@[expose] public section

namespace FFL.FirstOrder
namespace Semiterm

lemma val_comp_vecCons {L : Language} {M : Type*} [Tarski.Structure L M] {ξ : Type*}
    {k n : ℕ} (e : Fin n → M) (f : ξ → M) (t : Semiterm L ξ n) (w : Fin k → Semiterm L ξ n) :
    (fun i ↦ Semiterm.val e f ((t :> w) i)) =
      Semiterm.val e f t :> fun i ↦ Semiterm.val e f (w i) :=
  funext <| Fin.cases rfl fun _ ↦ rfl

end Semiterm

namespace Bounding.Prenex

open Arithmetic

variable {ξ : Type*}

/-- `φ` as a prenex formula of a level `t ≥ s`, with vacuous outermost quantifiers. -/
def raise {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s n : ℕ} (φ : ℬ.Prenex Γ s ξ n) {t : ℕ}
    (h : s ≤ t) : ℬ.Prenex Γ t ξ n :=
  Nat.leRec φ (fun _ _ ψ ↦ ψ.succ) h

lemma models_raise {L : Language} {ℬ : Bounding L} {Γ : Polarity} {s n : ℕ} {M : Type*}
    [Tarski.Structure L M] [Nonempty M] {f : ξ → M} (φ : ℬ.Prenex Γ s ξ n) {t : ℕ} (h : s ≤ t)
    (e : Fin n → M) : Semiformula.Eval e f (φ.raise h).val ↔ Semiformula.Eval e f φ.val := by
  induction t, h using Nat.le_induction with
  | base => simp [raise]
  | succ t h ih =>
    rw [raise, Nat.leRec_succ _ _ h]
    exact (models_succ _ e).trans ih

/-- `φ` with its first two free variables replaced by the two components of a single one. -/
def contract : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 2) → ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 1)
  | Γ, 0, n, φ =>
    bexs ‘#0 + 1’ <| bexs ‘#1 + 1’ <|
      (⟨⟨Rew.embSubsts ![#2, #1, #0] ▹ pairDef.val,
          (Hierarchy.zero_iff_bounded.mp pairDef.sigma_prop).rew _⟩⟩ :
        ℬ[<, ℒₒᵣ].Prenex Γ 0 ξ (n + 3)) ⋏
        φ.rew (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ.succ))
  | 𝚺, _ + 1, _, φ =>
    ((contract (φ.sigmaInv.rew (Rew.subst (#2 :> #0 :> #1 :> fun i ↦ #i.succ.succ.succ)))).rew
      (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ))).sigma
  | 𝚷, _ + 1, _, φ =>
    ((contract (φ.piInv.rew (Rew.subst (#2 :> #0 :> #1 :> fun i ↦ #i.succ.succ.succ)))).rew
      (Rew.subst (#1 :> #0 :> fun i ↦ #i.succ.succ))).pi

/-- The conjunction of two prenex formulas of the same polarity and level, with the two
existential quantifiers at each `𝚺` level merged by pairing. -/
def pairAnd : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => φ ⋏ ψ
  | 𝚺, _ + 1, _, φ, ψ =>
    (contract (pairAnd (φ.sigmaInv.rew (Rew.subst (#0 :> fun i ↦ #i.succ.succ)))
      (ψ.sigmaInv.rew (Rew.subst (#1 :> fun i ↦ #i.succ.succ))))).sigma
  | 𝚷, _ + 1, _, φ, ψ => (pairAnd φ.piInv ψ.piInv).pi

/-- The disjunction of two prenex formulas of the same polarity and level, with the two
universal quantifiers at each `𝚷` level merged by pairing. -/
def pairOr : {Γ : Polarity} → {s n : ℕ} →
    ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n → ℬ[<, ℒₒᵣ].Prenex Γ s ξ n
  | _, 0, _, φ, ψ => φ ⋎ ψ
  | 𝚺, _ + 1, _, φ, ψ => (pairOr φ.sigmaInv ψ.sigmaInv).sigma
  | 𝚷, _ + 1, _, φ, ψ =>
    (contract (pairOr (φ.piInv.rew (Rew.subst (#0 :> fun i ↦ #i.succ.succ)))
      (ψ.piInv.rew (Rew.subst (#1 :> fun i ↦ #i.succ.succ))))).pi

/-- The existential quantification of a prenex `𝚺 (s + 1)` formula, with its two outermost
existential quantifiers merged by pairing. -/
def pairExs {s n : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ n :=
  (contract φ.sigmaInv).sigma

/-- The universal quantification of a prenex `𝚷 (s + 1)` formula, with its two outermost
universal quantifiers merged by pairing. -/
def pairAll {s n : ℕ} (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ n :=
  (contract φ.piInv).pi

variable {Γ : Polarity} {s n : ℕ} {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]
  {f : ξ → V}

lemma eval_contract (φ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ (n + 2)) (z : V) (e : Fin n → V) :
    Semiformula.Eval (z :> e) f (contract φ).val ↔
      Semiformula.Eval (π₁ z :> π₂ z :> e) f φ.val := by
  induction s generalizing Γ n with
  | zero =>
    simp only [val, Nat.add_zero, contract, and_zero, bexs_zero, Rew.finitary2, Rew.bShift_bvar,
      Fin.succ_one_eq_two, Rew.finitary0, Fin.succ_zero_eq_one, Polarity.quantItr_zero,
      Semiformula.eval_bexs, Semiformula.eval_operator, Matrix.comp₂, Semiterm.val_bvar,
      Matrix.cons_val_zero, Semiterm.val_operator, Matrix.cons_val_one, Matrix.comp₀,
      Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one, Tarski.Structure.Add.add,
      Tarski.Structure.lt_iff_lt, Matrix.cons_val_fin_one, Arithmetic.lt_succ_iff_le,
      Matrix.cons_app_two, LogicalConnective.HomClass.map_and, Semiformula.eval_embSubsts,
      Matrix.comp₃, HierarchySymbol.Defined.iff, LogicalConnective.Prop.and_eq]
    simp only [Prenex.rew, Rew.qpow_zero, Bounding.Semiformula.val_rew, Semiformula.eval_rew,
      Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
      Semiterm.val_comp_vecCons]
    constructor
    · rintro ⟨a, -, b, -, rfl, hφ⟩
      simpa using hφ
    · intro hφ
      use π₁ z, pi₁_le_self z, π₂ z, pi₂_le_self z, by simp, hφ
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [contract, models_sigma, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        Semiterm.val_bvar, Matrix.cons_val, Matrix.cons_val_succ, ih, ← models_sigmaInv]
    · simp only [contract, models_pi, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        Semiterm.val_bvar, Matrix.cons_val, Matrix.cons_val_succ, ih, ← models_piInv]

lemma eval_pairAnd (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (e : Fin n → V) :
    Semiformula.Eval e f (pairAnd φ ψ).val ↔
      Semiformula.Eval e f φ.val ∧ Semiformula.Eval e f ψ.val := by
  induction s generalizing Γ n with
  | zero => simp [pairAnd, Prenex.val]
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [pairAnd, models_sigma, eval_contract, ih, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        models_sigmaInv φ, models_sigmaInv ψ]
      constructor
      · rintro ⟨z, ha, hb⟩
        exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        use ⟪a, b⟫
        and_intros <;> simpa
    · simp only [pairAnd, models_pi, ih, models_piInv φ, models_piInv ψ, forall_and]

lemma eval_pairOr (φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s ξ n) (e : Fin n → V) :
    Semiformula.Eval e f (pairOr φ ψ).val ↔
      Semiformula.Eval e f φ.val ∨ Semiformula.Eval e f ψ.val := by
  induction s generalizing Γ n with
  | zero => simp [pairOr, Prenex.val]
  | succ s ih =>
    rcases Γ with _ | _
    · simp only [pairOr, models_sigma, ih, models_sigmaInv φ, models_sigmaInv ψ, exists_or]
    · simp only [pairOr, models_pi, eval_contract, ih, val_rew, Semiformula.eval_rew,
        Function.comp_def, Rew.subst_bvar, Rew.subst_fvar, Semiterm.val_fvar,
        Semiterm.val_comp_vecCons,
        models_piInv φ, models_piInv ψ]
      constructor
      · intro h
        by_contra! hn
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hn
        rcases h ⟪a, b⟫ with h | h
        · exact ha (by simpa using h)
        · exact hb (by simpa using h)
      · rintro (h | h) z
        · exact Or.inl <| h _
        · exact Or.inr <| h _

lemma eval_pairExs (φ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (s + 1) ξ (n + 1)) (e : Fin n → V) :
    Semiformula.Eval e f (pairExs φ).val ↔ ∃ x, Semiformula.Eval (x :> e) f φ.val := by
  simp only [pairExs, models_sigma, eval_contract, models_sigmaInv φ]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨x, y, h⟩
    use ⟪y, x⟫
    simpa using h

lemma eval_pairAll (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (s + 1) ξ (n + 1)) (e : Fin n → V) :
    Semiformula.Eval e f (pairAll φ).val ↔ ∀ x, Semiformula.Eval (x :> e) f φ.val := by
  simp only [pairAll, models_pi, eval_contract, models_piInv φ]
  constructor
  · intro h x y
    simpa using h ⟪y, x⟫
  · intro h z
    exact h _ _

end Bounding.Prenex

namespace Bounding.Hierarchy

open Arithmetic

/-- A `𝚺ᴬ₁` formula `φ(x⃗)` has a bounded matrix `φ₀(w, x⃗)` such that `φ₀(w, x⃗)` implies `φ(x⃗)`
in every structure and `φ(x⃗)` implies `∃ w, φ₀(w, x⃗)` in every model of `𝗕𝚺₁`. -/
lemma exists_strictSigma1_matrix {n : ℕ} {φ : ArithmeticSemisentence n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : ∃ φ₀ : ℬ[<, ℒₒᵣ].Semisentence (n + 1),
      (∀ (V : Type) [ORingStructure V] (w : V) (e : Fin n → V), φ₀.val.Evalb (w :> e) → φ.Evalb e) ∧
      (∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁] (e : Fin n → V),
        φ.Evalb e → ∃ w, φ₀.val.Evalb (w :> e)) := by
  replace h : ∃ Γ s, Γ = 𝚺 ∧ s = 1 ∧ ℬ[<, ℒₒᵣ].Hierarchy Γ s φ := ⟨_, _, rfl, rfl, h⟩
  obtain ⟨Γ, s, hΓ, hs, h⟩ := h
  induction h with
  | bounded Γ s n h =>
    use ⟨Rew.bShift ▹ _, h.rew _⟩
    constructor
    · intro V _ w e hw
      simpa using hw
    · intro V _ _ e he
      use 0
      simpa using he
  | and _ _ ihφ ihψ =>
    obtain ⟨φ₀, hφM, hφC⟩ := ihφ hΓ hs
    obtain ⟨ψ₀, hψM, hψC⟩ := ihψ hΓ hs
    use ⟨“w. (∃ a < w, !φ₀.val a ⋯) ∧ (∃ b < w, !ψ₀.val b ⋯)”, (zero_iff_bounded (Γ := 𝚺)).mp <| by
      simp [Hierarchy.zero_iff_bounded.mpr φ₀.bounded, Hierarchy.zero_iff_bounded.mpr ψ₀.bounded]⟩
    constructor
    · intro V _ w e hw
      obtain ⟨⟨a, -, ha⟩, ⟨b, -, hb⟩⟩ : (∃ a < w, φ₀.val.Evalb (a :> e)) ∧
          ∃ b < w, ψ₀.val.Evalb (b :> e) := by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using hw
      simpa using And.intro (hφM V a e ha) (hψM V b e hb)
    · intro V _ _ e he
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁)
      obtain ⟨h₁, h₂⟩ : _ ∧ _ := by simpa using he
      obtain ⟨a, ha⟩ := hφC V e h₁
      obtain ⟨b, hb⟩ := hψC V e h₂
      use a + b + 1
      suffices (∃ x < a + b + 1, φ₀.val.Evalb (x :> e)) ∧
          ∃ x < a + b + 1, ψ₀.val.Evalb (x :> e) by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using this
      exact ⟨⟨a, lt_of_le_of_lt le_self_add (lt_add_one _), ha⟩,
        ⟨b, lt_of_le_of_lt le_add_self (lt_add_one _), hb⟩⟩
  | or _ _ ihφ ihψ =>
    obtain ⟨φ₀, hφM, hφC⟩ := ihφ hΓ hs
    obtain ⟨ψ₀, hψM, hψC⟩ := ihψ hΓ hs
    use ⟨φ₀.val ⋎ ψ₀.val, .or φ₀.bounded ψ₀.bounded⟩
    constructor
    · intro V _ w e hw
      simpa using (show _ ∨ _ by simpa using hw).imp (hφM V w e) (hψM V w e)
    · intro V _ _ e he
      rcases (show _ ∨ _ by simpa using he) with he | he
      · obtain ⟨w, hw⟩ := hφC V e he
        use w
        simp [hw]
      · obtain ⟨w, hw⟩ := hψC V e he
        use w
        simp [hw]
  | @ball Γ s n R ψ t hR ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨ψ₀, hψM, hψC⟩ := ih hΓ hs
    use ⟨“w. ∀ x < !!(Rew.bShift u), ∃ a < w, !ψ₀.val a x ⋯”, (zero_iff_bounded (Γ := 𝚺)).mp <| by
      simp [Hierarchy.zero_iff_bounded.mpr ψ₀.bounded]⟩
    constructor
    · intro V _ w e hw
      replace hw : ∀ x < u.val e Empty.elim, ∃ a < w, ψ₀.val.Evalb (a :> x :> e) := by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using hw
      suffices ∀ x < u.val e Empty.elim, ψ.Evalb (x :> e) by simpa using this
      intro x hx
      obtain ⟨a, -, ha⟩ := hw x hx
      exact hψM V a (x :> e) ha
    · intro V _ _ e he
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁)
      replace he : ∀ x < u.val e Empty.elim, ψ.Evalb (x :> e) := by simpa using he
      have hR : 𝚺ᴬ₁.DefinableRel fun x a : V ↦ ψ₀.val.Evalb (a :> x :> e) :=
        ((definable_of_hierarchy ((Hierarchy.zero_iff_bounded (Γ := 𝚺)).mpr ψ₀.bounded |>.accum 𝚺)
          (Empty.elim : Empty → V)).retractiont (#1 :> #0 :> fun i ↦ &(e i))).of_iff fun v ↦ by
            simp [Semiterm.val_comp_vecCons]
      obtain ⟨w, hw⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) (n := 1) hR _
        fun x hx ↦ hψC V (x :> e) (he x hx)
      use w
      simpa [Function.comp_def, Semiterm.val_comp_vecCons] using hw
  | @bexs Γ s n R ψ t hR ht _ ih =>
    obtain rfl : R = Semiformula.Operator.LT.lt := Set.mem_singleton_iff.mp hR
    obtain ⟨u, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨ψ₀, hψM, hψC⟩ := ih hΓ hs
    use ⟨“w. ∃ x < !!(Rew.bShift u), !ψ₀.val w x ⋯”, (zero_iff_bounded (Γ := 𝚺)).mp <| by
      simp [Hierarchy.zero_iff_bounded.mpr ψ₀.bounded]⟩
    constructor
    · intro V _ w e hw
      obtain ⟨x, hx, h⟩ : ∃ x < u.val e Empty.elim, ψ₀.val.Evalb (w :> x :> e) := by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using hw
      simpa using ⟨x, hx, hψM V w (x :> e) h⟩
    · intro V _ _ e he
      obtain ⟨x, hx, h⟩ : ∃ x < u.val e Empty.elim, ψ.Evalb (x :> e) := by simpa using he
      obtain ⟨w, hw⟩ := hψC V (x :> e) h
      use w
      simpa [Function.comp_def, Semiterm.val_comp_vecCons] using ⟨x, hx, hw⟩
  | @exs s n ψ _ ih =>
    obtain ⟨ψ₀, hψM, hψC⟩ := ih rfl hs
    use ⟨“w. ∃ x < w, ∃ a < w, !ψ₀.val a x ⋯”, (zero_iff_bounded (Γ := 𝚺)).mp <| by
      simp [Hierarchy.zero_iff_bounded.mpr ψ₀.bounded]⟩
    constructor
    · intro V _ w e hw
      obtain ⟨x, -, a, -, h⟩ : ∃ x < w, ∃ a < w, ψ₀.val.Evalb (a :> x :> e) := by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using hw
      simpa using ⟨x, hψM V a (x :> e) h⟩
    · intro V _ _ e he
      have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺₁)
      obtain ⟨x, h⟩ : ∃ x, ψ.Evalb (x :> e) := by simpa using he
      obtain ⟨a, ha⟩ := hψC V (x :> e) h
      use x + a + 1
      suffices ∃ y < x + a + 1, ∃ b < x + a + 1, ψ₀.val.Evalb (b :> y :> e) by
        simpa [Function.comp_def, Semiterm.val_comp_vecCons] using this
      use x
      and_intros
      · exact lt_of_le_of_lt le_self_add (lt_add_one _)
      · use a
        exact ⟨lt_of_le_of_lt le_add_self (lt_add_one _), ha⟩
  | all => simp at hΓ
  | pi => simp at hΓ
  | @sigma s n ψ h =>
    obtain rfl : s = 0 := by omega
    use ⟨ψ, Hierarchy.zero_iff_bounded.mp h⟩
    constructor
    · intro V _ w e hw
      simpa using ⟨w, hw⟩
    · intro V _ _ e he
      simpa using he
  | dummy_sigma => simp at hs
  | dummy_pi => simp at hΓ

end Bounding.Hierarchy

namespace Arithmetic

namespace PrenexDefinable

variable {V : Type*} [ORingStructure V] {Γ : Polarity} {s k : ℕ} {P Q : (Fin k → V) → Prop}

lemma of_lt {t : ℕ} (hP : PrenexDefinable Γ s P) (h : s < t) (Γ' : Polarity) :
    PrenexDefinable Γ' t P := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, H⟩ := hφ.exists_eval_iff_of_lt Γ' h
  exact ⟨ψ, hψ, fun v ↦ (H V v id).symm.trans (hP v)⟩

lemma of_definable_zero (hP : 𝚺ᴬ₀.Definable P) : PrenexDefinable Γ s P := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ, H⟩ :=
    Bounding.PrenexHierarchy.exists_eval_iff_of_deltaZero φ.sigma_prop Γ s
  exact ⟨ψ, hψ, fun v ↦ (H V v id).symm.trans hφ.iff⟩

lemma not (hP : PrenexDefinable Γ s P) : PrenexDefinable Γ.alt s fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, hφ.neg, fun v ↦ by simpa using not_congr (hP v)⟩

lemma retraction {l : ℕ} (hP : PrenexDefinable Γ s P) (f : Fin k → Fin l) :
    PrenexDefinable Γ s fun v : Fin l → V ↦ P (v ∘ f) := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨φ ⇜ fun i ↦ #(f i), hφ.rew _, fun v ↦ by simpa [Function.comp_def] using hP (v ∘ f)⟩

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

lemma and (hP : PrenexDefinable Γ s P) (hQ : PrenexDefinable Γ s Q) :
    PrenexDefinable Γ s fun v ↦ P v ∧ Q v := by
  obtain ⟨_, ⟨φ, rfl⟩, hP⟩ := hP
  obtain ⟨_, ⟨ψ, rfl⟩, hQ⟩ := hQ
  exact ⟨(φ.pairAnd ψ).val, Bounding.Prenex.val_prenexHierarchy,
    fun v ↦ (Bounding.Prenex.eval_pairAnd φ ψ v).trans (and_congr (hP v) (hQ v))⟩

lemma or (hP : PrenexDefinable Γ s P) (hQ : PrenexDefinable Γ s Q) :
    PrenexDefinable Γ s fun v ↦ P v ∨ Q v := by
  obtain ⟨_, ⟨φ, rfl⟩, hP⟩ := hP
  obtain ⟨_, ⟨ψ, rfl⟩, hQ⟩ := hQ
  exact ⟨(φ.pairOr ψ).val, Bounding.Prenex.val_prenexHierarchy,
    fun v ↦ (Bounding.Prenex.eval_pairOr φ ψ v).trans (or_congr (hP v) (hQ v))⟩

lemma exs {P : (Fin (k + 1) → V) → Prop} (hP : PrenexDefinable 𝚺 (s + 1) P) :
    PrenexDefinable 𝚺 (s + 1) fun v : Fin k → V ↦ ∃ x, P (x :> v) := by
  obtain ⟨_, ⟨φ, rfl⟩, hP⟩ := hP
  exact ⟨φ.pairExs.val, Bounding.Prenex.val_prenexHierarchy,
    fun v ↦ (Bounding.Prenex.eval_pairExs φ v).trans (exists_congr fun x ↦ hP (x :> v))⟩

end

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s]

lemma of_definable_of_models_IBroadSigma (hP : Γᴬ_[s].Definable P) : PrenexDefinable Γ s P := by
  rcases s with _ | s
  · exact of_definable_zero hP.of_zero
  · have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺(s + 1) := IBroadSigma.models_BSigma_succ
    exact .of_definable (Γ' := 𝚺) hP

lemma exists_and_of_definable {P Q : (Fin (k + 1) → V) → Prop} (hP : 𝚺ᴬ_[s].Definable P)
    (hQ : 𝚷ᴬ_[s].Definable Q) :
    PrenexDefinable 𝚺 (s + 1) fun v : Fin k → V ↦ ∃ x, P (x :> v) ∧ Q (x :> v) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺s)
  have hP' : PrenexDefinable 𝚺 s P := of_definable_of_models_IBroadSigma hP
  have hQ' : PrenexDefinable 𝚷 s Q := of_definable_of_models_IBroadSigma hQ
  exact ((hP'.of_lt s.lt_succ_self 𝚺).and <| hQ'.of_lt s.lt_succ_self 𝚺).exs

end

end PrenexDefinable

variable {Γ Γ' : Polarity} {m n : ℕ} (T : ArithmeticTheory) [𝗕𝚺m ⪯ T]

/-- Over `𝗕𝚺 m`, every `Γ'ᴬ_[m]` sentence is equivalent to a prenex `Γ n`
sentence if `Γ = Γ'` and `m ≤ n`, or if `m < n`. -/
lemma exists_prenexHierarchy_provable_iff (σ : Γ'ᴬ_[m].Sentence)
    (hn : Γ = Γ' ∧ m ≤ n ∨ m < n) : ∃ ψ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty 0, T ⊢ σ.val 🡘 ψ.val := by
  obtain ⟨φ, hφ⟩ := exists_prenex_of_hierarchy T σ.polarity_prop;
  obtain ⟨_, ⟨ψ, rfl⟩, hφψ⟩ : ∃ ψ, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n ψ ∧
      ∀ (M : Type) [Tarski.Structure ℒₒᵣ M] [Nonempty M] (e : Fin 0 → M) (f : Empty → M),
        Semiformula.Eval e f φ.val ↔ Semiformula.Eval e f ψ := by
    rcases hn with ⟨rfl, hn⟩ | hn;
    · exact φ.val_prenexHierarchy.exists_eval_iff_of_le hn;
    · exact φ.val_prenexHierarchy.exists_eval_iff_of_lt Γ hn;
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := eq_weakerThan_of_BSigma (n := m);
  use ψ;
  apply complete;
  intro (V : Type) _ _;
  have := models_of_provable (M := V) inferInstance hφ;
  simpa [models_iff, hφψ, -Bounding.Prenex.val_sigmaInv] using this

/-- In models of `𝗜𝗢𝗽𝗲𝗻`, a finite set of prenex `Γ n` sentences is equivalent to a single one. -/
lemma exists_prenex_models_iff_of_finite {F : ArithmeticTheory} (hF : F.Finite)
    (h : ∀ σ ∈ F, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n σ) :
    ∃ θ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty 0, ∀ (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻],
      V↓[ℒₒᵣ] ⊧ θ.val ↔ V↓[ℒₒᵣ] ⊧* F := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨.ofΔ₀ ⟨⊤, .verum _⟩ Γ n, by simp [models_iff, Bounding.Prenex.models_ofΔ₀]⟩
  | @insert σ F _ _ ih =>
    obtain ⟨θ, hθ⟩ := ih fun τ hτ ↦ h τ (Set.mem_insert_of_mem σ hτ)
    obtain ⟨φ, rfl⟩ := h σ (Set.mem_insert σ F)
    use φ.pairAnd θ
    intro V _ _
    rw [Semantics.ModelsSet.insert_iff, ← hθ V]
    exact Bounding.Prenex.eval_pairAnd φ θ _

namespace ISigma1

lemma exists_prenexHierarchy_refutable (Γ : Polarity) (n : ℕ) :
    ∃ χ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty 0, 𝗜𝚺₁ ⊢ ∼χ.val := by
  use .falsum;
  apply complete;
  intro (V : Type) _ _;
  simp [Bounding.Prenex.models_falsum]

end ISigma1

end Arithmetic
end FFL.FirstOrder
