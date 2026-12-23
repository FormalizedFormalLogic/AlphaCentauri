module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.LJ.Derivable
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

@[expose] public section
/-!
# Open formulas in `𝗶𝗣𝗔⁻`

Equality and order are decidable in `𝗶𝗣𝗔⁻`, and `𝗶𝗣𝗔⁻` proves the intuitionistic reading of
every open formula whose universal closure `𝗣𝗔⁻` proves. In particular `𝗶𝗣𝗔⁻` proves the basic
properties of the order with respect to `0` and the successor.
-/

namespace FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus

open LJ Rewriting

/-! ## Atoms -/

local notation "Γ₀" => (Rewriting.emb '' 𝗶𝗣𝗔⁻ : Set (Propositionᵢ ℒₒᵣ))

private lemma shift_eq_of_mem_axioms : ∀ φ ∈ Γ₀, Rewriting.shift φ = φ := by
  rintro _ ⟨σ, -, rfl⟩
  simp

section

variable {Γ : Set (Propositionᵢ ℒₒᵣ)} (hΓ : Γ₀ ⊆ Γ) (t u v : SyntacticTerm ℒₒᵣ)
include hΓ

private lemma derivable_of_mem_allClosure {k : ℕ} {φ : Semisentenceᵢ ℒₒᵣ k}
    (h : ∀¹* φ ∈ 𝗶𝗣𝗔⁻) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    Derivable Γ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have : Derivable Γ (∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ k)) := by
    simpa using Derivable.of_mem (hΓ ⟨_, h, rfl⟩)
  exact this.subst_of_allClosure w

private lemma derivable_eq_refl : Derivable Γ ᵢ“!!t = !!t” := by
  have := derivable_of_mem_allClosure hΓ (k := 1) (φ := ᵢ“x. x = x”) (.equal _ .refl) ![t]
  simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_eq_symm (h : Derivable Γ ᵢ“!!t = !!u”) : Derivable Γ ᵢ“!!u = !!t” := by
  have := derivable_of_mem_allClosure hΓ (k := 2) (φ := ᵢ“y x. x = y → y = x”) (.equal _ .symm)
    ![u, t]
  have i : Derivable Γ ((ᵢ“!!t = !!u” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“!!u = !!t”) := by
    simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using this
  exact i.mp h

private lemma derivable_lt_congr {t' u' : SyntacticTerm ℒₒᵣ} (ht : Derivable Γ ᵢ“!!t = !!t'”)
    (hu : Derivable Γ ᵢ“!!u = !!u'”) (h : Derivable Γ ᵢ“!!t < !!u”) :
    Derivable Γ ᵢ“!!t' < !!u'” := by
  let v : Fin 2 → SyntacticTerm ℒₒᵣ := ![t, u]
  let w : Fin 2 → SyntacticTerm ℒₒᵣ := ![t', u']
  have this := derivable_of_mem_allClosure hΓ (k := 2 + 2)
    (.equal _ (.relExt Language.LT.lt)) (Fin.addCases v w)
  have e₁ (i : Fin 2) : Fin.addCases v w (i.addCast 2) = v i := by
    rw [show i.addCast 2 = Fin.castAdd 2 i from Fin.ext rfl, Fin.addCases_left]
  have e₂ (i : Fin 2) : Fin.addCases v w (i.addNat 2) = w i := by
    rw [show i.addNat 2 = Fin.natAdd 2 i from Fin.ext (by simp), Fin.addCases_right]
  have e₃ (x : Fin 2) : (fun i ↦ (Rew.subst fun j ↦ Fin.addCases v w j)
      ((Rew.emb : Rew ℒₒᵣ Empty (2 + 2) ℕ (2 + 2))
        (![#(x.addCast 2), #(x.addNat 2)] i))) = ![v x, w x] := by
    funext i
    cases i using Fin.cases <;> simp [e₁, e₂]
  have i : Derivable Γ ((Matrix.conj fun i ↦ (ᵢ“!!(v i) = !!(w i)” : Propositionᵢ ℒₒᵣ)) 🡒
      Semiformulaᵢ.rel Language.LT.lt v 🡒 Semiformulaᵢ.rel Language.LT.lt w) := by
    simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.hom_conj₂, Function.comp_def,
      e₁, e₂, e₃] using this
  have hv : Derivable Γ (⊤ : Propositionᵢ ℒₒᵣ) :=
    Derivable.deduct (.of_mem (Set.mem_insert ⊥ Γ))
  exact (i.mp <| Derivable.and_iff.mpr ⟨ht, Derivable.and_iff.mpr ⟨hu, hv⟩⟩).mp h

private lemma derivable_lt_irrefl (h : Derivable Γ ᵢ“!!t < !!t”) : Derivable Γ ⊥ := by
  have := derivable_of_mem_allClosure hΓ (k := 1) (φ := ᵢ“x. ¬x < x”) .ltIrrefl ![t]
  have i : Derivable Γ (∼(ᵢ“!!t < !!t” : Propositionᵢ ℒₒᵣ)) := by
    simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using this
  exact i.mp h

private lemma derivable_lt_trans (h₁ : Derivable Γ ᵢ“!!t < !!u”)
    (h₂ : Derivable Γ ᵢ“!!u < !!v”) : Derivable Γ ᵢ“!!t < !!v” := by
  have := derivable_of_mem_allClosure hΓ (k := 3) (φ := ᵢ“z y x. x < y ∧ y < z → x < z”)
    .ltTrans ![v, u, t]
  have i : Derivable Γ (((ᵢ“!!t < !!u” : Propositionᵢ ℒₒᵣ) ⋏ ᵢ“!!u < !!v”) 🡒
      ᵢ“!!t < !!v”) := by
    simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using this
  exact i.mp <| Derivable.and_iff.mpr ⟨h₁, h₂⟩

private lemma derivable_lt_tri :
    Derivable Γ ((ᵢ“!!t < !!u” : Propositionᵢ ℒₒᵣ) ⋎ ᵢ“!!t = !!u” ⋎ ᵢ“!!u < !!t”) := by
  have := derivable_of_mem_allClosure hΓ (k := 2) (φ := ᵢ“y x. x < y ∨ x = y ∨ x > y”)
    .ltTri ![u, t]
  simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using this

private lemma derivable_eq_or_not_eq :
    Derivable Γ ((ᵢ“!!t = !!u” : Propositionᵢ ℒₒᵣ) ⋎ ∼ᵢ“!!t = !!u”) := by
  apply (derivable_lt_tri hΓ t u).or_elim ?lt <| Derivable.insert_or ?eq ?gt
  case lt =>
    apply Derivable.or_intro_right
    apply Derivable.deduct
    have hΓ' : Γ₀ ⊆ insert ᵢ“!!t = !!u” (insert ᵢ“!!t < !!u” Γ) :=
      hΓ.trans <| (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    have he : Derivable (insert ᵢ“!!t = !!u” (insert ᵢ“!!t < !!u” Γ)) ᵢ“!!t = !!u” :=
      .of_mem (by simp)
    exact derivable_lt_irrefl hΓ' t <| derivable_lt_congr hΓ' t u (derivable_eq_refl hΓ' t)
      (derivable_eq_symm hΓ' t u he) (.of_mem (by simp))
  case eq => exact .or_intro_left <| .of_mem (Set.mem_insert _ _)
  case gt =>
    apply Derivable.or_intro_right
    apply Derivable.deduct
    have hΓ' : Γ₀ ⊆ insert ᵢ“!!t = !!u” (insert ᵢ“!!u < !!t” Γ) :=
      hΓ.trans <| (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    have he : Derivable (insert ᵢ“!!t = !!u” (insert ᵢ“!!u < !!t” Γ)) ᵢ“!!t = !!u” :=
      .of_mem (by simp)
    exact derivable_lt_irrefl hΓ' u <| derivable_lt_congr hΓ' u t (derivable_eq_refl hΓ' u) he
      (.of_mem (by simp))

private lemma derivable_lt_or_not_lt :
    Derivable Γ ((ᵢ“!!t < !!u” : Propositionᵢ ℒₒᵣ) ⋎ ∼ᵢ“!!t < !!u”) := by
  apply (derivable_lt_tri hΓ t u).or_elim ?lt <| Derivable.insert_or ?eq ?gt
  case lt => exact .or_intro_left <| .of_mem (Set.mem_insert _ _)
  case eq =>
    apply Derivable.or_intro_right
    apply Derivable.deduct
    have hΓ' : Γ₀ ⊆ insert ᵢ“!!t < !!u” (insert ᵢ“!!t = !!u” Γ) :=
      hΓ.trans <| (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    have he : Derivable (insert ᵢ“!!t < !!u” (insert ᵢ“!!t = !!u” Γ)) ᵢ“!!t = !!u” :=
      .of_mem (by simp)
    exact derivable_lt_irrefl hΓ' t <| derivable_lt_congr hΓ' t u (derivable_eq_refl hΓ' t)
      (derivable_eq_symm hΓ' t u he) (.of_mem (by simp))
  case gt =>
    apply Derivable.or_intro_right
    apply Derivable.deduct
    have hΓ' : Γ₀ ⊆ insert ᵢ“!!t < !!u” (insert ᵢ“!!u < !!t” Γ) :=
      hΓ.trans <| (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    exact derivable_lt_irrefl hΓ' t <| derivable_lt_trans hΓ' t u t (.of_mem (by simp))
      (.of_mem (by simp))

private lemma derivable_rel_or_not_rel {k : ℕ} (r : (ℒₒᵣ).Rel k)
    (w : Fin k → SyntacticTerm ℒₒᵣ) :
    Derivable Γ (Semiformulaᵢ.rel r w ⋎ ∼Semiformulaᵢ.rel r w) := by
  cases r with
  | eq =>
    rw [show w = ![w 0, w 1] from Matrix.fun_eq_vec_two w]
    exact derivable_eq_or_not_eq hΓ (w 0) (w 1)
  | lt =>
    rw [show w = ![w 0, w 1] from Matrix.fun_eq_vec_two w]
    exact derivable_lt_or_not_lt hΓ (w 0) (w 1)

end

/-- Equality is decidable in `𝗶𝗣𝗔⁻`.

- [TvD88] -/
@[simp, grind .]
theorem provable_eq_or_not_eq : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x y, x = y ∨ ¬x = y” := by
  rw [Theoryᵢ.provable_iff_derivable]
  have := Derivable.allClosure_of_subst_fvar (k := 2) (φ := ᵢ“y x. x = y ∨ ¬x = y”)
    shift_eq_of_mem_axioms <| by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
        using derivable_eq_or_not_eq subset_rfl &1 &0
  simpa [allClosure_succ] using this

/-- The order is decidable in `𝗶𝗣𝗔⁻`.

- [TvD88] -/
@[simp, grind .]
theorem provable_lt_or_not_lt : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x y, x < y ∨ ¬x < y” := by
  rw [Theoryᵢ.provable_iff_derivable]
  have := Derivable.allClosure_of_subst_fvar (k := 2) (φ := ᵢ“y x. x < y ∨ ¬x < y”)
    shift_eq_of_mem_axioms <| by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]
        using derivable_lt_or_not_lt subset_rfl &1 &0
  simpa [allClosure_succ] using this

/-! ## Open formulas -/

private lemma derivable_of_open {n : ℕ} {φ : ArithmeticSemiproposition n} (hφ : φ.Open)
    (w : Fin n → SyntacticTerm ℒₒᵣ) {Γ : Set (Propositionᵢ ℒₒᵣ)} (hΓ : Γ₀ ⊆ Γ) :
    Derivable Γ (φⁱ ⇜ w ⋎ ∼(φⁱ ⇜ w)) ∧
      (Derivable Γ (φᴺ ⇜ w) → Derivable Γ (φⁱ ⇜ w)) := by
  have verum (Γ : Set (Propositionᵢ ℒₒᵣ)) : Derivable Γ ⊤ :=
    Derivable.deduct (.of_mem (Set.mem_insert ⊥ Γ))
  induction φ using Semiformula.rec' generalizing Γ with
  | hverum => simpa using ⟨(verum Γ).or_intro_left, fun _ ↦ verum Γ⟩
  | hfalsum =>
    simpa [Semiformulaᵢ.neg_def] using
      (Derivable.deduct (Γ := Γ) (.of_mem (Set.mem_insert ⊥ Γ))).or_intro_right
  | hrel r v =>
    have h := derivable_rel_or_not_rel hΓ r fun i ↦ Rew.subst w (v i)
    constructor
    · simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Function.comp_def] using h
    · intro hn
      replace hn : Derivable Γ (∼∼Semiformulaᵢ.rel r fun i ↦ Rew.subst w (v i)) := by
        simpa [Rewriting.subst, Semiformulaᵢ.rew_rel] using hn
      have : Derivable Γ (Semiformulaᵢ.rel r fun i ↦ Rew.subst w (v i)) :=
        h.or_elim (.of_mem (Set.mem_insert _ _)) <| .of_falsum <|
          (hn.mono (Set.subset_insert _ _)).mp (.of_mem (Set.mem_insert _ _))
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel] using this
  | hnrel r v =>
    have h := derivable_rel_or_not_rel hΓ r fun i ↦ Rew.subst w (v i)
    have e₁ : (Semiformula.nrel r v)ⁱ ⇜ w = ∼Semiformulaᵢ.rel r fun i ↦ Rew.subst w (v i) := by
      simp [Rewriting.subst, Semiformulaᵢ.rew_rel]
    have e₂ : (Semiformula.nrel r v)ᴺ ⇜ w = ∼Semiformulaᵢ.rel r fun i ↦ Rew.subst w (v i) := by
      simp [Rewriting.subst, Semiformulaᵢ.rew_rel]
    rw [e₁, e₂]
    and_intros
    · apply h.or_elim _ (.or_intro_left <| .of_mem (Set.mem_insert _ _))
      apply Derivable.or_intro_right
      apply Derivable.deduct
      exact .mp (.of_mem (Set.mem_insert _ _))
        (.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact id
  | hand φ ψ ihφ ihψ =>
    simp only [Semiformula.open_and] at hφ
    simp only [Semiformula.toIntuitionistic_and, Semiformula.doubleNegation_and,
      LogicalConnective.HomClass.map_and]
    constructor
    · apply (ihφ hφ.1 w hΓ).1.or_elim
      · apply (ihψ hφ.2 w (hΓ.trans (Set.subset_insert _ _))).1.or_elim
        · exact .or_intro_left <| Derivable.and_iff.mpr
            ⟨.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
              .of_mem (Set.mem_insert _ _)⟩
        · apply Derivable.or_intro_right
          apply Derivable.deduct
          exact .mp (φ := ψⁱ ⇜ w) (.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (Derivable.and_iff.mp (.of_mem (Set.mem_insert _ _))).2
      · apply Derivable.or_intro_right
        apply Derivable.deduct
        exact .mp (φ := φⁱ ⇜ w) (.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (Derivable.and_iff.mp (.of_mem (Set.mem_insert _ _))).1
    · intro h
      exact Derivable.and_iff.mpr ⟨(ihφ hφ.1 w hΓ).2 (Derivable.and_iff.mp h).1,
        (ihψ hφ.2 w hΓ).2 (Derivable.and_iff.mp h).2⟩
  | hor φ ψ ihφ ihψ =>
    simp only [Semiformula.open_or] at hφ
    simp only [Semiformula.toIntuitionistic_or, Semiformula.doubleNegation_or,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg]
    have dφ := (ihφ hφ.1 w hΓ).1
    have dψ {Δ} (hΔ : Γ ⊆ Δ) := (ihψ hφ.2 w (hΓ.trans hΔ)).1
    constructor
    · apply dφ.or_elim (.or_intro_left <| .or_intro_left <| .of_mem (Set.mem_insert _ _))
      apply (dψ (Set.subset_insert _ _)).or_elim
        (.or_intro_left <| .or_intro_right <| .of_mem (Set.mem_insert _ _))
      apply Derivable.or_intro_right
      apply Derivable.deduct
      apply (Derivable.of_mem (Set.mem_insert _ _)).or_elim
      · exact .mp (φ := φⁱ ⇜ w) (.of_mem (by simp [Semiformulaᵢ.neg_def]))
          (.of_mem (Set.mem_insert _ _))
      · exact .mp (φ := ψⁱ ⇜ w) (.of_mem (by simp [Semiformulaᵢ.neg_def]))
          (.of_mem (Set.mem_insert _ _))
    · intro h
      apply dφ.or_elim (.or_intro_left <| .of_mem (Set.mem_insert _ _))
      apply (dψ (Set.subset_insert _ _)).or_elim
        (.or_intro_right <| .of_mem (Set.mem_insert _ _))
      set Δ := insert (∼(ψⁱ ⇜ w)) (insert (∼(φⁱ ⇜ w)) Γ) with hΔ
      have hsub : Γ ⊆ Δ := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
      have nφ : Derivable Δ (∼(φᴺ ⇜ w)) := by
        apply Derivable.deduct
        exact .mp (φ := φⁱ ⇜ w)
          (.of_mem <| Set.mem_insert_of_mem _ <| Set.mem_insert_of_mem _ (Set.mem_insert _ _)) <|
          (ihφ hφ.1 w (hΓ.trans <| hsub.trans (Set.subset_insert _ _))).2
            (.of_mem (Set.mem_insert _ _))
      have nψ : Derivable Δ (∼(ψᴺ ⇜ w)) := by
        apply Derivable.deduct
        exact .mp (φ := ψⁱ ⇜ w) (.of_mem <| Set.mem_insert_of_mem _ (Set.mem_insert _ _)) <|
          (ihψ hφ.2 w (hΓ.trans <| hsub.trans (Set.subset_insert _ _))).2
            (.of_mem (Set.mem_insert _ _))
      exact .of_falsum <| (h.mono hsub).mp <| Derivable.and_iff.mpr ⟨nφ, nψ⟩
  | hall => simp at hφ
  | hexs => simp at hφ

/-- If `𝗣𝗔⁻` proves the universal closure of an open formula, then `𝗶𝗣𝗔⁻` proves the universal
closure of its intuitionistic reading.

- [TvD88] -/
theorem provable_toIntuitionistic_of_open {k : ℕ} {φ : ArithmeticSemisentence k} (hφ : φ.Open)
    (h : 𝗣𝗔⁻ ⊢ ∀¹* φ) : 𝗶𝗣𝗔⁻ ⊢ ∀¹* φⁱ := by
  rw [Theoryᵢ.provable_iff_derivable]
  have hn := Theoryᵢ.provable_iff_derivable.mp <| PeanoMinus.provable_iff_doubleNegation.mp h
  have hN : (∀¹* φ)ᴺ = ∀¹* φᴺ := by
    clear hφ h hn
    induction k with
    | zero => simp
    | succ k ih => simp [allClosure_succ, ih]
  rw [hN, Rewriting.emb_allClosure] at hn
  rw [Rewriting.emb_allClosure]
  apply Derivable.allClosure_of_subst_fvar shift_eq_of_mem_axioms
  have hw := hn.subst_of_allClosure fun i ↦ &(i : ℕ)
  have := (derivable_of_open (φ := Rewriting.emb φ) (by simpa using hφ) (fun i ↦ &(i : ℕ))
    (Γ := Γ₀) subset_rfl).2
  rw [← Semiformula.emb_doubleNegation, Semiformula.toIntuitionistic_emb] at this
  exact this hw

/-! ## Order, zero and successor -/

private lemma derivable_of_provable_open {k : ℕ} {φ : ArithmeticSemisentence k} (hφ : φ.Open)
    (h : 𝗣𝗔⁻ ⊢ ∀¹* φ) (w : Fin k → SyntacticTerm ℒₒᵣ) :
    Derivable Γ₀ ((Rewriting.emb φⁱ : Semipropositionᵢ ℒₒᵣ k) ⇜ w) := by
  have := Theoryᵢ.provable_iff_derivable.mp <| provable_toIntuitionistic_of_open hφ h
  rw [Rewriting.emb_allClosure] at this
  exact this.subst_of_allClosure w

/-- `𝗶𝗣𝗔⁻` proves that no number is less than `0`.

- [TvD88] -/
@[simp, grind .]
theorem provable_not_lt_zero : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x, ¬x < 0” := by
  have h : 𝗣𝗔⁻ ⊢ ∀¹* (“x. ¬x < 0” : ArithmeticSemisentence 1) :=
    complete.{0} 𝗣𝗔⁻ _ fun M _ _ ↦ by simp [models_iff]
  simpa [allClosure_succ, Semiformula.Operator.lt_def]
    using provable_toIntuitionistic_of_open (by simp) h

/-- `𝗶𝗣𝗔⁻` proves that every number is less than its successor.

- [TvD88] -/
@[simp, grind .]
theorem provable_lt_succ_self : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x, x < x + 1” := by
  have h : 𝗣𝗔⁻ ⊢ ∀¹* (“x. x < x + 1” : ArithmeticSemisentence 1) :=
    complete.{0} 𝗣𝗔⁻ _ fun M _ _ ↦ by simp [models_iff]
  simpa [allClosure_succ, Semiformula.Operator.lt_def]
    using provable_toIntuitionistic_of_open (by simp) h

/-- `𝗶𝗣𝗔⁻` proves that a number less than `u` is less than the successor of `u`.

- [TvD88] -/
@[simp, grind .]
theorem provable_lt_succ_of_lt : 𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x u, x < u → x < u + 1” := by
  have h : 𝗣𝗔⁻ ⊢ ∀¹* (“u x. x < u → x < u + 1” : ArithmeticSemisentence 2) :=
    complete.{0} 𝗣𝗔⁻ _ fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure]
      intro e
      simpa using fun hx : e 1 < e 0 ↦ lt_trans hx (lt_add_one (e 0))
  have d := derivable_of_provable_open (by simp) h ![&0, &1]
  have i : Derivable Γ₀ ((ᵢ“&1 < &0” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“&1 < &0 + 1”) := by
    apply Derivable.deduct
    have d' : Derivable Γ₀ (∼(ᵢ“&1 < &0” : Propositionᵢ ℒₒᵣ) ⋎ ᵢ“&1 < &0 + 1”) := by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Semiformula.Operator.lt_def,
        Semiformula.Operator.eq_def, Semiformula.imp_eq, Matrix.fun_eq_vec_two] using d
    apply (d'.mono (Set.subset_insert _ _)).or_elim _ (.of_mem (Set.mem_insert _ _))
    exact .of_falsum <| .mp (.of_mem (Set.mem_insert _ _))
      (.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  rw [Theoryᵢ.provable_iff_derivable]
  have := Derivable.allClosure_of_subst_fvar (k := 2) (φ := ᵢ“u x. x < u → x < u + 1”)
    shift_eq_of_mem_axioms <| by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using i
  simpa [allClosure_succ] using this

/-- `𝗶𝗣𝗔⁻` proves that a number less than the successor of `u` is less than `u` or equal to `u`.

- [TvD88] -/
@[simp, grind .]
theorem provable_lt_or_eq_of_lt_succ :
    𝗶𝗣𝗔⁻ ⊢ ᵢ“∀ x u, x < u + 1 → x < u ∨ x = u” := by
  have h : 𝗣𝗔⁻ ⊢ ∀¹* (“u x. x < u + 1 → x < u ∨ x = u” : ArithmeticSemisentence 2) :=
    complete.{0} 𝗣𝗔⁻ _ fun M _ _ ↦ by
      simp only [models_iff, Semiformula.eval_allClosure]
      intro e
      simpa [lt_succ_iff_le] using fun hx : e 1 ≤ e 0 ↦ lt_or_eq_of_le hx
  have d := derivable_of_provable_open (by simp) h ![&0, &1]
  have i : Derivable Γ₀ ((ᵢ“&1 < &0 + 1” : Propositionᵢ ℒₒᵣ) 🡒 ᵢ“&1 < &0 ∨ &1 = &0”) := by
    apply Derivable.deduct
    have d' : Derivable Γ₀ (∼(ᵢ“&1 < &0 + 1” : Propositionᵢ ℒₒᵣ) ⋎ ᵢ“&1 < &0 ∨ &1 = &0”) := by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Semiformula.Operator.lt_def,
        Semiformula.Operator.eq_def, Semiformula.imp_eq, Matrix.fun_eq_vec_two] using d
    apply (d'.mono (Set.subset_insert _ _)).or_elim _ (.of_mem (Set.mem_insert _ _))
    exact .of_falsum <| .mp (.of_mem (Set.mem_insert _ _))
      (.of_mem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  rw [Theoryᵢ.provable_iff_derivable]
  have := Derivable.allClosure_of_subst_fvar (k := 2) (φ := ᵢ“u x. x < u + 1 → x < u ∨ x = u”)
    shift_eq_of_mem_axioms <| by
      simpa [Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using i
  simpa [allClosure_succ] using this

end FFL.FirstOrder.Arithmetic.IntuitionisticPeanoMinus
