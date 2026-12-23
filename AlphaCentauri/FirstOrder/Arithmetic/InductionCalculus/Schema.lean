module

public import AlphaCentauri.FirstOrder.Arithmetic.InductionCalculus.Rewrite
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.BinderNotation
public import AlphaCentauri.FirstOrder.LJ.Derivable
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata.Intuitionistic

@[expose] public section
/-!
# The induction rule of `InductionCalculus` as induction axioms
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformulaᵢ Rewriting LawfulSyntacticRewriting

namespace InductionCalculus

namespace Derivation

variable {𝓢 : InductionCalculus}

private lemma shift_subst {n : ℕ} (φ : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticSemiterm ℒₒᵣ n) :
    shift (φ/[t]) = (shift φ)/[Rew.shift t] := by
  simp only [Rewriting.subst, Rewriting.shift, ← TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp [Rew.comp_app]

private lemma subst_succ_subst {n : ℕ} (φ : Semipropositionᵢ ℒₒᵣ 1)
    (t : SyntacticSemiterm ℒₒᵣ n) : (φ/[‘#0 + 1’])/[t] = φ/[‘!!t + 1’] := by
  simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp [Rew.comp_app]

/-- The induction axiom of a formula of the induction class is derivable in `𝓢`. -/
lemma derivable_succInd [RewriteClosedᵢ 𝓢.inductionClass] {φ : Semiformulaᵢ ℒₒᵣ ℕ 1}
    (hφ : 𝓢.inductionClass φ) : 0 ⊢ᴵ[𝓢] some (succIndᵢ φ) := by
  have hs : 𝓢.inductionClass (shift φ) := by
    have : shift φ = Rew.rewrite (fun x ↦ &(x + 1)) ▹ φ :=
      rew_eq_of_funEqOn (fun x ↦ by simp) fun x _ ↦ by simp
    exact this ▸ RewriteClosedᵢ.rewrite _ hφ
  let ψ : Semiformulaᵢ ℒₒᵣ ℕ 1 := φ 🡒 φ/[‘#0 + 1’]
  let Γ : LJ.Sequent ℒₒᵣ := ⦃shift (∀¹ ψ)⦄ + ⦃shift (φ/[‘0’])⦄
  have base : Γ ⊢ᴵ[𝓢]! some ((shift φ)/[‘0’]) :=
    (ofLJ (LJ.Derivation.eta ((shift φ)/[‘0’]))).weakening (φ := shift (∀¹ ψ)) |>.cast
      (by simp [Γ, shift_subst, add_comm]) rfl
  have step : (⦃shift (∀¹ ψ)⦄ : LJ.Sequent ℒₒᵣ)⁺ + ⦃free (shift φ)⦄
      ⊢ᴵ[𝓢]! some ((shift (shift φ))/[‘&0 + 1’]) := by
    have h₁ : ⦃free (shift φ)⦄ ⊢ᴵ[𝓢]! some ((shift (shift φ))/[&0]) :=
      (ofLJ (LJ.Derivation.eta (free (shift φ)))).cast rfl (by
        rw [app_subst_fbar_zero_comp_shift_eq_free])
    have h₂ := (ofLJ (𝓢 := 𝓢) (LJ.Derivation.eta ((shift (shift φ))/[‘&0 + 1’])))
    have h := negativeImply (Δ := 0) h₁ (h₂.cast (Multiset.zero_add _).symm rfl)
    have h' := negativeForall (Γ := ⦃free (shift φ)⦄) (t := &0)
      (φ := shift (shift φ) 🡒 (shift (shift φ))/[‘#0 + 1’])
      (h.cast (by simp [subst_succ_subst]) rfl)
    exact h'.cast (by simp [ψ, shift_subst, add_comm]) rfl
  have d := ind (shift φ) hs &0 base <|
    (step.weakening (φ := shift (shift (φ/[‘0’])))).cast
      (show _ = Γ⁺ + ⦃free (shift φ)⦄ by
        rw [Rewriting.shifts_add]; simp [Rewriting.shifts]; abel) rfl
  have d' : ⦃φ/[‘0’] ⋏ (∀¹ ψ)⦄ ⊢ᴵ[𝓢]! some (∀¹ φ) := by
    have e : (⦃φ/[‘0’], ∀¹ ψ⦄ : LJ.Sequent ℒₒᵣ)⁺ ⊢ᴵ[𝓢]! some (free φ) :=
      d.cast (by
        rw [show (⦃φ/[‘0’], ∀¹ ψ⦄ : LJ.Sequent ℒₒᵣ) = ⦃∀¹ ψ⦄ + ⦃φ/[‘0’]⦄ from
          Multiset.pair_comm _ _, Rewriting.shifts_add]
        simp [Γ, Rewriting.shifts]) (by simp)
    have f : 0 + ⦃φ/[‘0’], ∀¹ ψ⦄ ⊢ᴵ[𝓢]! some (∀¹ φ) :=
      (positiveForall e).cast (Multiset.zero_add _).symm rfl
    exact f.negativeAnd.cast (Multiset.zero_add _) rfl
  exact ⟨(positiveImply (Γ := 0) (d'.cast (Multiset.zero_add _).symm rfl)).cast rfl
    (by simp [succIndᵢ_eq, ψ])⟩

/-- The universal closure of a proposition derivable in `𝓢` is derivable. -/
lemma derivable_allClosure_fixitr {φ : Propositionᵢ ℒₒᵣ} (h : 0 ⊢ᴵ[𝓢] some φ) :
    ∀ m, 0 ⊢ᴵ[𝓢] some (∀¹* (Rew.fixitr 0 m ▹ φ))
  |     0 => by simpa
  | m + 1 => by
    obtain ⟨d⟩ := derivable_allClosure_fixitr h m
    rw [LawfulSyntacticRewriting.allClosure_fixitr]
    exact ⟨positiveForall <| d.cast (by simp [Rewriting.shifts]) (by simp)⟩

end Derivation

private lemma free_subst_succ (φ : Semipropositionᵢ ℒₒᵣ 1) :
    (Rewriting.free (φ/[(‘#0 + 1’ : SyntacticSemiterm ℒₒᵣ 1)]) : Propositionᵢ ℒₒᵣ) =
      (Rewriting.shift φ)/[(‘&0 + 1’ : SyntacticTerm ℒₒᵣ)] := by
  simp only [Rewriting.subst, Rewriting.shift, Rewriting.free, ← TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp [Rew.comp_app]

private lemma shifts_eq_self_of_mem_emb {Δ : LJ.Sequent ℒₒᵣ} {T : ArithmeticTheoryᵢ}
    (h : ∀ ψ ∈ Δ, ψ ∈ Rewriting.emb (ξ := ℕ) '' T) : Δ⁺ = Δ :=
  (Multiset.map_congr rfl fun ψ hψ ↦ by
    obtain ⟨σ, _, rfl⟩ := h ψ hψ
    simp).trans (Multiset.map_id' Δ)

/-- Every derivation in `𝓢` is turned into an `LJ` derivation by adding finitely many axioms of the
base theory of `𝓢` and the induction scheme of its induction class to its antecedent. -/
lemma Derivation.toInductionScheme {𝓢 : InductionCalculus} {Γ Ξ} (d : Γ ⊢ᴵ[𝓢]! Ξ) :
    ∃ Δ : LJ.Sequent ℒₒᵣ,
      (∀ ψ ∈ Δ, ψ ∈ Rewriting.emb (ξ := ℕ) '' (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass)) ∧
      Nonempty (Δ + Γ ⊢ᴸᴶ¹ Ξ) := by
  classical
  let A : Set (Propositionᵢ ℒₒᵣ) :=
    Rewriting.emb (ξ := ℕ) '' (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass)
  have merge {Δ₁ Δ₂ : LJ.Sequent ℒₒᵣ} (h₁ : ∀ ψ ∈ Δ₁, ψ ∈ A) (h₂ : ∀ ψ ∈ Δ₂, ψ ∈ A) :
      ∀ ψ ∈ Δ₁ + Δ₂, ψ ∈ A := fun ψ hψ ↦ (Multiset.mem_add.mp hψ).elim (h₁ ψ) (h₂ ψ)
  have wk {Γ Γ' : LJ.Sequent ℒₒᵣ} {Ξ} (e : Nonempty (Γ ⊢ᴸᴶ¹ Ξ)) (h : Γ ⊆ Γ') :
      Nonempty (Γ' ⊢ᴸᴶ¹ Ξ) := e.elim fun e ↦ e.nonempty_of_subset h
  induction d with
  | axm h =>
    exact ⟨⦃_⦄, fun ψ hψ ↦ Multiset.mem_singleton.mp hψ ▸ Set.mem_image_of_mem _ (Or.inl h),
      ⟨(LJ.Derivation.eta _).cast (add_zero _).symm rfl⟩⟩
  | @ind Γ φ hφ t _ _ ih₀ ih =>
    obtain ⟨Δ₁, h₁, e₁⟩ := ih₀
    obtain ⟨Δ₂, h₂, ⟨e⟩⟩ := ih
    obtain ⟨Δ₀, hΔ₀, ⟨e₀⟩⟩ : LJ.Derivable A (succIndᵢ φ) :=
      LJ.Derivable.of_univCl <| LJ.Derivable.of_mem <|
        Set.mem_image_of_mem _ (Or.inr ⟨φ, hφ, rfl⟩)
    use Δ₁ + Δ₂ + Δ₀, merge (merge h₁ h₂) hΔ₀
    have step : Δ₂ + Γ ⊢ᴸᴶ¹ some (∀¹ (φ 🡒 φ/[‘#0 + 1’])) := by
      apply LJ.Derivation.positiveForall
      have e' : (Δ₂ + Γ)⁺ + ⦃Rewriting.free φ⦄ ⊢ᴸᴶ¹
          some ((Rewriting.shift φ)/[‘&0 + 1’]) := e.cast (by
        rw [Rewriting.shifts_add, shifts_eq_self_of_mem_emb h₂, add_assoc]) rfl
      exact e'.positiveImply.cast rfl (by simp [free_subst_succ])
    have f : Δ₁ + Δ₂ + Δ₀ + Γ ⊢ᴸᴶ¹ some (φ/[‘0’] ⋏ (∀¹ (φ 🡒 φ/[‘#0 + 1’]))) := by
      apply LJ.Derivation.positiveAnd
      · exact Classical.choice <| wk e₁ fun θ hθ ↦ by
          simp only [Multiset.mem_add] at hθ ⊢; tauto
      · exact Classical.choice <| wk ⟨step⟩ fun θ hθ ↦ by
          simp only [Multiset.mem_add] at hθ ⊢; tauto
    have g : Δ₁ + Δ₂ + Δ₀ + Γ ⊢ᴸᴶ¹ some (succIndᵢ φ) :=
      Classical.choice <| wk ⟨e₀⟩ fun θ hθ ↦ by simp [hθ]
    exact ⟨((g.cast rfl (by rw [succIndᵢ_eq])).modusPonens f).specialize t⟩
  | identity R v =>
    exact ⟨0, by simp, ⟨(LJ.Derivation.identity R v).cast (zero_add _).symm rfl⟩⟩
  | cut _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, ⟨e₁⟩⟩ := ih₁
    obtain ⟨Δ₂, h₂, ⟨e₂⟩⟩ := ih₂
    exact ⟨Δ₁ + Δ₂, merge h₁ h₂, ⟨(e₁.cut (e₂.cast (add_assoc _ _ _).symm rfl)).cast
      (by abel) rfl⟩⟩
  | contraction _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨(e.cast (add_assoc _ _ _).symm rfl).contraction.cast (add_assoc _ _ _) rfl⟩⟩
  | weakening _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨e.weakening.cast (add_assoc _ _ _) rfl⟩⟩
  | weakeningRight _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨e.weakeningRight⟩⟩
  | verum => exact ⟨0, by simp, ⟨LJ.Derivation.verum.cast (zero_add _).symm rfl⟩⟩
  | falsum => exact ⟨0, by simp, ⟨LJ.Derivation.falsum.cast (zero_add _).symm rfl⟩⟩
  | positiveImply _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨(e.cast (add_assoc _ _ _).symm rfl).positiveImply⟩⟩
  | negativeImply _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, ⟨e₁⟩⟩ := ih₁
    obtain ⟨Δ₂, h₂, ⟨e₂⟩⟩ := ih₂
    exact ⟨Δ₁ + Δ₂, merge h₁ h₂,
      ⟨(e₁.negativeImply (e₂.cast (add_assoc _ _ _).symm rfl)).cast (by abel) rfl⟩⟩
  | @positiveAnd Γ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, e₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, e₂⟩ := ih₂
    obtain ⟨f₁⟩ := wk e₁ (Γ' := Δ₁ + Δ₂ + Γ) fun θ hθ ↦ by
      simp only [Multiset.mem_add] at hθ ⊢; tauto
    obtain ⟨f₂⟩ := wk e₂ (Γ' := Δ₁ + Δ₂ + Γ) fun θ hθ ↦ by
      simp only [Multiset.mem_add] at hθ ⊢; tauto
    exact ⟨Δ₁ + Δ₂, merge h₁ h₂, ⟨f₁.positiveAnd f₂⟩⟩
  | negativeAnd _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨(e.cast (add_assoc _ _ _).symm rfl).negativeAnd.cast (add_assoc _ _ _) rfl⟩⟩
  | positiveOrLeft _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨e.positiveOrLeft⟩⟩
  | positiveOrRight _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨e.positiveOrRight⟩⟩
  | @negativeOr Γ _ φ ψ _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, e₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, e₂⟩ := ih₂
    obtain ⟨f₁⟩ := wk e₁ (Γ' := Δ₁ + Δ₂ + Γ + ⦃φ⦄) fun θ hθ ↦ by
      simp only [Multiset.mem_add] at hθ ⊢; tauto
    obtain ⟨f₂⟩ := wk e₂ (Γ' := Δ₁ + Δ₂ + Γ + ⦃ψ⦄) fun θ hθ ↦ by
      simp only [Multiset.mem_add] at hθ ⊢; tauto
    exact ⟨Δ₁ + Δ₂, merge h₁ h₂, ⟨(f₁.negativeOr f₂).cast (add_assoc _ _ _) rfl⟩⟩
  | positiveForall _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨.positiveForall <| e.cast (by
      rw [Rewriting.shifts_add, shifts_eq_self_of_mem_emb hΔ]) rfl⟩⟩
  | negativeForall _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨(e.cast (add_assoc _ _ _).symm rfl).negativeForall.cast (add_assoc _ _ _) rfl⟩⟩
  | positiveExists _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    exact ⟨Δ, hΔ, ⟨e.positiveExists⟩⟩
  | @negativeExists Γ Ξ φ _ ih =>
    obtain ⟨Δ, hΔ, ⟨e⟩⟩ := ih
    have e' : (Δ + Γ)⁺ + ⦃Rewriting.free φ⦄ ⊢ᴸᴶ¹ LJ.Head.shift Ξ := e.cast (by
      rw [Rewriting.shifts_add, shifts_eq_self_of_mem_emb hΔ, add_assoc]) rfl
    exact ⟨Δ, hΔ, ⟨(LJ.Derivation.negativeExists (Ξ := Ξ) e').cast (add_assoc _ _ _) rfl⟩⟩

/-- A sentence provable in `𝓢` is provable from the base theory of `𝓢` together with the induction
scheme of its induction class. -/
@[grind →]
lemma inductionScheme_provable_of_provable {𝓢 : InductionCalculus} {σ : Sentenceᵢ ℒₒᵣ} (h : 𝓢 ⊢ σ) :
    (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass) ⊢ σ := by
  obtain ⟨d⟩ := h
  obtain ⟨Δ, hΔ, ⟨e⟩⟩ := d.toInductionScheme
  exact Theoryᵢ.provable_iff_derivable.mpr ⟨Δ, hΔ, ⟨e.cast (by simp) rfl⟩⟩

/-- If the induction class is closed under rewriting, `𝓢` proves the same sentences as its base
theory together with the induction scheme of its induction class. -/
theorem provable_iff_inductionScheme (𝓢 : InductionCalculus) [RewriteClosedᵢ 𝓢.inductionClass]
    {σ : Sentenceᵢ ℒₒᵣ} : 𝓢 ⊢ σ ↔ (𝓢.theory ∪ InductionSchemeᵢ ℒₒᵣ 𝓢.inductionClass) ⊢ σ := by
  constructor
  · exact inductionScheme_provable_of_provable
  · rintro ⟨⟨Δ, hΔ, d⟩⟩
    apply Derivable.cut_provable (Δ := Δ) _ ⟨.ofLJ d⟩
    intro τ hτ
    rcases hΔ τ hτ with h | ⟨φ, hφ, rfl⟩
    · exact ⟨.axm h⟩
    · rw [provable_iff_derivable, emb_univCl]
      exact Derivation.derivable_allClosure_fixitr (Derivation.derivable_succInd hφ) _

end InductionCalculus

end FFL.FirstOrder.Arithmetic
