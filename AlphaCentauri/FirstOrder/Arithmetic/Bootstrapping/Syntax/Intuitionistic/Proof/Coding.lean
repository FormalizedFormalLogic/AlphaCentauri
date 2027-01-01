module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Coding
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Basic
public import AlphaCentauri.FirstOrder.LJ.Derivable

/-!
# Internalization and soundness of coded derivations of `LJ`

A derivation of `LJ` gives a coded derivation inside every model of `𝗜𝚺₁`, and a coded derivation
in `ℕ` comes from a derivation of `LJ`. An empty succedent is coded by `^⊥`.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open Encodable Semiformulaᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

private lemma quote_subst₁ (φ : Semipropositionᵢ L 1) (t : SyntacticTerm L) :
    (⌜φ/[t]⌝ : V) = substs1ᵢ L ⌜t⌝ ⌜φ⌝ := by
  rw [quote_subst]
  simp [substs1ᵢ, Matrix.constant_eq_singleton, Semiterm.quote_def]

private lemma isTerm_quote (t : SyntacticTerm L) : IsTerm L (⌜t⌝ : V) := by
  simp [Semiterm.quote_def]

namespace Derivableᵢ

lemma of_derivation {Δ : LJ.Sequent L} {Ξ : LJ.Head L} (d : Δ ⊢ᴸᴶ¹ Ξ) {s : V}
    (hs : IsFormulaSetᵢ L s) (hΔ : ∀ φ ∈ Δ, (⌜φ⌝ : V) ∈ s) :
    Derivableᵢ L s (Ξ.elim ^⊥ (⌜·⌝)) := by
  have hf (φ : Propositionᵢ L) : IsFormulaᵢ L (⌜φ⌝ : V) := quote_isSemiformulaᵢ φ
  have hf₁ (φ : Semipropositionᵢ L 1) : IsSemiformulaᵢ L 1 (⌜φ⌝ : V) := quote_isSemiformulaᵢ₁ φ
  have hfalsum : IsFormulaᵢ L (^⊥ : V) := by simp
  have hf' {t : V} (φ : Propositionᵢ L) (ht : IsFormulaSetᵢ L t) :
      IsFormulaSetᵢ L (insert ⌜φ⌝ t) := IsFormulaSetᵢ.insert_iff.mpr ⟨hf φ, ht⟩
  have hmem {Γ : LJ.Sequent L} {φ : Propositionᵢ L} {t : V} (h : ∀ χ ∈ Γ, (⌜χ⌝ : V) ∈ t) :
      ∀ χ ∈ Γ + ⦃φ⦄, (⌜χ⌝ : V) ∈ insert ⌜φ⌝ t := by
    intro χ hχ
    rcases Multiset.mem_add.mp hχ with hχ | hχ
    · exact mem_bitInsert_iff.mpr <| .inr <| h χ hχ
    · exact mem_bitInsert_iff.mpr <| .inl <| by rw [show χ = φ by simpa using hχ]
  induction d generalizing s with
  | identity R v => exact initial hs (hΔ _ (by simp))
  | @cut φ Γ Δ Ξ _ _ ih₁ ih₂ =>
    apply cut (ih₁ hs fun ψ hψ ↦ hΔ ψ (Multiset.mem_add.mpr (.inl hψ)))
    exact ih₂ (hf' φ hs) <| hmem fun ψ hψ ↦ hΔ ψ (Multiset.mem_add.mpr (.inr hψ))
  | contraction _ ih =>
    apply ih hs
    intro ψ hψ
    apply hΔ
    simp_all [Multiset.mem_add]
  | weakening _ ih =>
    exact ih hs fun ψ hψ ↦ hΔ ψ (Multiset.mem_add.mpr (.inl hψ))
  | @weakeningRight Γ φ _ ih =>
    apply cut (ih hs hΔ)
    exact falsum (IsFormulaSetᵢ.insert_iff.mpr ⟨hfalsum, hs⟩) (hf φ)
      (mem_bitInsert_iff.mpr <| .inl rfl)
  | verum =>
    change Derivableᵢ L s (^⊥ ^🡒 ^⊥)
    exact impRight <| initial (IsFormulaSetᵢ.insert_iff.mpr ⟨hfalsum, hs⟩)
      (mem_bitInsert_iff.mpr <| .inl rfl)
  | falsum => exact initial hs (hΔ ⊥ (by simp))
  | @positiveImply Γ φ ψ _ ih => exact impRight <| ih (hf' φ hs) (hmem hΔ)
  | @negativeImply Γ Δ Ξ φ ψ _ _ ih₁ ih₂ =>
    apply impLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (hΔ (φ 🡒 ψ) (by simp [Multiset.mem_add]))
    · exact ih₁ hs fun χ hχ ↦ hΔ χ (by simp [Multiset.mem_add, hχ])
    · exact ih₂ (hf' ψ hs) <| hmem fun χ hχ ↦ hΔ χ (by simp [Multiset.mem_add, hχ])
  | positiveAnd _ _ ih₁ ih₂ => exact andRight (ih₁ hs hΔ) (ih₂ hs hΔ)
  | @negativeAnd Γ Ξ φ ψ _ ih =>
    apply andLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (hΔ (φ ⋏ ψ) (by simp [Multiset.mem_add]))
    apply ih (hf' φ (hf' ψ hs))
    intro χ hχ
    rcases Multiset.mem_add.mp hχ with hχ | hχ
    · exact mem_bitInsert_iff.mpr <| .inr <| mem_bitInsert_iff.mpr <| .inr <|
        hΔ χ (Multiset.mem_add.mpr (.inl hχ))
    · rcases show χ = φ ∨ χ = ψ by simpa using hχ with rfl | rfl
      · exact mem_bitInsert_iff.mpr <| .inl rfl
      · exact mem_bitInsert_iff.mpr <| .inr <| mem_bitInsert_iff.mpr <| .inl rfl
  | positiveOrLeft _ ih => exact orRight₁ (hf _) (ih hs hΔ)
  | positiveOrRight _ ih => exact orRight₂ (hf _) (ih hs hΔ)
  | @negativeOr Γ Ξ φ ψ _ _ ih₁ ih₂ =>
    have h : ∀ χ ∈ Γ, (⌜χ⌝ : V) ∈ s := fun χ hχ ↦ hΔ χ (Multiset.mem_add.mpr (.inl hχ))
    apply orLeft (p := ⌜φ⌝) (q := ⌜ψ⌝) (hΔ (φ ⋎ ψ) (by simp [Multiset.mem_add]))
    · exact ih₁ (hf' φ hs) (hmem h)
    · exact ih₂ (hf' ψ hs) (hmem h)
  | @positiveForall Γ φ _ ih =>
    apply allRight (hf₁ φ)
    rw [← quote_free]
    apply ih (IsFormulaSetᵢ.setShiftᵢ_iff.mpr hs)
    intro ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.mp hψ
    exact mem_setShiftᵢ_iff.mpr ⟨_, hΔ χ hχ, quote_shift χ⟩
  | @negativeForall Γ Ξ φ t _ ih =>
    apply allLeft (p := ⌜φ⌝) (u := ⌜t⌝) (hΔ (∀¹ φ) (by simp [Multiset.mem_add])) (isTerm_quote t)
    rw [← quote_subst₁]
    exact ih (hf' _ hs) <| hmem fun χ hχ ↦ hΔ χ (Multiset.mem_add.mpr (.inl hχ))
  | @positiveExists Γ φ t _ ih =>
    apply exsRight (hf₁ φ) (isTerm_quote t)
    rw [← quote_subst₁]
    exact ih hs hΔ
  | @negativeExists Γ Ξ φ _ ih =>
    apply exsLeft (p := ⌜φ⌝) (hΔ (∃¹ φ) (by simp [Multiset.mem_add]))
    have e : shiftᵢ L (Ξ.elim ^⊥ (⌜·⌝) : V) = Ξ.shift.elim ^⊥ (⌜·⌝) := by
      cases Ξ with
      | none => simp
      | some χ => exact (quote_shift χ).symm
    rw [e, ← quote_free]
    apply ih (hf' _ (IsFormulaSetᵢ.setShiftᵢ_iff.mpr hs))
    apply hmem
    intro χ hχ
    obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hχ
    exact mem_setShiftᵢ_iff.mpr ⟨_, hΔ ψ (Multiset.mem_add.mpr (.inl hψ)), quote_shift ψ⟩

private lemma setOf_quote_mem_insert (φ : Propositionᵢ L) (s : ℕ) :
    {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ insert (⌜φ⌝ : ℕ) s} =
      insert φ {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} := by
  ext
  simp

private lemma setOf_quote_mem_setShiftᵢ {s : ℕ} (hs : IsFormulaSetᵢ L s) :
    {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ setShiftᵢ L s} =
      Rewriting.shift '' {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, mem_setShiftᵢ_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨χ, rfl⟩ := (hs x hx).sound
    exact ⟨χ, hx, ((quote_inj_iff (V := ℕ)).mp <| h.trans (quote_shift χ).symm).symm⟩
  · rintro ⟨χ, hχ, rfl⟩
    exact ⟨_, hχ, quote_shift χ⟩

lemma sound {s : ℕ} {φ : Propositionᵢ L} (h : Derivableᵢ L s ⌜φ⌝) :
    LJ.Derivable {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} φ := by
  obtain ⟨d, H⟩ := h
  induction d using Nat.strongRec generalizing s φ with
  | ind d ih =>
  obtain ⟨p, q, d₁, d₂, rfl, hs, hr, h⟩ := derivationOfᵢ_iff.mp H
  have ih₁ {s' : ℕ} {ψ : Propositionᵢ L} (h : DerivationOfᵢ L d₁ s' ⌜ψ⌝) :
      LJ.Derivable {χ : Propositionᵢ L | (⌜χ⌝ : ℕ) ∈ s'} ψ :=
    ih d₁ (by simp) h
  have ih₂ {s' : ℕ} {ψ : Propositionᵢ L} (h : DerivationOfᵢ L d₂ s' ⌜ψ⌝) :
      LJ.Derivable {χ : Propositionᵢ L | (⌜χ⌝ : ℕ) ∈ s'} ψ :=
    ih d₂ (by simp) h
  have quoted {n x : ℕ} (h : IsSemiformulaᵢ L n x) : ∃ F : Semipropositionᵢ L n, ⌜F⌝ = x := h.sound
  have formula {d' s' x : ℕ} (h : DerivationOfᵢ L d' s' x) : IsFormulaᵢ L x :=
    (show Derivableᵢ L s' x from ⟨d', h⟩).isFormulaᵢ
  cases h with
  | initial h => exact .of_mem h
  | falsum h => exact .of_falsum <| .of_mem (φ := ⊥) (by simpa using h)
  | weakening h hd => exact (ih₁ hd).mono fun ψ hψ ↦ h hψ
  | shift e e' hd =>
    obtain ⟨Q, rfl⟩ := quoted (formula hd)
    obtain rfl : φ = Rewriting.shift Q :=
      (quote_inj_iff (V := ℕ)).mp <| e'.trans (quote_shift Q).symm
    have hp : IsFormulaSetᵢ L p :=
      (show Derivableᵢ L p (⌜Q⌝ : ℕ) from ⟨d₁, hd⟩).isFormulaSetᵢ
    rw [e, setOf_quote_mem_setShiftᵢ hp]
    exact (ih₁ hd).shift
  | cut hd₁ hd₂ =>
    obtain ⟨P, rfl⟩ := quoted (formula hd₁)
    have h₂ := ih₂ hd₂
    rw [setOf_quote_mem_insert] at h₂
    exact (ih₁ hd₁).cut h₂
  | andRight e hd₁ hd₂ =>
    obtain ⟨P, rfl⟩ := quoted (formula hd₁)
    obtain ⟨Q, rfl⟩ := quoted (formula hd₂)
    obtain rfl : φ = P ⋏ Q := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    exact LJ.Derivable.and_iff.mpr ⟨ih₁ hd₁, ih₂ hd₂⟩
  | andLeft h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    have h₁ := ih₁ hd
    rw [setOf_quote_mem_insert, setOf_quote_mem_insert] at h₁
    have h₂ := LJ.Derivable.and_iff.mp <|
      LJ.Derivable.of_mem (Γ := {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s}) (φ := P ⋏ Q)
        (by simpa using h)
    exact h₂.2.cut <| (h₂.1.mono (Set.subset_insert _ _)).cut h₁
  | orRight₁ e hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [e] using hr
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    obtain rfl : φ = P ⋎ Q := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    exact (ih₁ hd).or_intro_left
  | orRight₂ e hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [e] using hr
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    obtain rfl : φ = P ⋎ Q := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    exact (ih₁ hd).or_intro_right
  | orLeft h hd₁ hd₂ =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    have h₁ := ih₁ hd₁
    have h₂ := ih₂ hd₂
    rw [setOf_quote_mem_insert] at h₁ h₂
    exact (LJ.Derivable.of_mem (φ := P ⋎ Q) (by simpa using h)).or_elim h₁ h₂
  | impRight e hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [e] using hr
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    obtain rfl : φ = P 🡒 Q := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    have h₁ := ih₁ hd
    rw [setOf_quote_mem_insert] at h₁
    exact h₁.deduct
  | impLeft h hd₁ hd₂ =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    obtain ⟨P, rfl⟩ := quoted hpq.1
    obtain ⟨Q, rfl⟩ := quoted hpq.2
    have h₂ := ih₂ hd₂
    rw [setOf_quote_mem_insert] at h₂
    have h₃ : LJ.Derivable {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} (P 🡒 Q) :=
      .of_mem (by simpa using h)
    exact (h₃.mp (ih₁ hd₁)).cut h₂
  | allRight e hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
    obtain ⟨P, rfl⟩ := quoted hp
    obtain rfl : φ = ∀¹ P := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    rw [← quote_free] at hd
    have h₁ := ih₁ hd
    rw [setOf_quote_mem_setShiftᵢ hs] at h₁
    exact LJ.Derivable.all_of_shift h₁
  | allLeft h ht hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    obtain ⟨P, rfl⟩ := quoted hp
    obtain ⟨T, rfl⟩ := IsSemiterm.sound (n := 0) ht
    rw [← quote_subst₁] at hd
    have h₁ := ih₁ hd
    rw [setOf_quote_mem_insert] at h₁
    have h₂ : LJ.Derivable {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} (∀¹ P) :=
      .of_mem (by simpa using h)
    exact (h₂.all_elim T).cut h₁
  | exsRight e ht hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
    obtain ⟨P, rfl⟩ := quoted hp
    obtain ⟨T, rfl⟩ := IsSemiterm.sound (n := 0) ht
    obtain rfl : φ = ∃¹ P := (quote_inj_iff (V := ℕ)).mp <| by simpa using e
    rw [← quote_subst₁] at hd
    exact (ih₁ hd).exs_intro T
  | exsLeft h hd =>
    have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    obtain ⟨P, rfl⟩ := quoted hp
    rw [← quote_free, ← quote_shift] at hd
    have h₁ := ih₁ hd
    rw [setOf_quote_mem_insert, setOf_quote_mem_setShiftᵢ hs] at h₁
    have h₂ := LJ.Derivable.exs_left_of_shift h₁
    rwa [Set.insert_eq_of_mem (show ∃¹ P ∈ {ψ : Propositionᵢ L | (⌜ψ⌝ : ℕ) ∈ s} by
      simpa using h)] at h₂

end Derivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
