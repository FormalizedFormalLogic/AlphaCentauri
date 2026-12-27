module

public import AlphaCentauri.FirstOrder.Arithmetic.Collection.Strong
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic

/-! # Cofinal extensions of models of arithmetic

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Semiformula Tarski.Structure

universe u v

variable {M : Type u} {N : Type v} [ORingStructure M] [ORingStructure N]

/-- An embedding is cofinal if every element of the extension is below some element of the image.
- [Kay91] -/
def IsCofinalEmbedding (ι : M ↪ₛ[ℒₒᵣ] N) : Prop := ∀ y : N, ∃ x : M, y < ι x

/-- Strong collection for tuples: below every `b`, the witnesses of a formula with parameters are
bounded at all tuples that have one. -/
private lemma exists_bound_of_forall_lt [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}
    (φ : ArithmeticSemiformula M (n + 1)) (b : M) :
    ∃ c, ∀ e : Fin n → M, (∀ i, e i < b) → (∃ x, φ.Eval (x :> e) id) →
      ∃ x < c, φ.Eval (x :> e) id := by
  induction n with
  | zero =>
    by_cases h : ∃ x, φ.Eval ![x] id
    · obtain ⟨x, hx⟩ := h
      use x + 1
      intro e _ _
      exact ⟨x, by simp, by simpa [Matrix.empty_eq] using hx⟩
    · use 0
      intro e _ he
      exact (h <| by simpa [Matrix.empty_eq] using he).elim
  | succ n ih =>
    let φ' : ArithmeticSemiformula M (n + 3) :=
      Rew.subst (#0 :> #1 :> fun i ↦ #i.succ.succ.succ) ▹ φ
    let ψ : ArithmeticSemiformula M (n + 1) := ((∃¹ φ') 🡒 φ'.bexsLT #1).ballLT &b
    have hψ (x : M) (e : Fin n → M) : ψ.Eval (x :> e) id ↔ ∀ a < b,
        (∃ y, φ.Eval (y :> a :> e) id) → ∃ y < x, φ.Eval (y :> a :> e) id := by
      have (y a : M) : φ'.Eval (y :> a :> x :> e) id ↔ φ.Eval (y :> a :> e) id := by
        simp only [φ', eval_substs]
        congr! 2
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases <;> simp
      simp [ψ, eval_ballLT, eval_bexsLT, this]
    obtain ⟨c, hc⟩ := ih ψ
    use c
    intro e he h
    obtain ⟨a, e, rfl⟩ : ∃ a e', e = a :> e' := ⟨_, _, (Matrix.cons_head_tail e).symm⟩
    obtain ⟨s, hs⟩ := Bounding.Hierarchy.exists_level ℬ[<, ℒₒᵣ] φ
    obtain ⟨d, hd⟩ := strong_collection (n := s) (R := fun a y ↦ φ.Eval (y :> a :> e) id)
      (((Bounding.definable_of_hierarchy ((hs 𝚺).mono (Nat.le_succ s)) id).retractiont
        (#1 :> #0 :> fun i ↦ &(e i))).of_iff fun v ↦ by
          congr! 2
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ i => cases i using Fin.cases <;> simp) b
    obtain ⟨x, hx, h₁⟩ := hc e (fun i ↦ he i.succ) ⟨d, (hψ d e).mpr hd⟩
    obtain ⟨y, hy, h₂⟩ := (hψ x e).mp h₁ a (he 0) h
    exact ⟨y, hy.trans hx, h₂⟩

/-- Below every `b`, the formula `φ` with parameters from `M` is equivalent to one and the same
bounded formula in `M` and in `N`. -/
private def HasBoundedEquivalents (ι : M ↪ₛ[ℒₒᵣ] N) {n : ℕ} (φ : ArithmeticSemiformula M n) :
    Prop :=
  ∀ b : M, ∃ δ : ArithmeticSemiformula M n, ℬ[<, ℒₒᵣ].Closure δ ∧
    (∀ e : Fin n → M, (∀ i, e i < b) → (φ.Eval e id ↔ δ.Eval e id)) ∧
    ∀ e : Fin n → N, (∀ i, e i < ι b) → (φ.Eval e ι ↔ δ.Eval e ι)

private lemma HasBoundedEquivalents.neg {ι : M ↪ₛ[ℒₒᵣ] N} {n : ℕ} {φ : ArithmeticSemiformula M n}
    (h : HasBoundedEquivalents ι φ) : HasBoundedEquivalents ι (∼φ) := by
  intro b
  obtain ⟨δ, hδ, hM, hN⟩ := h b
  exact ⟨∼δ, hδ.neg, fun e he ↦ by simp [hM e he], fun e he ↦ by simp [hN e he]⟩

section

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {ι : M ↪ₛ[ℒₒᵣ] N}

/-- A bounded formula with parameters from `M` which holds at all tuples of `M` below `b` holds at
all tuples of `N` below `ι b`. -/
private lemma eval_of_forall_lt (h : IsElementary ℬ[<, ℒₒᵣ].Closure ι) {n : ℕ}
    {δ : ArithmeticSemiformula M n} (hδ : ℬ[<, ℒₒᵣ].Closure δ) {b : M}
    (H : ∀ e : Fin n → M, (∀ i, e i < b) → δ.Eval e id) {e : Fin n → N} (he : ∀ i, e i < ι b) :
    δ.Eval e ι := by
  induction n with
  | zero =>
    simpa [Matrix.empty_eq] using
      (h.eval_iff_of_rewriteMap (fun _ ↦ hδ.rew _) ![] id).mpr (H ![] (by simp))
  | succ n ih =>
    obtain ⟨a, e, rfl⟩ : ∃ a e', e = a :> e' := ⟨_, _, (Matrix.cons_head_tail e).symm⟩
    have h₁ : (δ.ballLT &b).Eval e ι := by
      apply ih
      · simpa using hδ
      · intro e he
        simp only [eval_ballLT, Semiterm.val_fvar, id]
        intro x hx
        apply H
        intro i
        cases i using Fin.cases <;> simp [hx, he]
      · exact fun i ↦ he i.succ
    simp only [eval_ballLT, Semiterm.val_fvar] at h₁
    exact h₁ a (he 0)

variable (hι : IsCofinalEmbedding ι) (h : IsElementary ℬ[<, ℒₒᵣ].Closure ι)

include hι h

lemma IsCofinalEmbedding.models_peanoMinus : N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  have htrans {x y z : N} (hxy : x < y) (hyz : y < z) : x < z := by
    obtain ⟨b, hb⟩ := hι z
    let δ : ArithmeticSemiformula M 1 :=
      ((“#0 < #2” : ArithmeticSemiformula M 3).ballLT #0).ballLT #0
    have h₁ : δ.Eval ![z] ι := by
      apply eval_of_forall_lt h (b := b)
      · exact Bounding.Closure.ballLT_iff.mpr <| Bounding.Closure.ballLT_iff.mpr <|
          .of_open (by simp)
      · intro e _
        simp only [δ, eval_ballLT]
        intro y hy x hx
        simpa using hx.trans hy
      · simpa using hb
    simp only [δ, eval_ballLT] at h₁
    simpa using h₁ y hyz x hxy
  have hbound {n : ℕ} (e : Fin n → N) : ∃ b, ∀ i, e i < ι b := by
    choose c hc using fun i ↦ hι (e i)
    obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
    use b + 1
    intro i
    exact htrans (hc i) <| (EmbeddingClass.map_lt_map_iff ι).mpr <|
      lt_succ_iff_le.mpr <| hb <| Set.mem_range_self i
  have key {Γ : Polarity} {n : ℕ} {φ : ArithmeticSemiformula M n}
      (hφ : ℬ[<, ℒₒᵣ].PrenexBlock Γ φ) (hΓ : Γ = 𝚷) (H : ∀ e : Fin n → M, φ.Eval e id)
      (e : Fin n → N) : φ.Eval e ι := by
    induction hφ with
    | bounded hφ =>
      obtain ⟨b, hb⟩ := hbound e
      exact eval_of_forall_lt h hφ (fun e _ ↦ H e) hb
    | exs => simp at hΓ
    | all _ ih =>
      apply eval_all.mpr
      intro x
      apply ih hΓ
      intro e
      obtain ⟨a, e, rfl⟩ : ∃ a e', e = a :> e' := ⟨_, _, (Matrix.cons_head_tail e).symm⟩
      exact eval_all.mp (H e) a
  apply models_theory_iff.mpr
  intro σ hσ
  have h₁ : M↓[ℒₒᵣ] ⊧ σ := models_theory_iff.mp inferInstance σ hσ
  have h₂ := key ((PeanoMinus.prenexBlock σ hσ).rew (Rew.emb : Rew ℒₒᵣ Empty 0 M 0)) rfl
    (fun e ↦ by simpa [models_iff, Matrix.empty_eq] using h₁) ![]
  simpa [models_iff] using h₂

section

variable [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

private lemma HasBoundedEquivalents.exs {n : ℕ} {φ : ArithmeticSemiformula M (n + 1)}
    (ih : HasBoundedEquivalents ι φ) : HasBoundedEquivalents ι (∃¹ φ) := by
  intro b
  have ih (c : M) : ∃ δ : ArithmeticSemiformula M (n + 1), ℬ[<, ℒₒᵣ].Closure δ ∧
      (∀ e : Fin n → M, (∀ i, e i < b) → ∀ x < c, (φ.Eval (x :> e) id ↔ δ.Eval (x :> e) id)) ∧
      ∀ e : Fin n → N, (∀ i, e i < ι b) → ∀ x < ι c,
        (φ.Eval (x :> e) ι ↔ δ.Eval (x :> e) ι) := by
    obtain ⟨δ, hδ, hM, hN⟩ := ih (max b c)
    have hmono {x y : M} (hxy : x ≤ y) : ι x ≤ ι y := by
      rcases hxy.eq_or_lt with rfl | hxy
      · rfl
      · exact ((EmbeddingClass.map_lt_map_iff ι).mpr hxy).le
    exact ⟨δ, hδ,
      fun e he x hx ↦ hM _ <| Fin.cases (by simp [hx]) (by simp [he]),
      fun e he x hx ↦ hN _ <| Fin.cases (hx.trans_le <| hmono <| le_max_right b c)
        fun i ↦ (he i).trans_le <| hmono <| le_max_left b c⟩
  obtain ⟨c, hc⟩ := exists_bound_of_forall_lt φ b
  obtain ⟨δ, hδ, hM, hN⟩ := ih c
  use δ.bexsLT &c
  simp only [eval_ex, eval_bexsLT, Semiterm.val_fvar, id]
  and_intros
  · simpa using hδ
  · intro e he
    constructor
    · intro h₁
      obtain ⟨x, hx, h₂⟩ := hc e he h₁
      exact ⟨x, hx, (hM e he x hx).mp h₂⟩
    · rintro ⟨x, hx, h₁⟩
      exact ⟨x, (hM e he x hx).mpr h₁⟩
  · intro e he
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨d, hd⟩ := hι x
      obtain ⟨δ', hδ', hM', hN'⟩ := ih d
      have h₁ : (δ'.bexsLT &d 🡒 δ.bexsLT &c).Eval e ι := by
        apply eval_of_forall_lt h _ _ he
        · exact .or (Bounding.Closure.bexsLT_iff.mpr hδ').neg <|
            Bounding.Closure.bexsLT_iff.mpr hδ
        · intro e he
          simp only [LogicalConnective.HomClass.map_imply, eval_bexsLT, Semiterm.val_fvar, id]
          rintro ⟨x, hx, h₂⟩
          obtain ⟨y, hy, h₃⟩ := hc e he ⟨x, (hM' e he x hx).mpr h₂⟩
          exact ⟨y, hy, (hM e he y hy).mp h₃⟩
      simp only [LogicalConnective.HomClass.map_imply, eval_bexsLT, Semiterm.val_fvar] at h₁
      exact h₁ ⟨x, hd, (hN' e he x hd).mp hx⟩
    · rintro ⟨x, hx, h₁⟩
      exact ⟨x, (hN e he x hx).mpr h₁⟩

private lemma hasBoundedEquivalents {n : ℕ} (φ : ArithmeticSemiformula M n) :
    HasBoundedEquivalents ι φ := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel | hnrel =>
    exact fun _ ↦ ⟨_, by simp, fun _ _ ↦ .rfl, fun _ _ ↦ .rfl⟩
  | hand φ ψ ihφ ihψ =>
    intro b
    obtain ⟨δ₁, h₁, hM₁, hN₁⟩ := ihφ b
    obtain ⟨δ₂, h₂, hM₂, hN₂⟩ := ihψ b
    exact ⟨δ₁ ⋏ δ₂, h₁.and h₂, fun e he ↦ by simp [hM₁ e he, hM₂ e he],
      fun e he ↦ by simp [hN₁ e he, hN₂ e he]⟩
  | hor φ ψ ihφ ihψ =>
    intro b
    obtain ⟨δ₁, h₁, hM₁, hN₁⟩ := ihφ b
    obtain ⟨δ₂, h₂, hM₂, hN₂⟩ := ihψ b
    exact ⟨δ₁ ⋎ δ₂, h₁.or h₂, fun e he ↦ by simp [hM₁ e he, hM₂ e he],
      fun e he ↦ by simp [hN₁ e he, hN₂ e he]⟩
  | hexs φ ih => exact ih.exs hι h
  | hall φ ih => simpa using (ih.neg.exs hι h).neg

end

/-- A cofinal `𝚫ᴬ₀`-elementary extension of a model of `𝗣𝗔` is elementary.
- [Kay91] -/
theorem IsCofinalEmbedding.isElementary : IsElementary (fun _ ↦ True) ι := by
  have := hι.models_peanoMinus h
  intro n φ _ e f
  let φ' : ArithmeticSemiformula M n := Rew.rewriteMap f ▹ φ
  obtain ⟨b, hb⟩ := (Set.finite_range e).bddAbove
  replace hb (i : Fin n) : e i < b + 1 := lt_succ_iff_le.mpr <| hb <| Set.mem_range_self i
  obtain ⟨δ, hδ, hM, hN⟩ := hasBoundedEquivalents hι h φ' (b + 1)
  calc
    φ.Eval (ι ∘ e) (ι ∘ f) ↔ φ'.Eval (ι ∘ e) ι := by simp [φ', eval_rewriteMap, Function.comp_def]
    _ ↔ δ.Eval (ι ∘ e) ι := hN _ fun i ↦ (EmbeddingClass.map_lt_map_iff ι).mpr (hb i)
    _ ↔ δ.Eval e id := h.eval_iff_of_rewriteMap (fun _ ↦ hδ.rew _) e id
    _ ↔ φ'.Eval e id := (hM e hb).symm
    _ ↔ φ.Eval e f := by simp [φ', eval_rewriteMap]

/-- A cofinal `𝚫ᴬ₀`-elementary extension of a model of `𝗣𝗔` is a model of `𝗣𝗔`.
- [Kay91] -/
theorem IsCofinalEmbedding.models_PA : N↓[ℒₒᵣ] ⊧* 𝗣𝗔 :=
  ⟨fun σ hσ ↦ (IsElementary.models_iff (hι.isElementary h) σ).mpr <|
    Semantics.ModelsSet.models _ hσ⟩

end

end FFL.FirstOrder.Arithmetic
