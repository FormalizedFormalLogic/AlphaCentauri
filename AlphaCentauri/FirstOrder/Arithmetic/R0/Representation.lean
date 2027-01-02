module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Cobham
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import Foundation.Meta.ClProver

/-!
# Representation of recursively enumerable sets in consistent theories

`𝚺ᴬ₁` formulas whose instances are decided in `𝗥₀` by a partial recursive function of the formula
itself, and numerations of r.e. sets in theories that need not be `𝚺ᴬ₁`-sound.

- [HP98]
- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open Encodable ORingStructure FFL.Entailment
open Nat.Partrec (Code)

namespace R0

private lemma exists_sigma1_separation {F : ℕ → ℕ →. Bool} (hF : Partrec₂ F) :
    ∃ σ : ArithmeticSemisentence 2, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ ∧
      ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] {e x : ℕ} {b : Bool}, b ∈ F e x →
        (V ⊧/![numeral e, numeral x] σ ↔ b = true) := by
  let f : List.Vector ℕ 2 →. ℕ := fun v ↦ (F (v.get 0) (v.get 1)).map encode
  have hf : Partrec f :=
    (hF.comp (Primrec.to_comp (by primrec)) (Primrec.to_comp (by primrec))).map
      (Computable.encode.comp .snd).to₂
  have h := codeOfPartrec'_sigma1 f
  let θ := h.prenex.sigmaInv.val
  have hθ (e x : ℕ) (b : Bool) : b ∈ F e x ↔ ∃ w, ℕ ⊧/![w, encode b, e, x] θ := by
    have h₁ := codeOfPartrec'_spec (Nat.Partrec'.of_part hf) (y := encode b) (v := ![e, x])
    have h₂ := ((Bounding.Prenex.models_exists_prenex.{_, 0} (Γ' := 𝚺) h).choose_spec ℕ
      (encode b :> ![e, x]) Empty.elim).trans (h.prenex.models_sigmaInv _)
    simpa [f, θ] using h₁.symm.trans h₂
  use “e x. ∃ w, !isRegularDef w ∧ !θ w 1 e x ∧ ∀ u < w, ¬!θ u 0 e x”
  and_intros
  · apply Bounding.PrenexHierarchy.exs
    apply Bounding.PrenexHierarchy.zero_iff.mpr
    simp [θ]
  intro V _ _ e x b hb
  have h₁ (i j : ℕ) : V ⊧/![numeral i, numeral j, numeral e, numeral x] θ ↔
      ℕ ⊧/![i, j, e, x] θ := by
    simpa using R0.models_iff_of_Sigma0 (M := V) (σ := θ) (by simp [θ]) (bv := ![i, j, e, x])
  have h₂ (c : Bool) (i : ℕ) (hc : V ⊧/![numeral i, numeral (encode c), numeral e, numeral x] θ) :
      b = c := Part.mem_unique hb <| (hθ e x c).mpr ⟨i, (h₁ _ _).mp hc⟩
  obtain ⟨m, hm⟩ := (hθ e x b).mp hb
  replace hm := (h₁ _ _).mpr hm
  suffices (∃ w, IsRegular w ∧ V ⊧/![w, 1, numeral e, numeral x] θ ∧
      ∀ u < w, ¬V ⊧/![u, 0, numeral e, numeral x] θ) ↔ b = true by simpa using this
  constructor
  · rintro ⟨w, hw, h₃, h₄⟩
    rcases exists_eq_numeral_or_numeral_le_of_isRegular hw m with ⟨i, -, rfl⟩ | rfl | h₅
    · exact h₂ true i (by simpa using h₃)
    · exact h₂ true m (by simpa using h₃)
    · by_contra hb
      obtain rfl : b = false := by simpa using hb
      exact h₄ _ h₅ (by simpa using hm)
  · rintro rfl
    use numeral m, isRegular_numeral m, by simpa using hm
    intro u hu h₃
    obtain ⟨i, rfl⟩ := lt_numeral_iff.mp hu
    simpa using h₂ false i (by simpa using h₃)

/-- A computable binary relation is defined on the numerals of every model of `𝗥₀` by one `𝚺ᴬ₁`
formula. -/
lemma exists_sigma1_of_computablePred {R : ℕ → ℕ → Prop}
    (hR : ComputablePred fun x : ℕ × ℕ ↦ R x.1 x.2) :
    ∃ σ : ArithmeticSemisentence 2, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ ∧
      ∀ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] {m n : ℕ},
        V ⊧/![numeral m, numeral n] σ ↔ R m n := by
  classical
  obtain ⟨σ, hσ, h⟩ := exists_sigma1_separation (F := fun m n ↦ Part.some (decide (R m n)))
    hR.decide.partrec
  exact ⟨σ, hσ, fun {_} _ _ {m n} ↦ by simpa using h (Part.mem_some (decide (R m n)))⟩

/-- For every partial recursive `F` there is a `𝚺ᴬ₁` formula `ξ(x)` such that `𝗥₀` proves `ξ(k)` if
`F ξ k` is `true`, and refutes `ξ(k)` if `F ξ k` is `false`. -/
lemma exists_sigma1_of_partrec {F : ArithmeticSemisentence 1 → ℕ →. Bool} (hF : Partrec₂ F) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧
      ∀ k : ℕ, (true ∈ F ξ k → 𝗥₀ ⊢ ξ/[k]) ∧ (false ∈ F ξ k → 𝗥₀ ⊢ ∼ξ/[k]) := by
  have hU : Partrec₂ fun e x ↦ ((Denumerable.ofNat Code e).eval x).bind
      fun y ↦ (decode (α := Bool) y : Part Bool) :=
    (Code.eval_part.comp ((Computable.ofNat Code).comp .fst) .snd).bind
      (Computable.decode.comp .snd).ofOption.to₂
  obtain ⟨σ, hσ, h⟩ := exists_sigma1_separation hU
  let ξ (c : Code) : ArithmeticSemisentence 1 := (Rew.subst (↑(encode c) :> fun i ↦ #i)) ▹ σ
  have hξ : Computable ξ := Sentence.computable₂_subst_numeral_params.comp (.const σ) .encode
  obtain ⟨c, hc⟩ := Code.fixed_point₂ (f := fun c k ↦ (F (ξ c) k).map encode) <|
    (hF.comp (hξ.comp .fst) .snd).map (Computable.encode.comp .snd).to₂
  have h₁ {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] {k : ℕ} {b : Bool} (hb : b ∈ F (ξ c) k) :
      V ⊧/![numeral k] (ξ c) ↔ b = true := by
    have := h (V := V) (e := encode c) (x := k) (b := b) (by simpa [hc] using hb)
    simpa [ξ, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using this
  use ξ c, hσ.rew _
  intro k
  constructor <;>
  · intro hk
    apply complete.{0}
    intro V _ _
    simpa [Matrix.constant_eq_singleton] using h₁ hk

/-- If `P` and `Q` are r.e., there is a `𝚺ᴬ₁` formula `ξ(x)` such that, whenever `P ξ k` or `Q ξ k`
holds, `𝗥₀` proves `ξ(k)` and `P ξ k` holds, or `𝗥₀` refutes `ξ(k)` and `Q ξ k` holds. -/
lemma exists_sigma1_of_rePred {P Q : ArithmeticSemisentence 1 → ℕ → Prop}
    (hP : REPred fun x : ArithmeticSemisentence 1 × ℕ ↦ P x.1 x.2)
    (hQ : REPred fun x : ArithmeticSemisentence 1 × ℕ ↦ Q x.1 x.2) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧
      ∀ k : ℕ, P ξ k ∨ Q ξ k → P ξ k ∧ 𝗥₀ ⊢ ξ/[k] ∨ Q ξ k ∧ 𝗥₀ ⊢ ∼ξ/[k] := by
  obtain ⟨F, hF, h⟩ := Partrec.merge' (hP.map (Computable.const true).to₂)
    (hQ.map (Computable.const false).to₂)
  obtain ⟨ξ, hξ, H⟩ := exists_sigma1_of_partrec (F := fun ξ k ↦ F (ξ, k)) hF
  use ξ, hξ
  intro k hk
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp <| (h (ξ, k)).2.mpr <| by simpa [Part.assert] using hk
  have := (h (ξ, k)).1 b hb
  cases b with
  | true => exact .inl ⟨by simpa using this, (H k).1 hb⟩
  | false => exact .inr ⟨by simpa using this, (H k).2 hb⟩

end R0

variable {p q : ℕ → Prop}

section family

variable {ι : Type*} {T : ι → ArithmeticTheory} [∀ i, 𝗥₀ ⪯ T i] [∀ i, Consistent (T i)]

/-- Let `T` be a family of consistent extensions of `𝗥₀` such that the sentences provable in some
`T i` form an r.e. set. Disjoint r.e. sets are numerated by a `𝚺ᴬ₁` formula and its negation in all
`T i` at once, and the formula defines the first set in `ℕ`.
- [HP98]
- [Lin97]
-/
theorem exists_simultaneous_numeration (hT : REPred fun σ ↦ ∃ i, T i ⊢ σ) (hp : REPred p)
    (hq : REPred q) (h : ∀ k, ¬(p k ∧ q k)) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧ ∀ k : ℕ,
      (ℕ ⊧/![k] ξ ↔ p k) ∧ ∀ i, (T i ⊢ ξ/[k] ↔ p k) ∧ (T i ⊢ ∼ξ/[k] ↔ q k) := by
  have : 𝗤.RE := .ofFinite RobinsonQ.finite
  have hQ : REPred fun σ ↦ 𝗤 ⊢ σ := Theory.rePred_theory
  have hs := Sentence.computable₂_subst_numeral
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_rePred
    (P := fun ξ k ↦ p k ∨ ∃ i, T i ⊢ ∼ξ/[k]) (Q := fun ξ k ↦ q k ∨ 𝗤 ⊢ ξ/[k] ∨ ∃ i, T i ⊢ ξ/[k])
    ((hp.comp .snd).or <| hT.comp <| Sentence.computable_neg.comp hs)
    ((hq.comp .snd).or <| (hQ.comp hs).or <| hT.comp hs)
  use ξ, hξ
  intro k
  have h₁ : ℕ ⊧/![k] ξ ↔ 𝗤 ⊢ ξ/[k] := by
    simpa [Matrix.constant_eq_singleton] using
      sigma_one_completeness_iff (T := 𝗤) (σ := ξ/[k]) (by simpa using hξ.hierarchy)
  have h₂ (U : ArithmeticTheory) [𝗥₀ ⪯ U] [Consistent U] :
      (𝗥₀ ⊢ ξ/[k] → U ⊢ ξ/[k] ∧ U ⊬ ∼ξ/[k]) ∧ (𝗥₀ ⊢ ∼ξ/[k] → U ⊢ ∼ξ/[k] ∧ U ⊬ ξ/[k]) := by
    have h₃ : ¬(U ⊢ ξ/[k] ∧ U ⊢ ∼ξ/[k]) := by
      rintro ⟨h, h'⟩
      exact Consistent.not_bot (𝓢 := U) <| by cl_prover [h, h']
    have h₄ : 𝗥₀ ⊢ ξ/[k] → U ⊢ ξ/[k] := WeakerThan.pbl
    have h₅ : 𝗥₀ ⊢ ∼ξ/[k] → U ⊢ ∼ξ/[k] := WeakerThan.pbl
    tauto
  have h₃ := h₂ 𝗤
  replace h₂ (i : ι) := h₂ (T i)
  have := H k
  have := h k
  rw [h₁]
  constructor
  · grind
  · intro i
    have : T i ⊢ ξ/[k] → ∃ i, T i ⊢ ξ/[k] := fun h ↦ ⟨i, h⟩
    have : T i ⊢ ∼ξ/[k] → ∃ i, T i ⊢ ∼ξ/[k] := fun h ↦ ⟨i, h⟩
    grind

/-- Disjoint r.e. sets are numerated by a `𝚺ᴬ₁` formula and its negation in finitely many consistent
r.e. extensions of `𝗥₀` at once, and the formula defines the first set in `ℕ`.
- [HP98]
- [Lin97]
-/
theorem exists_simultaneous_numeration_of_finite [Finite ι] [∀ i, (T i).RE] (hp : REPred p)
    (hq : REPred q) (h : ∀ k, ¬(p k ∧ q k)) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧ ∀ k : ℕ,
      (ℕ ⊧/![k] ξ ↔ p k) ∧ ∀ i, (T i ⊢ ξ/[k] ↔ p k) ∧ (T i ⊢ ∼ξ/[k] ↔ q k) :=
  exists_simultaneous_numeration (.exists_finite fun _ ↦ Theory.rePred_theory) hp hq h

end family

variable {T : ArithmeticTheory} [T.RE] [𝗥₀ ⪯ T] [Consistent T]

/-- Every r.e. set is numerated in a consistent r.e. extension of `𝗥₀` by a `𝚺ᴬ₁` formula which
defines it in `ℕ`.
- [HP98]
- [Lin97]
-/
theorem exists_correct_numeration (hp : REPred p) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧
      ∀ k : ℕ, (T ⊢ ξ/[k] ↔ p k) ∧ (ℕ ⊧/![k] ξ ↔ p k) := by
  obtain ⟨ξ, hξ, h⟩ := exists_simultaneous_numeration_of_finite (T := fun _ : Unit ↦ T) hp
    (.const False) (by simp)
  exact ⟨ξ, hξ, fun k ↦ ⟨((h k).2 ()).1, (h k).1⟩⟩

/-- Disjoint r.e. sets are numerated in a consistent r.e. extension of `𝗥₀` by a `𝚺ᴬ₁` formula and
its negation.
- [HP98]
- [Lin97]
-/
theorem exists_numeration_pair (hp : REPred p) (hq : REPred q) (h : ∀ k, ¬(p k ∧ q k)) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧
      ∀ k : ℕ, (T ⊢ ξ/[k] ↔ p k) ∧ (T ⊢ ∼ξ/[k] ↔ q k) := by
  obtain ⟨ξ, hξ, H⟩ := exists_simultaneous_numeration_of_finite (T := fun _ : Unit ↦ T) hp hq h
  exact ⟨ξ, hξ, fun k ↦ (H k).2 ()⟩

/-- Every r.e. set is numerated in a consistent r.e. extension of `𝗥₀` by a `𝚺ᴬ₁` formula and by a
`𝚷ᴬ₁` formula.
- [HP98]
- [Lin97]
-/
theorem exists_numeration (hp : REPred p) (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧
      ∀ k : ℕ, T ⊢ ξ/[k] ↔ p k := by
  match Γ with
  | 𝚺 =>
    obtain ⟨ξ, hξ, h⟩ := exists_numeration_pair (T := T) hp (.const False) (by simp)
    exact ⟨ξ, hξ, fun k ↦ (h k).1⟩
  | 𝚷 =>
    obtain ⟨ξ, hξ, h⟩ := exists_numeration_pair (T := T) (.const False) hp (by simp)
    exact ⟨∼ξ, by simpa using hξ, fun k ↦ by simpa using (h k).2⟩

end FFL.FirstOrder.Arithmetic
