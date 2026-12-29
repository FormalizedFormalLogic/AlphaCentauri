module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation

/-!
# Independent formulas of consistent r.e. theories

- [HP98]
- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment

/-- The members of an r.e. family of consistent extensions of `𝗥₀` have a common independent `𝚷ᴬ₁`
sentence.
- [Lin97] -/
theorem exists_independent_of_family {ι : Type*} [Primcodable ι] {T : ι → ArithmeticTheory}
    (hT : REPred fun x : ι × ArithmeticSentence ↦ x.2 ∈ T x.1) [∀ i, 𝗥₀ ⪯ T i]
    [∀ i, Consistent (T i)] :
    ∃ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π ∧ ∀ i, Independent (T i) π := by
  have h {f : ArithmeticSemisentence 1 × ℕ → ArithmeticSentence} (hf : Computable f) :
      REPred fun x ↦ ∃ i, T i ⊢ f x :=
    ((Theory.rePred_provable hT).comp <| Computable.snd.pair <| hf.comp .fst).projection
  have hs := Sentence.computable₂_subst_numeral
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_rePred (P := fun ξ k ↦ ∃ i, T i ⊢ ∼ξ/[k])
    (Q := fun ξ k ↦ ∃ i, T i ⊢ ξ/[k]) (h <| Sentence.computable_neg.comp hs) (h hs)
  have h₁ (i : ι) : ¬(T i ⊢ ξ/[(0 : ℕ)] ∧ T i ⊢ ∼ξ/[(0 : ℕ)]) := by
    rintro ⟨h₂, h₃⟩
    exact Consistent.not_bot (𝓢 := T i) <| by cl_prover [h₂, h₃]
  have h₂ : ¬((∃ i, T i ⊢ ∼ξ/[(0 : ℕ)]) ∨ ∃ i, T i ⊢ ξ/[(0 : ℕ)]) := by
    intro h
    rcases H 0 h with ⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩
    · exact h₁ i ⟨WeakerThan.pbl h, hi⟩
    · exact h₁ i ⟨hi, WeakerThan.pbl h⟩
  push Not at h₂
  exact ⟨∼ξ/[(0 : ℕ)], by simpa using hξ, fun i ↦ ⟨h₂.1 i, by simpa using h₂.2 i⟩⟩

section

variable {T : ArithmeticTheory}

/-- The extension of `T` that decides `ξ(k)` as `s[k]` says, for every `k < s.length`. -/
private def decided (T : ArithmeticTheory) (ξ : ArithmeticSemisentence 1) (s : List Bool) :
    ArithmeticTheory :=
  T ∪ {σ | ∃ k : ℕ, s[k]?.map (fun b ↦ bif b then ξ/[k] else ∼ξ/[k]) = some σ}

private lemma rePred_decided_provable_bot [T.RE] :
    REPred fun x : ArithmeticSemisentence 1 × List Bool ↦ decided T x.1 x.2 ⊢ ⊥ := by
  apply (Theory.rePred_provable (T := fun x : ArithmeticSemisentence 1 × List Bool ↦
    decided T x.1 x.2) _).comp (Computable.id.pair (.const ⊥))
  apply (Theory.RE.re.comp .snd).or
  apply REPred.projection (p := fun x : ((ArithmeticSemisentence 1 × List Bool) ×
    ArithmeticSentence) × ℕ ↦ x.1.1.2[x.2]?.map
      (fun b ↦ bif b then x.1.1.1/[x.2] else ∼x.1.1.1/[x.2]) = some x.1.2)
  have h₁ : Computable fun x : (((ArithmeticSemisentence 1 × List Bool) × ArithmeticSentence) × ℕ)
      × Bool ↦ (x.1.1.1.1/[x.1.2] : ArithmeticSentence) :=
    Sentence.computable₂_subst_numeral.comp
      (Computable.fst.comp <| Computable.fst.comp <| Computable.fst.comp .fst)
      (Computable.snd.comp .fst)
  have h₂ := Computable.option_map (Primrec.list_getElem?.to_comp.comp
    (Computable.snd.comp <| Computable.fst.comp .fst) .snd)
    (Computable.cond .snd h₁ (Sentence.computable_neg.comp h₁)).to₂
  exact (Primrec.eq.computablePred.to_re.comp <|
    h₂.pair <| Computable.option_some.comp <| Computable.snd.comp .fst).of_eq <| by simp

private lemma exists_decided_unprovable_bot [T.RE] [𝗥₀ ⪯ T] [Consistent T] :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 ξ ∧
      ∀ s, decided T ξ s ⊬ ⊥ := by
  obtain ⟨c, hc, hc₁, hc₂⟩ := (rePred_decided_provable_bot (T := T)).exists_partrec
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_partrec
    (F := fun ξ k ↦ (c ξ).bind fun s ↦ (s[k]? : Part Bool)) <| (hc.comp .fst).bind <|
      (Primrec.list_getElem?.to_comp.comp .snd (Computable.snd.comp .fst)).ofOption.to₂
  use ξ, hξ
  intro s h
  obtain ⟨s, hs⟩ := Part.dom_iff_mem.mp <| (hc₂ ξ).mpr ⟨s, h⟩
  have h₁ : decided T ξ s ⪯ T := by
    apply WeakerThan.ofAxm!
    rintro σ (hσ | ⟨k, hk⟩)
    · exact by_axm hσ
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hk
    have h₂ : b ∈ (c ξ).bind fun s ↦ (s[k]? : Part Bool) :=
      Part.mem_bind hs <| by simpa using hb
    cases b
    · exact WeakerThan.pbl <| (H k).2 h₂
    · exact WeakerThan.pbl <| (H k).1 h₂
  exact Consistent.not_bot (𝓢 := T) <| h₁.pbl <| hc₁ ξ s hs

/-- For a consistent r.e. extension `T` of `𝗥₀` there are a `𝚷ᴬ₁` and a `𝚺ᴬ₁` formula `ξ(x)` such
that `T` stays consistent when, for every numeral `k`, one of `ξ(k)` and `∼ξ(k)` is added to it, in
any combination.
- [HP98]
- [Lin97]
-/
theorem exists_independent_formula [T.RE] [𝗥₀ ⪯ T] [Consistent T] (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧
      ∀ f : ℕ → Bool, Consistent (T ∪ Set.range fun k : ℕ ↦ bif f k then ξ/[k] else ∼ξ/[k]) := by
  obtain ⟨ξ, hξ, h⟩ := exists_decided_unprovable_bot (T := T)
  have h₁ (f : ℕ → Bool) :
      Consistent (T ∪ Set.range fun k : ℕ ↦ bif f k then ξ/[k] else ∼ξ/[k]) := by
    apply consistent_iff_unprovable_bot.mpr
    intro hb
    obtain ⟨⟨s, hs⟩, hsb⟩ := Theory.compact_add_right hb
    choose! g hg using fun σ (hσ : σ ∈ s) ↦ hs hσ
    apply h ((List.range (s.sup g + 1)).map f)
    apply (Axiomatized.le_of_subset Set.subset_union_left).pbl hsb ⨀
      FConj_iff_forall_provable.mpr _
    intro σ hσ
    have h₂ : g σ < s.sup g + 1 := Nat.lt_succ_of_le <| Finset.le_sup hσ
    exact by_axm <| Set.mem_union_right _ ⟨g σ, by simpa [h₂] using hg σ hσ⟩
  match Γ with
  | 𝚺 => exact ⟨ξ, hξ, h₁⟩
  | 𝚷 =>
    use ∼ξ, by simpa using hξ
    intro f
    convert h₁ (fun k ↦ !f k) using 4 with k
    cases f k <;> simp

end

end FFL.FirstOrder.Arithmetic
