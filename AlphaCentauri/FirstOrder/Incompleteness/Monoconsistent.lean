module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import AlphaCentauri.FirstOrder.Arithmetic.R0.Representation

/-!
# Monoconsistent sets of sentences

Sets of sentences each of which is consistent with a theory by itself.

- [Lin97]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open FFL.Entailment

namespace Theory

variable {L : Language} {T U : Theory L} {X Y : Set (Sentence L)}

/-- Every member of `X` is consistent with `T`; the members together need not be.
- [Lin97] -/
def Monoconsistent (T : Theory L) (X : Set (Sentence L)) : Prop :=
  ∀ σ ∈ X, Consistent (insert σ T)

lemma monoconsistent_iff_unprovable_neg : T.Monoconsistent X ↔ ∀ σ ∈ X, T ⊬ ∼σ := by
  apply forall₂_congr
  intro σ _
  have h := unprovable_iff_consistent_adjoin (𝓢 := T) (φ := ∼σ)
  rw [TildeInvolutive.tilde_involutive] at h
  exact h.symm

@[simp]
lemma monoconsistent_union :
    T.Monoconsistent (X ∪ Y) ↔ T.Monoconsistent X ∧ T.Monoconsistent Y := by
  simp [Monoconsistent, or_imp, forall_and]

@[simp]
lemma monoconsistent_iUnion {ι : Sort*} {X : ι → Set (Sentence L)} :
    T.Monoconsistent (⋃ i, X i) ↔ ∀ i, T.Monoconsistent (X i) := by
  simp [Monoconsistent, forall_comm (β := ι)]

lemma Monoconsistent.of_le (h : T.Monoconsistent X) (hU : U ⪯ T) : U.Monoconsistent X :=
  monoconsistent_iff_unprovable_neg.mpr fun σ hσ hσU ↦
    monoconsistent_iff_unprovable_neg.mp h σ hσ <| hU.pbl hσU

lemma Monoconsistent.union_of_le (h : T.Monoconsistent X) (hU : U ⪯ T) :
    (U ∪ T).Monoconsistent X := by
  apply h.of_le
  apply WeakerThan.ofAxm!
  rintro σ (hσ | hσ)
  · exact hU.pbl <| by_axm hσ
  · exact by_axm hσ

lemma Monoconsistent.consistent (h : T.Monoconsistent X) (hX : X.Nonempty) : Consistent T :=
  (h _ hX.some_mem).of_subset <| Set.subset_insert _ _

@[simp]
lemma monoconsistent_theory_iff : T.Monoconsistent T.theory ↔ Consistent T := by
  constructor
  · exact fun h ↦ h.consistent ⟨⊤, by simp [theory]⟩
  · intro _
    apply monoconsistent_iff_unprovable_neg.mpr
    intro σ (hσ : T ⊢ σ) h
    exact Consistent.not_bot (𝓢 := T) <| by cl_prover [hσ, h]

end Theory

namespace Arithmetic

/-- For an r.e. set `X` of sentences monoconsistent with `𝗥₀` there is a `𝚷ᴬ₁` sentence such that
neither it nor its negation belongs to `X`.
- [Lin97] -/
theorem exists_pi1_notMem_of_monoconsistent {X : Set ArithmeticSentence} [Theory.RE X]
    (hX : Theory.Monoconsistent 𝗥₀ X) :
    ∃ π : ArithmeticSentence, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1 π ∧ π ∉ X ∧ ∼π ∉ X := by
  have hs := Sentence.computable₂_subst_numeral
  obtain ⟨ξ, hξ, H⟩ := R0.exists_sigma1_of_rePred (P := fun ξ k ↦ ∼ξ/[k] ∈ X)
    (Q := fun ξ k ↦ ξ/[k] ∈ X) (Theory.RE.re.comp <| Sentence.computable_neg.comp hs)
    (Theory.RE.re.comp hs)
  have h₁ := Theory.monoconsistent_iff_unprovable_neg.mp hX
  have h₂ : ¬(∼ξ/[(0 : ℕ)] ∈ X ∨ ξ/[(0 : ℕ)] ∈ X) := by
    intro h
    rcases H 0 h with ⟨h, h₃⟩ | ⟨h, h₃⟩
    · exact h₁ _ h <| by simpa using h₃
    · exact h₁ _ h h₃
  push Not at h₂
  exact ⟨∼ξ/[(0 : ℕ)], by simpa using hξ, h₂.1, by simpa using h₂.2⟩

section

variable {T : ArithmeticTheory} {Y : Set ArithmeticSentence} {p : ℕ → Prop}

/-- The extension of `T` that decides `ξ(k)` as `s[k]` says, for every `k < s.length`. -/
private def decided (T : ArithmeticTheory) (ξ : ArithmeticSemisentence 1) (s : List Bool) :
    ArithmeticTheory :=
  T ∪ {σ | ∃ k : ℕ, s[k]?.map (fun b ↦ bif b then ξ/[k] else ∼ξ/[k]) = some σ}

private lemma rePred_exists_decided_provable_neg [T.RE] [Theory.RE Y] :
    REPred fun x : ArithmeticSemisentence 1 × List Bool ↦ ∃ σ ∈ Y, decided T x.1 x.2 ⊢ ∼σ := by
  apply REPred.projection (p := fun x : (ArithmeticSemisentence 1 × List Bool) ×
    ArithmeticSentence ↦ x.2 ∈ Y ∧ decided T x.1.1 x.1.2 ⊢ ∼x.2)
  apply (Theory.RE.re.comp .snd).and
  apply (Theory.rePred_provable (T := fun x : ArithmeticSemisentence 1 × List Bool ↦
    decided T x.1 x.2) _).comp (Computable.fst.pair <| Sentence.computable_neg.comp .snd)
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

/-- There is a partial recursive `F` such that `F a` agrees with a list `s` for which `W (a, s)`
holds, or `F a` is `true` on `p` and `W (a, s)` fails for every `s` that is `true` on `p`. -/
private lemma exists_partrec₂_getElem?_or {α : Type*} [Primcodable α] (hp : REPred p)
    {W : α × List Bool → Prop} (hW : REPred W) : ∃ F : α → ℕ →. Bool, Partrec₂ F ∧
      ∀ a, (∃ s, W (a, s) ∧ ∀ (k : ℕ) (b : Bool), s[k]? = some b → b ∈ F a k) ∨
        (∀ k, p k → true ∈ F a k) ∧
          ∀ s : List Bool, (∀ k, p k → s.getD k true = true) → ¬W (a, s) := by
  classical
  obtain ⟨R, hR, hR₁, hR₂⟩ := hp.exists_primrecRel
  obtain ⟨S, hS, -, hS₂⟩ := hW.exists_primrecRel
  let s (n : ℕ) : List Bool := (Encodable.decode n.unpair.1).getD []
  let G (a : α) (n : ℕ) : Prop :=
    S (a, s n) n.unpair.2 ∧ ∀ k < (s n).length, R k n → (s n).getD k true = true
  have hs : Primrec s :=
    Primrec.option_getD.comp (Primrec.decode.comp <| Primrec.fst.comp .unpair) (.const [])
  have hG : PrimrecRel G := by
    apply (hS.comp (Primrec.fst.pair <| hs.comp .snd) (Primrec.snd.comp <| .comp .unpair .snd)).and
    apply PrimrecRel.comp (R := fun N (n : ℕ) ↦ ∀ k < N, R k n → (s n).getD k true = true) _
      (Primrec.list_length.comp <| hs.comp .snd) .snd
    apply PrimrecRel.forall_lt
    exact hR.imp <| Primrec.eq.comp ((Primrec.list_getD true).comp (hs.comp .snd) .fst) (.const _)
  let F (a : α) (k : ℕ) : Part Bool :=
    (Nat.rfind fun n ↦ Part.some (decide (R k n ∨ G a n))).map
      fun n ↦ decide (R k n ∨ (s n).getD k true = true)
  have hF {a : α} {k n : ℕ} (h : R k n ∨ G a n) : ∃ m ≤ n,
      (R k m ∨ G a m) ∧ decide (R k m ∨ (s m).getD k true = true) ∈ F a k := by
    have h₁ : ∃ n, R k n ∨ G a n := ⟨n, h⟩
    use Nat.find h₁, Nat.find_min' h₁ h, Nat.find_spec h₁
    apply Part.mem_map
    apply Nat.mem_rfind.mpr
    simpa using ⟨Nat.find_spec h₁, fun {m} ↦ by simpa using Nat.find_min h₁ (m := m)⟩
  use F
  constructor
  · have h₁ : PrimrecRel fun (x : α × ℕ) (n : ℕ) ↦ R x.2 n := hR.comp (Primrec.snd.comp .fst) .snd
    apply (Partrec.rfind (p := fun (x : α × ℕ) n ↦
      Part.some (decide (R x.2 n ∨ G x.1 n))) _).map
    · exact (h₁.or <| Primrec.eq.comp ((Primrec.list_getD true).comp (hs.comp .snd)
        (Primrec.snd.comp .fst)) (.const _)).decide.to_comp.to₂
    · exact (h₁.or <| hG.comp (Primrec.fst.comp .fst) .snd).decide.to_comp.to₂.partrec₂
  intro a
  by_cases h : ∃ n, G a n
  · left
    obtain ⟨h₁, h₂⟩ := Nat.find_spec h
    use s (Nat.find h), (hS₂ _).mpr ⟨_, h₁⟩
    intro k b hb
    have h₃ : (s (Nat.find h)).getD k true = b := by simp [hb]
    obtain ⟨m, hm, h₄, h₅⟩ := hF (k := k) (.inr <| Nat.find_spec h)
    have h₆ : R k (Nat.find h) → b = true := h₃ ▸ h₂ k (List.getElem?_eq_some_iff.mp hb).1
    convert h₅
    rcases hm.eq_or_lt with rfl | hm
    · cases b <;> simp_all
    · have h₇ : R k m := h₄.resolve_right (Nat.find_min h hm)
      simp [h₇, h₆ <| hR₁ k hm.le h₇]
  · right
    push Not at h
    constructor
    · intro k hk
      obtain ⟨n, hn⟩ := (hR₂ k).mp hk
      obtain ⟨m, -, h₁, h₂⟩ := hF (a := a) (.inl hn)
      simpa [h₁.resolve_right (h m)] using h₂
    · intro t ht hW
      obtain ⟨m, hm⟩ := (hS₂ _).mp hW
      apply h <| Nat.pair (Encodable.encode t) m
      simpa [G, s] using ⟨hm, fun k _ hk ↦ by simpa using ht k <| (hR₂ k).mpr ⟨_, hk⟩⟩

private lemma exists_decided_unprovable_neg (hp : REPred p) [T.RE] [Theory.RE Y]
    (hY : Theory.Monoconsistent (𝗥₀ ∪ T) Y) (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧ (∀ k, p k → 𝗥₀ ⊢ ξ/[k]) ∧
      ∀ s : List Bool, (∀ k, p k → s.getD k true = true) → ∀ σ ∈ Y, decided T ξ s ⊬ ∼σ := by
  obtain ⟨F, hF, h⟩ :=
    exists_partrec₂_getElem?_or hp (rePred_exists_decided_provable_neg (T := T) (Y := Y))
  obtain ⟨ξ, hξ, H⟩ := R0.exists_of_partrec hF Γ
  use ξ, hξ
  rcases h ξ with ⟨s, ⟨σ, hσ, hsσ⟩, hs⟩ | ⟨h₁, h₂⟩
  · suffices h : decided T ξ s ⪯ 𝗥₀ ∪ T from
      (Theory.monoconsistent_iff_unprovable_neg.mp hY σ hσ <| h.pbl hsσ).elim
    have : 𝗥₀ ⪯ 𝗥₀ ∪ T := Axiomatized.le_of_subset Set.subset_union_left
    apply WeakerThan.ofAxm!
    rintro π (hπ | ⟨k, hk⟩)
    · exact by_axm <| Set.mem_union_right _ hπ
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hk
    cases b
    · exact WeakerThan.pbl <| (H k).2 <| hs k _ hb
    · exact WeakerThan.pbl <| (H k).1 <| hs k _ hb
  · exact ⟨fun k hk ↦ (H k).1 <| h₁ k hk, fun s hs σ hσ h ↦ h₂ s hs ⟨σ, hσ, h⟩⟩

/-- For an r.e. set `p` and an r.e. set `Y` of sentences monoconsistent with `𝗥₀ ∪ T` there are a
`𝚷ᴬ₁` and a `𝚺ᴬ₁` formula `ξ(x)` such that `𝗥₀` proves `ξ(k)` for `k` in `p`, and `Y` stays
monoconsistent with `T` when, for every numeral `k`, one of `ξ(k)` and `∼ξ(k)` is added to `T`, in
any combination that has `ξ(k)` for `k` in `p`.
- [Lin97] -/
theorem exists_monoconsistent_union_range (hp : REPred p) [T.RE] [Theory.RE Y]
    (hY : Theory.Monoconsistent (𝗥₀ ∪ T) Y) (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧ (∀ k, p k → 𝗥₀ ⊢ ξ/[k]) ∧
      ∀ f : ℕ → Bool, (∀ k, p k → f k = true) →
        Theory.Monoconsistent (T ∪ Set.range fun k : ℕ ↦ bif f k then ξ/[k] else ∼ξ/[k]) Y := by
  obtain ⟨ξ, hξ, h₁, h₂⟩ := exists_decided_unprovable_neg hp hY Γ
  use ξ, hξ, h₁
  intro f hf
  apply Theory.monoconsistent_iff_unprovable_neg.mpr
  intro σ hσ h
  obtain ⟨⟨s, hs⟩, hsσ⟩ := Theory.compact_add_right h
  choose! g hg using fun π (hπ : π ∈ s) ↦ hs hπ
  apply h₂ ((List.range (s.sup g + 1)).map f) (by grind) σ hσ
  apply (Axiomatized.le_of_subset Set.subset_union_left).pbl hsσ ⨀ FConj_iff_forall_provable.mpr _
  intro π hπ
  have h₃ : g π < s.sup g + 1 := Nat.lt_succ_of_le <| Finset.le_sup hπ
  exact by_axm <| Set.mem_union_right _ ⟨g π, by simpa [h₃] using hg π hπ⟩

/-- Every r.e. set is numerated in a consistent r.e. extension `T` of `𝗥₀` by a `𝚷ᴬ₁` and by a `𝚺ᴬ₁`
formula `ξ(x)` such that no finite disjunction of sentences `ξ(k)` with `k` outside the set belongs
to a given r.e. set `Y` of sentences monoconsistent with `T`.
- [Lin97] -/
theorem exists_numeration_disj_notMem (hp : REPred p) [T.RE] [𝗥₀ ⪯ T] [Consistent T]
    [Theory.RE Y] (hY : T.Monoconsistent Y) (Γ : Polarity) :
    ∃ ξ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 1 ξ ∧ (∀ k : ℕ, T ⊢ ξ/[k] ↔ p k) ∧
      ∀ l : List ℕ, (∀ k ∈ l, ¬p k) → ⋁(l.map fun k ↦ (ξ/[k] : ArithmeticSentence)) ∉ Y := by
  classical
  have : Theory.RE (Y ∪ T.theory) := .add ‹_› inferInstance
  obtain ⟨ξ, hξ, h₁, h₂⟩ := exists_monoconsistent_union_range (T := T) (Y := Y ∪ T.theory) hp
    ((Theory.monoconsistent_union.mpr ⟨hY, Theory.monoconsistent_theory_iff.mpr ‹_›⟩).union_of_le
      inferInstance) Γ
  specialize h₂ (fun k ↦ decide (p k)) (by simp)
  have h₃ {k : ℕ} (hk : ¬p k) : T ∪ Set.range (fun k : ℕ ↦
      bif decide (p k) then ξ/[k] else (∼ξ/[k] : ArithmeticSentence)) ⊢ ∼ξ/[k] :=
    by_axm <| Set.mem_union_right _ ⟨k, by simp [hk]⟩
  replace h₂ := Theory.monoconsistent_iff_unprovable_neg.mp h₂
  use ξ, hξ
  and_intros
  · intro k
    constructor
    · intro hk
      by_contra hpk
      exact h₂ _ (.inr hk) (h₃ hpk)
    · exact fun hk ↦ WeakerThan.pbl (h₁ k hk)
  · intro l hl hlY
    apply h₂ _ (.inl hlY) <| N_iff_CO.mpr <| left_Disj₂_intro _ _
    simpa using fun k hk ↦ N_iff_CO.mp <| h₃ <| hl k hk

end

end Arithmetic

end FFL.FirstOrder
