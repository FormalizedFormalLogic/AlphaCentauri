module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Realizability.Sigma1
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Slash

/-!
# Soundness of realizability for `𝗛𝗔`

Realizers of the axioms of `𝗛𝗔`, and the soundness of realizability for `𝗛𝗔` together with realized
sentences.

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Semiformulaᵢ Rewriting LawfulSyntacticRewriting
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.KripkeStructure

namespace Kripke.Structure

variable {K : Kripke.Structure ℒₒᵣ} {q : Bool} {x : K.World} {a c : K.Carrier}

/-! ## Realizers of the axioms -/

open Semiformula (Operator) in
lemma IsSelfRealizing.of_mem_iPeanoMinus {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗶𝗣𝗔⁻) :
    IsSelfRealizing q σ := by
  cases hσ with
  | equal σ hσ =>
    cases hσ with
    | refl => exact .all (.rel _ _)
    | symm => exact .all (.all (.rel_imply (.rel _ _)))
    | trans => exact .all (.all (.all (.rel_imply (.rel_imply (.rel _ _)))))
    | funcExt f =>
      exact .allClosure <|
        .imply_of_isReflecting (IsReflecting.conj fun _ ↦ IsReflecting.rel _ _) (.rel _ _)
    | relExt r =>
      exact .allClosure <| .imply_of_isReflecting
        (IsReflecting.conj fun _ ↦ IsReflecting.rel _ _) (.rel_imply (.rel _ _))
  | addEqOfLt =>
    have h := of_sigma1 (q := q) (n := 2) (φ := “y x. ∃ z, z < y + 1 ∧ x + z = y”) (by simp)
    exact .all <| .all <| .rel_imply <| by simpa [Operator.eq_def, Operator.lt_def] using h
  | zeroLe =>
    have h := of_sigma1 (q := q) (n := 1) (φ := “x. 0 = x ∨ 0 < x”) (by simp)
    exact .all <| by simpa [Operator.eq_def, Operator.lt_def] using h
  | oneLeOfZeroLt =>
    have h := of_sigma1 (q := q) (n := 1) (φ := “x. 1 = x ∨ 1 < x”) (by simp)
    exact .all <| .rel_imply <| by simpa [Operator.eq_def, Operator.lt_def] using h
  | ltTri =>
    have h := of_sigma1 (q := q) (n := 2) (φ := “y x. x < y ∨ x = y ∨ y < x”) (by simp)
    exact .all <| .all <| by simpa [Operator.eq_def, Operator.lt_def] using h
  | zeroLtOne => exact .rel _ _
  | addZero | mulZero | mulOne => exact .all (.rel _ _)
  | addComm | mulComm => exact .all (.all (.rel _ _))
  | addAssoc | mulAssoc | distr => exact .all (.all (.all (.rel _ _)))
  | ltIrrefl => exact .all (.rel_imply .falsum)
  | addLtAdd => exact .all (.all (.all (.rel_imply (.rel _ _))))
  | mulLtMul | ltTrans =>
    exact .all <| .all <| .all <| .imply_of_isReflecting
      (IsReflecting.and (IsReflecting.rel _ _) (IsReflecting.rel _ _)) (.rel _ _)

/-! ### Induction -/

/-- Primitive recursion from the realizer `&0` of the premises of an induction axiom gives a
realizer of `φ` at `#0`. -/
private noncomputable def recursionFormula (q : Bool) (φ : Semipropositionᵢ ℒₒᵣ 1) :
    Semipropositionᵢ ℒₒᵣ 1 :=
  ∃¹ ∃¹ (Rew.embSubsts ![#1, &0, #2] ▹ pairDef.valⁱ ⋏
    Rew.embSubsts ![#1, #0] ▹ (kleeneAppAt KleeneIndex.primrec).valⁱ ⋏
      shift (realizer q φ) ⇜ ![#0, #2])

private lemma forces_recursionFormula {fv : ℕ → K.Carrier} {φ : Semipropositionᵢ ℒₒᵣ 1}
    (ha : a ∈ K.Domain x) (hc : c ∈ K.Domain x) :
    x ⊩[![c]|a :>ₙ fv] recursionFormula q φ ↔ ∃ b u, K.IsPair x b a c ∧
      K.Computes x KleeneIndex.primrec b u ∧ x ⊩[![u, c]|fv] realizer q φ := by
  have h₁ {b u} (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
      x ⊩[u :> b :> ![c]|a :>ₙ fv] (Rew.embSubsts ![#1, &0, #2] ▹ pairDef.valⁱ) ↔
        K.IsPair x b a c :=
    forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
      (by simpa [Fin.forall_fin_succ] using ⟨hb, ha, hc⟩)
  have h₂ {b u} (hb : b ∈ K.Domain x) (hu : u ∈ K.Domain x) :
      x ⊩[u :> b :> ![c]|a :>ₙ fv]
        (Rew.embSubsts ![#1, #0] ▹ (kleeneAppAt KleeneIndex.primrec).valⁱ) ↔
          K.Computes x KleeneIndex.primrec b u :=
    forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
      (by simpa [Fin.forall_fin_succ] using ⟨hb, hu⟩)
  have h₃ {b u} : x ⊩[u :> b :> ![c]|a :>ₙ fv] (shift (realizer q φ) ⇜ ![#0, #2]) ↔
      x ⊩[![u, c]|fv] realizer q φ :=
    (Forces.subst (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])).trans
      Forces.shift
  simp only [recursionFormula, Forces.ex, Forces.and, h₃]
  constructor
  · rintro ⟨b, hb, u, hu, h, h', h''⟩
    exact ⟨b, u, (h₁ hb hu).mp h, (h₂ hb hu).mp h', h''⟩
  · rintro ⟨b, u, h, h', h''⟩
    have hb := h.mem
    have hu := h'.mem_right
    exact ⟨b, hb, u, hu, (h₁ hb hu).mpr h, (h₂ hb hu).mpr h', h''⟩

lemma isRealizedSequent_succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) :
    IsRealizedSequent q 0 (some (succIndᵢ φ)) := by
  intro v _
  use KleeneIndex.curry <| KleeneIndex.curry <| KleeneIndex.comp (KleeneIndex.pair
    (KleeneIndex.comp KleeneIndex.fst KleeneIndex.snd) KleeneIndex.snd) KleeneIndex.primrec
  intro K hK x z fv hv _
  have hfv i := (hv i).mem_right
  have h := Forces.of_univCl (hK.models_set (.inr ⟨φ, trivial, rfl⟩)) x hfv
  change Realizes q x _ z fv (succIndᵢ φ)
  rw [succIndᵢ_eq] at h ⊢
  apply Realizes.imp hK (hv 0).mem_left _ fun _ ↦ h
  clear h
  intro y hy p p₁ hp₁ hp
  replace hfv i := K.domain_monotone hy (hfv i)
  obtain ⟨a, s, hp', ha, hs⟩ := (forces_realizer_and hp₁.mem_right).mp hp
  have hΨ {w : K.World} (hw : y ≼ w) {c} (hc : c ∈ K.Domain w) :=
    forces_recursionFormula (q := q) (φ := φ) (fv := fv) (K.domain_monotone hw hp₁.mem_right) hc
  have h : ∀ w, y ≼ w → ∀ c ∈ K.Domain w, w ⊩[![c]|p :>ₙ fv] recursionFormula q φ := by
    have hfv' : ∀ i, (p :>ₙ fv : ℕ → K.Carrier) i ∈ K.Domain y
      | 0 => hp₁.mem_right
      | i + 1 => hfv i
    apply HeytingArithmetic.forces_of_induction hK hfv'
    · have h₀ := isZero_val hK hp₁.mem (bv := ![]) (fv := p :>ₙ fv)
      have hm := (h₀.1 0 : _ ∈ K.Domain y)
      apply (hΨ (K.rel_refl y) hm).mpr
      obtain ⟨q', hq⟩ := exists_isPair hK hp₁.mem_right hm
      use q', a, hq, computes_primrec_zero hK hp' hq h₀
      rw [val_zero_eq (fv₂ := fv)]
      exact (forces_realizer_subst hp'.mem_left (fun i ↦ i.elim0) hfv).mp ha
    · intro w hw c hc h
      replace hfv i := K.domain_monotone hw (hfv i)
      obtain ⟨q', u, hq, hu, h⟩ := (hΨ hw hc).mp h
      have h₀ := isSucc_val hK hc (fv := p :>ₙ fv)
      have hm := (h₀.1 0 : _ ∈ K.Domain w)
      apply (hΨ hw hm).mpr
      obtain ⟨q'', hq'⟩ := exists_isPair hK (K.domain_monotone hw hp₁.mem_right) hm
      obtain ⟨v, hv, h'⟩ := (forces_realizer_all hp'.mem_right).mp hs w hw c hc
      obtain ⟨u', hu', h'⟩ := ((forces_realizer_imp hv.mem_right).mp h').1 w (K.rel_refl w) u
        hu.mem_right h
      use q'', u', hq', computes_primrec_succ hK (hp'.mono hw) hq hq' h₀ hu hv hu'
      rw [val_succ_eq (fv₂ := fv)]
      exact (forces_realizer_subst hu'.mem_right (by simpa using hc) hfv).mp h'
  apply Realizes.all hK hp₁.mem
  intro w hw c p₂ hp₂
  obtain ⟨q', u, hq', hu, h⟩ := (hΨ hw hp₂.mem_right).mp (h w hw c hp₂.mem_right)
  have h₁ := (hp₂.fst hK).comp hK ((hp₁.mono hw).snd hK)
  exact ⟨u, (h₁.pair hK (hp₂.snd hK) hq').comp hK hu, forces_realizer_free.mpr h⟩

/-! ### Theories -/

lemma isRealizedSequent_of_mem_heytingArithmetic {σ : Sentenceᵢ ℒₒᵣ} (hσ : σ ∈ 𝗛𝗔) :
    IsRealizedSequent q 0 (some σ) := by
  rcases hσ with h | ⟨φ, -, rfl⟩
  · intro v _
    obtain ⟨e, he⟩ := IsSelfRealizing.of_mem_iPeanoMinus (q := q) h ![]
    use e
    intro K hK x z fv hv _
    obtain ⟨u, hu, h⟩ := he (bv := ![]) hK (hv 0).mem_left (fun i ↦ i.elim0)
      (hK.models_set (.inl h) x)
    exact ⟨u, hu, forces_realizer_emb.mpr h⟩
  · exact (isRealizedSequent_succIndᵢ φ).univCl

lemma isRealizedSequent_of_provable {σ : Sentenceᵢ ℒₒᵣ} {n : ℕ}
    (h : 𝗛𝗔 ⊢ (realizer q σ)/[↑n]) : IsRealizedSequent q 0 (some σ) := by
  intro v _
  use KleeneIndex.term ![] v ↑n
  intro K hK x z fv hv _
  use K.val x ![] fv ↑n, computes_term hK (hv 0).mem_left (fun i ↦ i.elim0) hv ↑n
  rw [forces_realizer_emb, val_numeral]
  exact (Forces.subst₁ (stable_of_mem (fun i ↦ i.elim0) (fun i ↦ i.elim) _)).mp
    (K.sound_theory h hK x)

end Kripke.Structure

/-! ## Soundness -/

namespace Arithmetic.HeytingArithmetic

open Kripke.Structure

lemma exists_provable_realizer_of_isRealizedSequent {q : Bool} {σ : Sentenceᵢ ℒₒᵣ}
    (h : IsRealizedSequent q 0 (some σ)) : ∃ n : ℕ, 𝗛𝗔 ⊢ (realizer q σ)/[↑n] := by
  obtain ⟨e, he⟩ := h (fun _ ↦ KleeneIndex.term ![] Empty.elim ‘0’) fun _ ↦ 0
  apply exists_provable_subst_numeral_of_provable_exs
  apply Theoryᵢ.complete.{0}
  intro K hK x
  obtain ⟨z, hz⟩ := K.domain_nonempty x
  obtain ⟨u, hu, h⟩ := he hK (x := x) (z := z) (fv := fun _ ↦ K.val x ![] Empty.elim ‘0’)
    (fun _ ↦ computes_term hK hz (fun i ↦ i.elim0) (fun i ↦ i.elim) _) (by simp)
  exact ⟨u, hu.mem_right, forces_realizer_emb.mp h⟩

/-- Soundness of realizability for `𝗛𝗔` together with realized sentences.

- [TvD88] -/
theorem exists_provable_realizer {q : Bool} {Γ : ArithmeticTheoryᵢ}
    (hΓ : ∀ τ ∈ Γ, ∃ n : ℕ, 𝗛𝗔 ⊢ (realizer q τ)/[↑n]) {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ∪ Γ ⊢ σ) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ (realizer q σ)/[↑n] := by
  have h₁ : ∀ τ ∈ 𝗛𝗔 ∪ Γ, IsRealizedSequent q 0 (some τ) := by
    rintro τ (hτ | hτ)
    · exact isRealizedSequent_of_mem_heytingArithmetic hτ
    · obtain ⟨n, hn⟩ := hΓ τ hτ
      exact isRealizedSequent_of_provable hn
  obtain ⟨⟨Δ, hΔ, d⟩⟩ := h
  apply exists_provable_realizer_of_isRealizedSequent
  intro v ρ₀
  have h₂ : ∀ φ : Propositionᵢ ℒₒᵣ, ∃ e, φ ∈ Δ.map Rewriting.emb →
      ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
        ∀ {x : K.World} {z} {fv : ℕ → K.Carrier}, (∀ i, K.Computes x (v i) z (fv i)) →
          Realizes q x e z fv φ := by
    intro φ
    by_cases hφ : φ ∈ Δ.map Rewriting.emb
    · obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hφ
      obtain ⟨e, he⟩ := h₁ τ (hΔ τ hτ) v ρ₀
      exact ⟨e, fun _ _ hK _ _ _ hv ↦ he hK hv (by simp)⟩
    · exact ⟨0, fun h ↦ (hφ h).elim⟩
  choose ρ hρ using h₂
  obtain ⟨e, he⟩ := isRealizedSequent_of_derivation q d v ρ
  exact ⟨e, fun hK _ _ _ hv _ ↦ he hK hv fun φ hφ ↦ hρ φ hφ hK hv⟩

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
