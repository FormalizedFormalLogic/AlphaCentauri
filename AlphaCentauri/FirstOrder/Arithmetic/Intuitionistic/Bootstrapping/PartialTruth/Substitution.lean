module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Step

/-!
# Partial truth predicates and substitution

A formula satisfying the clauses of truth up to a depth respects the relations between formulas
under assignments which are preserved by the clauses. Substitution and the shift of the free
variables are such relations.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open Kripke.Structure PeanoExtension Semiformulaᵢ Bootstrapping.Arithmetic

/-! ## Relations preserved by the clauses of truth -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `R e p e' q` relates formulas `p`, `q` of the same form under assignments `e`, `e'`, equal terms
having equal values and the immediate subformulas being related again. -/
structure PreservesTruth (R : V → V → V → V → Prop) : Prop where
  isUFormulaᵢ {e p e' q} : R e p e' q → IsUFormulaᵢ ℒₒᵣ p ∧ IsUFormulaᵢ ℒₒᵣ q
  depthᵢ {e p e' q} : R e p e' q → depthᵢ ℒₒᵣ q = depthᵢ ℒₒᵣ p
  eq {e t u e' q} : R e (t ^= u) e' q → ∃ t' u', q = t' ^= u' ∧
    evalTerm e t = evalTerm e' t' ∧ evalTerm e u = evalTerm e' u'
  lt {e t u e' q} : R e (t ^< u) e' q → ∃ t' u', q = t' ^< u' ∧
    evalTerm e t = evalTerm e' t' ∧ evalTerm e u = evalTerm e' u'
  falsum {e e' q} : R e ^⊥ e' q → q = ^⊥
  and {e p₁ p₂ e' q} : R e (p₁ ^⋏ p₂) e' q → ∃ q₁ q₂, q = q₁ ^⋏ q₂ ∧ R e p₁ e' q₁ ∧ R e p₂ e' q₂
  or {e p₁ p₂ e' q} : R e (p₁ ^⋎ p₂) e' q → ∃ q₁ q₂, q = q₁ ^⋎ q₂ ∧ R e p₁ e' q₁ ∧ R e p₂ e' q₂
  imp {e p₁ p₂ e' q} : R e (p₁ ^🡒 p₂) e' q → ∃ q₁ q₂, q = q₁ ^🡒 q₂ ∧ R e p₁ e' q₁ ∧ R e p₂ e' q₂
  all {e p e' q} : R e (^∀ p) e' q → ∃ q₁, q = ^∀ q₁ ∧
    ∀ x, R (consBound x e) p (consBound x e') q₁
  exs {e p e' q} : R e (^∃ p) e' q → ∃ q₁, q = ^∃ q₁ ∧
    ∀ x, R (consBound x e) p (consBound x e') q₁

/-- `q` arises from `p` by the substitution of terms whose values under `e'` are those of the
variables of `p` under `e`. The free variables have the same values under `e` and `e'` unless `p`
has none. -/
def SubstRel (e p e' q : V) : Prop :=
  ∃ n m w, IsSemiformulaᵢ ℒₒᵣ n p ∧ IsSemitermVec ℒₒᵣ n m w ∧ q = substᵢ ℒₒᵣ w p ∧
    (π₂ e = π₂ e' ∨ shiftᵢ ℒₒᵣ p = p) ∧ ∀ i < n, (π₁ e).[i] = evalTerm e' w.[i]

/-- `q` arises from `p` by the shift of the free variables, as `e'` does from `e`. -/
def ShiftRel (e p e' q : V) : Prop :=
  IsUFormulaᵢ ℒₒᵣ p ∧ q = shiftᵢ ℒₒᵣ p ∧ π₁ e = π₁ e' ∧ π₂ e = sndIdx (π₂ e')

noncomputable def _root_.FFL.FirstOrder.Arithmetic.substRelᵢ : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “e p e' q. ∃ n m w, !(isSemiformulaᵢ ℒₒᵣ).sigma n p ∧ !(isSemitermVec ℒₒᵣ).sigma n m w ∧
    !(substᵢGraph ℒₒᵣ) q w p ∧ ((∃ f, !pi₂Def f e ∧ !pi₂Def f e') ∨ !(shiftᵢGraph ℒₒᵣ) p p) ∧
      ∃ b, !pi₁Def b e ∧ ∀ i < n, ∃ x, !nthDef x b i ∧ ∃ t, !nthDef t w i ∧ !evalTermDef x e' t”

noncomputable def _root_.FFL.FirstOrder.Arithmetic.shiftRelᵢ : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “e p e' q. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ !(shiftᵢGraph ℒₒᵣ) q p ∧
    (∃ b, !pi₁Def b e ∧ !pi₁Def b e') ∧ ∃ f, !pi₂Def f e' ∧ ∃ f', !sndIdxDef f' f ∧ !pi₂Def f' e”

instance SubstRel.defined : 𝚺ᴬ₁-Relation₄ (SubstRel : V → V → V → V → Prop) via substRelᵢ :=
  .mk fun v ↦ by simp [substRelᵢ, SubstRel, eq_comm (b := shiftᵢ ℒₒᵣ _)]

instance ShiftRel.defined : 𝚺ᴬ₁-Relation₄ (ShiftRel : V → V → V → V → Prop) via shiftRelᵢ :=
  .mk fun v ↦ by simp [shiftRelᵢ, ShiftRel, eq_comm (b := sndIdx _)]

private lemma consBound_qVec {n m w e e' : V} (hw : IsSemitermVec ℒₒᵣ n m w)
    (h : ∀ i < n, (π₁ e).[i] = evalTerm e' w.[i]) (x : V) :
    ∀ i < n + 1, (π₁ (consBound x e)).[i] = evalTerm (consBound x e') (qVec ℒₒᵣ w).[i] := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec]
  · have hi : i < n := by simpa using hi
    simp [qVec, hw.lh, nth_termBShiftVec hw.isUTerm hi, evalTerm_termBShift (hw.nth hi).isUTerm,
      h i hi]

lemma preservesTruth_substRel : PreservesTruth (SubstRel : V → V → V → V → Prop) where
  isUFormulaᵢ := by
    rintro e p e' q ⟨n, m, w, hp, hw, rfl, _⟩
    exact ⟨hp.isUFormulaᵢ, (hp.subst hw).isUFormulaᵢ⟩
  depthᵢ := by
    rintro e p e' q ⟨n, m, w, hp, hw, rfl, _⟩
    exact depthᵢ_substᵢ hp hw
  eq := by
    rintro e t u e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [qqEQ] using hp
    replace hf : π₂ e = π₂ e' ∨ termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
      simpa [qqEQ, hp.1.isUTerm, hp.2.isUTerm] using hf
    exact ⟨_, _, by simp [qqEQ, hp.1.isUTerm, hp.2.isUTerm],
      (evalTerm_termSubst hw hp.1 (hf.imp_right And.left) hb).symm,
      (evalTerm_termSubst hw hp.2 (hf.imp_right And.right) hb).symm⟩
  lt := by
    rintro e t u e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp : IsSemiterm ℒₒᵣ n t ∧ IsSemiterm ℒₒᵣ n u := by simpa [qqLT] using hp
    replace hf : π₂ e = π₂ e' ∨ termShift ℒₒᵣ t = t ∧ termShift ℒₒᵣ u = u := by
      simpa [qqLT, hp.1.isUTerm, hp.2.isUTerm] using hf
    exact ⟨_, _, by simp [qqLT, hp.1.isUTerm, hp.2.isUTerm],
      (evalTerm_termSubst hw hp.1 (hf.imp_right And.left) hb).symm,
      (evalTerm_termSubst hw hp.2 (hf.imp_right And.right) hb).symm⟩
  falsum := by
    rintro e e' q ⟨n, m, w, hp, hw, rfl, _⟩
    simp
  and := by
    rintro e p₁ p₂ e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp := IsSemiformulaᵢ.and.mp hp
    replace hf : π₂ e = π₂ e' ∨ shiftᵢ ℒₒᵣ p₁ = p₁ ∧ shiftᵢ ℒₒᵣ p₂ = p₂ := by
      simpa [hp.1.isUFormulaᵢ, hp.2.isUFormulaᵢ] using hf
    exact ⟨_, _, substᵢ_and hp.1.isUFormulaᵢ hp.2.isUFormulaᵢ,
      ⟨n, m, w, hp.1, hw, rfl, hf.imp_right And.left, hb⟩,
      ⟨n, m, w, hp.2, hw, rfl, hf.imp_right And.right, hb⟩⟩
  or := by
    rintro e p₁ p₂ e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp := IsSemiformulaᵢ.or.mp hp
    replace hf : π₂ e = π₂ e' ∨ shiftᵢ ℒₒᵣ p₁ = p₁ ∧ shiftᵢ ℒₒᵣ p₂ = p₂ := by
      simpa [hp.1.isUFormulaᵢ, hp.2.isUFormulaᵢ] using hf
    exact ⟨_, _, substᵢ_or hp.1.isUFormulaᵢ hp.2.isUFormulaᵢ,
      ⟨n, m, w, hp.1, hw, rfl, hf.imp_right And.left, hb⟩,
      ⟨n, m, w, hp.2, hw, rfl, hf.imp_right And.right, hb⟩⟩
  imp := by
    rintro e p₁ p₂ e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp := IsSemiformulaᵢ.imp.mp hp
    replace hf : π₂ e = π₂ e' ∨ shiftᵢ ℒₒᵣ p₁ = p₁ ∧ shiftᵢ ℒₒᵣ p₂ = p₂ := by
      simpa [hp.1.isUFormulaᵢ, hp.2.isUFormulaᵢ] using hf
    exact ⟨_, _, substᵢ_imp hp.1.isUFormulaᵢ hp.2.isUFormulaᵢ,
      ⟨n, m, w, hp.1, hw, rfl, hf.imp_right And.left, hb⟩,
      ⟨n, m, w, hp.2, hw, rfl, hf.imp_right And.right, hb⟩⟩
  all := by
    rintro e p e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp := IsSemiformulaᵢ.all.mp hp
    exact ⟨_, substᵢ_all hp.isUFormulaᵢ, fun x ↦ ⟨n + 1, m + 1, qVec ℒₒᵣ w, hp, hw.qVec, rfl,
      by simpa [hp.isUFormulaᵢ] using hf, consBound_qVec hw hb x⟩⟩
  exs := by
    rintro e p e' q ⟨n, m, w, hp, hw, rfl, hf, hb⟩
    have hp := IsSemiformulaᵢ.exs.mp hp
    exact ⟨_, substᵢ_exs hp.isUFormulaᵢ, fun x ↦ ⟨n + 1, m + 1, qVec ℒₒᵣ w, hp, hw.qVec, rfl,
      by simpa [hp.isUFormulaᵢ] using hf, consBound_qVec hw hb x⟩⟩

lemma preservesTruth_shiftRel : PreservesTruth (ShiftRel : V → V → V → V → Prop) where
  isUFormulaᵢ := by
    rintro e p e' q ⟨hp, rfl, _⟩
    exact ⟨hp, hp.shift⟩
  depthᵢ := by
    rintro e p e' q ⟨_, rfl, _⟩
    exact depthᵢ_shiftᵢ p
  eq := by
    rintro e t u e' q ⟨hp, rfl, hb, hf⟩
    have hp := isUFormulaᵢ_qqEQ.mp hp
    exact ⟨termShift ℒₒᵣ t, termShift ℒₒᵣ u, by simp [qqEQ, hp.1, hp.2],
      (evalTerm_termShift_of_sndIdx hp.1 hb hf).symm,
      (evalTerm_termShift_of_sndIdx hp.2 hb hf).symm⟩
  lt := by
    rintro e t u e' q ⟨hp, rfl, hb, hf⟩
    have hp := isUFormulaᵢ_qqLT.mp hp
    exact ⟨termShift ℒₒᵣ t, termShift ℒₒᵣ u, by simp [qqLT, hp.1, hp.2],
      (evalTerm_termShift_of_sndIdx hp.1 hb hf).symm,
      (evalTerm_termShift_of_sndIdx hp.2 hb hf).symm⟩
  falsum := by
    rintro e e' q ⟨_, rfl, _⟩
    simp
  and := by
    rintro e p₁ p₂ e' q ⟨hp, rfl, h⟩
    have hp := IsUFormulaᵢ.and.mp hp
    exact ⟨_, _, shiftᵢ_and hp.1 hp.2, ⟨hp.1, rfl, h⟩, ⟨hp.2, rfl, h⟩⟩
  or := by
    rintro e p₁ p₂ e' q ⟨hp, rfl, h⟩
    have hp := IsUFormulaᵢ.or.mp hp
    exact ⟨_, _, shiftᵢ_or hp.1 hp.2, ⟨hp.1, rfl, h⟩, ⟨hp.2, rfl, h⟩⟩
  imp := by
    rintro e p₁ p₂ e' q ⟨hp, rfl, h⟩
    have hp := IsUFormulaᵢ.imp.mp hp
    exact ⟨_, _, shiftᵢ_imp hp.1 hp.2, ⟨hp.1, rfl, h⟩, ⟨hp.2, rfl, h⟩⟩
  all := by
    rintro e p e' q ⟨hp, rfl, hb, hf⟩
    have hp := IsUFormulaᵢ.all.mp hp
    exact ⟨_, shiftᵢ_all hp, fun x ↦ ⟨hp, rfl, by simp [hb], by simp [hf]⟩⟩
  exs := by
    rintro e p e' q ⟨hp, rfl, hb, hf⟩
    have hp := IsUFormulaᵢ.exs.mp hp
    exact ⟨_, shiftᵢ_exs hp, fun x ↦ ⟨hp, rfl, by simp [hb], by simp [hf]⟩⟩

end

/-! ## Truth at a world of a Kripke model -/

section

universe u

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L} {P : PeanoExtension K}
  {x : K.World} {Ξ : Semisentenceᵢ L 2}

/-- The assignment `e` with the value of an element `a` added belongs to the domain. -/
private lemma exists_mem_consBound {a e : K.Carrier} (ha : a ∈ K.Domain x) (he : e ∈ K.Domain x) :
    ∃ e' ∈ K.Domain x, P.toModel x e' = consBound (P.toModel x a) (P.toModel x e) := by
  simpa using P.exists_models (v := ![a, e]) (φ := “e' a e. !consBoundDef e' a e”) (by simp)
    (Fin.forall_fin_two.mpr ⟨ha, he⟩) (by simp)

private lemma toModel_all_mono {y : K.World} (hxy : x ≼ y) {p q : K.Carrier}
    (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x) (h : P.toModel x p = ^∀ (P.toModel x q)) :
    P.toModel y p = ^∀ (P.toModel y q) := by
  simpa using P.models_mono (v := ![p, q]) (φ := “p q. !qqAllDef p q”) hxy (by simp)
    (Fin.forall_fin_two.mpr ⟨hp, hq⟩) (by simpa using h)

section

variable {k e p p₁ e' q q₁ : K.Carrier} (h : IsTruthAt P Ξ x k)
  (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x) (hp₁ : p₁ ∈ K.Domain x)
  (he' : e' ∈ K.Domain x) (hq : q ∈ K.Domain x) (hq₁ : q₁ ∈ K.Domain x)
  (hpk : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k)
  (hqk : depthᵢ ℒₒᵣ (P.toModel x q) ≤ P.toModel x k)
  (hp₁' : IsUFormulaᵢ ℒₒᵣ (P.toModel x p₁)) (hq₁' : IsUFormulaᵢ ℒₒᵣ (P.toModel x q₁))

include h he hp hp₁ he' hq hq₁ hpk hqk hp₁' hq₁'

private lemma IsTruthAt.forces_all_congr (hpp : P.toModel x p = ^∀ (P.toModel x p₁))
    (hqq : P.toModel x q = ^∀ (P.toModel x q₁))
    (H : ∀ y, x ≼ y → ∀ a, ∀ d ∈ K.Domain y, ∀ d' ∈ K.Domain y,
      P.toModel y d = consBound (P.toModel y a) (P.toModel y e) →
      P.toModel y d' = consBound (P.toModel y a) (P.toModel y e') →
      (y ⊩[![d, p₁]|Empty.elim] Ξ ↔ y ⊩[![d', q₁]|Empty.elim] Ξ)) :
    x ⊩[![e, p]|Empty.elim] Ξ ↔ x ⊩[![e', q]|Empty.elim] Ξ := by
  rw [h.all x (K.rel_refl x) e he p₁ hp₁ p hp ⟨hp₁', hpp, hpk⟩,
    h.all x (K.rel_refl x) e' he' q₁ hq₁ q hq ⟨hq₁', hqq, hqk⟩]
  constructor
  · intro h y hy a ha d' hd' h₂
    obtain ⟨d, hd, h₁⟩ := exists_mem_consBound (P := P) ha (K.domain_monotone hy he)
    exact (H y hy a d hd d' hd' h₁ h₂).mp <| h y hy a ha d hd h₁
  · intro h y hy a ha d hd h₁
    obtain ⟨d', hd', h₂⟩ := exists_mem_consBound (P := P) ha (K.domain_monotone hy he')
    exact (H y hy a d hd d' hd' h₁ h₂).mpr <| h y hy a ha d' hd' h₂

private lemma IsTruthAt.forces_exs_congr (hpp : P.toModel x p = ^∃ (P.toModel x p₁))
    (hqq : P.toModel x q = ^∃ (P.toModel x q₁))
    (H : ∀ a, ∀ d ∈ K.Domain x, ∀ d' ∈ K.Domain x,
      P.toModel x d = consBound (P.toModel x a) (P.toModel x e) →
      P.toModel x d' = consBound (P.toModel x a) (P.toModel x e') →
      (x ⊩[![d, p₁]|Empty.elim] Ξ ↔ x ⊩[![d', q₁]|Empty.elim] Ξ)) :
    x ⊩[![e, p]|Empty.elim] Ξ ↔ x ⊩[![e', q]|Empty.elim] Ξ := by
  rw [h.exs x (K.rel_refl x) e he p₁ hp₁ p hp ⟨hp₁', hpp, hpk⟩,
    h.exs x (K.rel_refl x) e' he' q₁ hq₁ q hq ⟨hq₁', hqq, hqk⟩]
  constructor
  · rintro ⟨a, ha, d, hd, h₁, h⟩
    obtain ⟨d', hd', h₂⟩ := exists_mem_consBound (P := P) ha he'
    exact ⟨a, ha, d', hd', h₂, (H a d hd d' hd' h₁ h₂).mp h⟩
  · rintro ⟨a, ha, d', hd', h₂, h⟩
    obtain ⟨d, hd, h₁⟩ := exists_mem_consBound (P := P) ha he
    exact ⟨a, ha, d, hd, h₁, (H a d hd d' hd' h₁ h₂).mpr h⟩

end

variable (hInd : K ⊧* InductionSchemeᵢ L fun _ ↦ True) {k : K.Carrier} (hk : k ∈ K.Domain x)

include hInd hk

/-- A formula satisfying the clauses of truth up to a depth does not distinguish formulas of at most
this depth which are related by `R`. -/
lemma IsTruthAt.forces_iff_of_preservesTruth (h : IsTruthAt P Ξ x k)
    {ρ : ArithmeticSemisentence 4} (hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ)
    {R : ∀ y, P.Model y → P.Model y → P.Model y → P.Model y → Prop}
    (hρR : ∀ y e p e' q, (P.Model y) ⊧/![e, p, e', q] ρ ↔ R y e p e' q)
    (hR : ∀ y, PreservesTruth (R y)) :
    ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ∀ p ∈ K.Domain y, ∀ e' ∈ K.Domain y, ∀ q ∈ K.Domain y,
      R y (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q) ∧
        depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k →
      (y ⊩[![e, p]|Empty.elim] Ξ ↔ y ⊩[![e', q]|Empty.elim] Ξ) := by
  let θ : ArithmeticSemisentence 5 :=
    “q e' e p k. !ρ e p e' q ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”
  have hθ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 θ := by simp [θ, hρ]
  let C (y) (e p e' q : P.Model y) : Prop := R y e p e' q ∧ depthᵢ ℒₒᵣ p ≤ P.toModel y k
  have hC (y e p e' q) : (P.Model y) ⊧/![q, e', e, p, P.toModel y k] θ ↔ C y e p e' q := by
    simp [θ, C, hρR]
  have mono {y z} (hxy : x ≼ y) (hyz : y ≼ z) {e p e' q} (he : e ∈ K.Domain y)
      (hp : p ∈ K.Domain y) (he' : e' ∈ K.Domain y) (hq : q ∈ K.Domain y) :
      C y (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q) →
        C z (P.toModel z e) (P.toModel z p) (P.toModel z e') (P.toModel z q) := by
    intro h
    have := P.models_mono (v := ![q, e', e, p, k]) hyz hθ
      (Fin.cases hq <| Fin.cases he' <| Fin.cases he <| Fin.cases hp <| by
        simpa using K.domain_monotone hxy hk) <| by
        simpa [Matrix.comp_vecCons''] using (hC y _ _ _ _).mpr h
    exact (hC z _ _ _ _).mp <| by simpa [Matrix.comp_vecCons''] using this
  apply forces_iff_of_sigma1_relation hInd hk hθ (C := C) hC
  rintro y hy e he p hp e' he' q hq ⟨hr, hd⟩ ih
  have hpq := (hR y).isUFormulaᵢ hr
  have hdq : depthᵢ ℒₒᵣ (P.toModel y q) ≤ P.toModel y k := by rwa [(hR y).depthᵢ hr]
  have hsub {p₁ q₁} (hp₁ : p₁ ∈ K.Domain y) (hq₁ : q₁ ∈ K.Domain y)
      (hpp : P.toModel y p₁ < P.toModel y p) {z} (hz : y ≼ z) {e₁ e₁'} (he₁ : e₁ ∈ K.Domain z)
      (he₁' : e₁' ∈ K.Domain z)
      (hC₁ : C z (P.toModel z e₁) (P.toModel z p₁) (P.toModel z e₁') (P.toModel z q₁)) :
      z ⊩[![e₁, p₁]|Empty.elim] Ξ ↔ z ⊩[![e₁', q₁]|Empty.elim] Ξ := by
    apply ih z hz e₁ he₁ p₁ (K.domain_monotone hz hp₁) e₁' he₁' q₁ (K.domain_monotone hz hq₁) _ hC₁
    simpa using P.models_mono (v := ![p₁, p]) (φ := “p q. p < q”) hz (by simp)
      (Fin.forall_fin_two.mpr ⟨hp₁, hp⟩) (by simpa using hpp)
  -- One case for each form of `p`, the form of `q` being the same by `hR`.
  rcases exists_of_isUFormulaᵢ hp hpq.1 with
    (⟨t, ht, u, hu, ht', hu', e₁⟩ | ⟨t, ht, u, hu, ht', hu', e₁⟩ | e₁ |
      ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ | ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ |
      ⟨p₁, hp₁, p₂, hp₂, hp₁', hp₂', e₁⟩ | ⟨p₁, hp₁, hp₁', e₀⟩ | ⟨p₁, hp₁, hp₁', e₀⟩)
  · rw [e₁] at hr
    obtain ⟨t', u', e₂, h₁, h₂⟩ := (hR y).eq hr
    have htu := by simpa [e₂] using hpq.2
    obtain ⟨t₂, ht₂, u₂, hu₂, ht₂', hu₂', e₃⟩ := exists_mem_eq hq ⟨t', u', htu.1, htu.2, e₂⟩
    obtain ⟨rfl, rfl⟩ := qqEQ_inj.mp (e₂.symm.trans e₃)
    rw [h.eq y hy e he t ht u hu p hp ⟨ht', hu', e₁⟩,
      h.eq y hy e' he' t₂ ht₂ u₂ hu₂ q hq ⟨ht₂', hu₂', e₃⟩, h₁, h₂]
  · rw [e₁] at hr
    obtain ⟨t', u', e₂, h₁, h₂⟩ := (hR y).lt hr
    have htu := by simpa [e₂] using hpq.2
    obtain ⟨t₂, ht₂, u₂, hu₂, ht₂', hu₂', e₃⟩ := exists_mem_lt hq ⟨t', u', htu.1, htu.2, e₂⟩
    obtain ⟨rfl, rfl⟩ := qqLT_inj.mp (e₂.symm.trans e₃)
    rw [h.lt y hy e he t ht u hu p hp ⟨ht', hu', e₁⟩,
      h.lt y hy e' he' t₂ ht₂ u₂ hu₂ q hq ⟨ht₂', hu₂', e₃⟩, h₁, h₂]
  · rw [e₁] at hr
    exact iff_of_false (h.falsum y hy e he p hp e₁)
      (h.falsum y hy e' he' q hq ((hR y).falsum hr))
  · rw [e₁] at hr
    obtain ⟨q₁', q₂', e₂, r₁, r₂⟩ := (hR y).and hr
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁', hq₂', e₃⟩ := exists_mem_and hq
      ⟨q₁', q₂', ((hR y).isUFormulaᵢ r₁).2, ((hR y).isUFormulaᵢ r₂).2, e₂⟩
    obtain ⟨rfl, rfl⟩ := (qqAnd_inj _ _ _ _).mp (e₂.symm.trans e₃)
    have hd' := by simpa [e₁, hp₁', hp₂'] using hd
    rw [h.and y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩,
      h.and y hy e' he' q₁ hq₁ q₂ hq₂ q hq ⟨hq₁', hq₂', e₃, hdq⟩,
      hsub hp₁ hq₁ (by simp [e₁]) (K.rel_refl y) he he' ⟨r₁, hd'.1⟩,
      hsub hp₂ hq₂ (by simp [e₁]) (K.rel_refl y) he he' ⟨r₂, hd'.2⟩]
  · rw [e₁] at hr
    obtain ⟨q₁', q₂', e₂, r₁, r₂⟩ := (hR y).or hr
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁', hq₂', e₃⟩ := exists_mem_or hq
      ⟨q₁', q₂', ((hR y).isUFormulaᵢ r₁).2, ((hR y).isUFormulaᵢ r₂).2, e₂⟩
    obtain ⟨rfl, rfl⟩ := (qqOr_inj _ _ _ _).mp (e₂.symm.trans e₃)
    have hd' := by simpa [e₁, hp₁', hp₂'] using hd
    rw [h.or y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩,
      h.or y hy e' he' q₁ hq₁ q₂ hq₂ q hq ⟨hq₁', hq₂', e₃, hdq⟩,
      hsub hp₁ hq₁ (by simp [e₁]) (K.rel_refl y) he he' ⟨r₁, hd'.1⟩,
      hsub hp₂ hq₂ (by simp [e₁]) (K.rel_refl y) he he' ⟨r₂, hd'.2⟩]
  · rw [e₁] at hr
    obtain ⟨q₁', q₂', e₂, r₁, r₂⟩ := (hR y).imp hr
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁', hq₂', e₃⟩ := exists_mem_imp hq
      ⟨q₁', q₂', ((hR y).isUFormulaᵢ r₁).2, ((hR y).isUFormulaᵢ r₂).2, e₂⟩
    obtain ⟨rfl, rfl⟩ := (qqImp_inj _ _ _ _).mp (e₂.symm.trans e₃)
    have hd' : max (depthᵢ ℒₒᵣ (P.toModel y p₁)) (depthᵢ ℒₒᵣ (P.toModel y p₂)) ≤ P.toModel y k := by
      rw [e₁, depthᵢ_imp hp₁' hp₂'] at hd
      exact le_self_add.trans hd
    rw [h.imp y hy e he p₁ hp₁ p₂ hp₂ p hp ⟨hp₁', hp₂', e₁, hd⟩,
      h.imp y hy e' he' q₁ hq₁ q₂ hq₂ q hq ⟨hq₁', hq₂', e₃, hdq⟩]
    exact forall₂_congr fun z hz ↦ imp_congr
      (hsub hp₁ hq₁ (by simp [e₁]) hz (K.domain_monotone hz he) (K.domain_monotone hz he') <|
        mono hy hz he hp₁ he' hq₁ ⟨r₁, (le_max_left _ _).trans hd'⟩)
      (hsub hp₂ hq₂ (by simp [e₁]) hz (K.domain_monotone hz he) (K.domain_monotone hz he') <|
        mono hy hz he hp₂ he' hq₂ ⟨r₂, (le_max_right _ _).trans hd'⟩)
  · have hr' := hr
    rw [e₀] at hr
    obtain ⟨q₁', e₂, r₁⟩ := (hR y).all hr
    obtain ⟨q₁, hq₁, hq₁', e₃⟩ := exists_mem_all hq ⟨q₁', ((hR y).isUFormulaᵢ (r₁ 0)).2, e₂⟩
    apply (h.mono hk hy).forces_all_congr he hp hp₁ he' hq hq₁ hd hdq hp₁' hq₁' e₀ e₃
    intro z hz a d hd₁ d' hd₁' h₁ h₂
    obtain ⟨hr, hd⟩ := mono hy hz he hp he' hq ⟨hr', hd⟩
    rw [toModel_all_mono hz hp hp₁ e₀] at hr hd
    obtain ⟨q₁', e₂, r₁⟩ := (hR z).all hr
    obtain rfl := (qqAll_inj _ _).mp ((toModel_all_mono hz hq hq₁ e₃).symm.trans e₂)
    rw [depthᵢ_all ((hR z).isUFormulaᵢ (r₁ 0)).1] at hd
    apply hsub hp₁ hq₁ (by simp [e₀]) hz hd₁ hd₁' ⟨_, le_self_add.trans hd⟩
    rw [h₁, h₂]
    exact r₁ _
  · rw [e₀] at hr
    obtain ⟨q₁', e₂, r₁⟩ := (hR y).exs hr
    obtain ⟨q₁, hq₁, hq₁', e₃⟩ := exists_mem_exs hq ⟨q₁', ((hR y).isUFormulaᵢ (r₁ 0)).2, e₂⟩
    obtain rfl := (qqExs_inj _ _).mp (e₃.symm.trans e₂)
    apply (h.mono hk hy).forces_exs_congr he hp hp₁ he' hq hq₁ hd hdq hp₁' hq₁' e₀ e₃
    intro a d hd₁ d' hd₁' h₁ h₂
    rw [e₀, depthᵢ_exs hp₁'] at hd
    apply hsub hp₁ hq₁ (by simp [e₀]) (K.rel_refl y) hd₁ hd₁' ⟨_, le_self_add.trans hd⟩
    rw [h₁, h₂]
    exact r₁ _

/-- A formula satisfying the clauses of truth respects substitution. -/
lemma IsTruthAt.forces_substᵢ_iff (h : IsTruthAt P Ξ x k) {y : K.World} (hy : x ≼ y)
    {e p e' q : K.Carrier} (he : e ∈ K.Domain y) (hp : p ∈ K.Domain y) (he' : e' ∈ K.Domain y)
    (hq : q ∈ K.Domain y)
    (h' : SubstRel (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q))
    (hd : depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k) :
    y ⊩[![e, p]|Empty.elim] Ξ ↔ y ⊩[![e', q]|Empty.elim] Ξ :=
  h.forces_iff_of_preservesTruth hInd hk substRelᵢ.sigma_prop (fun _ _ _ _ _ ↦ by simp)
    (fun _ ↦ preservesTruth_substRel) y hy e he p hp e' he' q hq ⟨h', hd⟩

/-- A formula satisfying the clauses of truth respects the substitution of one term. -/
lemma IsTruthAt.forces_substs1ᵢ_iff (h : IsTruthAt P Ξ x k) {y : K.World} (hy : x ≼ y)
    {e p t q e' : K.Carrier} (he : e ∈ K.Domain y) (hp : p ∈ K.Domain y) (hq : q ∈ K.Domain y)
    (he' : e' ∈ K.Domain y) (hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel y p))
    (ht' : IsUTerm ℒₒᵣ (P.toModel y t))
    (hq' : P.toModel y q = substs1ᵢ ℒₒᵣ (P.toModel y t) (P.toModel y p))
    (hee' : P.toModel y e' =
      consBound (evalTerm (P.toModel y e) (P.toModel y t)) (P.toModel y e))
    (hd : depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k) :
    y ⊩[![e, q]|Empty.elim] Ξ ↔ y ⊩[![e', p]|Empty.elim] Ξ :=
  (h.forces_substᵢ_iff hInd hk hy he' hp he hq ⟨1, _, ?[P.toModel y t], hp',
    by simpa using ht'.isSemiterm, hq', by simp [hee'], by simp [hee']⟩ hd).symm

/-- A formula satisfying the clauses of truth respects the shift of the free variables. -/
lemma IsTruthAt.forces_shiftᵢ_iff (h : IsTruthAt P Ξ x k) {y : K.World} (hy : x ≼ y)
    {e p e' q : K.Carrier} (he : e ∈ K.Domain y) (hp : p ∈ K.Domain y) (he' : e' ∈ K.Domain y)
    (hq : q ∈ K.Domain y)
    (h' : ShiftRel (P.toModel y e) (P.toModel y p) (P.toModel y e') (P.toModel y q))
    (hd : depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k) :
    y ⊩[![e, p]|Empty.elim] Ξ ↔ y ⊩[![e', q]|Empty.elim] Ξ :=
  h.forces_iff_of_preservesTruth hInd hk shiftRelᵢ.sigma_prop (fun _ _ _ _ _ ↦ by simp)
    (fun _ ↦ preservesTruth_shiftRel) y hy e he p hp e' he' q hq ⟨h', hd⟩

end

/-! ## Truth of the formulas of arithmetic -/

section

universe u

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L} {P : PeanoExtension K}
  {x y : K.World} {Ξ : Semisentenceᵢ L 2} {k : K.Carrier}

/-- `e` and `p` are codes of the assignment `v` and of the formula `A`, of depth at most `k`. -/
private structure Codes (P : PeanoExtension K) (k : K.Carrier) (x : K.World) {n : ℕ}
    (v : Fin n → K.Carrier) (A : Semisentenceᵢ ℒₒᵣ n) (e p : K.Carrier) : Prop where
  mem : ∀ i, v i ∈ K.Domain x
  mem_assignment : e ∈ K.Domain x
  mem_formula : p ∈ K.Domain x
  assignment : P.toModel x e = assignmentOf (P.toModel x ∘ v)
  formula : P.toModel x p = ⌜A⌝
  depth : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k

private lemma Codes.mono {n : ℕ} {v : Fin n → K.Carrier} {A : Semisentenceᵢ ℒₒᵣ n}
    {e p : K.Carrier} (h : Codes P k x v A e p) (hk : k ∈ K.Domain x) (hxy : x ≼ y) :
    Codes P k y v A e p where
  mem i := K.domain_monotone hxy (h.mem i)
  mem_assignment := K.domain_monotone hxy h.mem_assignment
  mem_formula := K.domain_monotone hxy h.mem_formula
  assignment := by
    simpa [Matrix.comp_vecCons'', Function.comp_def] using P.models_mono (v := e :> v)
      (φ := (assignmentOfDef n).val) hxy (by simp) (Fin.cases h.mem_assignment h.mem) <| by
        simpa [Matrix.comp_vecCons'', Function.comp_def] using h.assignment
  formula := by
    simpa using P.models_mono (v := ![p]) (φ := “p. p = ⌜A⌝”) hxy (by simp)
      (by simpa using h.mem_formula) (by simpa using h.formula)
  depth := by
    simpa using P.models_mono (v := ![p, k]) (φ := “p k. ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”) hxy
      (by simp) (Fin.forall_fin_two.mpr ⟨h.mem_formula, hk⟩) (by simpa using h.depth)

private lemma Codes.cons {n : ℕ} {v : Fin n → K.Carrier} {A : Semisentenceᵢ ℒₒᵣ n}
    {B : Semisentenceᵢ ℒₒᵣ (n + 1)} {e p a e' q : K.Carrier} (h : Codes P k x v A e p)
    (ha : a ∈ K.Domain x) (he' : e' ∈ K.Domain x) (hq : q ∈ K.Domain x)
    (h' : P.toModel x e' = consBound (P.toModel x a) (P.toModel x e))
    (hB : P.toModel x q = ⌜B⌝)
    (hd : depthᵢ ℒₒᵣ (P.toModel x q) + 1 ≤ P.toModel x k) : Codes P k x (a :> v) B e' q where
  mem := Fin.cases ha h.mem
  mem_assignment := he'
  mem_formula := hq
  assignment := by rw [h', h.assignment, consBound_assignmentOf, Matrix.comp_vecCons'']
  formula := hB
  depth := le_self_add.trans hd

private lemma IsTruthAt.forces_rel_iff_of_codes (h : IsTruthAt P Ξ y k) {n m : ℕ}
    {r : Language.Rel ℒₒᵣ m} {t : Fin m → ClosedSemiterm ℒₒᵣ n} {v : Fin n → K.Carrier}
    {e p : K.Carrier} (hc : Codes P k y v (rel r t) e p) : y ⊩[![e, p]|Empty.elim] Ξ ↔
      y ⊩[v|Empty.elim] ((rel r t : Semisentenceᵢ ℒₒᵣ n).lMap (Language.ORing.embedding L)) := by
  have hval (i) := val_mem (fv := Empty.elim) hc.mem (fun i ↦ i.elim)
    ((t i).lMap (Language.ORing.embedding L))
  rw [lMap_rel, Forces.rel]
  cases r with
  | eq =>
    have hp : P.toModel y p = ⌜t 0⌝ ^= ⌜t 1⌝ := by
      rw [hc.formula, Matrix.fun_eq_vec_two (v := t)]
      exact Sentenceᵢ.quote_equals _ _
    obtain ⟨t', ht, u', hu, ht', hu', e₁⟩ := exists_mem_eq (P := P) hc.mem_formula
      ⟨⌜t 0⌝, ⌜t 1⌝, by simp [Semiterm.empty_quote_eq], by simp [Semiterm.empty_quote_eq], hp⟩
    obtain ⟨h₁, h₂⟩ := qqEQ_inj.mp (e₁.symm.trans hp)
    rw [h.eq y (K.rel_refl y) e hc.mem_assignment t' ht u' hu p hc.mem_formula ⟨ht', hu', e₁⟩, h₁,
      h₂, hc.assignment, evalTerm_quote, evalTerm_quote, ← P.toModel_val hc.mem,
      ← P.toModel_val hc.mem, ← P.rel_eq_iff (hval 0) (hval 1)]
    exact iff_of_eq <| congrArg _ <| Eq.symm <| Matrix.fun_eq_vec_two fun i ↦
      K.val y v Empty.elim ((t i).lMap (Language.ORing.embedding L))
  | lt =>
    have hp : P.toModel y p = ⌜t 0⌝ ^< ⌜t 1⌝ := by
      rw [hc.formula, Matrix.fun_eq_vec_two (v := t)]
      exact Sentenceᵢ.quote_lessThan _ _
    obtain ⟨t', ht, u', hu, ht', hu', e₁⟩ := exists_mem_lt (P := P) hc.mem_formula
      ⟨⌜t 0⌝, ⌜t 1⌝, by simp [Semiterm.empty_quote_eq], by simp [Semiterm.empty_quote_eq], hp⟩
    obtain ⟨h₁, h₂⟩ := qqLT_inj.mp (e₁.symm.trans hp)
    rw [h.lt y (K.rel_refl y) e hc.mem_assignment t' ht u' hu p hc.mem_formula ⟨ht', hu', e₁⟩, h₁,
      h₂, hc.assignment, evalTerm_quote, evalTerm_quote, ← P.toModel_val hc.mem,
      ← P.toModel_val hc.mem, ← P.rel_lt_iff (hval 0) (hval 1)]
    exact iff_of_eq <| congrArg _ <| Eq.symm <| Matrix.fun_eq_vec_two fun i ↦
      K.val y v Empty.elim ((t i).lMap (Language.ORing.embedding L))

private lemma IsTruthAt.forces_iff_of_codes (hk : k ∈ K.Domain x) (h : IsTruthAt P Ξ x k) {n : ℕ}
    (A : Semisentenceᵢ ℒₒᵣ n) : ∀ y, x ≼ y → ∀ (v : Fin n → K.Carrier) (e p : K.Carrier),
      Codes P k y v A e p → (y ⊩[![e, p]|Empty.elim] Ξ ↔
        y ⊩[v|Empty.elim] (A.lMap (Language.ORing.embedding L))) := by
  induction A using Semiformulaᵢ.rec' with
  | hRel r t => exact fun y hy v e p hc ↦ (h.mono hk hy).forces_rel_iff_of_codes hc
  | hFalsum =>
    intro y hy v e p hc
    have hp := hc.formula
    exact iff_of_false (h.falsum y hy e hc.mem_assignment p hc.mem_formula (by simpa using hp)) id
  | hAnd A B ihA ihB =>
    intro y hy v e p hc
    have hp := hc.formula
    obtain ⟨q, hq, r, hr, hq', hr', e₁⟩ := exists_mem_and (P := P) hc.mem_formula
      ⟨⌜A⌝, ⌜B⌝, by simp, by simp, by simp [hp]⟩
    obtain ⟨h₁, h₂⟩ := (qqAnd_inj _ _ _ _).mp <|
      e₁.symm.trans <| hp.trans <| Sentenceᵢ.quote_and _ _
    have hd := by simpa [e₁, hq', hr'] using hc.depth
    exact (h.and y hy e hc.mem_assignment q hq r hr p hc.mem_formula ⟨hq', hr', e₁, hc.depth⟩).trans
      <| and_congr (ihA y hy v e q { hc with mem_formula := hq, formula := h₁, depth := hd.1 })
        (ihB y hy v e r { hc with mem_formula := hr, formula := h₂, depth := hd.2 })
  | hOr A B ihA ihB =>
    intro y hy v e p hc
    have hp := hc.formula
    obtain ⟨q, hq, r, hr, hq', hr', e₁⟩ := exists_mem_or (P := P) hc.mem_formula
      ⟨⌜A⌝, ⌜B⌝, by simp, by simp, by simp [hp]⟩
    obtain ⟨h₁, h₂⟩ := (qqOr_inj _ _ _ _).mp <|
      e₁.symm.trans <| hp.trans <| Sentenceᵢ.quote_or _ _
    have hd := by simpa [e₁, hq', hr'] using hc.depth
    exact (h.or y hy e hc.mem_assignment q hq r hr p hc.mem_formula ⟨hq', hr', e₁, hc.depth⟩).trans
      <| or_congr (ihA y hy v e q { hc with mem_formula := hq, formula := h₁, depth := hd.1 })
        (ihB y hy v e r { hc with mem_formula := hr, formula := h₂, depth := hd.2 })
  | hImp A B ihA ihB =>
    intro y hy v e p hc
    have hp := hc.formula
    obtain ⟨q, hq, r, hr, hq', hr', e₁⟩ := exists_mem_imp (P := P) hc.mem_formula
      ⟨⌜A⌝, ⌜B⌝, by simp, by simp, by simp [hp]⟩
    obtain ⟨h₁, h₂⟩ := (qqImp_inj _ _ _ _).mp <|
      e₁.symm.trans <| hp.trans <| Sentenceᵢ.quote_imp _ _
    have hd : max (depthᵢ ℒₒᵣ (P.toModel y q)) (depthᵢ ℒₒᵣ (P.toModel y r)) ≤ P.toModel y k := by
      have := hc.depth
      rw [e₁, depthᵢ_imp hq' hr'] at this
      exact le_self_add.trans this
    have hk := K.domain_monotone hy hk
    have hA : Codes P k y v A e q :=
      { hc with mem_formula := hq, formula := h₁, depth := (le_max_left _ _).trans hd }
    have hB : Codes P k y v B e r :=
      { hc with mem_formula := hr, formula := h₂, depth := (le_max_right _ _).trans hd }
    exact (h.imp y hy e hc.mem_assignment q hq r hr p hc.mem_formula ⟨hq', hr', e₁, hc.depth⟩).trans
      <| forall₂_congr fun z hz ↦ imp_congr (ihA z (K.rel_trans hy hz) v e q (hA.mono hk hz))
        (ihB z (K.rel_trans hy hz) v e r (hB.mono hk hz))
  | hAll A ih =>
    intro y hy v e p hc
    have hp := hc.formula
    obtain ⟨q, hq, hq', e₁⟩ := exists_mem_all (P := P) hc.mem_formula ⟨⌜A⌝, by simp, by simp [hp]⟩
    rw [h.all y hy e hc.mem_assignment q hq p hc.mem_formula ⟨hq', e₁, hc.depth⟩]
    have hk := K.domain_monotone hy hk
    have ih {z} (hz : y ≼ z) {a e' : K.Carrier} (ha : a ∈ K.Domain z) (he' : e' ∈ K.Domain z)
        (h' : P.toModel z e' = consBound (P.toModel z a) (P.toModel z e)) :
        z ⊩[![e', q]|Empty.elim] Ξ ↔
          z ⊩[a :> v|Empty.elim] (A.lMap (Language.ORing.embedding L)) := by
      have e₁ := toModel_all_mono hz hc.mem_formula hq e₁
      have hc := hc.mono hk hz
      have hd := hc.depth
      have hqA := (qqAll_inj _ _).mp <| e₁.symm.trans <| hc.formula.trans <| Sentenceᵢ.quote_all _
      rw [e₁, depthᵢ_all (by simp [hqA])] at hd
      exact ih z (K.rel_trans hy hz) _ e' q <|
        hc.cons ha he' (K.domain_monotone hz hq) h' hqA hd
    constructor
    · intro h z hz a ha
      obtain ⟨e', he', h'⟩ := exists_mem_consBound (P := P) ha
        (K.domain_monotone hz hc.mem_assignment)
      exact (ih hz ha he' h').mp <| h z hz a ha e' he' h'
    · intro h z hz a ha e' he' h'
      exact (ih hz ha he' h').mpr <| h z hz a ha
  | hExs A ih =>
    intro y hy v e p hc
    have hp := hc.formula
    obtain ⟨q, hq, hq', e₁⟩ := exists_mem_exs (P := P) hc.mem_formula ⟨⌜A⌝, by simp, by simp [hp]⟩
    rw [h.exs y hy e hc.mem_assignment q hq p hc.mem_formula ⟨hq', e₁, hc.depth⟩]
    have ih {a e' : K.Carrier} (ha : a ∈ K.Domain y) (he' : e' ∈ K.Domain y)
        (h' : P.toModel y e' = consBound (P.toModel y a) (P.toModel y e)) :
        y ⊩[![e', q]|Empty.elim] Ξ ↔
          y ⊩[a :> v|Empty.elim] (A.lMap (Language.ORing.embedding L)) := by
      have hd := hc.depth
      have hqA := (qqExs_inj _ _).mp <| e₁.symm.trans <| hp.trans <| Sentenceᵢ.quote_exs _
      rw [e₁, depthᵢ_exs hq'] at hd
      exact ih y hy _ e' q <| hc.cons ha he' hq h' hqA hd
    constructor
    · rintro ⟨a, ha, e', he', h', h⟩
      exact ⟨a, ha, (ih ha he' h').mp h⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨e', he', h'⟩ := exists_mem_consBound (P := P) ha hc.mem_assignment
      exact ⟨a, ha, e', he', h', (ih ha he' h').mpr h⟩

/-- A formula satisfying the clauses of truth up to a depth is equivalent at the code of `A`, of at
most this depth, to `A`. -/
lemma IsTruthAt.forces_quote_iff (h : IsTruthAt P Ξ x k) (hk : k ∈ K.Domain x) {n : ℕ}
    (A : Semisentenceᵢ ℒₒᵣ n) (hxy : x ≼ y) {v : Fin n → K.Carrier} {e p : K.Carrier}
    (hv : ∀ i, v i ∈ K.Domain y) (he : e ∈ K.Domain y) (hp : p ∈ K.Domain y)
    (he' : P.toModel y e = assignmentOf (P.toModel y ∘ v)) (hp' : P.toModel y p = ⌜A⌝)
    (hd : depthᵢ ℒₒᵣ (P.toModel y p) ≤ P.toModel y k) :
    y ⊩[![e, p]|Empty.elim] Ξ ↔
      y ⊩[v|Empty.elim] (A.lMap (Language.ORing.embedding L)) :=
  h.forces_iff_of_codes hk A y hxy v e p ⟨hv, he, hp, he', hp', hd⟩

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
