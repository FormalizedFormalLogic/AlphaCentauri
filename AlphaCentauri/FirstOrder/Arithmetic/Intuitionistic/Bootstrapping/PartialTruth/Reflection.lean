module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DepthDerivability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Step
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.PartialTruth.Substitution
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Closure

/-!
# Truth is preserved by derivations of bounded depth

At a world of a Kripke model at which `Ξ` satisfies the clauses of truth for the formulas of depth
at most `k`, the axioms of `𝗛𝗔` of depth at most `k` are true, and the derivations in which every
formula has depth at most `k` preserve truth.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open Kripke.Structure PeanoExtension Semiformulaᵢ Bootstrapping.Arithmetic HeytingArithmetic

universe u

/-! ## Formulas of bounded depth -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {e e' k p q : V}

private def IsWithin (k p : V) : Prop := IsUFormulaᵢ ℒₒᵣ p ∧ depthᵢ ℒₒᵣ p ≤ k

private lemma IsWithin.and_iff : IsWithin k (p ^⋏ q) ↔ IsWithin k p ∧ IsWithin k q := by
  grind [IsWithin, max_le_iff]

private lemma IsWithin.or_iff : IsWithin k (p ^⋎ q) ↔ IsWithin k p ∧ IsWithin k q := by
  grind [IsWithin, max_le_iff]

private lemma IsWithin.of_imp (h : IsWithin k (p ^🡒 q)) : IsWithin k p ∧ IsWithin k q := by
  obtain ⟨h₁, h₂⟩ := h
  have h₁ := IsUFormulaᵢ.imp.mp h₁
  have h₂ := le_self_add.trans <| (depthᵢ_imp h₁.1 h₁.2).symm.trans_le h₂
  exact ⟨⟨h₁.1, (le_max_left _ _).trans h₂⟩, ⟨h₁.2, (le_max_right _ _).trans h₂⟩⟩

private lemma IsWithin.of_all (h : IsWithin k (^∀ p)) : IsWithin k p := by
  have h₁ := IsUFormulaᵢ.all.mp h.1
  exact ⟨h₁, le_self_add.trans <| (depthᵢ_all h₁).symm.trans_le h.2⟩

private lemma IsWithin.of_exs (h : IsWithin k (^∃ p)) : IsWithin k p := by
  have h₁ := IsUFormulaᵢ.exs.mp h.1
  exact ⟨h₁, le_self_add.trans <| (depthᵢ_exs h₁).symm.trans_le h.2⟩

/-! ## The terms of the induction axioms -/

private lemma substRel_zero (hq : IsSemiformulaᵢ ℒₒᵣ 1 q) (hf : π₂ e' = π₂ e)
    (hb : (π₁ e').[0] = 0) :
    SubstRel e' q e (substs1ᵢ ℒₒᵣ ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ q) := by
  use 1, 0, ?[⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝], hq
  have h₁ : evalTerm e ⌜(‘0’ : ArithmeticSemiterm ℕ 0)⌝ = 0 := by simp [Semiterm.quote_def]
  exact ⟨by simp, rfl, .inl hf, by simp [h₁, hb]⟩

private lemma substRel_succ (hq : IsSemiformulaᵢ ℒₒᵣ 1 q) (hf : π₂ e' = π₂ e)
    (hb : (π₁ e').[0] = (π₁ e).[0] + 1) :
    SubstRel e' q e (substs1ᵢ ℒₒᵣ ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ q) := by
  use 1, 1, ?[⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝], hq
  have h₁ : evalTerm e ⌜(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)⌝ = (π₁ e).[0] + 1 := by
    simpa [Semiterm.quote_def] using
      evalTerm_add (e := e) (t := ^#0) (u := numeral 1) (by simp) (numeral_uterm _)
  exact ⟨by simp, rfl, .inl hf, by simp [h₁, hb]⟩

end

/-! ## Truth of sequents -/

section

variable {L : Language} [L.ORing] (Ξ : Semisentenceᵢ L 2)

/-- If the formulas with codes in `s` are true under the assignment `e`, then so is the formula with
code `r`. -/
noncomputable def sequentTruthᵢ : Semisentenceᵢ L 3 :=
  (∀¹ (liftᵢ L “p e s r. p ∈ s” 🡒 Ξ ⇜ ![#1, #0])) 🡒 Ξ ⇜ ![#0, #2]

@[simp, grind =]
lemma substPredicate_sequentTruthᵢ {m : ℕ} (Ξ : Semisentenceᵢ ℒₒᵣ m)
    (Θ : Semisentenceᵢ (Language.add ℒₒᵣ (Language.predicate m)) 2) :
    substPredicate (.id ℒₒᵣ) Ξ (sequentTruthᵢ Θ) =
      sequentTruthᵢ (substPredicate (.id ℒₒᵣ) Ξ Θ) := by
  simp only [sequentTruthᵢ, substRel_all, LogicalConnective.HomClass.map_imply,
    substPredicate_liftᵢ, substPredicate_subst_bvar]

variable {K : Kripke.Structure.{0, u} L} (P : PeanoExtension K)

/-- The formulas with codes in `s` are true under the assignment `e` from the world `x` on. -/
def ForcesSet (x : K.World) (e s : K.Carrier) : Prop :=
  ∀ y, x ≼ y → ∀ p ∈ K.Domain y, P.toModel y p ∈ P.toModel y s → y ⊩[![e, p]|Empty.elim] Ξ

variable {Ξ} {x : K.World} {n : ℕ} {bv : Fin n → K.Carrier}

lemma forces_sequentTruthᵢ_iff (hbv : ∀ i, bv i ∈ K.Domain x) {i j l : Fin n} :
    x ⊩[bv|Empty.elim] (sequentTruthᵢ Ξ ⇜ ![#i, #j, #l]) ↔
      ∀ y, x ≼ y → ForcesSet Ξ P y (bv i) (bv j) → y ⊩[![bv i, bv l]|Empty.elim] Ξ := by
  have h : ∀ m, ![bv i, bv j, bv l] m ∈ K.Domain x := by simp [Fin.forall_fin_succ, hbv]
  have e : (fun m ↦ K.val x bv Empty.elim ((![#i, #j, #l] : Fin 3 → ClosedSemiterm L n) m)) =
      ![bv i, bv j, bv l] := by
    funext m
    cases m using Fin.cases with
    | zero => rfl
    | succ m => cases m using Fin.cases <;> simp [val]
  apply (Forces.rew (by simp [Fin.forall_fin_succ]) fun i ↦ i.elim).trans
  simp only [Rew.subst_bvar, e, Empty.eq_elim]
  exact Forces.imply.trans <| forall₂_congr fun y hy ↦ imp_congr
    (forces_all_iff (fun i ↦ K.domain_monotone hy (h i)) fun y _ p h ↦
      forces_lift_imp_iff P h (by simp) (by intro z; simp) fun z hz ↦
        (forces_iff_forall fun i ↦ K.domain_monotone hz (h i)).trans <|
          forall₂_congr fun _ _ ↦ forces_subst_iff) forces_subst_iff

end

section

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L} {P : PeanoExtension K}
  {x y : K.World} {Ξ : Semisentenceᵢ L 2} {k a d e e' p q r s s' : K.Carrier}

/-! ### Codes at a world -/

section

private lemma IsWithin.mono (hxy : x ≼ y) (hk : k ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (h : IsWithin (P.toModel x k) (P.toModel x p)) : IsWithin (P.toModel y k) (P.toModel y p) := by
  simpa [IsWithin] using P.models_mono (v := ![k, p]) (φ := “k p. !(isUFormulaᵢ ℒₒᵣ).sigma p ∧
    ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”) hxy (by simp) (Fin.forall_fin_two.mpr ⟨hk, hp⟩)
    (by simpa [IsWithin] using h)

private lemma isSemiformulaᵢ_mono (hxy : x ≼ y) (hp : p ∈ K.Domain x)
    (h : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p)) : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel y p) := by
  simpa using P.models_mono (v := ![p]) (φ := “p. !(isSemiformulaᵢ ℒₒᵣ).sigma 1 p”) hxy (by simp)
    (by simpa using hp) (by simpa using h)

private lemma forall_mem_isWithin_mono (hxy : x ≼ y) (hk : k ∈ K.Domain x) (hs : s ∈ K.Domain x)
    (h : ∀ p ∈ P.toModel x s, IsWithin (P.toModel x k) p) :
    ∀ p ∈ P.toModel y s, IsWithin (P.toModel y k) p := by
  simpa [IsWithin] using P.models_mono (v := ![k, s])
    (φ := “k s. ∀ p ∈' s, !(isUFormulaᵢ ℒₒᵣ).sigma p ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”) hxy
    (by simp) (Fin.forall_fin_two.mpr ⟨hk, hs⟩) (by simpa [IsWithin] using h)

variable (P)

private lemma exists_eq_insert (hp : p ∈ K.Domain x) (hs : s ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = insert (P.toModel y p) (P.toModel y s) :=
  P.exists_forall_toModel_eq₂ (φ := insertDef.val) (f := fun _ ↦ insert) (by simp) (by simp) hp hs

private lemma exists_eq_setShiftᵢ (hs : s ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = setShiftᵢ ℒₒᵣ (P.toModel y s) :=
  P.exists_forall_toModel_eq₁ (φ := (setShiftᵢGraph ℒₒᵣ).val) (f := fun _ ↦ setShiftᵢ ℒₒᵣ)
    (by simp) (by simp) hs

private lemma exists_eq_freeᵢ (hp : p ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = freeᵢ ℒₒᵣ (P.toModel y p) :=
  P.exists_forall_toModel_eq₁ (φ := (freeᵢGraph ℒₒᵣ).val) (f := fun _ ↦ freeᵢ ℒₒᵣ)
    (by simp) (by simp) hp

private lemma exists_eq_shiftᵢ (hp : p ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = shiftᵢ ℒₒᵣ (P.toModel y p) :=
  P.exists_forall_toModel_eq₁ (φ := (shiftᵢGraph ℒₒᵣ).val) (f := fun _ ↦ shiftᵢ ℒₒᵣ)
    (by simp) (by simp) hp

private lemma exists_eq_consBound (ha : a ∈ K.Domain x) (he : e ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = consBound (P.toModel y a) (P.toModel y e) :=
  P.exists_forall_toModel_eq₂ (φ := consBoundDef.val) (f := fun _ ↦ consBound) (by simp) (by simp)
    ha he

private lemma exists_eq_consFree (ha : a ∈ K.Domain x) (he : e ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = consFree (P.toModel y a) (P.toModel y e) :=
  P.exists_forall_toModel_eq₂ (φ := consFreeDef.val) (f := fun _ ↦ consFree) (by simp) (by simp)
    ha he

private lemma exists_eq_and (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = P.toModel y p ^⋏ P.toModel y q :=
  P.exists_forall_toModel_eq₂ (φ := qqAndDef.val) (f := fun _ ↦ qqAnd) (by simp) (by simp) hp hq

private lemma exists_eq_or (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = P.toModel y p ^⋎ P.toModel y q :=
  P.exists_forall_toModel_eq₂ (φ := qqOrDef.val) (f := fun _ ↦ qqOr) (by simp) (by simp) hp hq

private lemma exists_eq_imp (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = P.toModel y p ^🡒 P.toModel y q :=
  P.exists_forall_toModel_eq₂ (φ := qqImpDef.val) (f := fun _ ↦ qqImp) (by simp) (by simp) hp hq

private lemma exists_eq_all (hp : p ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = ^∀ (P.toModel y p) :=
  P.exists_forall_toModel_eq₁ (φ := qqAllDef.val) (f := fun _ ↦ qqAll) (by simp) (by simp) hp

private lemma exists_eq_exs (hp : p ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = ^∃ (P.toModel y p) :=
  P.exists_forall_toModel_eq₁ (φ := qqExsDef.val) (f := fun _ ↦ qqExs) (by simp) (by simp) hp

/-- The code of a term is a number not to be evaluated. -/
private lemma exists_eq_substs1ᵢ {n : ℕ} (t : ArithmeticSemiterm ℕ n) (hp : p ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = substs1ᵢ ℒₒᵣ ⌜t⌝ (P.toModel y p) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ y, (⌜t⌝ : P.Model y) = ↑m :=
    ⟨_, fun _ ↦ (Semiterm.coe_quote_eq_quote t).symm⟩
  simp only [hm]
  exact P.exists_forall_toModel_eq₁ (φ := “a q. !(substs1ᵢGraph ℒₒᵣ) a ↑m q”)
    (f := fun _ ↦ substs1ᵢ ℒₒᵣ ↑m) (by simp) (by simp) hp

end

/-! ### The clauses of truth -/

private lemma ForcesSet.mono (h : ForcesSet Ξ P x e s) (hxy : x ≼ y) : ForcesSet Ξ P y e s :=
  fun z hz ↦ h z (K.rel_trans hxy hz)

private lemma ForcesSet.insert (hEq : K ⊧* 𝗘𝗤ᵢ L) (he : e ∈ K.Domain x) (hp : p ∈ K.Domain x)
    (h : ForcesSet Ξ P x e s) (h' : x ⊩[![e, p]|Empty.elim] Ξ)
    (hs : ∀ y, x ≼ y → P.toModel y s' = insert (P.toModel y p) (P.toModel y s)) :
    ForcesSet Ξ P x e s' := by
  intro y hy q hq hqs
  rw [hs y hy, mem_bitInsert_iff] at hqs
  rcases hqs with hqp | hqs
  · exact (forces_congr_right hEq (K.domain_monotone hy he) hq (K.domain_monotone hy hp) hqp).mpr <|
      h'.monotone (Fin.forall_fin_two.mpr ⟨he, hp⟩) (fun i ↦ i.elim) hy
  · exact h y hy q hq hqs

variable (hEq : K ⊧* 𝗘𝗤ᵢ L) (hInd : K ⊧* InductionSchemeᵢ L fun _ ↦ True)
  (hk : k ∈ K.Domain x) (h : IsTruthAt P Ξ x k)

include hInd hk h

/-- Truth of a finite set of formulas is preserved by the shift of the free variables. -/
private lemma IsTruthAt.forcesSet_shift_iff (he : e ∈ K.Domain x) (he' : e' ∈ K.Domain x)
    (hs : s ∈ K.Domain x) (hsk : ∀ p ∈ P.toModel x s, IsWithin (P.toModel x k) p)
    (hss : ∀ y, x ≼ y → P.toModel y s' = setShiftᵢ ℒₒᵣ (P.toModel y s))
    (hee : ∀ y, x ≼ y → π₁(P.toModel y e) = π₁(P.toModel y e') ∧
      π₂(P.toModel y e) = sndIdx (π₂(P.toModel y e'))) :
    ForcesSet Ξ P x e' s' ↔ ForcesSet Ξ P x e s := by
  have H (y) (hy : x ≼ y) (p) (hp : p ∈ K.Domain y) (q) (hq : q ∈ K.Domain y)
      (hps : P.toModel y p ∈ P.toModel y s) (hpq : P.toModel y q = shiftᵢ ℒₒᵣ (P.toModel y p)) :
      y ⊩[![e, p]|Empty.elim] Ξ ↔ y ⊩[![e', q]|Empty.elim] Ξ := by
    have hpk := forall_mem_isWithin_mono hy hk hs hsk _ hps
    exact h.forces_shiftᵢ_iff hInd hk hy (K.domain_monotone hy he) hp (K.domain_monotone hy he') hq
      ⟨hpk.1, hpq, hee y hy⟩ hpk.2
  constructor
  · intro h' y hy p hp hps
    obtain ⟨q, hq, hpq⟩ := exists_eq_shiftᵢ P hp
    have hpq := hpq y (K.rel_refl y)
    apply (H y hy p hp q hq hps hpq).mpr
    apply h' y hy q hq
    rw [hss y hy, hpq]
    exact mem_setShiftᵢ_iff.mpr ⟨_, hps, rfl⟩
  · intro h' y hy q hq hqs
    rw [hss y hy, mem_setShiftᵢ_iff] at hqs
    obtain ⟨p, hp, hps, hpq⟩ : ∃ p ∈ K.Domain y, P.toModel y p ∈ P.toModel y s ∧
        P.toModel y q = shiftᵢ ℒₒᵣ (P.toModel y p) := by
      simpa using P.exists_models (v := ![q, s]) (φ := “p q s. p ∈ s ∧ !(shiftᵢGraph ℒₒᵣ) q p”)
        (by simp) (Fin.forall_fin_two.mpr ⟨hq, K.domain_monotone hy hs⟩) (by simpa using hqs)
    exact (H y hy p hp q hq hps hpq).mp <| h' y hy p hp hps

/-- The eigenvariable of a rule takes the value of the bound variable. -/
private lemma IsTruthAt.forces_freeᵢ_iff (he' : e' ∈ K.Domain x) (hd : d ∈ K.Domain x)
    (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x) (ha : a ∈ K.Domain x)
    (hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p))
    (hpk : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k)
    (hee : P.toModel x e' = consFree (P.toModel x a) (P.toModel x e))
    (hed : P.toModel x d = consBound (P.toModel x a) (P.toModel x e))
    (hpq : P.toModel x q = freeᵢ ℒₒᵣ (P.toModel x p)) :
    x ⊩[![e', q]|Empty.elim] Ξ ↔ x ⊩[![d, p]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  obtain ⟨p₁, hp₁, hpp⟩ := exists_eq_shiftᵢ P hp
  obtain ⟨e₁, he₁, h₁⟩ := exists_eq_consBound P ha he'
  replace hpp := hpp x hx
  replace h₁ := h₁ x hx
  rw [h.forces_shiftᵢ_iff hInd hk hx hd hp he₁ hp₁
    ⟨hp'.isUFormulaᵢ, hpp, by simp [h₁, hee, hed], by simp [h₁, hee, hed]⟩ hpk]
  symm
  apply h.forces_substᵢ_iff hInd hk hx he₁ hp₁ he' hq _ (by simpa [hpp] using hpk)
  exact ⟨1, 0, ?[^&0], by simpa [hpp] using hp', by simp, by rw [hpq, hpp, freeᵢ, substs1ᵢ],
    by simp [h₁], by simp [h₁, hee]⟩

/-- The value of a term is a witness of the instance it gives. -/
private lemma IsTruthAt.exists_forces_substs1ᵢ_iff {t : K.Carrier} (he : e ∈ K.Domain x)
    (hp : p ∈ K.Domain x) (ht : t ∈ K.Domain x) (ht' : IsTerm ℒₒᵣ (P.toModel x t))
    (hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p))
    (hpk : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k) :
    ∃ q ∈ K.Domain x, (∀ y, x ≼ y →
        P.toModel y q = substs1ᵢ ℒₒᵣ (P.toModel y t) (P.toModel y p)) ∧
      ∃ a ∈ K.Domain x, ∃ d ∈ K.Domain x,
        P.toModel x d = consBound (P.toModel x a) (P.toModel x e) ∧
          (x ⊩[![e, q]|Empty.elim] Ξ ↔ x ⊩[![d, p]|Empty.elim] Ξ) := by
  have hx := K.rel_refl x
  obtain ⟨q, hq, hpq⟩ := P.exists_forall_toModel_eq₂ (φ := (substs1ᵢGraph ℒₒᵣ).val)
    (f := fun _ ↦ substs1ᵢ ℒₒᵣ) (by simp) (by simp) ht hp
  obtain ⟨a, ha, hat⟩ := P.exists_forall_toModel_eq₂ (φ := evalTermDef.val)
    (f := fun _ ↦ evalTerm) (by simp) (by simp) he ht
  obtain ⟨d, hd, had⟩ := exists_eq_consBound P ha he
  use q, hq, hpq, a, ha, d, hd, had x hx
  exact h.forces_substs1ᵢ_iff hInd hk hx he hp hq hd hp' ht'.isUTerm (hpq x hx)
    (by rw [had x hx, hat x hx]) hpk

/-! ### Soundness of the rules -/

omit hInd hk h in
/-- The formulas in the antecedent have depth at most `k`, and the sequent is true. -/
private structure IsTrueSequent (P : PeanoExtension K) (Ξ : Semisentenceᵢ L 2) (x : K.World)
    (k : K.Carrier) (s₀ r₀ : P.Model x) : Prop where
  isWithin : ∀ p ∈ s₀, IsWithin (P.toModel x k) p
  forces : ∀ s ∈ K.Domain x, ∀ r ∈ K.Domain x, P.toModel x s = s₀ → P.toModel x r = r₀ →
    ∀ y, x ≼ y → ∀ e ∈ K.Domain y, ForcesSet Ξ P y e s → y ⊩[![e, r]|Empty.elim] Ξ

section

variable (hs : s ∈ K.Domain x) (hr : r ∈ K.Domain x) (hp : p ∈ K.Domain x) (hq : q ∈ K.Domain x)
  (he : e ∈ K.Domain x) (H : ForcesSet Ξ P x e s)

include hs hr hp he H

private lemma IsTruthAt.forces_of_shift (hq : q ∈ K.Domain x)
    (hrk : IsWithin (P.toModel x k) (P.toModel x r))
    (hsp : P.toModel x s = setShiftᵢ ℒₒᵣ (P.toModel x p))
    (hrq : P.toModel x r = shiftᵢ ℒₒᵣ (P.toModel x q))
    (hd : IsTrueSequent P Ξ x k (P.toModel x p) (P.toModel x q)) : x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  obtain ⟨e₀, he₀, h₀⟩ := P.exists_forall_toModel_eq₁
    (φ := “e' e. ∃ b, !pi₁Def b e ∧ ∃ f, !pi₂Def f e ∧ ∃ f', !sndIdxDef f' f ∧ !pairDef e' b f'”)
    (f := fun _ e ↦ ⟪π₁ e, sndIdx (π₂ e)⟫) (by simp) (by simp) he
  have hsp (y) (hy : x ≼ y) : P.toModel y s = setShiftᵢ ℒₒᵣ (P.toModel y p) := by
    simpa using P.models_mono (v := ![s, p]) (φ := “s p. !(setShiftᵢGraph ℒₒᵣ) s p”) hy (by simp)
      (Fin.forall_fin_two.mpr ⟨hs, hp⟩) (by simpa using hsp)
  have h₁ : x ⊩[![e₀, q]|Empty.elim] Ξ := by
    apply hd.forces p hp q hq rfl rfl x hx e₀ he₀
    exact (h.forcesSet_shift_iff hInd hk he₀ he hp hd.isWithin hsp fun y hy ↦ by
      simp [h₀ y hy]).mp H
  simp only [IsWithin, hrq, IsUFormulaᵢ.shift_iff, depthᵢ_shiftᵢ] at hrk
  exact (h.forces_shiftᵢ_iff hInd hk hx he₀ hq he hr ⟨hrk.1, hrq, by simp [h₀ x hx],
    by simp [h₀ x hx]⟩ hrk.2).mp h₁

private lemma IsTruthAt.forces_of_allRight (hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p))
    (hsk : ∀ p ∈ P.toModel x s, IsWithin (P.toModel x k) p)
    (hrk : IsWithin (P.toModel x k) (P.toModel x r)) (hrp : P.toModel x r = ^∀ (P.toModel x p))
    (hd : IsTrueSequent P Ξ x k (setShiftᵢ ℒₒᵣ (P.toModel x s)) (freeᵢ ℒₒᵣ (P.toModel x p))) :
    x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  have hpk : IsWithin (P.toModel x k) (P.toModel x p) := .of_all (hrp ▸ hrk)
  apply (h.all x hx e he p hp r hr ⟨hpk.1, hrp, hrk.2⟩).mpr
  intro y hy a ha d hd₁ hed
  have he := K.domain_monotone hy he
  have hky := K.domain_monotone hy hk
  obtain ⟨s', hs', hss⟩ := exists_eq_setShiftᵢ P hs
  obtain ⟨f, hf, hpf⟩ := exists_eq_freeᵢ P hp
  obtain ⟨e', he', hee⟩ := exists_eq_consFree P ha he
  apply ((h.mono hk hy).forces_freeᵢ_iff hInd hky he' hd₁ (K.domain_monotone hy hp)
    (K.domain_monotone hy hf) ha (isSemiformulaᵢ_mono hy hp hp') (hpk.mono hy hk hp).2
    (hee y (K.rel_refl y)) hed (hpf y hy)).mp
  apply hd.forces s' hs' f hf (hss x hx) (hpf x hx) y hy e' he'
  exact ((h.mono hk hy).forcesSet_shift_iff hInd hky he he' (K.domain_monotone hy hs)
    (forall_mem_isWithin_mono hy hk hs hsk) (fun z hz ↦ hss z (K.rel_trans hy hz)) fun z hz ↦
      by simp [hee z hz]).mpr (H.mono hy)

include hEq

private lemma IsTruthAt.forces_of_exsLeft (hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p))
    (hsk : ∀ p ∈ P.toModel x s, IsWithin (P.toModel x k) p)
    (hrk : IsWithin (P.toModel x k) (P.toModel x r)) (hps : ^∃ (P.toModel x p) ∈ P.toModel x s)
    (hd : IsTrueSequent P Ξ x k (insert (freeᵢ ℒₒᵣ (P.toModel x p)) (setShiftᵢ ℒₒᵣ (P.toModel x s)))
      (shiftᵢ ℒₒᵣ (P.toModel x r))) : x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  have hpk := (hsk _ hps).of_exs
  obtain ⟨c, hc, hc'⟩ := exists_eq_exs P hp
  have hcs : P.toModel x c ∈ P.toModel x s := by rwa [hc' x hx]
  obtain ⟨a, ha, d, hd₁, hed, h₁⟩ := (h.exs x hx e he p hp c hc ⟨hpk.1, hc' x hx,
    (hsk _ hcs).2⟩).mp <| H x hx c hc hcs
  obtain ⟨e', he', hee⟩ := exists_eq_consFree P ha he
  obtain ⟨f, hf, hpf⟩ := exists_eq_freeᵢ P hp
  obtain ⟨r', hr', hrr⟩ := exists_eq_shiftᵢ P hr
  obtain ⟨s₁, hs₁, hss₁⟩ := exists_eq_setShiftᵢ P hs
  obtain ⟨s₂, hs₂, hss₂⟩ := exists_eq_insert P hf hs₁
  apply (h.forces_shiftᵢ_iff hInd hk hx he hr he' hr' ⟨hrk.1, hrr x hx, by simp [hee x hx],
    by simp [hee x hx]⟩ hrk.2).mpr
  apply hd.forces s₂ hs₂ r' hr' (by rw [hss₂ x hx, hss₁ x hx, hpf x hx]) (hrr x hx) x hx e' he'
  apply ForcesSet.insert hEq he' hf _ _ hss₂
  · exact (h.forcesSet_shift_iff hInd hk he he' hs hsk hss₁ fun y hy ↦ by simp [hee y hy]).mpr H
  · exact (h.forces_freeᵢ_iff hInd hk he' hd₁ hp hf ha hp' hpk.2 (hee x hx) hed (hpf x hx)).mpr h₁

include hq

/-- The rules of `LJ` preserve truth. -/
private lemma IsTruthAt.forces_of_stepᵢ {d₁ d₂ : P.Model x}
    (hsf : ∀ p ∈ P.toModel x s, IsFormulaᵢ ℒₒᵣ p)
    (hsk : ∀ p ∈ P.toModel x s, IsWithin (P.toModel x k) p)
    (hrf : IsFormulaᵢ ℒₒᵣ (P.toModel x r))
    (hrk : IsWithin (P.toModel x k) (P.toModel x r))
    (hstep : Stepᵢ ℒₒᵣ (fun _ ↦ IsTrueSequent P Ξ x k) (P.toModel x s) (P.toModel x r)
      (P.toModel x p) (P.toModel x q) d₁ d₂) : x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  cases hstep with
  | initial h' => exact H x hx r hr h'
  | falsum h' =>
    obtain ⟨c, hc, hc'⟩ := P.exists_forall_toModel_eq (x := x) (v := ![]) (φ := qqFalsumDef.val)
      (F := fun _ _ ↦ ^⊥) (by simp) (by simp [Matrix.empty_eq]) (by simp)
    replace hc' := hc' x hx
    exact (h.falsum x hx e he c hc hc' <| H x hx c hc (by rwa [hc'])).elim
  | weakening h' hd =>
    apply hd.forces p hp r hr rfl rfl x hx e he
    intro y hy a ha hap
    have : P.toModel y p ⊆ P.toModel y s := by
      simpa using P.models_mono (v := ![p, s]) (φ := “p s. !bitSubsetDef p s”) hy (by simp)
        (Fin.forall_fin_two.mpr ⟨hp, hs⟩) (by simpa using h')
    exact H y hy a ha (this hap)
  | shift hsp hrq hd => exact h.forces_of_shift hInd hk hs hr hp he H hq hrk hsp hrq hd
  | cut hd hd' =>
    obtain ⟨s', hs', hss⟩ := exists_eq_insert P hp hs
    apply hd'.forces s' hs' r hr (hss x hx) rfl x hx e he
    exact H.insert hEq he hp (hd.forces s hs p hp rfl rfl x hx e he H) hss
  | andRight h' hd hd' =>
    have hpq := IsWithin.and_iff.mp (h' ▸ hrk)
    exact (h.and x hx e he p hp q hq r hr ⟨hpq.1.1, hpq.2.1, h', hrk.2⟩).mpr
      ⟨hd.forces s hs p hp rfl rfl x hx e he H, hd'.forces s hs q hq rfl rfl x hx e he H⟩
  | andLeft h' hd =>
    have hpq := IsWithin.and_iff.mp (hsk _ h')
    obtain ⟨c, hc, hc'⟩ := exists_eq_and P hp hq
    rw [← hc' x hx] at h'
    have h₁ := (h.and x hx e he p hp q hq c hc ⟨hpq.1.1, hpq.2.1, hc' x hx, (hsk _ h').2⟩).mp <|
      H x hx c hc h'
    obtain ⟨s₁, hs₁, hss₁⟩ := exists_eq_insert P hq hs
    obtain ⟨s₂, hs₂, hss₂⟩ := exists_eq_insert P hp hs₁
    apply hd.forces s₂ hs₂ r hr (by rw [hss₂ x hx, hss₁ x hx]) rfl x hx e he
    exact (H.insert hEq he hq h₁.2 hss₁).insert hEq he hp h₁.1 hss₂
  | orRight₁ h' hd =>
    have hpq := IsWithin.or_iff.mp (h' ▸ hrk)
    exact (h.or x hx e he p hp q hq r hr ⟨hpq.1.1, hpq.2.1, h', hrk.2⟩).mpr <|
      .inl <| hd.forces s hs p hp rfl rfl x hx e he H
  | orRight₂ h' hd =>
    have hpq := IsWithin.or_iff.mp (h' ▸ hrk)
    exact (h.or x hx e he p hp q hq r hr ⟨hpq.1.1, hpq.2.1, h', hrk.2⟩).mpr <|
      .inr <| hd.forces s hs q hq rfl rfl x hx e he H
  | orLeft h' hd hd' =>
    have hpq := IsWithin.or_iff.mp (hsk _ h')
    obtain ⟨c, hc, hc'⟩ := exists_eq_or P hp hq
    rw [← hc' x hx] at h'
    obtain ⟨s₁, hs₁, hss₁⟩ := exists_eq_insert P hp hs
    obtain ⟨s₂, hs₂, hss₂⟩ := exists_eq_insert P hq hs
    rcases (h.or x hx e he p hp q hq c hc ⟨hpq.1.1, hpq.2.1, hc' x hx, (hsk _ h').2⟩).mp <|
      H x hx c hc h' with h₁ | h₁
    · exact hd.forces s₁ hs₁ r hr (hss₁ x hx) rfl x hx e he <| H.insert hEq he hp h₁ hss₁
    · exact hd'.forces s₂ hs₂ r hr (hss₂ x hx) rfl x hx e he <| H.insert hEq he hq h₁ hss₂
  | impRight h' hd =>
    have hpq := IsWithin.of_imp (h' ▸ hrk)
    apply (h.imp x hx e he p hp q hq r hr ⟨hpq.1.1, hpq.2.1, h', hrk.2⟩).mpr
    intro y hy h₁
    obtain ⟨s', hs', hss⟩ := exists_eq_insert P hp hs
    apply hd.forces s' hs' q hq (hss x hx) rfl y hy e (K.domain_monotone hy he)
    exact (H.mono hy).insert hEq (K.domain_monotone hy he) (K.domain_monotone hy hp) h₁ fun z hz ↦
      hss z (K.rel_trans hy hz)
  | impLeft h' hd hd' =>
    have hpq := IsWithin.of_imp (hsk _ h')
    obtain ⟨c, hc, hc'⟩ := exists_eq_imp P hp hq
    rw [← hc' x hx] at h'
    have h₁ := (h.imp x hx e he p hp q hq c hc ⟨hpq.1.1, hpq.2.1, hc' x hx, (hsk _ h').2⟩).mp
      (H x hx c hc h') x hx <| hd.forces s hs p hp rfl rfl x hx e he H
    obtain ⟨s', hs', hss⟩ := exists_eq_insert P hq hs
    exact hd'.forces s' hs' r hr (hss x hx) rfl x hx e he <| H.insert hEq he hq h₁ hss
  | allRight h' hd =>
    exact h.forces_of_allRight hInd hk hs hr hp he H (by simpa [h'] using hrf) hsk hrk h' hd
  | allLeft h' ht hd =>
    have hpk := (hsk _ h').of_all
    have hp' : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x p) := by simpa using hsf _ h'
    obtain ⟨c, hc, hc'⟩ := exists_eq_all P hp
    rw [← hc' x hx] at h'
    obtain ⟨f, hf, hpf, a, ha, d, hd₁, hed, h₁⟩ :=
      h.exists_forces_substs1ᵢ_iff hInd hk he hp hq ht hp' hpk.2
    have h₂ := (h.all x hx e he p hp c hc ⟨hpk.1, hc' x hx, (hsk _ h').2⟩).mp (H x hx c hc h') x hx
      a ha d hd₁ hed
    obtain ⟨s', hs', hss⟩ := exists_eq_insert P hf hs
    exact hd.forces s' hs' r hr (by rw [hss x hx, hpf x hx]) rfl x hx e he <|
      H.insert hEq he hf (h₁.mpr h₂) hss
  | exsRight h' ht hd =>
    have hpk := IsWithin.of_exs (h' ▸ hrk)
    obtain ⟨f, hf, hpf, a, ha, d, hd₁, hed, h₁⟩ :=
      h.exists_forces_substs1ᵢ_iff hInd hk he hp hq ht (by simpa [h'] using hrf) hpk.2
    apply (h.exs x hx e he p hp r hr ⟨hpk.1, h', hrk.2⟩).mpr
    exact ⟨a, ha, d, hd₁, hed, h₁.mp <| hd.forces s hs f hf rfl (hpf x hx) x hx e he H⟩
  | exsLeft h' hd =>
    exact h.forces_of_exsLeft hEq hInd hk hs hr hp he H (by simpa using hsf _ h') hsk hrk h' hd

end

/-! ### Axioms -/

omit h hk in
/-- Induction on the value of the variable bound by the outermost quantifier. -/
private lemma forces_of_consBound_succ (hq : q ∈ K.Domain x) (he : e ∈ K.Domain x)
    (h₀ : ∀ y, x ≼ y → ∀ b ∈ K.Domain y, ∀ d ∈ K.Domain y, P.toModel y b = 0 →
      P.toModel y d = consBound (P.toModel y b) (P.toModel y e) → y ⊩[![d, q]|Empty.elim] Ξ)
    (h₁ : ∀ y, x ≼ y → ∀ b ∈ K.Domain y, ∀ d ∈ K.Domain y, ∀ b' ∈ K.Domain y, ∀ d' ∈ K.Domain y,
      P.toModel y b' = P.toModel y b + 1 →
      P.toModel y d = consBound (P.toModel y b) (P.toModel y e) →
      P.toModel y d' = consBound (P.toModel y b') (P.toModel y e) →
      y ⊩[![d, q]|Empty.elim] Ξ → y ⊩[![d', q]|Empty.elim] Ξ) :
    ∀ b ∈ K.Domain x, ∀ d ∈ K.Domain x,
      P.toModel x d = consBound (P.toModel x b) (P.toModel x e) → x ⊩[![d, q]|Empty.elim] Ξ := by
  let ψ : Semisentenceᵢ L 3 := ∀¹ (liftᵢ L “d b e q. !consBoundDef d b e” 🡒 Ξ ⇜ ![#0, #3])
  have heq (y) (hy : x ≼ y) : ∀ i, ![e, q] i ∈ K.Domain y :=
    Fin.forall_fin_two.mpr ⟨K.domain_monotone hy he, K.domain_monotone hy hq⟩
  have hψ (y) (hy : x ≼ y) (b) (hb : b ∈ K.Domain y) : y ⊩[b :> ![e, q]|Empty.elim] ψ ↔
      ∀ z, y ≼ z → ∀ d ∈ K.Domain z,
        P.toModel z d = consBound (P.toModel z b) (P.toModel z e) → z ⊩[![d, q]|Empty.elim] Ξ :=
    forces_all_iff (Fin.cases hb (heq y hy)) fun y _ d h ↦
      forces_lift_imp_iff P h (by simp) (by intro z; simp) fun z hz ↦
        (forces_iff_forall fun i ↦ K.domain_monotone hz (h i)).trans <|
          forall₂_congr fun _ _ ↦ forces_subst_iff
  intro b hb
  apply (hψ x (K.rel_refl x) b hb).mp _ x (K.rel_refl x)
  apply P.order_induction hInd (heq x (K.rel_refl x)) _ b hb
  intro y hy b hb ih
  apply (hψ y hy b hb).mpr
  intro z hz d hd hbd
  have hxz := K.rel_trans hy hz
  replace hb := K.domain_monotone hz hb
  rcases zero_or_succ (P.toModel z b) with hb₀ | ⟨n, hbn⟩
  · exact h₀ z hxz b hb d hd hb₀ hbd
  · obtain ⟨b', hb', hbb'⟩ : ∃ b' ∈ K.Domain z, P.toModel z b = P.toModel z b' + 1 := by
      simpa using P.exists_models (v := ![b]) (φ := “c b. b = c + 1”) (by simp) (by simpa using hb)
        (by simpa using ⟨n, hbn⟩)
    obtain ⟨d', hd', hbd'⟩ := exists_eq_consBound P hb' (K.domain_monotone hxz he)
    replace hbd' := hbd' z (K.rel_refl z)
    exact h₁ z hxz b' hb' d' hd' b hb d hd hbb' hbd' hbd <|
      (hψ z hxz b' hb').mp (ih z hz b' hb' (by simp [hbb'])) z (K.rel_refl z) d' hd' hbd'

/-- The induction axiom of a formula, before the universal closure, is true. -/
private lemma IsTruthAt.forces_of_eq_qqSuccIndᵢ (hq : q ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (he : e ∈ K.Domain x) (hqf : IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel x q))
    (hrk : IsWithin (P.toModel x k) (P.toModel x r))
    (hrq : P.toModel x r = qqSuccIndᵢ (P.toModel x q)) : x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  obtain ⟨q₀, hq₀, hqq₀⟩ := exists_eq_substs1ᵢ P (‘0’ : ArithmeticSemiterm ℕ 0) hq
  obtain ⟨q₁, hq₁, hqq₁⟩ := exists_eq_substs1ᵢ P (‘#0 + 1’ : ArithmeticSemiterm ℕ 1) hq
  obtain ⟨i, hi, hqi⟩ := exists_eq_imp P hq hq₁
  obtain ⟨u, hu, hiu⟩ := exists_eq_all P hi
  obtain ⟨c, hc, huc⟩ := exists_eq_and P hq₀ hu
  obtain ⟨a, ha, hqa⟩ := exists_eq_all P hq
  rw [qqSuccIndᵢ, ← hqq₀ x hx, ← hqq₁ x hx, ← hqi x hx, ← hiu x hx, ← huc x hx, ← hqa x hx] at hrq
  obtain ⟨hck, hak⟩ := IsWithin.of_imp (hrq ▸ hrk)
  obtain ⟨hq₀k, huk⟩ := IsWithin.and_iff.mp (huc x hx ▸ hck)
  have hik := IsWithin.of_all (hiu x hx ▸ huk)
  obtain ⟨hqk, hq₁k⟩ := IsWithin.of_imp (hqi x hx ▸ hik)
  apply (h.imp x hx e he c hc a ha r hr ⟨hck.1, hak.1, hrq, hrk.2⟩).mpr
  intro y hy hcy
  have mono {z b} (hz : x ≼ z) (hb : b ∈ K.Domain x) := K.domain_monotone hz hb
  obtain ⟨hy₀, hyu⟩ := (h.and y hy e (mono hy he) q₀ (mono hy hq₀) u (mono hy hu) c (mono hy hc)
    ⟨(hq₀k.mono hy hk hq₀).1, (huk.mono hy hk hu).1, huc y hy, (hck.mono hy hk hc).2⟩).mp hcy
  apply (h.all y hy e (mono hy he) q (mono hy hq) a (mono hy ha)
    ⟨(hqk.mono hy hk hq).1, hqa y hy, (hak.mono hy hk ha).2⟩).mpr
  intro z hz b hb d hd hbd
  have hxz := K.rel_trans hy hz
  apply forces_of_consBound_succ hInd (mono hxz hq) (mono hxz he) _ _ b hb d hd hbd
  · intro w hw b hb d hd hb₀ hbd
    have hxw := K.rel_trans hxz hw
    apply (h.forces_substᵢ_iff hInd hk hxw hd (mono hxw hq) (mono hxw he) (mono hxw hq₀) _
      (hqk.mono hxw hk hq).2).mpr
    · exact hy₀.monotone (Fin.forall_fin_two.mpr ⟨mono hy he, mono hy hq₀⟩) (fun i ↦ i.elim) <|
        K.rel_trans hz hw
    · rw [hqq₀ w hxw]
      exact substRel_zero (isSemiformulaᵢ_mono hxw hq hqf) (by simp [hbd]) (by simp [hbd, hb₀])
  · intro w hw b hb d hd b' hb' d' hd' hbb hbd hbd' hdq
    have hxw := K.rel_trans hxz hw
    have hdi := (h.all y hy e (mono hy he) i (mono hy hi) u (mono hy hu)
      ⟨(hik.mono hy hk hi).1, hiu y hy, (huk.mono hy hk hu).2⟩).mp hyu w (K.rel_trans hz hw)
        b hb d hd hbd
    apply (h.forces_substᵢ_iff hInd hk hxw hd' (mono hxw hq) hd (mono hxw hq₁) _
      (hqk.mono hxw hk hq).2).mpr
    · exact (h.imp w hxw d hd q (mono hxw hq) q₁ (mono hxw hq₁) i (mono hxw hi)
        ⟨(hqk.mono hxw hk hq).1, (hq₁k.mono hxw hk hq₁).1, hqi w hxw,
          (hik.mono hxw hk hi).2⟩).mp hdi w (K.rel_refl w) hdq
    · rw [hqq₁ w hxw]
      exact substRel_succ (isSemiformulaᵢ_mono hxw hq hqf) (by simp [hbd, hbd'])
        (by simp [hbd, hbd', hbb])

/-- The induction axioms are true. -/
private lemma IsTruthAt.forces_of_isInductionAxiomᵢ (hp : p ∈ K.Domain x) (he : e ∈ K.Domain x)
    (hps : IsSentenceᵢ ℒₒᵣ (P.toModel x p)) (hpi : IsInductionAxiomᵢ (P.toModel x p))
    (hpk : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k) : x ⊩[![e, p]|Empty.elim] Ξ := by
  -- `p` consists of quantifiers in front of a formula without free variables which becomes an
  -- induction axiom when its bound variables are replaced by free ones.
  let C (y) (p : P.Model y) : Prop := ∃ b q i, p = qqAlls b i ∧ IsUFormulaᵢ ℒₒᵣ b ∧
    shiftᵢ ℒₒᵣ b = b ∧ IsSemiformulaᵢ ℒₒᵣ 1 q ∧
    substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ b + 1)) b = qqSuccIndᵢ q ∧ depthᵢ ℒₒᵣ p ≤ P.toModel y k
  let ρ : ArithmeticSemisentence 5 := “q' e' e p k. ∃ b q i, !qqAllsDef p b i ∧
    !(isUFormulaᵢ ℒₒᵣ).sigma b ∧ !(shiftᵢGraph ℒₒᵣ) b b ∧ !(isSemiformulaᵢ ℒₒᵣ).sigma 1 q ∧
    (∃ m, !(bvᵢGraph ℒₒᵣ) m b ∧ ∃ f, !fvarVecDef f (m + 1) ∧
      ∃ s, !(substᵢGraph ℒₒᵣ) s f b ∧ !qqSuccIndᵢGraph s q) ∧
    ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”
  have hρ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ρ := by simp [ρ]
  have hρC (y) (e p e' q : P.Model y) : (P.Model y) ⊧/![q, e', e, p, P.toModel y k] ρ ↔ C y p := by
    simp [ρ, C, eq_comm (b := shiftᵢ ℒₒᵣ _), -fvarVec_succ]
  have hx := K.rel_refl x
  have hCp : C x (P.toModel x p) := by
    obtain ⟨b, q, hpb, hb, hq, hbq⟩ := hpi
    have hbs := hps.shift_eq
    rw [hpb, shiftᵢ_qqAlls hb] at hbs
    exact ⟨b, q, _, hpb, hb, qqAlls_inj.mp hbs, hq, hbq, hpk⟩
  apply (forces_iff_of_sigma1_relation (Ξ₁ := Ξ) (Ξ₂ := ⊤) hInd hk hρ hρC _ x hx e he p hp e he p hp
    hCp).mpr Forces.verum
  intro y hy e he p hp _ _ _ _ ⟨b, q, i, hpb, hb, hbs, hq, hbq, hpk⟩ ih
  apply iff_of_true _ Forces.verum
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [qqAlls_zero] at hpb
    subst hpb
    obtain ⟨q', hq', hqf, hbq'⟩ : ∃ q' ∈ K.Domain y, IsSemiformulaᵢ ℒₒᵣ 1 (P.toModel y q') ∧
        substᵢ ℒₒᵣ (fvarVec (bvᵢ ℒₒᵣ (P.toModel y p) + 1)) (P.toModel y p) =
          qqSuccIndᵢ (P.toModel y q') := by
      simpa [-fvarVec_succ] using P.exists_models (v := ![p])
        (φ := “q p. !(isSemiformulaᵢ ℒₒᵣ).sigma 1 q ∧ ∃ m, !(bvᵢGraph ℒₒᵣ) m p ∧
          ∃ f, !fvarVecDef f (m + 1) ∧ ∃ s, !(substᵢGraph ℒₒᵣ) s f p ∧ !qqSuccIndᵢGraph s q”)
        (by simp) (by simpa using hp) (by simpa [-fvarVec_succ] using ⟨q, hq, hbq⟩)
    obtain ⟨r, hr, hqr⟩ := P.exists_forall_toModel_eq₁ (φ := qqSuccIndᵢGraph.val)
      (f := fun _ ↦ qqSuccIndᵢ) (by simp) (by simp) hq'
    obtain ⟨e', he', hee⟩ := P.exists_forall_toModel_eq₁
      (φ := “e' e. ∃ b, !pi₁Def b e ∧ !pairDef e' 0 b”) (f := fun _ e ↦ ⟪0, π₁ e⟫) (by simp)
      (by simp) he
    replace hqr := hqr y (K.rel_refl y)
    replace hee := hee y (K.rel_refl y)
    have hpf : IsSemiformulaᵢ ℒₒᵣ (bvᵢ ℒₒᵣ (P.toModel y p) + 1) (P.toModel y p) := ⟨hb, by simp⟩
    have hv := isSemitermVec_fvarVec (L := ℒₒᵣ) (bvᵢ ℒₒᵣ (P.toModel y p) + 1) 0
    apply (h.forces_substᵢ_iff hInd hk hy he hp he' hr ⟨_, 0, _, hpf, hv, hqr.trans hbq'.symm,
      .inr hbs, fun i hi ↦ by simp [nth_fvarVec _ i hi, hee, -fvarVec_succ]⟩ hpk).mpr
    apply (h.mono hk hy).forces_of_eq_qqSuccIndᵢ hInd (K.domain_monotone hy hk) hq' hr he' hqf _ hqr
    rw [hqr, ← hbq']
    exact ⟨(hpf.subst hv).isUFormulaᵢ, by rwa [depthᵢ_substᵢ hpf hv]⟩
  · rw [qqAlls_succ] at hpb
    obtain ⟨p₁, hp₁, hp₁', hpp⟩ := exists_mem_all hp ⟨_, isUFormulaᵢ_qqAlls.mpr hb, hpb⟩
    have hpk' : IsWithin (P.toModel y k) (P.toModel y p₁) := .of_all (by
      rw [← hpp]
      exact ⟨by simpa [hpp] using hp₁', hpk⟩)
    apply (h.all y hy e he p₁ hp₁ p hp ⟨hp₁', hpp, hpk⟩).mpr
    intro z hz a ha d hd _
    have hlt : P.toModel z p₁ < P.toModel z p := by
      simpa using P.models_mono (v := ![p₁, p]) (φ := “p q. p < q”) hz (by simp)
        (Fin.forall_fin_two.mpr ⟨hp₁, hp⟩) (by simp [hpp])
    have hC₁ : C z (P.toModel z p₁) := by
      have hky := K.domain_monotone hy hk
      have := P.models_mono (v := ![p₁, p₁, p₁, p₁, k]) hz hρ
        (by simp [Fin.forall_fin_succ, hp₁, hky]) <| by
          simpa [Matrix.comp_vecCons''] using (hρC y _ _ _ _).mpr
            ⟨b, q, i, (qqAll_inj _ _).mp (hpp.symm.trans hpb), hb, hbs, hq, hbq, hpk'.2⟩
      exact (hρC z (P.toModel z p₁) _ (P.toModel z p₁) (P.toModel z p₁)).mp <| by
        simpa [Matrix.comp_vecCons''] using this
    exact (ih z hz d hd p₁ (K.domain_monotone hz hp₁) d hd p₁ (K.domain_monotone hz hp₁) hlt
      hC₁).mpr Forces.verum

/-- The axioms of `𝗛𝗔` are true. -/
private lemma IsTruthAt.forces_of_isAxiom (hPA : K.lMap (Language.ORing.embedding L) ⊧* 𝗶𝗣𝗔⁻)
    (hp : p ∈ K.Domain x) (he : e ∈ K.Domain x) (hps : IsSentenceᵢ ℒₒᵣ (P.toModel x p))
    (hpa : IsAxiom (P.toModel x p)) (hpk : depthᵢ ℒₒᵣ (P.toModel x p) ≤ P.toModel x k) :
    x ⊩[![e, p]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  rcases hpa with ⟨σ, hσ, hpσ⟩ | hpi
  · obtain ⟨e₀, he₀, he₀'⟩ := P.exists_models (x := x) (φ := (assignmentOfDef 0).val) (v := ![])
      (by simp) (by simp) ⟨assignmentOf ![], by simp [Matrix.empty_eq]⟩
    replace he₀' : P.toModel x e₀ = assignmentOf (P.toModel x ∘ ![]) := by
      simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using he₀'
    have h₁ : SubstRel (P.toModel x e) (P.toModel x p) (P.toModel x e₀) (P.toModel x p) :=
      ⟨0, 0, 0, hps.isFormulaᵢ, by simp,
        (substᵢ_eq_self₀ hps.isFormulaᵢ (.empty (L := ℒₒᵣ) 0)).symm, .inr hps.shift_eq, by simp⟩
    apply (h.forces_substᵢ_iff hInd hk hx he hp he₀ hp h₁ hpk).mpr
    apply (h.forces_quote_iff hk σ hx (by simp) he₀ hp he₀' hpσ hpk).mpr
    exact (Forces.lMap _).mpr <| hPA.models_set hσ x
  · exact h.forces_of_isInductionAxiomᵢ hInd hk hp he hps hpi hpk

/-! ### Soundness of derivations -/

include hEq

/-- Derivations of bounded depth in `LJ` preserve truth. -/
private lemma IsTruthAt.forces_of_isDerivationSetᵢ {c : K.Carrier} (hc : c ∈ K.Domain x)
    (hC : IsDerivationSetᵢ ℒₒᵣ (P.toModel x k) (P.toModel x c)) (hd : d ∈ K.Domain x)
    (hdc : P.toModel x d ∈ P.toModel x c) (hs : s ∈ K.Domain x) (hr : r ∈ K.Domain x)
    (hsr : fstIdx (P.toModel x d) = ⟪P.toModel x s, P.toModel x r⟫) (he : e ∈ K.Domain x)
    (H : ForcesSet Ξ P x e s) : x ⊩[![e, r]|Empty.elim] Ξ := by
  let φ : ArithmeticSemisentence 6 := “e r s d c k. !(isDerivationSetᵢ ℒₒᵣ) k c ∧ d ∈ c ∧
    ∃ i, !fstIdxDef i d ∧ !pairDef i s r”
  let C (y) (d s r : P.Model y) : Prop := IsDerivationSetᵢ ℒₒᵣ (P.toModel y k) (P.toModel y c) ∧
    d ∈ P.toModel y c ∧ fstIdx d = ⟪s, r⟫
  have hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ := by simp [φ]
  have hφC (y e r s d) : (P.Model y) ⊧/![e, r, s, d, P.toModel y c, P.toModel y k] φ ↔
      C y d s r := by simp [φ, C, IsDerivationSetᵢ.defined.df]
  let ψ : Semisentenceᵢ L 3 := ∀¹ ∀¹ ∀¹ (liftᵢ L φ 🡒 sequentTruthᵢ Ξ ⇜ ![#0, #2, #1])
  have hck (y) (hy : x ≼ y) : ∀ i, ![c, k] i ∈ K.Domain y :=
    Fin.forall_fin_two.mpr ⟨K.domain_monotone hy hc, K.domain_monotone hy hk⟩
  have hψ (y) (hy : x ≼ y) (d) (hd : d ∈ K.Domain y) : y ⊩[d :> ![c, k]|Empty.elim] ψ ↔
      ∀ z, y ≼ z → ∀ s ∈ K.Domain z, ∀ r ∈ K.Domain z, ∀ e ∈ K.Domain z,
        C z (P.toModel z d) (P.toModel z s) (P.toModel z r) → ForcesSet Ξ P z e s →
          z ⊩[![e, r]|Empty.elim] Ξ :=
    forces_all_iff (Fin.cases hd (hck y hy)) fun y _ s h ↦ forces_all_iff h fun y _ r h ↦
      forces_all_iff h fun y _ e h ↦ forces_lift_imp_iff P h hφ
        (by intro z; simpa [Matrix.comp_vecCons''] using hφC z _ _ _ _) fun y hy ↦
          forces_sequentTruthᵢ_iff P fun i ↦ K.domain_monotone hy (h i)
  apply (hψ x (K.rel_refl x) d hd).mp _ x (K.rel_refl x) s hs r hr e he ⟨hC, hdc, hsr⟩ H
  apply P.order_induction hInd (hck x (K.rel_refl x)) _ d hd
  clear! d s r e
  intro y₀ hxy₀ d hd ih
  apply (hψ y₀ hxy₀ d hd).mpr
  intro y hy s hs r hr e he ⟨hC, hdc, hsr⟩ H
  have hxy := K.rel_trans hxy₀ hy
  replace hd := K.domain_monotone hy hd
  have hform (d) (hd : d ∈ P.toModel y c) := Fixpoint.Construction.StrongFinite.strong_finite
    (c := Derivationᵢ.construction ℒₒᵣ) (v := ![]) (hC d hd).1
  obtain ⟨s₀, r₀, p₀, q₀, d₁, d₂, e₀, hsf, hrf, hstep⟩ := hform _ hdc
  obtain ⟨rfl, rfl⟩ : s₀ = P.toModel y s ∧ r₀ = P.toModel y r := by simpa [e₀] using hsr
  -- The data of the last rule belong to the domain.
  obtain ⟨p, hp, q, hq, c₁, t₁, t₂, e₁⟩ : ∃ p ∈ K.Domain y, ∃ q ∈ K.Domain y, ∃ c₁ t₁ t₂,
      P.toModel y d = derivationNodeᵢ c₁ (P.toModel y p) (P.toModel y q) t₁ t₂ := by
    simpa using P.exists_models₂ (v := ![d])
      (φ := “p q d. ∃ c₁ t₁ t₂, !derivationNodeᵢGraph d c₁ p q t₁ t₂”) (by simp) (by simpa using hd)
      (by simpa using ⟨_, _, _, _, _, e₀⟩)
  obtain ⟨g₁, hg₁, g₂, hg₂, c₂, t₃, t₄, e₂⟩ : ∃ g₁ ∈ K.Domain y, ∃ g₂ ∈ K.Domain y, ∃ c₂ t₃ t₄,
      P.toModel y d = derivationNodeᵢ c₂ t₃ t₄ (P.toModel y g₁) (P.toModel y g₂) := by
    simpa using P.exists_models₂ (v := ![d])
      (φ := “g₁ g₂ d. ∃ c₂ t₃ t₄, !derivationNodeᵢGraph d c₂ t₃ t₄ g₁ g₂”) (by simp)
      (by simpa using hd) (by simpa using ⟨_, _, _, _, _, e₀⟩)
  obtain ⟨-, rfl, rfl, -⟩ : _ ∧ p₀ = P.toModel y p ∧ q₀ = P.toModel y q ∧ _ := by
    simpa [derivationNodeᵢ] using e₀.symm.trans e₁
  obtain ⟨-, -, -, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ d₁ = P.toModel y g₁ ∧ d₂ = P.toModel y g₂ := by
    simpa [derivationNodeᵢ] using e₀.symm.trans e₂
  have hsk := (hC _ hdc).2
  simp only [hsr, pi₁_pair, pi₂_pair] at hsk
  have premise (g) (hg : g ∈ K.Domain y) (s₁ r₁ : P.Model y) :
      fstIdx (P.toModel y g) = ⟪s₁, r₁⟫ ∧ P.toModel y g ∈ P.toModel y c ∧
        P.toModel y g < P.toModel y d → IsTrueSequent P Ξ y k s₁ r₁ := by
    rintro ⟨hg₁, hgc, hlt⟩
    constructor
    · intro p hp
      obtain ⟨s₂, r₂, _, _, _, _, e₃, hs₂, -⟩ := hform _ hgc
      obtain ⟨rfl, rfl⟩ : s₂ = s₁ ∧ r₂ = r₁ := by simpa [e₃] using hg₁
      have := (hC _ hgc).2.1 p
      simp only [hg₁, pi₁_pair] at this
      exact ⟨(hs₂ p hp).isUFormulaᵢ, this hp⟩
    · rintro s' hs' r' hr' rfl rfl z hz e he H
      have hyz := K.rel_trans hy hz
      have hlt' : P.toModel z g < P.toModel z d := by
        simpa using P.models_mono (v := ![g, d]) (φ := “p q. p < q”) hz (by simp)
          (Fin.forall_fin_two.mpr ⟨hg, hd⟩) (by simpa using hlt)
      have hCz : C z (P.toModel z g) (P.toModel z s') (P.toModel z r') := by
        have := P.models_mono (v := ![r', r', s', g, c, k]) hz hφ
          (by simpa [Fin.forall_fin_succ, hr', hs', hg] using hck y hxy) <| by
            simpa [Matrix.comp_vecCons''] using (hφC y _ _ _ _).mpr ⟨hC, hgc, hg₁⟩
        exact (hφC z (P.toModel z r') _ _ _).mp <| by simpa [Matrix.comp_vecCons''] using this
      exact (hψ z (K.rel_trans hxy₀ hyz) g (K.domain_monotone hz hg)).mp
        (ih z hyz g (K.domain_monotone hz hg) hlt') z (K.rel_refl z) s' (K.domain_monotone hz hs')
        r' (K.domain_monotone hz hr') e he hCz H
  apply (h.mono hk hxy).forces_of_stepᵢ hEq hInd (K.domain_monotone hxy hk) hs hr hp hq he H hsf
    (fun p hp ↦ ⟨(hsf p hp).isUFormulaᵢ, hsk.1 p hp⟩) hrf ⟨hrf.isUFormulaᵢ, hsk.2⟩
  apply hstep.mono
  · intro s r h
    exact premise g₁ hg₁ s r <| by simpa [e₀] using h
  · intro s r h
    exact premise g₂ hg₂ s r <| by simpa [e₀] using h

/-- Derivations of bounded depth from the axioms of `𝗛𝗔` preserve truth. -/
theorem IsTruthAt.forces_of_depthDerivableᵢ
    (hPA : K.lMap (Language.ORing.embedding L) ⊧* 𝗶𝗣𝗔⁻) (hs : s ∈ K.Domain x)
    (hr : r ∈ K.Domain x) (he : e ∈ K.Domain x)
    (hsr : DepthDerivableᵢ (P.toModel x k) (P.toModel x s) (P.toModel x r))
    (H : ForcesSet Ξ P x e s) : x ⊩[![e, r]|Empty.elim] Ξ := by
  have hx := K.rel_refl x
  obtain ⟨a, ha, ha', hsar⟩ : ∃ a ∈ K.Domain x,
      (∀ p ∈ P.toModel x a, IsSentenceᵢ ℒₒᵣ p ∧ IsAxiom p) ∧
        BoundedDerivableᵢ ℒₒᵣ (P.toModel x k) (P.toModel x s ∪ P.toModel x a) (P.toModel x r) := by
    simpa [BoundedDerivableᵢ.defined.df, IsAxiom.defined.df] using
      P.exists_models (v := ![k, s, r]) (φ := “a k s r. (∀ p ∈' a, !(isSentenceᵢ ℒₒᵣ).sigma p ∧
        !isAxiom p) ∧ ∃ t, !unionDef t s a ∧ !(boundedDerivableᵢ ℒₒᵣ) k t r”) (by simp)
        (by simp [Fin.forall_fin_succ, hk, hs, hr])
        (by simpa [BoundedDerivableᵢ.defined.df, IsAxiom.defined.df] using! hsr)
  obtain ⟨t, ht, hsa⟩ := P.exists_forall_toModel_eq₂ (φ := unionDef.val) (f := fun _ ↦ (· ∪ ·))
    (by simp) (by simp) hs ha
  have hak := hsar.depthᵢ_antecedent_le
  rw [← hsa x hx] at hsar
  obtain ⟨c, hc, d, hd, hC, hdc, htr⟩ : ∃ c ∈ K.Domain x, ∃ d ∈ K.Domain x,
      IsDerivationSetᵢ ℒₒᵣ (P.toModel x k) (P.toModel x c) ∧ P.toModel x d ∈ P.toModel x c ∧
        fstIdx (P.toModel x d) = ⟪P.toModel x t, P.toModel x r⟫ := by
    obtain ⟨c, hC, d, hdc, htr⟩ := hsar
    simpa [IsDerivationSetᵢ.defined.df] using
      P.exists_models₂ (v := ![k, t, r]) (φ := “c d k t r. !(isDerivationSetᵢ ℒₒᵣ) k c ∧ d ∈ c ∧
        ∃ i, !fstIdxDef i d ∧ !pairDef i t r”) (by simp)
        (by simp [Fin.forall_fin_succ, hk, ht, hr])
        (by simpa [IsDerivationSetᵢ.defined.df] using ⟨c, hC, d, hdc, htr⟩)
  apply h.forces_of_isDerivationSetᵢ hEq hInd hk hc hC hd hdc ht hr htr he
  intro y hy p hp hpt
  rw [hsa y hy, mem_cup_iff] at hpt
  rcases hpt with hps | hpa
  · exact H y hy p hp hps
  · have ha' : ∀ p ∈ P.toModel y a, IsSentenceᵢ ℒₒᵣ p ∧ IsAxiom p ∧
        depthᵢ ℒₒᵣ p ≤ P.toModel y k := by
      simpa [IsAxiom.defined.df] using P.models_mono (v := ![a, k]) (φ := “a k. ∀ p ∈' a,
        !(isSentenceᵢ ℒₒᵣ).sigma p ∧ !isAxiom p ∧ ∃ d, !(depthᵢGraph ℒₒᵣ) d p ∧ d ≤ k”) hy
        (by simp) (Fin.forall_fin_two.mpr ⟨ha, hk⟩) (by
          simpa [IsAxiom.defined.df] using fun p hp ↦
            ⟨(ha' p hp).1, (ha' p hp).2, hak p (by simp [hp])⟩)
    obtain ⟨h₁, h₂, h₃⟩ := ha' _ hpa
    exact (h.mono hk hy).forces_of_isAxiom hInd (K.domain_monotone hy hk) hPA hp
      (K.domain_monotone hy he) h₁ h₂ h₃

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
