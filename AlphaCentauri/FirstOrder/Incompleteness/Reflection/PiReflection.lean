module

public import Foundation.FirstOrder.Incompleteness.Reflection.SigmaReflection
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform

/-!
# Local reflection on prenex `𝚷` sentences and the hierarchies of local reflection
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable (T : ArithmeticTheory) [T.Δ₁] (n : ℕ)

private noncomputable def piReflectionPremise : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. !(isSemiformula ℒₒᵣ).sigma 0 x ∧ !(shiftGraph ℒₒᵣ) x x ∧
    !(isPrenexHierarchy 𝚷 (n + 1)).sigma x ∧ !(provable T) x”

private noncomputable def piReflectionPremiseMatrix : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  (ISigma1.exists_matrix_provable (φ := (piReflectionPremise T n).val) (by simp)).choose

private noncomputable def piReflectionFormula : ArithmeticSemisentence 1 :=
  (piReflectionPremise T n).val 🡒 (partialTrue 𝚷 (n + 1)).val

private noncomputable def piReflectionBody : 𝚷ᴬ_[n + 1].Semisentence 1 := .mkPi
  “x. ∀ u, ¬!(piReflectionPremiseMatrix T n).val u x ∨ !(partialTrue 𝚷 (n + 1)).val x”
  (by simp [(partialTrue 𝚷 (n + 1)).pi_prop])

-- The vacuous disjunct `x ≠ x` makes the free variable occur in every numeral instance.
private noncomputable def piReflectionFormulaPrenex : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 1 :=
  ⟨⟨“!!(#⟨n + 1, by omega⟩) ≠ !!(#⟨n + 1, by omega⟩)” ⋎
      (piReflectionBody T n).pi_prop.prenex.matrix.val,
    by simp [(piReflectionBody T n).pi_prop.prenex.matrix.bounded, Semiformula.Operator.eq_def]⟩⟩

private noncomputable def piReflectionTheory : ArithmeticTheory :=
  Set.range fun m : ℕ ↦ ((piReflectionFormulaPrenex T n).val/[↑m] : ArithmeticSentence)

variable {T n}

private lemma eval_prenex_congr {V : Type*} [ORingStructure V] :
    ∀ {Γ : Polarity} {s k : ℕ} {φ ψ : ℬ[<, ℒₒᵣ].Prenex Γ s Empty k},
      (∀ e : Fin (k + s) → V, V ⊧/e φ.matrix.val ↔ V ⊧/e ψ.matrix.val) →
        ∀ e : Fin k → V, V ⊧/e φ.val ↔ V ⊧/e ψ.val
  | _, 0, _, _, _, h, e => h e
  | 𝚺, s + 1, _, φ, ψ, h, e => by
    rw [φ.models_sigmaInv, ψ.models_sigmaInv]
    exact exists_congr fun x ↦
      eval_prenex_congr (fun e ↦ by simp [Bounding.Prenex.sigmaInv, h]) (x :> e)
  | 𝚷, s + 1, _, φ, ψ, h, e => by
    rw [φ.models_piInv, ψ.models_piInv]
    exact forall_congr' fun x ↦
      eval_prenex_congr (fun e ↦ by simp [Bounding.Prenex.piInv, h]) (x :> e)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private lemma eval_piReflectionFormula (x : V) :
    V ⊧/![x] (piReflectionFormula T n) ↔
      (IsSemiformula ℒₒᵣ (0 : V) x ∧ shift ℒₒᵣ x = x ∧
        IsPrenexHierarchy 𝚷 (n + 1) x ∧ Provable T x → PartialTrue 𝚷 (n + 1) x) := by
  simp [piReflectionFormula, piReflectionPremise, eq_comm,
    (PartialTrue.pi_defined (V := V) (n + 1)).df]

private lemma provable_piReflectionFormula_of_not_code {m : ℕ}
    (h : ∀ φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0, m ≠ ⌜φ.val⌝) :
    𝗜𝚺₁ ⊢ (piReflectionFormula T n)/[↑m] :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have hV : V ⊧/![(m : V)] (piReflectionFormula T n) := by
      rw [eval_piReflectionFormula]
      rintro ⟨hsemi, hshift, hpre, -⟩
      obtain ⟨F, hF⟩ := IsSemiformula.sound <| isSemiformula_natCast_iff.mpr hsemi
      have hshiftN : shift ℒₒᵣ m = m := by
        have h := DefinedFunction.shigmaOne_absolute_func V
          shift.defined (shift.defined (L := ℒₒᵣ) (V := V)) ![m]
        simp only [Matrix.cons_val_zero, Function.comp_apply] at h
        exact_mod_cast h.trans hshift
      have hF' : Rewriting.shift F = F := by
        apply (Semiformula.quote_inj_iff (V := ℕ)).mp
        rw [Semiformula.quote_shift, hF, hshiftN]
      obtain ⟨σ, rfl⟩ : ∃ σ : ArithmeticSentence, ⌜σ⌝ = m :=
        ⟨F.toEmpty (Semiformula.freeVariables_eq_empty_of_shift_eq hF'),
          by simp [Sentence.quote_def, hF]⟩
      rw [Sentence.coe_quote_eq_quote] at hpre
      obtain ⟨φ, rfl⟩ := (isPrenexHierarchy_quote_iff σ).mp hpre
      exact absurd rfl (h φ)
    simpa [models_iff, numeral_eq_natCast] using hV

private lemma provable_piReflectionFormula_iff (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0) :
    𝗜𝚺₁ ⊢ (piReflectionFormula T n)/[↑(⌜φ.val⌝ : ℕ)] 🡘
      (T.standardProvability φ.val 🡒 φ.val) :=
  complete 𝗜𝚺₁ _ fun (V : Type) _ _ ↦ by
    have h : V ⊧/![(⌜φ.val⌝ : V)] (piReflectionFormula T n) ↔
        (Provable T (⌜φ.val⌝ : V) → V↓[ℒₒᵣ] ⊧ φ.val) := by
      rw [eval_piReflectionFormula, ← partialTrue_quote_iff φ]
      simp [isPrenexHierarchy_quote_iff, -Bounding.Prenex.val_piInv]
    simpa [models_iff, Arithmetic.standardProvability_def, numeral_eq_natCast,
      -Bounding.Prenex.val_piInv] using h

private lemma le_quote_piReflectionFormulaPrenex (m : ℕ) :
    m ≤ (⌜((piReflectionFormulaPrenex T n).val/[↑m] : ArithmeticSentence)⌝ : ℕ) := by
  have hb : ∀ k (h : k < 1 + k),
      (Rew.subst ![(↑m : ArithmeticSemiterm Empty 0)]).qpow k #⟨k, h⟩ =
        (↑m : ArithmeticSemiterm Empty (0 + k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      exact fun _ ↦ (Rew.q_bvar_succ
        ((Rew.subst ![(↑m : ArithmeticSemiterm Empty 0)]).qpow k) ⟨k, by omega⟩).trans <|
          (congrArg Rew.bShift (ih (by omega))).trans (by simp)
  set R : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0 :=
    (piReflectionFormulaPrenex T n).rew (Rew.subst ![↑m]) with hR
  have e : ((piReflectionFormulaPrenex T n).val/[↑m] : ArithmeticSentence) = R.val :=
    (Bounding.Prenex.val_rew _ _).symm
  have h₁ : m < (⌜R.matrix.val⌝ : ℕ) := by
    simp only [hR, piReflectionFormulaPrenex, Bounding.Prenex.rew, Bounding.Semiformula.val_rew,
      LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg, Sentence.quote_or]
    apply lt_trans' (lt_or_left _ _)
    simp only [Semiformula.Operator.eq_def, Semiformula.rew_rel_eq_comp, Matrix.comp₂, hb,
      Semiformula.neg_rel, Sentence.quote_notEquals]
    apply lt_of_le_of_lt ?_ (Arithmetic.lt_qqNEQ_left (V := ℕ) _ _)
    simp only [Semiterm.empty_quote_eq, Semiterm.empty_typed_quote_numeral_eq_numeral,
      natCast_nat, Bootstrapping.Arithmetic.val_numeral]
    exact (Arithmetic.le_numeral_self (V := ℕ) m).elim (·.le) (·.le)
  rw [e, Bounding.Prenex.val, quote_toPrenex]
  rcases le_qqToPrenex (V := ℕ) (Γ := 𝚷) (s := n + 1) (θ := ⌜R.matrix.val⌝) with e | e
  · exact e ▸ h₁.le
  · exact (h₁.trans e).le

variable [𝗜𝚺₁ ⪯ T] [𝗕𝚺(n + 1) ⪯ T]

private lemma provable_piReflectionFormulaPrenex_iff (m : ℕ) :
    T ⊢ (piReflectionFormulaPrenex T n).val/[↑m] 🡘 (piReflectionFormula T n)/[↑m] :=
  complete.{0} T _ fun V _ _ ↦ by
    have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T)
    have : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 (n + 1) := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* T)
    have h (x : V) : V ⊧/![x] (piReflectionFormulaPrenex T n).val ↔
        V ⊧/![x] (piReflectionFormula T n) := by
      set Q := (piReflectionBody T n).pi_prop.prenex
      calc
        _ ↔ V ⊧/![x] Q.val :=
          eval_prenex_congr (fun e ↦ by simp [piReflectionFormulaPrenex, Q]) _
        _ ↔ V ⊧/![x] (piReflectionBody T n).val := by
          symm
          have h := models_of_provable (M := V) inferInstance
            ((piReflectionBody T n).pi_prop.provable_prenex (𝗕𝚺 (n + 1)))
          simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
            LogicalConnective.Prop.iff_eq] at h
          apply h
        _ ↔ _ := by
          have h := models_of_provable (M := V) inferInstance
            (ISigma1.exists_matrix_provable
              (φ := (piReflectionPremise T n).val) (by simp)).choose_spec
          simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_iff,
            Semiformula.eval_ex, LogicalConnective.Prop.iff_eq] at h
          simp [piReflectionBody, piReflectionFormula, piReflectionPremiseMatrix, h,
            imp_iff_not_or, forall_or_right]
    simpa [models_iff, numeral_eq_natCast, -Bounding.Prenex.val_piInv] using h (m : V)

lemma exists_prenex_axiomatization_localReflectionOn_Pi :
    ∃ (U : ArithmeticTheory) (_ : U.Δ₁), (∀ σ ∈ U, ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1) σ) ∧
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T ≊ T ∪ U := by
  use piReflectionTheory T n, Theory.Δ₁.numeralInstances _ le_quote_piReflectionFormulaPrenex
  and_intros
  · rintro _ ⟨m, rfl⟩
    use (piReflectionFormulaPrenex T n).rew (Rew.subst ![↑m])
    exact (Bounding.Prenex.val_rew _ _).symm
  · set U := piReflectionTheory T n
    set R := 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T
    have : 𝗜𝚺₁ ⪯ T ∪ U := (inferInstance : 𝗜𝚺₁ ⪯ T).trans <|
      WeakerThan.ofSubset Set.subset_union_left
    have hR : 𝗜𝚺₁ ⪯ T ∪ R := (inferInstance : 𝗜𝚺₁ ⪯ T).trans <|
      WeakerThan.ofSubset Set.subset_union_left
    apply Equiv.antisymm
    constructor
    · apply WeakerThan.ofAxm!
      rintro φ (hφ | ⟨_, ⟨φ, rfl⟩, rfl⟩)
      · exact by_axm <| Set.mem_union_left _ hφ
      · have h : T ∪ U ⊢ (piReflectionFormulaPrenex T n).val/[↑(⌜φ.val⌝ : ℕ)] :=
          by_axm <| Set.mem_union_right _ ⟨⌜φ.val⌝, rfl⟩
        cl_prover [h, provable_piReflectionFormulaPrenex_iff (T := T) (n := n) ⌜φ.val⌝,
          provable_piReflectionFormula_iff (T := T) φ]
    · apply WeakerThan.ofAxm!
      rintro φ (hφ | ⟨m, rfl⟩)
      · exact by_axm <| Set.mem_union_left _ hφ
      · have h : T ∪ R ⊢ (piReflectionFormula T n)/[↑m] := by
          by_cases hm : ∃ φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 0, m = ⌜φ.val⌝
          · obtain ⟨φ, rfl⟩ := hm
            have h : T ∪ R ⊢ T.standardProvability φ.val 🡒 φ.val :=
              by_axm <| Set.mem_union_right _ ⟨φ.val, ⟨φ, rfl⟩, rfl⟩
            cl_prover [h, provable_piReflectionFormula_iff (T := T) φ]
          · exact hR.pbl <| provable_piReflectionFormula_of_not_code fun φ e ↦ hm ⟨φ, e⟩
        cl_prover [h, provable_piReflectionFormulaPrenex_iff (T := T) (n := n) m]

section hierarchy

variable {T : ArithmeticTheory} [T.Δ₁] [𝗜𝚺₁ ⪯ T] {Γ : Polarity} {s s' : ℕ}

theorem union_localReflectionOn_weakerThan_of_le (h : s ≤ s') :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s] T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s'] T := by
  apply WeakerThan.ofAxm!
  rintro φ (hφ | hφ)
  · exact by_axm <| Set.mem_union_left _ hφ
  · exact provable_localReflectionOn_prenexHierarchy_of_le
      (WeakerThan.ofSubset Set.subset_union_left) h
      (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ

private lemma provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma {k : ℕ}
    [𝗕𝚺k ⪯ T] {S : ArithmeticTheory} (hTS : T ⪯ S)
    (h : S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ k] T) :
    S ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy Γ k] T := by
  apply provable_localReflectionOn_of_provable_iff hTS h
  intro σ hσ
  obtain ⟨σ', hσ', e⟩ := exists_prenexHierarchy_of_hierarchy T hσ
  use σ', hσ'
  simpa using e

private lemma union_localReflectionOn_Pi1_weakerThan_zero :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 0] T := by
  have h₁ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T ⪯
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1] T :=
    WeakerThan.ofSubset <| Set.union_subset_union_right T <|
      T.standardProvability.localReflectionOn_mono fun _ hσ ↦ hσ.hierarchy
  have h₂ : T ∪ T.Con ⪯ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy Γ 0] T := by
    apply WeakerThan.ofAxm!
    rintro φ (hφ | rfl)
    · exact by_axm <| Set.mem_union_left _ hφ
    · exact T.standardProvability.con_of_localReflection <|
        Bounding.PrenexHierarchy.zero_iff.mpr (by simp)
  exact (h₁.trans localReflection_Pi1_equiv_con.le).trans h₂

theorem union_localReflectionOn_Pi0_equiv_Pi1 :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 0] T ≊ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
  apply Equiv.antisymm
  constructor
  · exact union_localReflectionOn_weakerThan_of_le zero_le_one
  · exact union_localReflectionOn_Pi1_weakerThan_zero

private lemma not_provable_localReflectionOn_Sigma_of_Pi {n : ℕ} [𝗕𝚺(n + 1) ⪯ T]
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T)) :
    ¬T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 (n + 1)] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (n + 1)] T := by
  intro hR
  obtain ⟨U, _, hU, e⟩ := exists_prenex_axiomatization_localReflectionOn_Pi (T := T) (n := n)
  exact not_provable_localReflectionOn_union hU e hC <|
    provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
      (WeakerThan.ofSubset Set.subset_union_left) hR

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Pi_strictlyWeakerThan_of_lt [𝗕𝚺s ⪯ T] (h : s < s')
    (hs' : 2 ≤ s') (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s'] T := by
  constructor
  · exact union_localReflectionOn_weakerThan_of_le h.le
  intro h'
  have hR {k : ℕ} (hk : k < s') :
      T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 s'] T ⊢* 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 k] T :=
    provable_localReflectionOn_prenexHierarchy_of_lt (WeakerThan.ofSubset Set.subset_union_left) hk
      fun hσ ↦ by_axm <| Set.mem_union_right _ hσ
  rcases s with _ | n
  · have : 𝗕𝚺(0 + 1) ⪯ T := BSigma_weakerThan_ISigma.trans inferInstance
    apply not_provable_localReflectionOn_Sigma_of_Pi (n := 0)
      (hC.of_le union_localReflectionOn_Pi0_equiv_Pi1.symm.le)
    exact fun hσ ↦ (h'.trans union_localReflectionOn_Pi0_equiv_Pi1.le).pbl (hR hs' hσ)
  · exact not_provable_localReflectionOn_Sigma_of_Pi hC fun hσ ↦ h'.pbl (hR h hσ)

/-- - [Bek05, Proposition 2.25] -/
theorem union_localReflectionOn_Sigma_strictlyWeakerThan_of_lt [𝗕𝚺(s + 1) ⪯ T] (h : s < s')
    (hC : Consistent (T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T)) :
    T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T ⪱ T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s'] T := by
  constructor
  · exact union_localReflectionOn_weakerThan_of_le h.le
  intro h'
  have hR : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 s] T ⊢*
      𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (s + 1)] T := fun hσ ↦
    h'.pbl <| provable_localReflectionOn_prenexHierarchy_of_le
      (WeakerThan.ofSubset Set.subset_union_left) h
      (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hσ
  rcases s with _ | n
  · have h₀ : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 0] T ⪯
        T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] T := by
      apply WeakerThan.ofAxm!
      rintro φ (hφ | hφ)
      · exact by_axm <| Set.mem_union_left _ hφ
      · exact provable_localReflectionOn_prenexHierarchy_of_lt
          (WeakerThan.ofSubset Set.subset_union_left) zero_lt_one
          (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ
    apply not_provable_localReflectionOn_Sigma_of_Pi (n := 0)
      (hC.of_le union_localReflectionOn_Pi1_weakerThan_zero)
    exact fun hσ ↦ h₀.pbl (hR hσ)
  · have : 𝗕𝚺(n + 1) ⪯ T :=
      (CollectionOnPrenexHierarchy_weakerThan_of_le (Nat.le_succ _)).trans inferInstance
    have e : T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 (n + 1)] T ≊
        T ∪ 𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1)] T := by
      apply Equiv.antisymm
      constructor
      · exact WeakerThan.ofSubset <| Set.union_subset_union_right T <|
          T.standardProvability.localReflectionOn_mono fun _ hσ ↦ hσ.hierarchy
      · apply WeakerThan.ofAxm!
        rintro φ (hφ | hφ)
        · exact by_axm <| Set.mem_union_left _ hφ
        · exact provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
            (WeakerThan.ofSubset Set.subset_union_left)
            (fun hσ ↦ by_axm <| Set.mem_union_right _ hσ) hφ
    obtain ⟨U, _, hU, e'⟩ :=
      exists_prenex_axiomatization_localReflectionOn_Sigma (T := T) (n := n + 1)
    exact not_provable_localReflectionOn_union hU (e.trans e') hC <|
      provable_localReflectionOn_hierarchy_of_prenexHierarchy_of_BSigma
        (WeakerThan.ofSubset Set.subset_union_left) hR

end hierarchy

end FFL.FirstOrder.Arithmetic
