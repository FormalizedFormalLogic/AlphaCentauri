module

public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Provability.IteratedConsistency
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform.Induction
public import AlphaCentauri.FirstOrder.Incompleteness.Reflection.Uniform.Internal
@[expose] public section
/-!
# Iterated uniform reflection

The tower of iterated uniform `𝚷ᴬ_[n]` reflection, `T.iterUniformReflection n 0 = T` and
`T.iterUniformReflection n (m + 1) = U ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] U`
for `U = T.iterUniformReflection n m`, is `𝚺ᴬ₁` at every stage; for `n = 1` it is the tower of
iterated consistency.

- [Bek99, §5]
-/

open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.Entailment Bootstrapping

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

section

/-- The pair of the `m`-th stage of iterated uniform `𝚷ᴬ_[n]` reflection over `T` and its
`𝚺ᴬ₁` presentation. -/
noncomputable def _root_.FFL.FirstOrder.Theory.iterUniformReflectionSigma (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] (n : ℕ) :
    ℕ → Σ' U : ArithmeticTheory, U.Presentation 𝚺 1
  | 0 => ⟨T, ‹_›⟩
  | m + 1 =>
    match T.iterUniformReflectionSigma n m with
    | ⟨U, hU⟩ => letI := hU; ⟨U ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] U, inferInstance⟩

/-- The `m`-th stage `T.iterUniformReflection n m` of iterated uniform `𝚷ᴬ_[n]` reflection over `T`:
`T.iterUniformReflection n 0 = T` and
`T.iterUniformReflection n (m + 1) = U ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] U`
for `U = T.iterUniformReflection n m`.
- [Bek99, §5] -/
noncomputable def _root_.FFL.FirstOrder.Theory.iterUniformReflection (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] (n m : ℕ) : ArithmeticTheory :=
  (T.iterUniformReflectionSigma n m).1

variable (T) (n : ℕ)

noncomputable instance (m : ℕ) : (T.iterUniformReflection n m).Presentation 𝚺 1 :=
  (T.iterUniformReflectionSigma n m).2

@[simp] lemma iterUniformReflection_zero : T.iterUniformReflection n 0 = T := rfl

lemma iterUniformReflection_succ (m : ℕ) :
    T.iterUniformReflection n (m + 1) =
      T.iterUniformReflection n m ∪
        𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 n] (T.iterUniformReflection n m) := rfl

lemma weakerThan_iterUniformReflection (m : ℕ) : T ⪯ T.iterUniformReflection n m := by
  induction m with
  | zero => exact WeakerThan.ofSubset le_rfl
  | succ m ih => exact ih.trans (WeakerThan.ofSubset Set.subset_union_left)

end

variable [𝗜𝚺₁ ⪯ T]

lemma provable_iterUniformReflection_one_iff_provable_iterCon (m : ℕ) {V : Type}
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    Provable (T.iterUniformReflection 1 m) x ↔ Provable (T.iterCon m) x := by
  induction m generalizing V x with
  | zero => rfl
  | succ m ih =>
    set U := T.iterUniformReflection 1 m
    have : 𝗜𝚺₁ ⪯ U := WeakerThan.trans ‹_› (weakerThan_iterUniformReflection T 1 m)
    have hcon : 𝗜𝚺₁ ⊢ U.consistent.val 🡘 (T.iterCon m).consistent.val := by
      apply Arithmetic.complete.{0}
      intro W _ hW
      have : W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := hW
      simpa [models_iff, Theory.Consistent] using (ih (⌜(⊥ : ArithmeticSentence)⌝ : W)).not
    have hUT : T.iterUniformReflection 1 (m + 1) ⊢ (T.iterCon m).consistent.val := by
      have h : U ∪ U.Con ⊢ U.consistent.val := by_axm <| Set.mem_union_right _ rfl
      have h' : U ∪ 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U ⊢ U.consistent.val :=
        (uniformReflectionOn_Pi_one_equiv_con (T := U)).symm.le.pbl h
      exact K_left ((weakerThan_iterUniformReflection T 1 (m + 1)).pbl (‹𝗜𝚺₁ ⪯ T›.pbl hcon)) ⨀ h'
    have hTU : T.iterCon (m + 1) ⊢ U.consistent.val := by
      have h : T.iterCon (m + 1) ⊢ (T.iterCon m).consistent.val :=
        by_axm <| Set.mem_union_right _ rfl
      exact K_right ((weakerThan_iterCon (m + 1)).pbl (‹𝗜𝚺₁ ⪯ T›.pbl hcon)) ⨀ h
    have hUU :
        Theory.axiomClass (V := V) U ⊆ Theory.axiomClass (T.iterUniformReflection 1 (m + 1)) :=
      fun q hq ↦ (Theory.mem_axiomClass_union (T := U)
        (U := 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U)).mpr <| .inl hq
    have hTT : Theory.axiomClass (V := V) (T.iterCon m) ⊆ Theory.axiomClass (T.iterCon (m + 1)) :=
      fun q hq ↦
        (Theory.mem_axiomClass_union (T := T.iterCon m) (U := (T.iterCon m).Con)).mpr <| .inl hq
    constructor
    · intro hx
      apply Derivable.of_forall_provable _ hx
      intro p hp hpf
      rcases (Theory.mem_axiomClass_union
        (T := U) (U := 𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 1] U)).mp hp with hp | hp
      · exact Derivable.of_ss hTT <|
          (ih p).mp <| Derivable.by_axm (by simp [hpf.isSemiformula]) p (by simp) hpf hp
      · have h := (Derivation.provable_union_singleton_iff _).mp
          (provable_union_con_of_mem_uniformReflectionOn_Pi1 hp)
        exact provable_of_provable_imp_of_provable
          (Derivable.of_ss hTT ((ih _).mp h))
          (internalize_provability hTU)
    · intro hx
      apply Derivable.of_forall_provable _ hx
      intro p hp hpf
      rcases (Theory.mem_axiomClass_union (T := T.iterCon m) (U := (T.iterCon m).Con)).mp hp
        with hp | hp
      · exact Derivable.of_ss hUU <|
          (ih p).mpr <| Derivable.by_axm (by simp [hpf.isSemiformula]) p (by simp) hpf hp
      · rw [(mem_axiomClass_singleton_iff _ p).mp hp]
        exact internalize_provability hUT

/-- Iterated uniform `𝚷ᴬ₁` reflection is iterated consistency. -/
theorem iterUniformReflection_one_equiv_iterCon (m : ℕ) :
    T.iterUniformReflection 1 m ≊ T.iterCon m := by
  apply Equiv.iff.mpr
  intro σ
  simpa using provable_iterUniformReflection_one_iff_provable_iterCon m (⌜σ⌝ : ℕ)

end FFL.FirstOrder.Arithmetic
