module

public import AlphaCentauri.Propositional.Entailment.Preservativity
public import AlphaCentauri.Propositional.Kripke.PrimeFactors
public import AlphaCentauri.Propositional.Projective

/-!
# Formulas without projective resolutions

For variables `p`, `q` and a parameter `a`, the formula `#a 🡒 #p ⋎ #q` has no projective resolution
relative to the `NNIL` formulas in the parameters, and whether `(#a 🡒 #p) ⋎ (#a 🡒 #q)` is admissible
from it relative to these formulas depends on the number of parameters.
-/

@[expose] public section

namespace FFL.Propositional.Formula

open Entailment Kripke Kripke.Model Kripke.Model.World

variable {ν π : Type*} {p q : ν} {a b c : π} {B D : Formula (ν ⊕ π)} {X : Set (Formula π)}

/-- A root `0` below `1` and `2`. The variable `p` holds at `1`, `q` at `2`, and the parameters in
`V i` at `i`. -/
private abbrev forkModel (p q : ν) (V : Fin 3 → Set π) (hV : ∀ i, V 0 ⊆ V i) :
    Model (Fin 3) (ν ⊕ π) where
  Rel' i j := i = 0 ∨ i = j
  Val' i := Sum.elim (fun r ↦ i = 1 ∧ r = p ∨ i = 2 ∧ r = q) (· ∈ V i)
  rel_refl _ := .inr rfl
  rel_trans _ _ := by omega
  val_persistent := by
    rintro i j (x | x) (rfl | rfl) h
    · simp at h
    · exact h
    · exact hV j h
    · exact h

private lemma forces_forkModel_congr {V V' : Fin 3 → Set π} {hV : ∀ i, V 0 ⊆ V i}
    {hV' : ∀ i, V' 0 ⊆ V' i} {i : Fin 3} (hi : i ≠ 0)
    (h : ∀ d, .inr d ∈ D.atoms → (d ∈ V i ↔ d ∈ V' i)) :
    i ⊩[forkModel p q V hV] D ↔ i ⊩[forkModel p q V' hV'] D := by
  have h₁ (V : Fin 3 → Set π) (hV) :
      (⟨forkModel p q V hV, i⟩ : PointedModel _).Extends
        (Empty.elim : Empty → PointedModel.{0} _) :=
    ⟨Empty.rec, Empty.rec, Empty.rec, fun z Rz ↦ .inl <| .inr <| (Rz.resolve_left hi).symm⟩
  apply (h₁ V hV).models_congr (h₁ V' hV')
  rintro (x | d) hd
  · rfl
  · exact h d hd

private lemma forces_forkModel_ofParam_iff {V : Set π} {E : Formula π} (i : Fin 3) :
    i ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] E.ofParam ↔
      (0 : Fin 3) ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] E.ofParam := by
  induction E generalizing i with
  | atom | falsum => rfl
  | and E F ihE ihF => exact and_congr (ihE i) (ihF i)
  | or E F ihE ihF => exact or_congr (ihE i) (ihF i)
  | imp E F ihE ihF =>
    have h (i : Fin 3) : i ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] (E 🡒 F).ofParam ↔
        ((0 : Fin 3) ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] E.ofParam →
          (0 : Fin 3) ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] F.ofParam) := by
      constructor
      · intro h hE
        exact (ihF i).mp <| h i (.inr rfl) <| (ihE i).mpr hE
      · intro h j _ hE
        exact (ihF j).mpr <| h <| (ihE j).mp hE
    rw [h i, h 0]

/-- A formula below `#a 🡒 #p ⋎ #q` that is projective fails at `1` or `2` if the same parameters,
`a` among them, hold at all worlds. -/
private lemma not_forces_of_projectsTo {V : Set π} {s : Substitution (ν ⊕ π) (ν ⊕ π)}
    {E : Formula π} (hpq : p ≠ q) (ha : a ∈ V) (hD : D.ProjectsTo s E)
    (h : 𝐈𝐧𝐭 ⊢ D 🡒 #(.inr a) 🡒 #(.inl p) ⋎ #(.inl q)) :
    ¬∀ i : Fin 3, i ≠ 0 → i ⊩[forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)] D := by
  intro h₁
  let N := forkModel p q (fun _ ↦ V) (fun _ ↦ subset_rfl)
  have hs {A : Formula (ν ⊕ π)} (h : 𝐈𝐧𝐭 ⊢ A) (i : Fin 3) : i ⊩[N] A := Logic.Int.kripke_sound N h i
  have h₂ : (0 : Fin 3) ⊩[N] D⟦s⟧ := (hs hD.subst 0).2 0 (.inl rfl) <|
    (forces_forkModel_ofParam_iff 1).mp <|
      hs hD.provable_imp_ofParam 1 1 (.inr rfl) <| h₁ 1 (by simp)
  have h₃ (r : ν) (i : Fin 3) (hi : i ≠ 0) (h : (0 : Fin 3) ⊩[N] s (.inl r)) : N i (.inl r) :=
    (hs (hD.var r) i i (.inr rfl) (h₁ i hi)).2 i (.inr rfl) <| h.mono (.inl rfl)
  have h₄ := hs (Logic.Int.provable_subst (s := s) h) 0 0 (.inl rfl) h₂ 0 (.inl rfl) <| by
    simpa [N, hD.param, Val] using ha
  rcases h₄ with h₄ | h₄
  · simpa [N, Val, hpq] using h₃ p 2 (by simp) h₄
  · simpa [N, Val, hpq.symm] using h₃ q 1 (by simp) h₄

private lemma forces_forkModel_of_admissibleIn (hpq : p ≠ q) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : AdmissibleIn {C | C.IsNNIL} (#(.inr a) 🡒 #(.inl p) ⋎ #(.inl q)) B) :
    (0 : Fin 3) ⊩[forkModel p q ![∅, {a, b}, {a, c}] (by simp)] B := by
  classical
  let K := forkModel p q ![∅, {a, b}, {a, c}] (by simp)
  let θ : ν → Formula (ν ⊕ π) :=
    Function.update (Function.update (fun r ↦ #(.inl r)) p #(.inr b)) q #(.inr c)
  have hp : θ p = #(.inr b) := by simp [θ, hpq]
  have hq : θ q = #(.inr c) := by simp [θ]
  have h₁ := Logic.Int.kripke_sound K (h θ (#a 🡒 #b ⋎ #c) (by simp) (by simp [hp, hq]))
    (0 : Fin 3) (0 : Fin 3) (.inl rfl) <| by
      simp [K, Fin.forall_fin_succ, Model.Rel, Model.Val]
  rw [← subst_id (φ := B)]
  apply (forces_subst_congr _).mp h₁
  rintro (r | d)
  · by_cases hrp : r = p
    · subst hrp
      constructor <;> simp [hp, K, Fin.forall_fin_succ, Model.Rel, Model.Val] <;> grind
    by_cases hrq : r = q
    · subst hrq
      constructor <;> simp [hq, K, Fin.forall_fin_succ, Model.Rel, Model.Val] <;> grind
    simpa [θ, hrp, hrq] using ⟨fun _ _ ↦ id, fun _ _ ↦ id⟩
  · simpa using ⟨fun _ _ ↦ id, fun _ _ ↦ id⟩

/-- If there are infinitely many parameters, no disjunction of formulas that are projective relative
to formulas in the parameters both implies `#a 🡒 #p ⋎ #q` and is admissible from it relative to the
`NNIL` formulas in the parameters. -/
theorem not_admissibleIn_of_mem_disjClosure_projectiveIn [Infinite π] (hpq : p ≠ q)
    (hB : B ∈ disjClosure {D | D.ProjectiveIn X})
    (h : 𝐈𝐧𝐭 ⊢ B 🡒 #(.inr a) 🡒 #(.inl p) ⋎ #(.inl q)) :
    ¬AdmissibleIn {C | C.IsNNIL} (#(.inr a) 🡒 #(.inl p) ⋎ #(.inl q)) B := by
  classical
  intro hAB
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a B.atoms.toFinset.toRight)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert b (insert a B.atoms.toFinset.toRight))
  simp only [Finset.mem_insert, Finset.mem_toRight, Multiset.mem_toFinset, not_or] at hb hc
  have h₁ := forces_forkModel_of_admissibleIn hpq (Ne.symm hb.1) (Ne.symm hc.2.1) (Ne.symm hc.1) hAB
  obtain ⟨D, ⟨s, E, -, hD⟩, ⟨h₂, hDB⟩, h₃⟩ := exists_mem_of_mem_disjClosure 𝐈𝐧𝐭
    (P := fun D ↦ (0 : Fin 3) ⊩[forkModel p q ![∅, {a, b}, {a, c}] (by simp)] D ∧
      D.atoms ⊆ B.atoms)
    (by rintro D D' ⟨h | h, hB⟩ <;> grind [Multiset.subset_iff]) hB ⟨h₁, fun _ ↦ id⟩
  apply not_forces_of_projectsTo hpq (Set.mem_singleton a) hD (C_trans h₃ h)
  intro i hi
  apply (forces_forkModel_congr hi _).mp (h₂.mono (y := i) (.inl rfl))
  intro d hd
  have h₄ := hDB hd
  have hdb : d ≠ b := by grind
  have hdc : d ≠ c := by grind
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  all_goals simp [hdb, hdc]

/-! ### Dependence of admissibility on the parameters -/

/-- If there is only one parameter `a`, then `(#a 🡒 A) ⋎ (#a 🡒 B)` is admissible from
`#a 🡒 A ⋎ B` relative to all formulas in the parameters. -/
theorem admissibleIn_imp_or_imp_of_subsingleton [Subsingleton π] {A B : Formula (ν ⊕ π)} :
    AdmissibleIn X (#(.inr a) 🡒 A ⋎ B) ((#(.inr a) 🡒 A) ⋎ (#(.inr a) 🡒 B)) := by
  classical
  have h₁ (C : Formula π) : 𝐈𝐧𝐭 ⊢ #a 🡒 C ∨ 𝐈𝐧𝐭 ⊢ #a 🡒 ∼C := by
    induction C with
    | atom b => exact .inl <| Subsingleton.elim a b ▸ C_id
    | falsum => exact .inr <| by int_prover
    | and C D ihC ihD =>
      rcases ihC with hC | hC <;> rcases ihD with hD | hD <;>
        first | (left; int_prover [hC, hD]) | (right; int_prover [hC, hD])
    | or C D ihC ihD =>
      rcases ihC with hC | hC <;> rcases ihD with hD | hD <;>
        first | (left; int_prover [hC, hD]) | (right; int_prover [hC, hD])
    | imp C D ihC ihD =>
      rcases ihC with hC | hC <;> rcases ihD with hD | hD <;>
        first | (left; int_prover [hC, hD]) | (right; int_prover [hC, hD])
  intro θ C _ h
  simp only [subst_imp, subst_or, subst_atom, Sum.elim_inr] at h ⊢
  rcases h₁ C with hC | hC
  · have h₂ : 𝐈𝐧𝐭 ⊢ (#(.inr a) 🡒 C.ofParam : Formula (ν ⊕ π)) := provable_ofParam_iff.mpr hC
    rcases Logic.Int.isPrime_atom _ (C_trans h₂ h ⨀₁ C_id) with h₃ | h₃
    · exact C_of_conseq <| or₁ ⨀ h₃
    · exact C_of_conseq <| or₂ ⨀ h₃
  · have h₂ : 𝐈𝐧𝐭 ⊢ (#(.inr a) 🡒 ∼C.ofParam : Formula (ν ⊕ π)) := provable_ofParam_iff.mpr hC
    int_prover [h₂]

/-- If there are two parameters besides `a`, then `(#a 🡒 #p) ⋎ (#a 🡒 #q)` is not admissible from
`#a 🡒 #p ⋎ #q` relative to the `NNIL` formulas in the parameters. -/
theorem not_admissibleIn_imp_or_imp (hpq : p ≠ q) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬AdmissibleIn {C | C.IsNNIL} (#(.inr a) 🡒 #(.inl p) ⋎ #(.inl q))
      ((#(.inr a) 🡒 #(.inl p)) ⋎ (#(.inr a) 🡒 #(.inl q))) := by
  intro h
  have h₁ := forces_forkModel_of_admissibleIn hpq hab hac hbc h
  simp [Fin.forall_fin_succ, Model.Rel, Model.Val, hpq, hpq.symm] at h₁

end FFL.Propositional.Formula

end
