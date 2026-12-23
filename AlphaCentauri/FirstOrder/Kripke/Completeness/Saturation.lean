module

public import AlphaCentauri.FirstOrder.LJ.Derivable
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Coding
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables

@[expose] public section
/-!
# Saturated sets of propositions

The constants added to a language in the Henkin construction are represented by the free
variables `&c`.
-/

namespace FFL.FirstOrder.LJ

variable {L : Language}

/-- `Γ` is saturated over the constants `C`: it consists of propositions whose constants are in
`C`, is closed under derivability, consistent and prime, and has witnesses in `C`. -/
structure Saturated (C : Set ℕ) (Γ : Set (Propositionᵢ L)) : Prop where
  freeVariables_subset : ∀ φ ∈ Γ, ∀ x ∈ φ.freeVariables, x ∈ C
  closed : ∀ φ : Propositionᵢ L, (∀ x ∈ φ.freeVariables, x ∈ C) → Derivable Γ φ → φ ∈ Γ
  consistent : ⊥ ∉ Γ
  prime : ∀ {φ ψ : Propositionᵢ L}, φ ⋎ ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ
  witness : ∀ {φ : Semipropositionᵢ L 1}, ∃¹ φ ∈ Γ → ∃ c ∈ C, φ/[&c] ∈ Γ

attribute [grind →] Saturated.consistent

/-! ## Saturation -/

namespace Saturation

variable (Γ : Set (Propositionᵢ L)) (C E : Set ℕ) (hE : E.Infinite) (φ : Propositionᵢ L)

open Classical in
/-- The formulas added to `Γ ∪ Δ` on treating a disjunction or an existential proposition: a
disjunct keeping `φ` underivable, or an instance at a fresh constant of `E`. -/
private noncomputable def extend (Δ : List (Propositionᵢ L)) :
    Propositionᵢ L → List (Propositionᵢ L)
  | ψ₁ ⋎ ψ₂ => if Derivable (insert ψ₁ (Γ ∪ {ψ | ψ ∈ Δ})) φ then ψ₂ :: Δ else ψ₁ :: Δ
  | ∃¹ ψ => ψ/[&(hE.exists_notMem_finset
      (φ.freeVariables + ψ.freeVariables +
        (↑Δ : Multiset (Propositionᵢ L)).bind (·.freeVariables)).toFinset).choose] :: Δ
  | _ => Δ

open Classical in
private noncomputable def step (Δ : List (Propositionᵢ L)) (χ : Propositionᵢ L) :
    List (Propositionᵢ L) :=
  if (∀ x ∈ χ.freeVariables, x ∈ C) ∧ Derivable (Γ ∪ {ψ | ψ ∈ Δ}) χ then extend Γ E hE φ Δ χ else Δ

private noncomputable def chain (θ : ℕ → Propositionᵢ L) : ℕ → List (Propositionᵢ L)
  | 0 => []
  | n + 1 => step Γ C E hE φ (chain θ n) (θ n)

private lemma setOf_mem_cons (ψ : Propositionᵢ L) (Δ : List (Propositionᵢ L)) :
    Γ ∪ {θ | θ ∈ ψ :: Δ} = insert ψ (Γ ∪ {θ | θ ∈ Δ}) := by
  ext θ
  simp [or_left_comm]

private lemma subset_step (Δ : List (Propositionᵢ L)) (χ : Propositionᵢ L) :
    Δ ⊆ step Γ C E hE φ Δ χ := by
  classical
  unfold step
  split_ifs
  · cases χ using Semiformulaᵢ.cases' <;> simp only [extend] <;> (try split_ifs) <;> simp
  · simp

private lemma freeVariables_step (hEC : E ⊆ C) {Δ : List (Propositionᵢ L)}
    (hΔ : ∀ ψ ∈ Δ, ∀ x ∈ ψ.freeVariables, x ∈ C) (χ : Propositionᵢ L) :
    ∀ ψ ∈ step Γ C E hE φ Δ χ, ∀ x ∈ ψ.freeVariables, x ∈ C := by
  classical
  unfold step
  split_ifs with h
  swap
  · exact hΔ
  obtain ⟨hχ, -⟩ := h
  cases χ using Semiformulaᵢ.cases' with
  | hOr ψ₁ ψ₂ =>
    simp only [Semiformulaᵢ.freeVariables_or, Multiset.mem_add, or_imp, forall_and] at hχ
    simp only [extend]
    split_ifs <;> exact List.forall_mem_cons.mpr ⟨by tauto, hΔ⟩
  | hExs ψ =>
    simp only [extend]
    rw [List.forall_mem_cons]
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp (Semiformulaᵢ.freeVariables_subst₁ ψ _ hx) with hx | hx
      · exact hχ x hx
      · rw [Semiterm.fvarList_fvar, Multiset.mem_coe, List.mem_singleton] at hx
        exact hx ▸ hEC (Exists.choose_spec (hE.exists_notMem_finset _)).1
    · exact hΔ
  | _ => exact hΔ

private lemma not_derivable_step (hΓ : ∀ ψ ∈ Γ, ∀ d ∈ E, d ∉ ψ.freeVariables)
    {Δ : List (Propositionᵢ L)}
    (h : ¬Derivable (Γ ∪ {ψ | ψ ∈ Δ}) φ) (χ : Propositionᵢ L) :
    ¬Derivable (Γ ∪ {ψ | ψ ∈ step Γ C E hE φ Δ χ}) φ := by
  classical
  unfold step
  split_ifs with hχ
  swap
  · exact h
  obtain ⟨-, hχ⟩ := hχ
  cases χ using Semiformulaᵢ.cases' with
  | hOr ψ₁ ψ₂ =>
    simp only [extend]
    split_ifs with h₁
    · rw [setOf_mem_cons]
      exact fun h₂ ↦ h <| hχ.or_elim h₁ h₂
    · rwa [setOf_mem_cons]
  | hExs ψ =>
    simp only [extend]
    have hd := Exists.choose_spec (hE.exists_notMem_finset
      (φ.freeVariables + ψ.freeVariables +
        (↑Δ : Multiset (Propositionᵢ L)).bind (·.freeVariables)).toFinset)
    generalize Exists.choose (hE.exists_notMem_finset
      (φ.freeVariables + ψ.freeVariables +
        (↑Δ : Multiset (Propositionᵢ L)).bind (·.freeVariables)).toFinset) = d at hd ⊢
    obtain ⟨hdE, hd⟩ := hd
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_coe,
      not_or, not_exists, not_and] at hd
    obtain ⟨⟨hdφ, hdψ⟩, hdΔ⟩ := hd
    rw [setOf_mem_cons]
    intro h'
    apply h <| hχ.cut <| Derivable.exs_left_of_fresh _ hdψ hdφ h'
    intro θ hθ
    exact hθ.elim (hΓ θ · d hdE) (hdΔ θ)
  | _ => exact h

private lemma mem_step_or {Δ : List (Propositionᵢ L)} {ψ₁ ψ₂ : Propositionᵢ L}
    (hC : ∀ x ∈ (ψ₁ ⋎ ψ₂).freeVariables, x ∈ C) (h : Derivable (Γ ∪ {ψ | ψ ∈ Δ}) (ψ₁ ⋎ ψ₂)) :
    ψ₁ ∈ step Γ C E hE φ Δ (ψ₁ ⋎ ψ₂) ∨ ψ₂ ∈ step Γ C E hE φ Δ (ψ₁ ⋎ ψ₂) := by
  rw [step, ite_eq_left ⟨hC, h⟩]
  simp only [extend]
  split_ifs <;> simp

private lemma mem_step_exs {Δ : List (Propositionᵢ L)} {ψ : Semipropositionᵢ L 1}
    (hC : ∀ x ∈ (∃¹ ψ).freeVariables, x ∈ C) (h : Derivable (Γ ∪ {θ | θ ∈ Δ}) (∃¹ ψ)) :
    ∃ d ∈ E, ψ/[&d] ∈ step Γ C E hE φ Δ (∃¹ ψ) := by
  rw [step, ite_eq_left ⟨hC, h⟩]
  exact ⟨_, (Exists.choose_spec (hE.exists_notMem_finset _)).1, List.mem_cons_self⟩

end Saturation

open Saturation in
/-- A set of propositions not deriving `φ` extends to a saturated set, over a larger set of
constants, not containing `φ`. -/
theorem exists_saturated [∀ k, Countable (L.Func k)] [∀ k, Countable (L.Rel k)] {C : Set ℕ}
    (hC : Cᶜ.Infinite) {Γ : Set (Propositionᵢ L)} (hΓ : ∀ ψ ∈ Γ, ∀ x ∈ ψ.freeVariables, x ∈ C)
    {φ : Propositionᵢ L} (hφ : ∀ x ∈ φ.freeVariables, x ∈ C) (h : ¬Derivable Γ φ) :
    ∃ C' : Set ℕ, ∃ Γ' : Set (Propositionᵢ L), C ⊆ C' ∧ C'ᶜ.Infinite ∧ C'.Nonempty ∧
      Γ ⊆ Γ' ∧ Saturated C' Γ' ∧ φ ∉ Γ' := by
  let e := hC.natEmbedding
  have he : Function.Injective fun k ↦ (e k : ℕ) := Subtype.val_injective.comp e.injective
  let E : Set ℕ := Set.range fun k ↦ (e (2 * k) : ℕ)
  have hE : E.Infinite :=
    Set.infinite_range_of_injective <| he.comp fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hEC : ∀ d ∈ E, d ∉ C := by
    rintro _ ⟨k, rfl⟩
    exact (e (2 * k)).property
  let C' := C ∪ E
  have hC' : C'ᶜ.Infinite := by
    have : (Set.range fun k ↦ (e (2 * k + 1) : ℕ)).Infinite :=
      Set.infinite_range_of_injective <| he.comp fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
    apply this.mono
    rintro _ ⟨k, rfl⟩ (h | ⟨j, hj⟩)
    · exact (e (2 * k + 1)).property h
    · have : 2 * j = 2 * k + 1 := he hj
      omega
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Propositionᵢ L)
  let θ : ℕ → Propositionᵢ L := fun n ↦ enum n.unpair.1
  have hθ : ∀ χ m, ∃ n ≥ m, θ n = χ := fun χ m ↦ by
    obtain ⟨i, rfl⟩ := henum χ
    exact ⟨Nat.pair i m, Nat.right_le_pair i m, by simp [θ]⟩
  let S : ℕ → Set (Propositionᵢ L) := fun n ↦ {ψ | ψ ∈ chain Γ C' E hE φ θ n}
  have hS : Monotone S := monotone_nat_of_le_succ fun n _ hψ ↦ subset_step _ _ _ _ _ _ _ hψ
  have hfv : ∀ n, ∀ ψ ∈ chain Γ C' E hE φ θ n, ∀ x ∈ ψ.freeVariables, x ∈ C' := fun n ↦ by
    induction n with
    | zero => simp [chain]
    | succ n ih => exact freeVariables_step _ _ _ _ _ Set.subset_union_right ih _
  have hnd : ∀ n, ¬Derivable (Γ ∪ S n) φ := fun n ↦ by
    induction n with
    | zero => simpa [S, chain] using h
    | succ n ih =>
      exact not_derivable_step _ _ _ _ _ (fun ψ hψ d hd hdψ ↦ hEC d hd (hΓ ψ hψ d hdψ)) ih _
  let Γ' : Set (Propositionᵢ L) :=
    {χ | (∀ x ∈ χ.freeVariables, x ∈ C') ∧ Derivable (Γ ∪ ⋃ n, S n) χ}
  have down : ∀ χ ∈ Γ', ∃ n, Derivable (Γ ∪ S n) χ := fun χ hχ ↦
    Derivable.exists_of_iUnion hS hχ.2
  have closed : ∀ χ : Propositionᵢ L, (∀ x ∈ χ.freeVariables, x ∈ C') → Derivable Γ' χ → χ ∈ Γ' :=
    fun χ hχ h ↦ ⟨hχ, h.trans fun _ hψ ↦ hψ.2⟩
  have mem_of_chain : ∀ n, ∀ ψ ∈ chain Γ C' E hE φ θ n, ψ ∈ Γ' := fun n ψ hψ ↦
    ⟨hfv n ψ hψ, .of_mem <| .inr <| Set.mem_iUnion.mpr ⟨n, hψ⟩⟩
  have subset : Γ ⊆ Γ' := fun ψ hψ ↦
    ⟨fun x hx ↦ .inl (hΓ ψ hψ x hx), .of_mem (.inl hψ)⟩
  have notMem : φ ∉ Γ' := fun h ↦
    have ⟨n, hn⟩ := down φ h
    hnd n hn
  have later : ∀ χ ∈ Γ', ∃ n, θ n = χ ∧ Derivable (Γ ∪ S n) χ := fun χ hχ ↦ by
    obtain ⟨m, hm⟩ := down χ hχ
    obtain ⟨n, hn, rfl⟩ := hθ χ m
    exact ⟨n, rfl, hm.mono <| Set.union_subset_union_right _ (hS hn)⟩
  have saturated : Saturated C' Γ' := by
    constructor
    · exact fun _ h ↦ h.1
    · exact closed
    · intro hbot
      exact notMem <| closed φ (fun x hx ↦ .inl (hφ x hx)) (Derivable.of_mem hbot).of_falsum
    · intro ψ₁ ψ₂ hor
      obtain ⟨n, hn, hd⟩ := later _ hor
      have : chain Γ C' E hE φ θ (n + 1) = step Γ C' E hE φ (chain Γ C' E hE φ θ n) (ψ₁ ⋎ ψ₂) := by
        rw [chain, hn]
      exact (mem_step_or Γ C' E hE φ hor.1 hd).imp
        (fun h ↦ mem_of_chain (n + 1) _ (this ▸ h)) (fun h ↦ mem_of_chain (n + 1) _ (this ▸ h))
    · intro ψ hexs
      obtain ⟨n, hn, hd⟩ := later _ hexs
      have : chain Γ C' E hE φ θ (n + 1) = step Γ C' E hE φ (chain Γ C' E hE φ θ n) (∃¹ ψ) := by
        rw [chain, hn]
      obtain ⟨d, hdE, hd⟩ := mem_step_exs Γ C' E hE φ hexs.1 hd
      exact ⟨d, .inr hdE, mem_of_chain (n + 1) _ (this ▸ hd)⟩
  exact ⟨C', Γ', Set.subset_union_left, hC', hE.nonempty.mono Set.subset_union_right, subset,
    saturated, notMem⟩

end FFL.FirstOrder.LJ
