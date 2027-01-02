module

public import AlphaCentauri.FirstOrder.Kripke.Basic

@[expose] public section
/-!
# Soundness of intuitionistic first-order logic for Kripke models
-/

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {K : Kripke.Structure L}

/-- Soundness of `LJ` for Kripke forcing under an assignment into the domain of the world. -/
theorem sound {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (x : K.World) → (fv : ℕ → K.Carrier) → (∀ i, fv i ∈ K.Domain x) →
      (∀ φ ∈ Γ, x ⊩[![]|fv] φ) → Ξ.elim False (x ⊩[![]|fv] ·)
  | .identity R v, x, fv, _, hΓ => hΓ _ (by simp)
  | .cut dφ d, x, fv, hfv, hΓ => by
    obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
    exact sound d x fv hfv <| Multiset.forall_mem_add.mpr
      ⟨hΔ, by simpa using sound dφ x fv hfv hΓ⟩
  | .contraction d, x, fv, hfv, hΓ =>
    sound d x fv hfv
      (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, x, fv, hfv, hΓ =>
    sound d x fv hfv fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | .weakeningRight d, x, fv, hfv, hΓ => (sound d x fv hfv hΓ).elim
  | .verum, _, _, _, _ => Forces.verum
  | .falsum, _, _, _, hΓ => (Forces.falsum <| hΓ (⊥ : Propositionᵢ L) (by simp)).elim
  | .positiveImply d, x, fv, hfv, hΓ => fun y hy hφ ↦
    sound d y fv (fun i ↦ K.domain_monotone hy (hfv i)) <| Multiset.forall_mem_add.mpr
      ⟨fun θ hθ ↦ (hΓ θ hθ).monotone (by simp) hfv hy, by simpa using hφ⟩
  | .negativeImply dφ dψ, x, fv, hfv, hΓ => by
    obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    exact sound dψ x fv hfv <| Multiset.forall_mem_add.mpr
      ⟨hΔ, by simpa using hi x (K.rel_refl x) (sound dφ x fv hfv hΓ)⟩
  | .positiveAnd dφ dψ, x, fv, hfv, hΓ => ⟨sound dφ x fv hfv hΓ, sound dψ x fv hfv hΓ⟩
  | .negativeAnd d, x, fv, hfv, hΓ =>
    sound d x fv hfv
      (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, Forces.and] using hΓ)
  | .positiveOrLeft d, x, fv, hfv, hΓ => Or.inl <| sound d x fv hfv hΓ
  | .positiveOrRight d, x, fv, hfv, hΓ => Or.inr <| sound d x fv hfv hΓ
  | .negativeOr dφ dψ, x, fv, hfv, hΓ => by
    obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    · exact sound dφ x fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
    · exact sound dψ x fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | .positiveForall d, x, fv, hfv, hΓ => fun y hy a ha ↦ by
    have := sound d y (a :>ₙ fv)
      (by rintro (i | i) <;> simp [ha, K.domain_monotone hy (hfv _)])
      (fun θ hθ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hθ
        exact Forces.shift.mpr <| (hΓ ψ hψ).monotone (by simp) hfv hy)
    simpa [Matrix.constant_eq_singleton] using this
  | .negativeForall (φ := φ) (t := t) d, x, fv, hfv, hΓ => by
    obtain ⟨hΓ, hφ⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    have ht : K.val x ![] fv t ∈ K.Domain x := val_mem (by simp) hfv t
    exact sound d x fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by
      simpa using (Forces.subst₁ (stable_of_mem (by simp) hfv t)).mpr (hφ x (K.rel_refl x) _ ht)⟩
  | .positiveExists (t := t) d, x, fv, hfv, hΓ =>
    ⟨K.val x ![] fv t, val_mem (by simp) hfv t,
      (Forces.subst₁ (stable_of_mem (by simp) hfv t)).mp (sound d x fv hfv hΓ)⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, x, fv, hfv, hΓ => by
    obtain ⟨a, ha, h⟩ : x ⊩[![]|fv] (∃¹ φ) := hΓ _ (by simp)
    have hd := sound d x (a :>ₙ fv) (by rintro (i | i) <;> simp [ha, hfv]) (fun θ hθ ↦ by
      rcases Multiset.mem_add.mp hθ with hθ | hθ
      · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hθ
        exact Forces.shift.mpr <| hΓ ψ (by simp [hψ])
      · obtain rfl : θ = Rewriting.free φ := by simpa using hθ
        simpa [Matrix.constant_eq_singleton] using h)
    cases Ξ with
    | none => exact hd
    | some ψ => exact Forces.shift.mp hd

/-- A sentence provable from a theory holds in every Kripke model of the theory. -/
theorem sound_theory {T : Theoryᵢ L} {σ : Sentenceᵢ L} (b : T ⊢ σ) (h : K ⊧* T) : K ⊧ σ :=
    fun x ↦ by
  obtain ⟨a, ha⟩ := K.domain_nonempty x
  rcases b with ⟨Γ, hΓ, d⟩
  have hd := sound d x (fun _ ↦ a) (fun _ ↦ ha) fun ψ hψ ↦ by
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ
    exact Forces.emb.mpr <| h.models_set (hΓ τ hτ) x
  exact Forces.emb.mp hd

end FFL.FirstOrder.Kripke.Structure
