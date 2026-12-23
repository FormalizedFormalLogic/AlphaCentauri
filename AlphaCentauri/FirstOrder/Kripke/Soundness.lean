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
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (w : K) → (fv : ℕ → K.Carrier) → (∀ x, fv x ∈ K.Domain w) →
      (∀ φ ∈ Γ, w ⊩[![]|fv] φ) → Ξ.elim False (w ⊩[![]|fv] ·)
  | .identity R v, w, fv, _, hΓ => hΓ _ (by simp)
  | .cut dφ d, w, fv, hfv, hΓ => by
    obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
    exact sound d w fv hfv <| Multiset.forall_mem_add.mpr
      ⟨hΔ, by simpa using sound dφ w fv hfv hΓ⟩
  | .contraction d, w, fv, hfv, hΓ =>
    sound d w fv hfv
      (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, w, fv, hfv, hΓ =>
    sound d w fv hfv fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | .weakeningRight d, w, fv, hfv, hΓ => (sound d w fv hfv hΓ).elim
  | .verum, _, _, _, _ => Forces.verum
  | .falsum, _, _, _, hΓ => (Forces.falsum <| hΓ (⊥ : Propositionᵢ L) (by simp)).elim
  | .positiveImply d, w, fv, hfv, hΓ => fun v hv hφ ↦
    sound d v fv (fun x ↦ K.domain_antimonotone hv (hfv x)) <| Multiset.forall_mem_add.mpr
      ⟨fun θ hθ ↦ (hΓ θ hθ).monotone (by simp) hfv hv, by simpa using hφ⟩
  | .negativeImply dφ dψ, w, fv, hfv, hΓ => by
    obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    exact sound dψ w fv hfv <| Multiset.forall_mem_add.mpr
      ⟨hΔ, by simpa using hi w le_rfl (sound dφ w fv hfv hΓ)⟩
  | .positiveAnd dφ dψ, w, fv, hfv, hΓ => ⟨sound dφ w fv hfv hΓ, sound dψ w fv hfv hΓ⟩
  | .negativeAnd d, w, fv, hfv, hΓ =>
    sound d w fv hfv
      (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom, Forces.and] using hΓ)
  | .positiveOrLeft d, w, fv, hfv, hΓ => Or.inl <| sound d w fv hfv hΓ
  | .positiveOrRight d, w, fv, hfv, hΓ => Or.inr <| sound d w fv hfv hΓ
  | .negativeOr dφ dψ, w, fv, hfv, hΓ => by
    obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    · exact sound dφ w fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
    · exact sound dψ w fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | .positiveForall d, w, fv, hfv, hΓ => fun v hv x hx ↦ by
    have := sound d v (x :>ₙ fv)
      (by rintro (i | i) <;> simp [hx, K.domain_antimonotone hv (hfv _)])
      (fun θ hθ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp hθ
        exact Forces.shift.mpr <| (hΓ ψ hψ).monotone (by simp) hfv hv)
    simpa [Matrix.constant_eq_singleton] using this
  | .negativeForall (φ := φ) (t := t) d, w, fv, hfv, hΓ => by
    obtain ⟨hΓ, hφ⟩ := (by simpa only [Multiset.forall_mem_add,
      Multiset.forall_mem_atom] using hΓ)
    have ht : K.val w ![] fv t ∈ K.Domain w := val_mem (by simp) hfv t
    exact sound d w fv hfv <| Multiset.forall_mem_add.mpr ⟨hΓ, by
      simpa using (Forces.subst₁ (stable_of_mem (by simp) hfv t)).mpr (hφ w le_rfl _ ht)⟩
  | .positiveExists (t := t) d, w, fv, hfv, hΓ =>
    ⟨K.val w ![] fv t, val_mem (by simp) hfv t,
      (Forces.subst₁ (stable_of_mem (by simp) hfv t)).mp (sound d w fv hfv hΓ)⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, w, fv, hfv, hΓ => by
    obtain ⟨x, hx, h⟩ : w ⊩[![]|fv] (∃¹ φ) := hΓ _ (by simp)
    have hd := sound d w (x :>ₙ fv) (by rintro (i | i) <;> simp [hx, hfv]) (fun θ hθ ↦ by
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
    fun w ↦ by
  obtain ⟨x, hx⟩ := K.domain_nonempty w
  rcases b with ⟨Γ, hΓ, d⟩
  have hd := sound d w (fun _ ↦ x) (fun _ ↦ hx) fun ψ hψ ↦ by
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ
    exact Forces.emb.mpr <| h.models_set (hΓ τ hτ) w
  exact Forces.emb.mp hd

end FFL.FirstOrder.Kripke.Structure
