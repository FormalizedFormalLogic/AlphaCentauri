module

public import Foundation.FirstOrder.Tarski.Operator
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import AlphaCentauri.FirstOrder.Syntax.Classical.ToIntuitionistic
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.ToClassical
public import Foundation.FirstOrder.LJ.Basic

@[expose] public section
/-!
# Classical truth of intuitionistic formulas

The derivations of LJ are sound for the truth of the classical readings `φᶜ` in Tarski structures.
-/

namespace FFL.FirstOrder

variable {L : Language} {M : Type*} [s : Tarski.Structure L M] {ξ : Type*}

namespace Semiformula

variable {n : ℕ} {b : Fin n → M} {f : ξ → M}

@[simp high, grind =]
lemma eval_rel_eq [L.Eq] (t u : Semiterm L ξ n) :
    Eval b f (rel Language.Eq.eq ![t, u]) ↔
      (Operator.Eq.eq (L := L)).val ![t.val b f, u.val b f] := by
  simp [Operator.val, Operator.Eq.sentence_eq, Matrix.fun_eq_vec_two]

@[simp high, grind =]
lemma eval_rel_lt [L.LT] (t u : Semiterm L ξ n) :
    Eval b f (rel Language.LT.lt ![t, u]) ↔
      (Operator.LT.lt (L := L)).val ![t.val b f, u.val b f] := by
  simp [Operator.val, Operator.LT.sentence_eq, Matrix.fun_eq_vec_two]

lemma eval_toClassical_imp {φ ψ : Semiformulaᵢ L ξ n} :
    Eval b f (φ 🡒 ψ)ᶜ ↔ (Eval b f φᶜ → Eval b f ψᶜ) := by
  simp

@[simp, grind =]
lemma eval_toClassical_conj {k : ℕ} {v : Fin k → Semiformulaᵢ L ξ n} :
    Eval b f (Matrix.conj v)ᶜ ↔ ∀ i, Eval b f (v i)ᶜ := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj, ih, Fin.forall_fin_succ, Matrix.vecTail]

@[simp, grind =]
lemma eval_toClassical_toIntuitionistic (φ : Semiformula L ξ n) :
    Eval b f φⁱᶜ ↔ Eval b f φ := by
  induction φ using rec' <;> simp [*, eval_rel, eval_nrel]

end Semiformula

@[simp, grind =]
lemma models_toClassical_toIntuitionistic [Nonempty M] {σ : Sentence L} : M↓[L] ⊧ σⁱᶜ ↔ M↓[L] ⊧ σ :=
  Semiformula.eval_toClassical_toIntuitionistic σ

@[grind =]
lemma Theoryᵢ.models_toClassical_iff [Nonempty M] {T : Theoryᵢ L} :
    M↓[L] ⊧* T.toClassical ↔ ∀ σ ∈ T, M↓[L] ⊧ σᶜ := by
  simp [Theoryᵢ.toClassical]

namespace LJ.Derivation

/-- Soundness of LJ for the truth of the classical readings in a Tarski structure. -/
theorem sound_tarski {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (d : Γ ⊢ᴸᴶ¹ Ξ) → (f : ℕ → M) → (∀ φ ∈ Γ, φᶜ.Eval ![] f) → Ξ.elim False (·ᶜ.Eval ![] f)
  | .identity R v, f, hΓ => hΓ _ (by simp)
  | .cut dφ d, f, hΓ => by
      obtain ⟨hΓ, hΔ⟩ := Multiset.forall_mem_add.mp hΓ
      exact sound_tarski d f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using sound_tarski dφ f hΓ⟩
  | .contraction d, f, hΓ =>
      sound_tarski d f (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, and_self] using hΓ)
  | .weakening d, f, hΓ =>
      sound_tarski d f fun φ hφ ↦ hΓ φ (Multiset.mem_add.mpr (Or.inl hφ))
  | .weakeningRight d, f, hΓ => (sound_tarski d f hΓ).elim
  | .verum, _, _ => by simp
  | .falsum, _, hΓ => by simpa using hΓ (⊥ : Propositionᵢ L) (by simp)
  | .positiveImply d, f, hΓ => Semiformula.eval_toClassical_imp.mpr fun hφ ↦
      sound_tarski d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
  | .negativeImply dφ dψ, f, hΓ => by
      obtain ⟨⟨hΓ, hΔ⟩, hi⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom] using hΓ)
      exact sound_tarski dψ f <| Multiset.forall_mem_add.mpr
        ⟨hΔ, by simpa using (Semiformula.eval_toClassical_imp.mp hi) (sound_tarski dφ f hΓ)⟩
  | .positiveAnd dφ dψ, f, hΓ => ⟨sound_tarski dφ f hΓ, sound_tarski dψ f hΓ⟩
  | .negativeAnd d, f, hΓ =>
      sound_tarski d f (by simpa only [Multiset.forall_mem_add, Multiset.forall_mem_atom,
        Multiset.insert_eq_cons, Multiset.forall_mem_cons, Semiformulaᵢ.toClassical_and,
        LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, and_assoc] using hΓ)
  | .positiveOrLeft d, f, hΓ => Or.inl <| sound_tarski d f hΓ
  | .positiveOrRight d, f, hΓ => Or.inr <| sound_tarski d f hΓ
  | .negativeOr dφ dψ, f, hΓ => by
      obtain ⟨hΓ, hφ | hψ⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, Semiformulaᵢ.toClassical_or,
        LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq] using hΓ)
      · exact sound_tarski dφ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hφ⟩
      · exact sound_tarski dψ f <| Multiset.forall_mem_add.mpr ⟨hΓ, by simpa using hψ⟩
  | .positiveForall (φ := φ) d, f, hΓ => Semiformula.eval_all.mpr fun x ↦ by
      have := sound_tarski d (x :>ₙ f) fun χ hχ ↦ by
        rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        simpa using hΓ ψ hψ
      simpa [Matrix.empty_eq] using this
  | .negativeForall (φ := φ) (t := t) d, f, hΓ => by
      obtain ⟨hΓ, hAll⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, Semiformulaᵢ.toClassical_all,
        Semiformula.eval_all] using hΓ)
      exact sound_tarski d f <| Multiset.forall_mem_add.mpr ⟨hΓ, by
        simpa [Matrix.constant_eq_singleton] using hAll (t.val ![] f)⟩
  | .positiveExists (t := t) d, f, hΓ =>
      Semiformula.eval_ex.mpr ⟨t.val ![] f, by
        simpa [Matrix.constant_eq_singleton] using sound_tarski d f hΓ⟩
  | .negativeExists (φ := φ) (Ξ := Ξ) d, f, hΓ => by
      obtain ⟨hΓ, x, hx⟩ := (by simpa only [Multiset.forall_mem_add,
        Multiset.forall_mem_atom, Semiformulaᵢ.toClassical_exs,
        Semiformula.eval_ex] using hΓ)
      have hd := sound_tarski d (x :>ₙ f) (fun χ hχ ↦ by
        rcases Multiset.mem_add.mp hχ with hχ | hχ
        · rcases Multiset.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
          simpa using hΓ ψ hψ
        · have : χ = Rewriting.free φ := by simpa using hχ
          simpa [this, Matrix.empty_eq] using hx)
      cases Ξ with
      | none => exact hd
      | some ψ => simpa [LJ.Head.shift] using hd

end LJ.Derivation

/-- The classical readings of the theorems of `T` are true in the structures satisfying the
classical readings of the axioms of `T`. -/
@[grind →]
lemma Theoryᵢ.models_toClassical_of_provable [Nonempty M] {T : Theoryᵢ L} {σ : Sentenceᵢ L}
    (h : T ⊢ σ) (hM : M↓[L] ⊧* T.toClassical) : M↓[L] ⊧ σᶜ := by
  obtain ⟨b⟩ := h
  have := LJ.Derivation.sound_tarski b.derivation (fun _ ↦ Classical.arbitrary M) fun φ hφ ↦ by
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.mp hφ
    simpa [Matrix.empty_eq] using Theoryᵢ.models_toClassical_iff.mp hM π (b.axioms_mem π hπ)
  simpa [Matrix.empty_eq] using this

/-- The classical reading of the universal closure of a proposition is true if and only if the
universal closure of its classical reading is. -/
@[grind =]
lemma Semiformulaᵢ.models_toClassical_univCl [Nonempty M] (φ : Propositionᵢ L) :
    M↓[L] ⊧ φ.univClᶜ ↔ M↓[L] ⊧ φᶜ.univCl := by
  have e (f : ℕ → M) : φ.univClᶜ.Eval (M := M) ![] Empty.elim ↔
      ∀ e : Fin (0 + (φ.fvSup + 1)) → M, (Rew.fixitr 0 (φ.fvSup + 1) ▹ φᶜ).Eval e f := by
    rw [← Semiformula.eval_emb (f := f), ← Semiformulaᵢ.toClassical_emb,
      Semiformulaᵢ.emb_univCl, Semiformulaᵢ.toClassical_allClosure,
      Semiformulaᵢ.toClassical_rew, Semiformula.eval_allClosure]
  have hφ : (Rew.fixitr 0 (φ.fvSup + 1) ▹ φᶜ) ⇜ (fun i ↦ &(i : ℕ)) = φᶜ := by
    rw [← Semiformulaᵢ.toClassical_rew, ← Semiformulaᵢ.toClassical_subst,
      Semiformulaᵢ.subst_fixitr_fvar φ (Nat.le_succ _)]
  apply Iff.trans _ (Semiformula.eval_univCl φᶜ).symm
  change φ.univClᶜ.Eval (M := M) ![] Empty.elim ↔ _
  constructor
  · intro h g
    have := (e g).mp h fun i ↦ g i
    rw [← hφ, Semiformula.eval_substs]
    exact this
  · intro h
    apply (e fun _ ↦ Classical.arbitrary M).mpr
    intro e'
    rw [Semiformula.eval_rew]
    convert h _

end FFL.FirstOrder
