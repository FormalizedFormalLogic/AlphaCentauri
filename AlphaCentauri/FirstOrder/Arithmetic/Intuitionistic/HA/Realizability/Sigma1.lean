module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Realizability.Basic

/-!
# Realizers of `𝚺ᴬ₁` formulas in `𝗛𝗔`

A realizer of a true instance of a `𝚺ᴬ₁` formula is computed from the values of its variables.
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open Arithmetic Bootstrapping Semiformulaᵢ
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

variable {K : Kripke.Structure ℒₒᵣ} {n : ℕ} {q : Bool} {x : K.World} {bv : Fin n → K.Carrier}

/-- A realized instance of `φ` is true. -/
def IsReflecting (q : Bool) (φ : Semisentenceᵢ ℒₒᵣ n) : Prop :=
  ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {u} {bv : Fin n → K.Carrier},
    u ∈ K.Domain x → x ⊩[u :> bv|Empty.elim] realizer q φ → x ⊩[bv|Empty.elim] φ

namespace IsReflecting

lemma rel {k : ℕ} (r : Language.Rel ℒₒᵣ k) (t : Fin k → ClosedSemiterm ℒₒᵣ n) :
    IsReflecting q (.rel r t) := fun _ h ↦ forces_realizer_rel.mp h

lemma and {φ ψ : Semisentenceᵢ ℒₒᵣ n} (hφ : IsReflecting q φ) (hψ : IsReflecting q ψ) :
    IsReflecting q (φ ⋏ ψ) := by
  intro K x u bv hu h
  obtain ⟨a, b, hp, h₁, h₂⟩ := (forces_realizer_and hu).mp h
  exact ⟨hφ hp.mem_left h₁, hψ hp.mem_right h₂⟩

lemma conj : ∀ {k : ℕ} {φ : Fin k → Semisentenceᵢ ℒₒᵣ n}, (∀ i, IsReflecting q (φ i)) →
    IsReflecting q (Matrix.conj φ)
  | 0, _, _ => fun _ _ ↦ Forces.verum
  | _ + 1, _, h => and (h 0) (conj fun i ↦ h i.succ)

end IsReflecting

/-- Realizers of the true instances of `φ` are computed from the values of its variables. -/
def IsSelfRealizing (q : Bool) (φ : Semisentenceᵢ ℒₒᵣ n) : Prop :=
  ∀ v : Fin n → ℕ, ∃ e, ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
    ∀ {x : K.World} {z} {bv : Fin n → K.Carrier}, z ∈ K.Domain x →
      (∀ i, K.Computes x (v i) z (bv i)) → x ⊩[bv|Empty.elim] φ →
        ∃ u, K.Computes x e z u ∧ x ⊩[u :> bv|Empty.elim] realizer q φ

private lemma forces_toIntuitionistic_matrixConj {k : ℕ}
    {φ : Fin k → ArithmeticSemisentence n} :
    x ⊩[bv|Empty.elim] (Matrix.conj φ)ⁱ ↔ ∀ i, x ⊩[bv|Empty.elim] (φ i)ⁱ := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj, Matrix.vecTail, Fin.forall_fin_succ, ih]

section

variable {φ : ArithmeticSemisentence n} {χ : 𝚺ᴬ₁.Semisentence (n + 1)}
  (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (b : Fin n → M),
    M ⊧/b φ → ∃ u, M ⊧/(u :> b) χ.val) (v : Fin n → ℕ)

include h

private lemma exists_kleeneApp_witness : ∃ e : ℕ, ∀ (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z : M) (b : Fin n → M), (∀ i, KleeneApp (v i : M) z (b i)) → M ⊧/b φ →
      ∃ u, KleeneApp (e : M) z u ∧ M ⊧/(u :> b) χ.val := by
  let θ : 𝚺ᴬ₁.Semisentence 2 := .mkSigma <| ∃¹^[n] ((Matrix.conj fun i ↦
    (kleeneAppAt (v i)).val ⇜ ![#((0 : Fin 2).addNat n), #(i.addCast 2)]) ⋏
      χ.val ⇜ (#((1 : Fin 2).addNat n) :> fun i ↦ #(i.addCast 2)))
  use kleeneIndex θ
  intro M _ _ z b hb hφ
  have hθ {u : M} : M ⊧/![z, u] θ.val ↔
      ∃ b : Fin n → M, (∀ i, KleeneApp (v i : M) z (b i)) ∧ M ⊧/(u :> b) χ.val := by
    have h₁ (b : Fin n → M) : (Semiterm.val (L := ℒₒᵣ) (Matrix.appendr b ![z, u]) Empty.elim ∘
        fun i ↦ #(i.addCast 2)) = b := by
      ext i
      simp
    simp [θ, Semiformula.eval_substs, h₁]
  obtain ⟨u, hu⟩ := h M b hφ
  obtain ⟨u, hu⟩ := exists_kleeneApp_kleeneIndex_iff.mpr ⟨u, hθ.mpr ⟨b, hb, hu⟩⟩
  obtain ⟨b', hb', h'⟩ := hθ.mp hu.of_kleeneIndex
  obtain rfl : b = b' := funext fun i ↦ (hb i).functional (hb' i)
  exact ⟨u, hu, h'⟩

/-- An index that computes from the values `b` of the indices `v` some `u` with `χ(u, b)`, provided
that `φ(b)` implies the existence of such a `u`. -/
private lemma exists_computes_witness : ∃ e, ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
    ∀ {x : K.World} {z} {bv : Fin n → K.Carrier}, z ∈ K.Domain x →
      (∀ i, K.Computes x (v i) z (bv i)) → x ⊩[bv|Empty.elim] φⁱ →
        ∃ u, K.Computes x e z u ∧ x ⊩[u :> bv|Empty.elim] χ.valⁱ := by
  obtain ⟨e, hM⟩ := exists_kleeneApp_witness h v
  use e
  intro K hK x z bv hz hv hφ
  have hm : ∀ i, (z :> bv) i ∈ K.Domain x := Fin.cases hz fun i ↦ (hv i).mem_right
  have h₁ := (Holds.of_models (x := x) (bv := z :> bv)
    (φ := (Matrix.conj fun i ↦ (kleeneAppAt (v i)).val ⇜ ![#0, #i.succ]) ⋏ φ ⇜ fun i ↦ #i.succ)
    (ψ := ∃¹ ((kleeneAppAt e).val ⇜ ![#1, #0] ⋏ χ.val ⇜ (#0 :> fun i ↦ #i.succ.succ)))
    hK (by simp) (fun M _ _ w hw ↦ by
      obtain ⟨z, b, rfl⟩ : ∃ z b, w = z :> b := ⟨w 0, _, (Matrix.cons_head_tail w).symm⟩
      have hw := by simpa [Semiformula.eval_substs, Function.comp_def] using hw
      simpa [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons'] using
        hM M z b hw.1 hw.2)
    ⟨hm, by
      apply Forces.and.mpr
      constructor
      · apply forces_toIntuitionistic_matrixConj.mpr
        intro i
        apply (Forces.toIntuitionistic_subst_of_val_eq (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
          (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)).mpr (hv i).2
      · exact (Forces.toIntuitionistic_subst_of_val_eq (fun _ ↦ by simp) fun _ ↦ rfl).mpr hφ⟩).2
  obtain ⟨u, hu, h₁, h₂⟩ := h₁
  exact ⟨u, ⟨Fin.forall_fin_two.mpr ⟨hz, hu⟩,
    (Forces.toIntuitionistic_subst_of_val_eq (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)).mp h₁⟩,
    (Forces.toIntuitionistic_subst_of_val_eq (Fin.cases (by simp) fun _ ↦ by simp)
      (Fin.cases rfl fun _ ↦ rfl)).mp h₂⟩

end

namespace IsSelfRealizing

section

variable {φ ψ : Semisentenceᵢ ℒₒᵣ n}

lemma rel {k : ℕ} (r : Language.Rel ℒₒᵣ k) (t : Fin k → ClosedSemiterm ℒₒᵣ n) :
    IsSelfRealizing q (.rel r t) := by
  intro v
  use KleeneIndex.inl
  intro K hK x z bv hz hv h
  obtain ⟨u, _, hu, -⟩ := exists_computes_inl hK hz
  exact ⟨u, hu, forces_realizer_rel.mpr h⟩

lemma falsum : IsSelfRealizing q (⊥ : Semisentenceᵢ ℒₒᵣ n) :=
  fun _ ↦ ⟨0, fun _ _ _ _ _ _ h ↦ h.elim⟩

lemma imply_of_isReflecting (hφ : IsReflecting q φ) (hψ : IsSelfRealizing q ψ) :
    IsSelfRealizing q (φ 🡒 ψ) := by
  intro v
  obtain ⟨e, h⟩ := hψ fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i)
  use KleeneIndex.curry e
  intro K hK x z bv hz hv hi
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_imp hs.mem_right).mpr ⟨_, fun _ ↦ hi⟩
  intro y hy a ha h''
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  obtain ⟨u, hu, h⟩ := h hK hp.mem (fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy))
    (hi y hy (hφ ha h''))
  exact ⟨u, h' hy hp hu, h⟩

lemma rel_imply {k : ℕ} {r : Language.Rel ℒₒᵣ k} {t : Fin k → ClosedSemiterm ℒₒᵣ n}
    (hψ : IsSelfRealizing q ψ) : IsSelfRealizing q (.rel r t 🡒 ψ) :=
  imply_of_isReflecting (IsReflecting.rel r t) hψ

lemma all {φ : Semisentenceᵢ ℒₒᵣ (n + 1)} (hφ : IsSelfRealizing q φ) :
    IsSelfRealizing q (∀¹ φ) := by
  intro v
  obtain ⟨e, h⟩ := hφ (KleeneIndex.snd :> fun i ↦ KleeneIndex.comp KleeneIndex.fst (v i))
  use KleeneIndex.curry e
  intro K hK x z bv hz hv hi
  obtain ⟨s, hs, h'⟩ := exists_computes_curry (e := e) hK hz
  use s, hs
  apply (forces_realizer_all hs.mem_right).mpr
  intro y hy a ha
  obtain ⟨p, hp⟩ := exists_isPair hK (K.domain_monotone hy hz) ha
  obtain ⟨u, hu, h⟩ := h hK hp.mem
    (Fin.cases (hp.snd hK) fun i ↦ .comp hK (hp.fst hK) ((hv i).mono hy)) (hi y hy a ha)
  exact ⟨u, h' hy hp hu, h⟩

lemma allClosure : ∀ {n : ℕ} {φ : Semisentenceᵢ ℒₒᵣ n}, IsSelfRealizing q φ →
    IsSelfRealizing q (∀¹* φ)
  | 0, _, h => h
  | _ + 1, φ, h => allClosure (φ := ∀¹ φ) h.all

lemma and (hφ : IsSelfRealizing q φ) (hψ : IsSelfRealizing q ψ) :
    IsSelfRealizing q (φ ⋏ ψ) := by
  intro v
  obtain ⟨e₁, h₁⟩ := hφ v
  obtain ⟨e₂, h₂⟩ := hψ v
  use KleeneIndex.pair e₁ e₂
  intro K hK x z bv hz hv h
  obtain ⟨a, ha, h₁⟩ := h₁ hK hz hv h.1
  obtain ⟨b, hb, h₂⟩ := h₂ hK hz hv h.2
  obtain ⟨p, hp⟩ := exists_isPair hK ha.mem_right hb.mem_right
  exact ⟨p, ha.pair hK hb hp, (forces_realizer_and hp.mem).mpr ⟨a, b, hp, h₁, h₂⟩⟩

end

variable {φ ψ : ArithmeticSemisentence n}

private lemma or_of_sigma1 (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h₁ : IsSelfRealizing q φⁱ) (h₂ : IsSelfRealizing q ψⁱ) : IsSelfRealizing q (φ ⋎ ψ)ⁱ := by
  intro v
  obtain ⟨e₁, h₁⟩ := h₁ v
  obtain ⟨e₂, h₂⟩ := h₂ v
  obtain ⟨e, he⟩ := exists_computes_witness (φ := φ ⋎ ψ)
    (χ := .mkSigma (((“z. z = 0” : ArithmeticSemisentence 1) ⇜ ![#0] ⋏ φ ⇜ fun i ↦ #i.succ) ⋎
      ((“z. ¬z = 0” : ArithmeticSemisentence 1) ⇜ ![#0] ⋏ ψ ⇜ fun i ↦ #i.succ))
      (by simp [hφ, hψ])) (fun M _ _ b hb ↦ by
        replace hb : M ⊧/b φ ∨ M ⊧/b ψ := by simpa using hb
        have e (c : M) : (Semiterm.val (L := ℒₒᵣ) (c :> b) Empty.elim ∘ fun i ↦ #i.succ) = b := by
          ext i
          simp
        rcases hb with h | h
        · exact ⟨0, by simpa [Semiformula.eval_substs, e] using h⟩
        · exact ⟨1, by simpa [Semiformula.eval_substs, e] using h⟩) v
  use KleeneIndex.cases e (KleeneIndex.comp e₁ KleeneIndex.inl)
    (KleeneIndex.comp e₂ KleeneIndex.inr)
  intro K hK x z bv hz hv h
  obtain ⟨c, hc, h⟩ := he hK hz hv h
  have h₃ {θ : ArithmeticSemisentence 1} (h : x ⊩[c :> bv|Empty.elim] (θ ⇜ ![#0])ⁱ) :
      K.Holds x θ ![c] :=
    ⟨by simpa using hc.mem_right,
      (Forces.toIntuitionistic_subst_of_val_eq (by simp) (by simp)).mp h⟩
  have h₄ {θ : ArithmeticSemisentence n}
      (h : x ⊩[c :> bv|Empty.elim] (θ ⇜ fun i ↦ #i.succ)ⁱ) : x ⊩[bv|Empty.elim] θⁱ :=
    (Forces.toIntuitionistic_subst_of_val_eq (fun _ ↦ by simp) fun _ ↦ rfl).mp h
  rcases h with ⟨hc', h⟩ | ⟨hc', h⟩
  · obtain ⟨a, ha, h⟩ := h₁ hK hz hv (h₄ h)
    obtain ⟨u, d, hu, hp, hd⟩ := exists_computes_inl hK ha.mem_right
    exact ⟨u, hc.cases hK (.inl ⟨h₃ hc', ha.comp hK hu⟩),
      (forces_realizer_or hu.mem_right).mpr ⟨d, a, hp, .inl ⟨hd, h⟩⟩⟩
  · obtain ⟨a, ha, h⟩ := h₂ hK hz hv (h₄ h)
    obtain ⟨u, d, hu, hp, hd⟩ := exists_computes_inr hK ha.mem_right
    exact ⟨u, hc.cases hK (.inr ⟨h₃ hc', ha.comp hK hu⟩),
      (forces_realizer_or hu.mem_right).mpr ⟨d, a, hp, .inr ⟨hd, h⟩⟩⟩

private lemma exs_of_sigma1 {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (h : IsSelfRealizing q φⁱ) :
    IsSelfRealizing q (∃¹ φ)ⁱ := by
  intro v
  obtain ⟨e₁, he₁⟩ := exists_computes_witness (φ := ∃¹ φ) (χ := .mkSigma φ hφ)
    (fun M _ _ b hb ↦ by simpa using hb) v
  obtain ⟨e₂, he₂⟩ := h (e₁ :> v)
  use KleeneIndex.pair e₁ e₂
  intro K hK x z bv hz hv h
  obtain ⟨a, ha, h⟩ := he₁ hK hz hv h
  obtain ⟨b, hb, h⟩ := he₂ hK hz (Fin.cases ha hv) h
  obtain ⟨p, hp⟩ := exists_isPair hK ha.mem_right hb.mem_right
  exact ⟨p, ha.pair hK hb hp, (forces_realizer_exs hp.mem).mpr ⟨a, b, hp, h⟩⟩

/-- Realizers of the true instances of a `𝚺ᴬ₁` formula are computed from the values of its
variables. -/
@[grind .]
theorem of_sigma1 (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : IsSelfRealizing q φⁱ := by
  induction hφ using Bounding.Hierarchy.sigma₁_induction with
  | verum n => exact imply_of_isReflecting (fun _ h ↦ h.elim) falsum
  | falsum n => exact falsum
  | rel n k r v => exact rel r v
  | nrel n k r v => exact rel_imply falsum
  | and n φ ψ _ _ hφ hψ => exact hφ.and hψ
  | or n φ ψ h₁ h₂ hφ hψ => exact or_of_sigma1 h₁ h₂ hφ hψ
  | ball R hR n t φ h ih =>
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    rw [Semiformula.ball_eq, Semiformula.imp_eq, Semiformula.Operator.lt_def]
    exact .all <| or_of_sigma1 (.nrel _ _ _ _) h (rel_imply falsum) ih
  | exs n φ h ih => exact exs_of_sigma1 h ih
  | operator R hR n t =>
    change R ∈ ({Semiformula.Operator.LT.lt} : Set (Semiformula.Operator ℒₒᵣ 2)) at hR
    obtain rfl := Set.mem_singleton_iff.mp hR
    simpa [Semiformula.Operator.lt_def] using rel _ _

end IsSelfRealizing

end FFL.FirstOrder.Kripke.Structure
