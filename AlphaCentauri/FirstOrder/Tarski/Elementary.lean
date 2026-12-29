module

public import AlphaCentauri.FirstOrder.Axiomatizability
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness
public import Foundation.Vorspiel.Computability
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.DirectedInverseSystem

/-!
# Elementary substructures
-/

@[expose] public section

namespace FFL.FirstOrder

open Semiformula Tarski.Structure

universe u v w

variable {L : Language} {ℬ : Bounding L} {M : Type u} {N : Type v} {K : Type w}
  [Tarski.Structure L M] [Tarski.Structure L N] [Tarski.Structure L K] {T : Theory L}

/-! ## Embeddings -/

namespace Tarski.Structure.Embedding

variable (L M) in
/-- The identity embedding. -/
@[refl]
protected def refl : M ↪ₛ[L] M where
  toFun := id
  func' _ _ := rfl
  rel' _ _ h := h
  toFun_inj := Function.injective_id
  rel_inv' _ _ h := h

@[simp]
lemma refl_apply (x : M) : Embedding.refl L M x = x := rfl

/-- The composition of embeddings. -/
@[trans]
protected def trans (ι : M ↪ₛ[L] N) (κ : N ↪ₛ[L] K) : M ↪ₛ[L] K where
  toFun := κ ∘ ι
  func' f v := by simp [HomClass.func ι, HomClass.func κ, Function.comp_def]
  rel' r v h := HomClass.rel κ r _ (HomClass.rel ι r v h)
  toFun_inj := (EmbeddingClass.map_inj κ).comp (EmbeddingClass.map_inj ι)
  rel_inv' r v h := EmbeddingClass.map_rel_inv ι r v (EmbeddingClass.map_rel_inv κ r _ h)

@[simp]
lemma trans_apply (ι : M ↪ₛ[L] N) (κ : N ↪ₛ[L] K) (x : M) : ι.trans κ x = κ (ι x) := rfl

end Tarski.Structure.Embedding

/-! ## Elementary substructures -/

section

/-- `ι` is `Γ`-elementary: every formula of `Γ` takes the same truth value at elements of
`M` as at their images.
- [Kay91, §2.2]
- [HP98, Definition IV.1.17] -/
def IsElementary (Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop) (ι : M ↪ₛ[L] N) : Prop :=
  ∀ {n : ℕ} {φ : Semiformula L ℕ n}, Γ φ → ∀ (e : Fin n → M) (f : ℕ → M),
    φ.Eval (ι ∘ e) (ι ∘ f) ↔ φ.Eval e f

/-- The Tarski–Vaught test: an embedding is elementary as soon as every formula with parameters
from `M` and a witness in `N` has a witness in `M`.
- [Kay91, Theorem 0.5] -/
theorem IsElementary.of_tarskiVaught (ι : M ↪ₛ[L] N)
    (witness : ∀ {n : ℕ} (φ : Semiformula L ℕ (n + 1)) (e : Fin n → M) (f : ℕ → M),
      (∃ x : N, φ.Eval (x :> ι ∘ e) (ι ∘ f)) → ∃ x : M, φ.Eval (ι x :> ι ∘ e) (ι ∘ f)) :
    IsElementary (fun _ ↦ True) ι := by
  intro n φ _ e f
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp
  | hrel r v => exact (eval_hom_iff_of_open ι (φ := rel r v) (by simp)).symm
  | hnrel r v => exact (eval_hom_iff_of_open ι (φ := nrel r v) (by simp)).symm
  | hand φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hor φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hall φ ih =>
    rw [eval_all, eval_all]
    constructor
    · intro h x
      exact (ih (x :> e)).mp <| by simpa [Matrix.comp_vecCons''] using h (ι x)
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨x, hx⟩ := witness (∼φ) e f <| by simpa using hn
      exact (by simpa using hx : ¬φ.Eval (ι x :> ι ∘ e) (ι ∘ f)) <| by
        simpa [Matrix.comp_vecCons''] using (ih (x :> e)).mpr (h x)
  | hexs φ ih =>
    rw [eval_ex, eval_ex]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := witness φ e f h
      use x, (ih (x :> e)).mp <| by simpa [Matrix.comp_vecCons''] using hx
    · rintro ⟨x, hx⟩
      use ι x
      simpa [Matrix.comp_vecCons''] using (ih (x :> e)).mpr hx

/-- An embedding is elementary as soon as it is elementary for the semisentences obtained from the
formulas of the class by rewriting. -/
lemma IsElementary.of_rew {Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop} {ι : M ↪ₛ[L] N}
    (h : ∀ {n k : ℕ} {φ : Semiformula L ℕ n}, Γ φ → ∀ (ω : Rew L ℕ n Empty k) (u : Fin k → M),
      N ⊧/(ι ∘ u) (ω ▹ φ) ↔ M ⊧/u (ω ▹ φ)) : IsElementary Γ ι := by
  intro n φ hφ e f
  let ω : Rew L ℕ n Empty (n + (φ.fvSup + 1)) :=
    Rew.bind (fun i ↦ #(i.castAdd _)) fun x ↦ #(Fin.natAdd n ⟨min x φ.fvSup, by omega⟩)
  have h₁ : Function.funEqOn φ.FVar? (fun x ↦ f (min x φ.fvSup)) f := by
    intro x hx
    simp [(lt_fvSup_of_fvar? hx).le]
  have h₂ : φ.Eval (ι ∘ e) (fun x ↦ ι (f (min x φ.fvSup))) ↔
      φ.Eval e (fun x ↦ f (min x φ.fvSup)) := by
    simpa [eval_rew, Function.comp_def, ω, -Fin.natAdd_mk] using
      h hφ ω (Fin.append e fun x ↦ f x)
  rwa [eval_iff_of_funEqOn φ h₁, eval_iff_of_funEqOn φ fun x hx ↦ congrArg ι (h₁ x hx)] at h₂

/-- A `Γ`-elementary embedding preserves the truth of the formulas whose free variables come from an
arbitrary type, as soon as renaming these to numbers gives a formula of `Γ`. -/
lemma IsElementary.eval_iff_of_rewriteMap [Nonempty M] {Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop}
    {ι : M ↪ₛ[L] N} (h : IsElementary Γ ι) {ξ : Type*} {n : ℕ} {φ : Semiformula L ξ n}
    (hφ : ∀ g : ξ → ℕ, Γ (Rew.rewriteMap g ▹ φ)) (e : Fin n → M) (f : ξ → M) :
    φ.Eval (ι ∘ e) (ι ∘ f) ↔ φ.Eval e f := by
  classical
  let g : ℕ → M := fun k ↦ (φ.fvarList.map f).getD k Classical.ofNonempty
  have h₁ : Function.funEqOn φ.FVar? (fun x ↦ g (φ.idxOfFVar x)) f := by
    intro x hx
    have := List.idxOf_lt_length_iff.mpr <| mem_fvarList_iff_fvar?.mpr hx
    simp [g, idxOfFVar, this]
  have h₂ := h (hφ φ.idxOfFVar) e g
  rw [eval_rewriteMap, eval_rewriteMap] at h₂
  exact (eval_iff_of_funEqOn φ fun x hx ↦ congrArg ι (h₁ x hx)).symm.trans <|
    h₂.trans <| eval_iff_of_funEqOn φ h₁

/-- If the image of `a` is the only element of `N` satisfying a formula with parameters from `M`,
then `a` is the only element of `M` satisfying it. -/
lemma IsElementary.eval_iff_eq [Nonempty M] {ι : M ↪ₛ[L] N} (h : IsElementary (fun _ ↦ True) ι)
    {ξ : Type*} {φ : Semiformula L ξ 1} {f : ξ → M} {a : M}
    (ha : ∀ y, φ.Eval ![y] (ι ∘ f) ↔ y = ι a) (x : M) : φ.Eval ![x] f ↔ x = a := by
  rw [← h.eval_iff_of_rewriteMap fun _ ↦ trivial, Matrix.comp_vecCons'', Matrix.empty_eq (ι ∘ ![]),
    ha, (EmbeddingClass.map_inj ι).eq_iff]

lemma IsElementary.models_iff [Nonempty M] [Nonempty N] {ι : M ↪ₛ[L] N}
    (h : IsElementary (fun _ ↦ True) ι) (σ : Sentence L) : N↓[L] ⊧ σ ↔ M↓[L] ⊧ σ := by
  rw [FFL.FirstOrder.models_iff, FFL.FirstOrder.models_iff]
  simpa [Matrix.empty_eq] using h (φ := Rewriting.emb σ) trivial ![] fun _ ↦ Classical.ofNonempty

lemma IsElementary.modelsTheory [Nonempty M] [Nonempty N] {ι : M ↪ₛ[L] N}
    (h : IsElementary (fun _ ↦ True) ι) [N↓[L] ⊧* T] : M↓[L] ⊧* T :=
  ⟨fun σ hσ ↦ (h.models_iff σ).mp <| Semantics.ModelsSet.models _ hσ⟩

/-- An elementary embedding of `M` preserves the truth of sentences with constants for a family `c`
of elements of `M`. -/
lemma IsElementary.strucOfTuple_models_iff [Nonempty M] [Nonempty N] {ι : M ↪ₛ[L] N}
    (h : IsElementary (fun _ ↦ True) ι) {ξ : Type*} (c : ξ → M)
    (σ : Sentence (L.add (Language.constant ξ))) :
    strucOfTuple N (ι ∘ c) ⊧ σ ↔ strucOfTuple M c ⊧ σ := by
  obtain ⟨φ, rfl⟩ := liftParameters_surjective σ
  have h₁ := h.eval_iff_of_rewriteMap (φ := φ) (fun _ ↦ trivial) ![] c
  rw [Matrix.empty_eq (ι ∘ ![])] at h₁
  exact (eval_strucOfTuple_liftParameters N _ φ _).trans <|
    h₁.trans (eval_strucOfTuple_liftParameters M c φ _).symm

/-- A `Γ`-elementary substructure: an embedding of `M` into `N` which is `Γ`-elementary.
- [Kay91, §2.2] -/
structure ElementarySubstructureOn (Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop)
    (M : Type u) (N : Type v) [Tarski.Structure L M] [Tarski.Structure L N] where
  emb : M ↪ₛ[L] N
  isElementary : IsElementary Γ emb

variable (L) in
/-- An elementary substructure.
- [Kay91, §0.1] -/
abbrev ElementarySubstructure (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] :=
  ElementarySubstructureOn (L := L) (fun _ ↦ True) M N

/-- A proper `Γ`-elementary substructure: a `Γ`-elementary substructure which is not
surjective. -/
structure ProperElementarySubstructureOn (Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop)
    (M : Type u) (N : Type v) [Tarski.Structure L M] [Tarski.Structure L N]
    extends ElementarySubstructureOn Γ M N where
  not_surjective : ¬Function.Surjective emb

variable (L) in
/-- A proper elementary substructure. -/
abbrev ProperElementarySubstructure (M : Type u) (N : Type v) [Tarski.Structure L M]
    [Tarski.Structure L N] :=
  ProperElementarySubstructureOn (L := L) (fun _ ↦ True) M N

@[inherit_doc ElementarySubstructureOn]
notation:50 M " ≼ₑ[" L "; " Γ "] " N => @ElementarySubstructureOn L Γ M N _ _

@[inherit_doc ProperElementarySubstructureOn]
notation:50 M " ≺ₑ[" L "; " Γ "] " N => @ProperElementarySubstructureOn L Γ M N _ _

@[inherit_doc]
notation:50 M " ≼ₑ[" L "] " N => ElementarySubstructure L M N

@[inherit_doc]
notation:50 M " ≺ₑ[" L "] " N => ProperElementarySubstructure L M N

variable {Γ Γ' : ∀ {n : ℕ}, Semiformula L ℕ n → Prop}

instance : CoeFun (M ≼ₑ[L; Γ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

instance : CoeFun (M ≺ₑ[L; Γ] N) (fun _ ↦ M → N) := ⟨fun e ↦ e.emb⟩

namespace ElementarySubstructureOn

variable (M Γ) in
/-- The identity `Γ`-elementary substructure. -/
@[refl]
protected def refl : M ≼ₑ[L; Γ] M where
  emb := .refl L M
  isElementary _ _ _ := Iff.rfl

@[simp]
lemma refl_apply (x : M) : ElementarySubstructureOn.refl M Γ x = x := rfl

/-- The composition of `Γ`-elementary substructures. -/
@[trans]
protected def trans (e₁ : M ≼ₑ[L; Γ] N) (e₂ : N ≼ₑ[L; Γ] K) : M ≼ₑ[L; Γ] K where
  emb := e₁.emb.trans e₂.emb
  isElementary hφ e f := (e₂.isElementary hφ (e₁ ∘ e) (e₁ ∘ f)).trans (e₁.isElementary hφ e f)

@[simp]
lemma trans_apply (e₁ : M ≼ₑ[L; Γ] N) (e₂ : N ≼ₑ[L; Γ] K) (x : M) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- A `Γ`-elementary substructure is `Γ'`-elementary for every `Γ'` contained in
`Γ`. -/
def mono (e : M ≼ₑ[L; Γ] N) (h : ∀ {n : ℕ} {φ : Semiformula L ℕ n}, Γ' φ → Γ φ) :
    M ≼ₑ[L; Γ'] N where
  emb := e.emb
  isElementary hφ := e.isElementary (h hφ)

end ElementarySubstructureOn

/-- A proper `Γ`-elementary substructure is proper `Γ'`-elementary for every `Γ'`
contained in `Γ`. -/
def ProperElementarySubstructureOn.mono (e : M ≺ₑ[L; Γ] N)
    (h : ∀ {n : ℕ} {φ : Semiformula L ℕ n}, Γ' φ → Γ φ) : M ≺ₑ[L; Γ'] N where
  toElementarySubstructureOn := e.toElementarySubstructureOn.mono h
  not_surjective := e.not_surjective

def Tarski.Structure.Iso.toElementarySubstructure (f : M ≃ₛ[L] N) : M ≼ₑ[L] N where
  emb := f.toEmbedding
  isElementary := by
    apply IsElementary.of_tarskiVaught
    intro n φ e g ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := f.toFun_bij.2 x
    use a, hx

/-- An embedding which is elementary after composition with an isomorphism is elementary. -/
lemma IsElementary.of_comp_iso {Γ : ∀ {n : ℕ}, Semiformula L ℕ n → Prop} {ι : M ↪ₛ[L] N}
    {κ : K ↪ₛ[L] N} (h : IsElementary Γ ι) (f : M ≃ₛ[L] K) (hf : ∀ x, κ (f x) = ι x) :
    IsElementary Γ κ := by
  intro n φ hφ e g
  obtain ⟨e, rfl⟩ := f.toFun_bij.2.comp_left e
  obtain ⟨g, rfl⟩ := f.toFun_bij.2.comp_left g
  have h₁ : κ ∘ f = ι := funext hf
  have h₂ := f.toElementarySubstructure.isElementary (φ := φ) trivial e g
  have h₃ := h hφ e g
  rw [← h₁] at h₃
  exact h₃.trans h₂.symm

lemma Tarski.Structure.ElementaryEquiv.of_elementarySubstructure [Nonempty M] [Nonempty N]
    (e : M ≼ₑ[L] N) : M ≡ₑ[L] N :=
  ⟨fun {σ} ↦ (IsElementary.models_iff e.isElementary σ).symm⟩

lemma Tarski.Structure.ElementaryEquiv.existsUnique_iff [Nonempty M] [Nonempty N] [L.Eq]
    [Tarski.Structure.Eq L M] [Tarski.Structure.Eq L N] [M ≡ₑ[L] N] (θ : Semisentence L 1) :
    (∃! x : M, M ⊧/![x] θ) ↔ ∃! y : N, N ⊧/![y] θ := by
  simpa [existsUnique, models_iff, ExistsUnique, Matrix.constant_eq_singleton] using
    ElementaryEquiv.models (L := L) (M₁ := M) (M₂ := N) (φ := ∃¹! θ)

/-- Let `e` be an elementary extension of ordered structures such that some element of `N` is above
every element of `M`. Such an element satisfying `θ`, a formula with parameters from `M`, exists if
and only if the elements of `M` satisfying `θ` are unbounded in `M`.
- [Kay91, Exercise 8.6] -/
theorem ElementarySubstructureOn.exists_above_eval_iff_unbounded [Nonempty M] [L.LT] [LT M]
    [Preorder N] [Tarski.Structure.LT L M] [Tarski.Structure.LT L N] {e : M ≼ₑ[L] N}
    (h : ∃ d, ∀ b, e b < d) {ξ : Type*} (θ : Semiformula L ξ 1) (f : ξ → M) :
    (∃ c, (∀ b, e b < c) ∧ θ.Eval ![c] (e ∘ f)) ↔ ∀ b, ∃ x, b < x ∧ θ.Eval ![x] f := by
  constructor
  · rintro ⟨c, hc, hθ⟩ b
    have h₁ : (∃ x, e b < x ∧ θ.Eval ![x] (e ∘ f)) ↔ ∃ x, b < x ∧ θ.Eval ![x] f := by
      simpa using IsElementary.eval_iff_of_rewriteMap e.isElementary (φ := “y. ∃ x, y < x ∧ !θ x”)
        (fun _ ↦ trivial) ![b] f
    exact h₁.mp ⟨c, hc b, hθ⟩
  · intro hθ
    obtain ⟨d, hd⟩ := h
    have h₁ : (∀ y, ∃ x, y < x ∧ θ.Eval ![x] (e ∘ f)) ↔ ∀ y, ∃ x, y < x ∧ θ.Eval ![x] f := by
      simpa using IsElementary.eval_iff_of_rewriteMap e.isElementary (φ := “∀ y, ∃ x, y < x ∧ !θ x”)
        (fun _ ↦ trivial) ![] f
    obtain ⟨c, hc, hθc⟩ := h₁.mpr hθ d
    exact ⟨c, fun b ↦ (hd b).trans hc, hθc⟩

end

/-! ## Conservative embeddings -/

section

/-- `ι` is conservative: every subset of `N` definable with parameters from `N` intersects `M` in a
set definable with parameters from `M`.
- [Kay91] -/
def IsConservativeEmbedding (ι : M ↪ₛ[L] N) : Prop :=
  ∀ P : N → Prop, (L-predicate P) → L-predicate fun x ↦ P (ι x)

lemma isConservativeEmbedding_iff {ι : M ↪ₛ[L] N} : IsConservativeEmbedding ι ↔
    ∀ φ : Semiformula L N 1, ∃ ψ : Semiformula L M 1, ∀ x, φ.Eval ![ι x] id ↔ ψ.Eval ![x] id := by
  constructor
  · intro h φ
    obtain ⟨ψ, hψ⟩ := h (fun y ↦ φ.Eval ![y] id) ⟨φ, fun v ↦ by simp [← Matrix.fun_eq_vec_one]⟩
    exact ⟨ψ, fun x ↦ (hψ ![x]).symm⟩
  · rintro h P ⟨φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := h φ
    use ψ
    intro v
    rw [Matrix.fun_eq_vec_one (v := v)]
    exact (hψ (v 0)).symm.trans <| hφ ![ι (v 0)]

end

/-! ## The Tarski–Vaught test for prenex formulas -/

section

variable {S : Type u} {M : Type v} [Tarski.Structure L S] [Tarski.Structure L M] (ι : S ↪ₛ[L] M)

lemma eval_ex_iff_of_witness {n : ℕ} {χ : Semiformula L ℕ (n + 1)} {e : Fin n → S} {f : ℕ → S}
    (witness : (∃ x : M, χ.Eval (x :> ι ∘ e) (ι ∘ f)) → ∃ x : S, χ.Eval (ι x :> ι ∘ e) (ι ∘ f))
    (h : ∀ x : S, χ.Eval (ι ∘ (x :> e)) (ι ∘ f) ↔ χ.Eval (x :> e) f) :
    (∃¹ χ).Eval (ι ∘ e) (ι ∘ f) ↔ (∃¹ χ).Eval e f := by
  simp only [eval_ex, Matrix.comp_vecCons''] at h ⊢
  constructor
  · intro h₁
    obtain ⟨x, hx⟩ := witness h₁
    use x, (h x).mp hx
  · rintro ⟨x, hx⟩
    use ι x, (h x).mpr hx

/-- The Tarski–Vaught test for prenex formulas: `ι` is elementary for the prenex `𝚺 m` and
`𝚷 m` formulas, `m ≤ s`, when bounded formulas are absolute along `ι` and every prenex `𝚷 m`
formula, `m < s`, with parameters from `S` and a witness in `M` has a witness in `S`.
- [HP98, Lemma IV.1.19] -/
lemma IsElementary.prenexHierarchyLE_of_tarskiVaught (s : ℕ)
    (bounded : IsElementary ℬ.Closure ι)
    (witness : ∀ m < s, ∀ {n : ℕ} (φ : ℬ.Prenex 𝚷 m ℕ (n + 1)) (e : Fin n → S) (f : ℕ → S),
      (∃ x : M, φ.val.Eval (x :> ι ∘ e) (ι ∘ f)) → ∃ x : S, φ.val.Eval (ι x :> ι ∘ e) (ι ∘ f)) :
    IsElementary (ℬ.PrenexHierarchyLE s) ι := by
  suffices ∀ {Γ : Polarity} {m n : ℕ} (φ : ℬ.Prenex Γ m ℕ n), m ≤ s →
      ∀ (e : Fin n → S) (f : ℕ → S), φ.val.Eval (ι ∘ e) (ι ∘ f) ↔ φ.val.Eval e f by
    rintro n _ ⟨m, hm, Γ, φ, rfl⟩
    exact this φ hm
  intro Γ m n φ hm
  induction m generalizing Γ n with
  | zero => exact bounded φ.matrix.bounded
  | succ m ih =>
    intro e f
    rcases Γ
    · rw [Bounding.Prenex.val_sigmaInv]
      exact eval_ex_iff_of_witness ι (witness m (by omega) φ.sigmaInv e f)
        fun x ↦ ih φ.sigmaInv (by omega) (x :> e) f
    · let ψ : ℬ.Prenex 𝚷 m ℕ (n + 1) := φ.piInv.neg
      have h : ψ.val = ∼φ.piInv.val := φ.piInv.val_neg
      simpa [h] using (eval_ex_iff_of_witness ι (witness m (by omega) ψ e f)
        fun x ↦ ih ψ (by omega) (x :> e) f).not

/-- If `κ` is elementary for the prenex formulas of level at most `s` and `ι.trans κ` for those of
level at most `s + 1`, then so is `ι` for those of level at most `s + 1`. -/
lemma IsElementary.prenexHierarchyLE_succ_of_trans {K : Type w} [Tarski.Structure L K]
    {ι : S ↪ₛ[L] M} {κ : M ↪ₛ[L] K} {s : ℕ} (hκ : IsElementary (ℬ.PrenexHierarchyLE s) κ)
    (h : IsElementary (ℬ.PrenexHierarchyLE (s + 1)) (ι.trans κ)) :
    IsElementary (ℬ.PrenexHierarchyLE (s + 1)) ι := by
  have hι : IsElementary (ℬ.PrenexHierarchyLE s) ι := by
    rintro n φ ⟨m, hm, hφ⟩ e f
    exact (hκ ⟨m, hm, hφ⟩ _ _).symm.trans <| h ⟨m, hm.trans s.le_succ, hφ⟩ e f
  apply IsElementary.prenexHierarchyLE_of_tarskiVaught
  · intro n φ hφ
    exact hι ⟨0, s.zero_le, 𝚷, Bounding.PrenexHierarchy.zero_iff_bounded.mpr hφ⟩
  · rintro m hm n φ e f ⟨x, hx⟩
    have hφ : ℬ.PrenexHierarchyLE s φ.val := ⟨m, by omega, 𝚷, φ.val_prenexHierarchy⟩
    replace hx := (hκ hφ (x :> ι ∘ e) (ι ∘ f)).mpr hx
    rw [Matrix.comp_vecCons''] at hx
    obtain ⟨y, hy⟩ := (φ.models_sigma e).mp <|
      (h ⟨m + 1, hm, 𝚺, φ.sigma.val_prenexHierarchy⟩ e f).mp <| (φ.models_sigma _).mpr ⟨κ x, hx⟩
    exact ⟨y, by simpa [Matrix.comp_vecCons''] using (hι hφ (y :> e) f).mpr hy⟩

/-- The Tarski–Vaught test for bounded formulas: bounded formulas are absolute along `ι` as soon as
every bounded formula with parameters from `S` and a witness in `M` has a witness in `S`. -/
lemma IsElementary.bounded_of_tarskiVaught [L.LT]
    (witness : ∀ {n : ℕ} {φ : Semiformula L ℕ (n + 1)}, ℬ[<, L].Closure φ →
      ∀ (e : Fin n → S) (f : ℕ → S),
        (∃ x : M, φ.Eval (x :> ι ∘ e) (ι ∘ f)) → ∃ x : S, φ.Eval (ι x :> ι ∘ e) (ι ∘ f)) :
    IsElementary ℬ[<, L].Closure ι := by
  intro n φ hφ
  induction hφ using Bounding.Closure.induction_open with
  | isOpen n φ hφ =>
    intro _ _
    exact (eval_hom_iff_of_open ι hφ).symm
  | and n φ ψ _ _ ihφ ihψ =>
    intro e f
    simp [ihφ e f, ihψ e f]
  | or n φ ψ _ _ ihφ ihψ =>
    intro e f
    simp [ihφ e f, ihψ e f]
  | ball n t θ hθ ih =>
    intro e f
    have hχ : ℬ[<, L].Closure (“#0 < !!(Rew.bShift t)” ⋏ ∼θ) := .and (.of_open (by simp)) hθ.neg
    simpa [ball] using (eval_ex_iff_of_witness ι (witness hχ e f) fun x ↦ by
      simpa using and_congr (eval_hom_iff_of_open ι (φ := “#0 < !!(Rew.bShift t)”)
        (e₁ := x :> e) (ε₁ := f) (by simp)).symm (ih (x :> e) f).not).not
  | bex n t θ hθ ih =>
    intro e f
    have hχ : ℬ[<, L].Closure (“#0 < !!(Rew.bShift t)” ⋏ θ) := .and (.of_open (by simp)) hθ
    exact eval_ex_iff_of_witness ι (witness hχ e f) fun x ↦ by
      simpa using and_congr (eval_hom_iff_of_open ι (φ := “#0 < !!(Rew.bShift t)”)
        (e₁ := x :> e) (ε₁ := f) (by simp)).symm (ih (x :> e) f)

end

/-! ## Elementary chains -/

section

variable (L : Language) in
/-- A countable elementary chain: a sequence of `L`-structures
`chain 0 ≼ₑ[L] chain 1 ≼ₑ[L] chain 2 ≼ₑ[L] ⋯`.
- [Kay91, Lemma 0.6] -/
structure ElementaryChain where
  chain : ℕ → Type u
  [inst : ∀ n, Tarski.Structure L (chain n)]
  step : ∀ n, chain n ≼ₑ[L] chain (n + 1)

namespace ElementaryChain

attribute [instance] inst

instance : CoeFun (ElementaryChain.{u} L) fun _ ↦ ℕ → Type u := ⟨chain⟩

variable (c : ElementaryChain.{u} L) {k l m n : ℕ}

/-- The elementary substructure `c m ≼ₑ[L] c n` of the steps from `m` to `n`. -/
def map (h : m ≤ n) : c m ≼ₑ[L] c n :=
  Nat.leRecOn h (fun e ↦ e.trans (c.step _)) (.refl _ _)

@[simp]
lemma map_self (x : c m) : c.map le_rfl x = x := by
  simp [map, Nat.leRecOn_self]

lemma map_succ (h : m ≤ n) (x : c m) :
    c.map (h.trans n.le_succ) x = c.step n (c.map h x) := by
  simp [map, Nat.leRecOn_succ h]

@[simp]
lemma map_map (h₁ : l ≤ m) (h₂ : m ≤ n) (x : c l) :
    c.map h₂ (c.map h₁ x) = c.map (h₁.trans h₂) x := by
  induction n, h₂ using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [map_succ c h, ih, ← map_succ]

instance : DirectedSystem c fun _ _ h ↦ (c.map h).emb where
  map_self _ := c.map_self
  map_map _ _ _ := c.map_map

/-- The union of an elementary chain.
- [Kay91, Lemma 0.6] -/
abbrev Union : Type u := DirectLimit c fun _ _ h ↦ (c.map h).emb

lemma mk_eq_mk_iff {x : c m} {y : c n} (hm : m ≤ k) (hn : n ≤ k) :
    (⟦⟨m, x⟩⟧ : c.Union) = ⟦⟨n, y⟩⟧ ↔ c.map hm x = c.map hn y := by
  constructor
  · intro h
    obtain ⟨j, hmj, hnj, hj⟩ := Quotient.exact h
    apply EmbeddingClass.map_inj (c.map (le_max_left k j)).emb
    rw [map_map, map_map, ← c.map_map hmj (le_max_right k j), ← c.map_map hnj (le_max_right k j)]
    exact congrArg _ hj
  · intro h
    rw [← DirectLimit.mk_apply m k x hm, ← DirectLimit.mk_apply n k y hn]
    exact congrArg (fun z : c k ↦ (⟦⟨k, z⟩⟧ : c.Union)) h

/-- A stage of the chain at which finitely many elements of its union all appear. -/
noncomputable def stage (v : Fin k → c.Union) : ℕ := Finset.univ.sup fun i ↦ (v i).out.1

/-- Finitely many elements of the union, as elements of a common stage. -/
noncomputable def lift (v : Fin k → c.Union) (i : Fin k) : c (c.stage v) :=
  c.map (Finset.le_sup (f := fun i ↦ (v i).out.1) (Finset.mem_univ i)) (v i).out.2

lemma mk_lift (v : Fin k → c.Union) (i : Fin k) : (⟦⟨c.stage v, c.lift v i⟩⟧ : c.Union) = v i :=
  (DirectLimit.mk_apply _ _ _ _).trans (Quotient.out_eq (v i))

noncomputable instance : Tarski.Structure L c.Union where
  func _ f v := ⟦⟨c.stage v, func f (c.lift v)⟩⟧
  rel _ r v := rel r (c.lift v)

lemma func_mk (f : L.Func k) (w : Fin k → c n) :
    func f (fun i ↦ (⟦⟨n, w i⟩⟧ : c.Union)) = ⟦⟨n, func f w⟩⟧ := by
  let v : Fin k → c.Union := fun i ↦ ⟦⟨n, w i⟩⟧
  have hs := le_max_left (c.stage v) n
  have hn := le_max_right (c.stage v) n
  change (⟦⟨c.stage v, func f (c.lift v)⟩⟧ : c.Union) = _
  rw [c.mk_eq_mk_iff hs hn, HomClass.func, HomClass.func]
  congr 1
  funext i
  exact (c.mk_eq_mk_iff hs hn).mp (c.mk_lift v i)

lemma rel_mk (r : L.Rel k) (w : Fin k → c n) :
    rel r (fun i ↦ (⟦⟨n, w i⟩⟧ : c.Union)) ↔ rel r w := by
  let v : Fin k → c.Union := fun i ↦ ⟦⟨n, w i⟩⟧
  have hs := le_max_left (c.stage v) n
  have hn := le_max_right (c.stage v) n
  change rel r (c.lift v) ↔ _
  rw [← EmbeddingClass.rel (c.map hs).emb r (c.lift v), ← EmbeddingClass.rel (c.map hn).emb r w]
  congr! 1
  funext i
  exact (c.mk_eq_mk_iff hs hn).mp (c.mk_lift v i)

/-- The embedding of `c n` into the union of the chain. -/
noncomputable def of (n : ℕ) : c n ↪ₛ[L] c.Union where
  toFun x := ⟦⟨n, x⟩⟧
  func' f v := (c.func_mk f v).symm
  rel' r v h := (c.rel_mk r v).mpr h
  toFun_inj := DirectLimit.mk_injective _ (fun _ _ _ ↦ EmbeddingClass.map_inj _) n
  rel_inv' r v h := (c.rel_mk r v).mp h

@[simp]
lemma of_map (h : m ≤ n) (x : c m) : c.of n (c.map h x) = c.of m x :=
  DirectLimit.mk_apply ..

@[simp]
lemma of_comp_map (h : m ≤ n) : c.of n ∘ c.map h = c.of m := funext (c.of_map h)

lemma exists_eq_of_le (n : ℕ) (y : c.Union) : ∃ m, ∃ _ : n ≤ m, ∃ x, y = c.of m x := by
  obtain ⟨m, x, rfl⟩ := DirectLimit.exists_eq_mk _ y
  use max n m, le_max_left n m, c.map (le_max_right n m) x
  exact (c.of_map _ x).symm

/-- The elementary chain theorem: the union of an elementary chain is an elementary extension of
each structure in the chain.
- [Kay91, Lemma 0.6] -/
theorem isElementary_of (n : ℕ) : IsElementary (fun _ ↦ True) (c.of n) := by
  suffices ∀ {k} (φ : Semiformula L ℕ k) (n : ℕ) (e : Fin k → c n) (f : ℕ → c n),
      φ.Eval (c.of n ∘ e) (c.of n ∘ f) ↔ φ.Eval e f from fun {_ φ} _ ↦ this φ n
  intro k φ
  induction φ using Semiformula.rec' with
  | hverum | hfalsum => simp
  | hrel r v | hnrel r v => intro n e f; exact (eval_hom_iff_of_open (c.of n) (by simp)).symm
  | hand φ ψ ihφ ihψ | hor φ ψ ihφ ihψ => intro n e f; simp [ihφ, ihψ]
  | hall φ ih =>
    intro n e f
    rw [eval_all, eval_all]
    constructor
    · intro h x
      exact (ih n (x :> e) f).mp (by simpa [Matrix.comp_vecCons''] using h (c.of n x))
    · intro h y
      obtain ⟨m, hn, x, rfl⟩ := c.exists_eq_of_le n y
      have h₁ := ((c.map hn).isElementary (φ := ∀¹ φ) trivial e f).mpr (by simpa using h)
      simpa [Matrix.comp_vecCons'', ← Function.comp_assoc] using
        (ih m (x :> c.map hn ∘ e) (c.map hn ∘ f)).mpr (eval_all.mp h₁ x)
  | hexs φ ih =>
    intro n e f
    rw [eval_ex, eval_ex]
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨m, hn, x, rfl⟩ := c.exists_eq_of_le n y
      have h₁ := (ih m (x :> c.map hn ∘ e) (c.map hn ∘ f)).mp
        (by simpa [Matrix.comp_vecCons'', ← Function.comp_assoc] using h)
      simpa using ((c.map hn).isElementary (φ := ∃¹ φ) trivial e f).mp (eval_ex.mpr ⟨_, h₁⟩)
    · rintro ⟨x, h⟩
      use c.of n x
      simpa [Matrix.comp_vecCons''] using (ih n (x :> e) f).mpr h

/-- Each structure in an elementary chain is an elementary substructure of its union. -/
noncomputable def toUnion (n : ℕ) : c n ≼ₑ[L] c.Union where
  emb := c.of n
  isElementary := c.isElementary_of n

end ElementaryChain

end

end FFL.FirstOrder
