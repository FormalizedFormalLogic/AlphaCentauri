module

public import AlphaCentauri.FirstOrder.Arithmetic.PA.Recursion
public import AlphaCentauri.FirstOrder.Tarski.DefinableStructure

/-!
# The embedding of a model of `𝗣𝗔` into a definable model of `𝗣𝗔⁻`

A model of `𝗣𝗔⁻` definable in a model `M` of `𝗣𝗔` contains a copy of `M`, and the embedding is the
only homomorphism definable in `M`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder

/-- A structure for `ℒₒᵣ` with true equality is the structure of an `ORingStructure`. -/
lemma Arithmetic.exists_standardModel_eq {N : Type*} (s : Tarski.Structure ℒₒᵣ N)
    [Tarski.Structure.Eq ℒₒᵣ N] : ∃ o : ORingStructure N, s = @Arithmetic.standardModel N o := by
  let o : ORingStructure N :=
    { zero := s.func Language.Zero.zero ![]
      one := s.func Language.One.one ![]
      add := fun a b ↦ s.func Language.Add.add ![a, b]
      mul := fun a b ↦ s.func Language.Mul.mul ![a, b]
      lt := fun a b ↦ s.rel Language.LT.lt ![a, b] }
  use o
  apply Tarski.Structure.ext
  · funext k f v
    cases f
    · exact congrArg _ (Matrix.empty_eq v)
    · exact congrArg _ (Matrix.empty_eq v)
    · exact congrArg _ (Matrix.fun_eq_vec_two v)
    · exact congrArg _ (Matrix.fun_eq_vec_two v)
  · funext k R v
    cases R
    · apply propext
      change Tarski.Structure.rel (Language.Eq.eq : (ℒₒᵣ).Rel 2) v ↔ v 0 = v 1
      simp
    · exact congrArg _ (Matrix.fun_eq_vec_two v)

namespace DefinableNaming

open Arithmetic

variable {M N : Type*} [ORingStructure M] [ORingStructure N]
  {ι : N → M} (hι : DefinableNaming ℒₒᵣ ℒₒᵣ ι) {k l : ℕ}
include hι

/-- If `e` is definable, what is definable in `N` is definable in `M` on the values of `e`. -/
lemma definable_comp {e : M → N} (he : ℒₒᵣ-function₁ (ι ∘ e)) {P : (Fin k → N) → Prop}
    (hP : (ℒₒᵣ).Definable P) {g : Fin k → (Fin l → M) → M}
    (hg : ∀ i, (ℒₒᵣ).DefinableFunction (g i)) :
    (ℒₒᵣ).Definable fun v ↦ P fun i ↦ e (g i v) := by
  obtain ⟨Q, hQ, hQ'⟩ := hι.exists_definable_iff hP
  apply (hQ.substitution (f := fun i v ↦ ι (e (g i v))) fun i ↦
    Language.DefinableFunction₁.comp (F := ι ∘ e) (hg i)).of_iff
  exact fun v ↦ (hQ' _).symm

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

private lemma exists_succ : ∃ e : M → N, (ℒₒᵣ-function₁ (ι ∘ e)) ∧ e 0 = 0 ∧
    ∀ a, e (a + 1) = e a + 1 := by
  classical
  let S : M → M := Function.extend ι (fun a ↦ ι (a + 1)) id
  have hS : ∀ a, S (ι a) = ι (a + 1) := hι.injective.extend_apply _ _
  have hr := hι.range
  have h₁ : ℒₒᵣ-function₁ S := by
    have h₂ : (ℒₒᵣ).Definable fun v : Fin 2 → N ↦ v 0 = v 1 + 1 := by definability
    apply ((hι.definable_image h₂).or <|
      (hr.retraction ![1]).not.and <| .retraction .eq ![0, 1]).of_iff
    intro v
    by_cases hv : v 1 ∈ Set.range ι
    · obtain ⟨a, ha⟩ := hv
      have h₃ : v = v 0 :> ι ∘ ![a] := by
        rw [Matrix.fun_eq_vec_two v]
        simp [ha]
      rw [h₃, hι.image_cons_iff]
      simp [hS, eq_comm]
    · have h₃ : ∀ u : Fin 2 → N, ι ∘ u ≠ v := fun u hu ↦ hv ⟨u 1, congrFun hu 1⟩
      simp [S, hv, h₃, Function.extend_apply' _ _ _ hv]
  obtain ⟨f, hf, h₀, hs⟩ := Peano.exists_iterate h₁ (ι 0)
  have h₂ : ∀ a, f a ∈ Set.range ι := by
    intro a
    induction a using Peano.succ_induction with
    | hP =>
      exact Language.DefinablePred.comp (P := (· ∈ Set.range ι)) <|
        Language.DefinableFunction₁.comp (F := f) (.projection 0)
    | zero => exact h₀ ▸ Set.mem_range_self 0
    | succ a ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨b + 1, by rw [hs, ← hb, hS]⟩
  choose e he using h₂
  obtain rfl : ι ∘ e = f := funext he
  exact ⟨e, hf, hι.injective h₀, fun a ↦ hι.injective <| (hs a).trans <| hS _⟩

/-- A model `M` of `𝗣𝗔` embeds definably into every model of `𝗣𝗔⁻` definable in `M`.

- [Tro73] -/
theorem exists_embedding : ∃ e : M ↪ₛ[ℒₒᵣ] N, ℒₒᵣ-function₁ (ι ∘ e) := by
  obtain ⟨e, he, h₀, hs⟩ := hι.exists_succ
  have hadd : ∀ a b, e (a + b) = e a + e b := by
    intro a b
    induction b using Peano.succ_induction with
    | hP =>
      exact hι.definable_comp he (P := fun u : Fin 3 → N ↦ u 0 = u 1 + u 2) (by definability)
        (g := ![fun v ↦ a + v 0, fun _ ↦ a, fun v ↦ v 0]) <| by
          simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          exact ⟨by definability, by definability, by definability, finZeroElim⟩
    | zero => simp [h₀]
    | succ b ih => rw [← add_assoc, hs, hs, ih, add_assoc]
  have hmul : ∀ a b, e (a * b) = e a * e b := by
    intro a b
    induction b using Peano.succ_induction with
    | hP =>
      exact hι.definable_comp he (P := fun u : Fin 3 → N ↦ u 0 = u 1 * u 2) (by definability)
        (g := ![fun v ↦ a * v 0, fun _ ↦ a, fun v ↦ v 0]) <| by
          simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          exact ⟨by definability, by definability, by definability, finZeroElim⟩
    | zero => simp [h₀]
    | succ b ih => rw [mul_add_one, hadd, hs, ih, mul_add_one]
  have h₁ : e 1 = 1 := by simpa [h₀] using hs 0
  have hlt : StrictMono e := by
    intro a b hab
    obtain ⟨c, rfl⟩ := exists_add_of_le (succ_le_iff_lt.mpr hab)
    rw [hadd, hs]
    exact (lt_add_one _).trans_le le_self_add
  exact ⟨{
    toFun := e
    func' f v := by
      cases f
      · exact h₀
      · exact h₁
      · exact hadd _ _
      · exact hmul _ _
    rel' r v := by
      cases r
      · exact congrArg e
      · exact fun h ↦ hlt h
    toFun_inj := hlt.injective
    rel_inv' r v := by
      cases r
      · exact fun h ↦ hlt.injective h
      · exact hlt.lt_iff_lt.mp }, he⟩

/-- The definable embedding of a model of `𝗣𝗔` into a model of `𝗣𝗔⁻` definable in it. -/
noncomputable def embedding : M ↪ₛ[ℒₒᵣ] N := hι.exists_embedding.choose

lemma definable_embedding : ℒₒᵣ-function₁ (ι ∘ hι.embedding) := hι.exists_embedding.choose_spec

/-- The embedding is the only homomorphism of `M` into `N` that is definable in `M`. -/
lemma eq_embedding {e : M →ₛ[ℒₒᵣ] N} (he : ℒₒᵣ-function₁ (ι ∘ e)) (a : M) :
    e a = hι.embedding a := by
  have h₀ : ∀ e : M →ₛ[ℒₒᵣ] N, e 0 = 0 := fun e ↦
    Tarski.Structure.HomClass.map_func e Language.Zero.zero ![]
  have h₁ : ∀ e : M →ₛ[ℒₒᵣ] N, e 1 = 1 := fun e ↦
    Tarski.Structure.HomClass.map_func e Language.One.one ![]
  have hs : ∀ (e : M →ₛ[ℒₒᵣ] N) a, e (a + 1) = e a + 1 := by
    intro e a
    exact (Tarski.Structure.HomClass.map_func e Language.Add.add ![a, 1]).trans <|
      congrArg (e a + ·) (h₁ e)
  have he' := hι.definable_embedding
  apply hι.injective
  induction a using Peano.succ_induction with
  | hP =>
    exact Language.DefinableRel.comp (L := ℒₒᵣ) (P := Eq)
      (Language.DefinableFunction₁.comp (F := ι ∘ e) (.projection 0))
      (Language.DefinableFunction₁.comp (F := ι ∘ hι.embedding) (.projection 0))
  | zero => exact congrArg ι <| (h₀ e).trans (h₀ hι.embedding.toHom).symm
  | succ a ih =>
    apply congrArg ι
    exact (hs e a).trans <| (congrArg (· + 1) (hι.injective ih)).trans
      (hs hι.embedding.toHom a).symm

end DefinableNaming

end FFL.FirstOrder
