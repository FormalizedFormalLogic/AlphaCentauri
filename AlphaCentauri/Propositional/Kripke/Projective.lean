module

public import AlphaCentauri.Propositional.Kripke.Pointed
public import AlphaCentauri.Propositional.Projective

/-!
# Projectivity and extensions of Kripke models

A formula is projective relative to a formula in the parameters iff its finite pointed models can be
extended from below, up to the values of the variables.

- [MP24v2]
- [Moj25v3]
-/

@[expose] public section

namespace FFL.Propositional

open Entailment Formula Kripke Kripke.Model Kripke.Model.World Kripke.PointedModel

universe w

section

variable {α κ ι : Type*} [DecidableEq α] {A B : Formula α} {X V : Finset α} {L : List (Finset α)}
  {M : Model κ α} {x y : M.World} {a : α}

/-- The substitution which makes the atoms of `X` in `V` as true as possible, and the others false,
where `A` fails. -/
private def stepSubstitution (A : Formula α) (X V : Finset α) : Substitution α α :=
  fun a ↦ if a ∈ V then A 🡒 #a else if a ∈ X then A ⋏ #a else #a

/-- The composition of `stepSubstitution A X V` for the `V` in `L`, of which the first acts first on
models. -/
private def iterSubstitution (A : Formula α) (X : Finset α) : List (Finset α) → Substitution α α
  | [] => .id
  | V :: L => iterSubstitution A X L ∘ stepSubstitution A X V

private lemma iterSubstitution_eq_atom (ha : a ∉ X) (hL : ∀ V ∈ L, V ⊆ X) :
    iterSubstitution A X L a = #a := by
  induction L with
  | nil => rfl
  | cons V L ih =>
    have h₁ : a ∉ V := fun h ↦ ha (hL V (by simp) h)
    simp [iterSubstitution, Substitution.comp, ih (by grind), stepSubstitution, ha, h₁]

private lemma forces_subst_cons : x ⊩ B⟦iterSubstitution A X (V :: L)⟧ ↔
    x ⊩[M.subst (stepSubstitution A X V)] B⟦iterSubstitution A X L⟧ := by
  rw [iterSubstitution, subst_comp, forces_subst]

private lemma forces_subst_stepSubstitution (hA : x ⊩ A) :
    x ⊩[M.subst (stepSubstitution A X V)] B ↔ x ⊩ B := by
  rw [forces_subst]
  nth_rw 2 [← subst_id (φ := B)]
  apply forces_subst_congr
  intro a
  constructor
  all_goals
    intro z Rxz
    have h₁ := hA.mono Rxz
    unfold stepSubstitution
    split_ifs <;> grind

private lemma forces_subst_iterSubstitution (hA : x ⊩ A) :
    x ⊩ B⟦iterSubstitution A X L⟧ ↔ x ⊩ B := by
  induction L generalizing M with
  | nil => rw [iterSubstitution, subst_id]
  | cons V L ih =>
    rw [forces_subst_cons, ih ((forces_subst_stepSubstitution hA).mpr hA),
      forces_subst_stepSubstitution hA]

/-- If `A` becomes true at `x` on the way, then the atoms in `X` true at `x` in the end belong to
some `V` in `L`. -/
private lemma exists_mem_of_forces (hA : ¬x ⊩ A) (hA' : x ⊩ A⟦iterSubstitution A X L⟧) :
    ∃ V ∈ L, ∀ a ∈ X, x ⊩ (#a)⟦iterSubstitution A X L⟧ → a ∈ V := by
  induction L generalizing M with
  | nil => exact absurd (by rwa [iterSubstitution, subst_id] at hA') hA
  | cons V L ih =>
    simp only [forces_subst_cons] at hA' ⊢
    by_cases h : x ⊩[M.subst (stepSubstitution A X V)] A
    · use V, by simp
      intro a ha h₁
      by_contra haV
      have h₂ := (forces_subst_iterSubstitution h).mp h₁
      simp only [forces_subst, subst_atom, stepSubstitution, haV, ha, ite_true, ite_false] at h₂
      exact hA h₂.left
    · obtain ⟨V', hV', h₁⟩ := ih h hA'
      exact ⟨V', by simp [hV'], h₁⟩

/-- `A` becomes true at `y` if it does at all worlds strictly above `y` and some model `P` of `A`
extends these worlds. -/
private lemma forces_of_extends {y' : ι → M.World} {Q : ι → PointedModel α} {P : PointedModel α}
    (hL : L.Pairwise fun V V' ↦ ¬V ⊂ V') (hLX : ∀ V ∈ L, V ⊆ X)
    (hy' : ∀ i, y ≼ y' i ∧ y' i ≠ y) (hy : ∀ z, y ≼ z → z = y ∨ ∃ i, y' i = z)
    (hQ : ∀ i B, Q i ⊧ B ↔ y' i ⊩ B⟦iterSubstitution A X L⟧) (hP : P.Extends Q) (hA : P ⊧ A)
    (hVL : V ∈ L) (hV : ∀ a ∈ X, P ⊧ #a ↔ a ∈ V)
    (hPy : ∀ a ∈ A.atoms, a ∉ X → (P ⊧ #a ↔ M y a)) :
    y ⊩ A⟦iterSubstitution A X L⟧ := by
  induction L generalizing M with
  | nil => simp at hVL
  | cons U L ih =>
    have h₁ : ∀ a ∈ A.atoms, a ∉ X → (P ⊧ #a ↔ (M.subst (stepSubstitution A X U)) y a) := by
      intro a ha haX
      have haU : a ∉ U := fun h ↦ haX (hLX U (by simp) h)
      rw [hPy a ha haX]
      simp [Model.subst, stepSubstitution, haX, haU, Val]
    simp only [forces_subst_cons] at hQ ⊢
    by_cases hVL' : V ∈ L
    · exact ih (M := M.subst (stepSubstitution A X U)) hL.of_cons (by grind) hy' hy hQ hVL' h₁
    obtain rfl : V = U := by grind
    have hVX : V ⊆ X := hLX V hVL
    suffices h : y ⊩[M.subst (stepSubstitution A X V)] A from
      (forces_subst_iterSubstitution h).mpr h
    by_cases hyA : y ⊩ A
    · exact (forces_subst_stepSubstitution hyA).mpr hyA
    have h₂ : ∀ i, y' i ⊩[M.subst (stepSubstitution A X V)] A := by
      intro i
      by_contra h
      obtain ⟨V', hV', h₃⟩ := exists_mem_of_forces h <| (hQ i A).mp (hP.models_of_models hA i)
      have h₄ : V ⊆ V' := by
        intro a ha
        apply h₃ a (hVX ha)
        exact (hQ i _).mp <| hP.models_of_models ((hV a (hVX ha)).mpr ha) i
      exact (List.pairwise_cons.mp hL).left V' hV' <|
        h₄.ssubset_of_ne (ne_of_mem_of_not_mem hV' hVL').symm
    have h₅ : PointedModel.Extends ⟨M.subst (stepSubstitution A X V), y⟩ Q := by
      use y'
      and_intros
      · exact fun i ↦ (hy' i).left
      · exact fun i B ↦ ((hQ i B).trans (forces_subst_iterSubstitution (h₂ i))).symm
      · intro z Rz
        rcases hy z Rz with h | ⟨i, h⟩
        · exact .inl (h ▸ M.rel_refl y)
        · exact .inr ⟨i, h ▸ M.rel_refl _⟩
    apply (h₅.models_congr hP _).mpr hA
    intro a ha
    by_cases haX : a ∈ X
    · rw [hV a haX]
      change y ⊩[M] stepSubstitution A X V a ↔ _
      by_cases haV : a ∈ V
      · simp only [stepSubstitution, haV, ite_true, iff_true]
        intro z Rz hz
        rcases hy z Rz with rfl | ⟨i, rfl⟩
        · exact absurd hz hyA
        · have h₆ := (hQ i #a).mp <| hP.models_of_models ((hV a haX).mpr haV) i
          rwa [forces_subst_iterSubstitution (h₂ i), forces_subst_stepSubstitution hz] at h₆
      · simp [stepSubstitution, haV, haX, hyA]
    · exact (h₁ a ha haX).symm

private lemma provable_imp_subst_of_extends {E : Formula α}
    (hL : L.Pairwise fun V V' ↦ ¬V ⊂ V') (hLX : ∀ V, V ∈ L ↔ V ⊆ X)
    (hsE : E⟦iterSubstitution A X L⟧ = E)
    (h : ∀ {n : ℕ} (Q : Fin n → PointedModel.{w} α) (P : PointedModel.{w} α),
      (∀ i, (Q i).IsFinite ∧ Q i ⊧ A) → P.IsFinite → P.Extends Q → P ⊧ E →
        ∃ P' : PointedModel.{w} α, P'.Extends Q ∧ P' ⊧ A ∧
          ∀ a ∈ A.atoms, a ∉ X → (P' ⊧ #a ↔ P ⊧ #a)) :
    𝐈𝐧𝐭 ⊢ E 🡒 A⟦iterSubstitution A X L⟧ := by
  classical
  apply Logic.Int.provable_iff_forall_finite_kripke.{_, w}.mpr
  intro κ M _ _ x y Rxy hE
  let _ : PartialOrder κ :=
    { le := M.Rel
      le_refl := M.rel_refl
      le_trans := fun _ _ _ ↦ M.rel_trans
      le_antisymm := Std.Antisymm.antisymm (r := M.Rel) }
  have : Finite κ := ‹Finite M.World›
  induction y using WellFoundedGT.induction with
  | ind y ih =>
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {z : κ // y < z}
  let y' : Fin n → κ := fun i ↦ (e.symm i).val
  let N := M.subst (iterSubstitution A X L)
  let Q : Fin n → PointedModel α := fun i ↦ ⟨N, y' i⟩
  have h₁ : ∀ i, y < y' i := fun i ↦ (e.symm i).prop
  have h₂ : ∀ z, y ≼ z → z = y ∨ ∃ i, y' i = z := by
    intro z Ryz
    by_cases hz : z = y
    · exact .inl hz
    · exact .inr ⟨e ⟨z, lt_of_le_of_ne Ryz (Ne.symm hz)⟩, by simp [y']⟩
  have h₃ : PointedModel.Extends ⟨N, y⟩ Q := by
    use y'
    and_intros
    · exact fun i ↦ (h₁ i).le
    · exact fun i B ↦ Iff.rfl
    · intro z Ryz
      rcases h₂ z Ryz with h | ⟨i, h⟩
      · exact .inl (h ▸ M.rel_refl y)
      · exact .inr ⟨i, h ▸ M.rel_refl _⟩
  have h₄ : ∀ i, (Q i).IsFinite ∧ Q i ⊧ A := by
    intro i
    have Ryz : y ≼ y' i := (h₁ i).le
    exact ⟨Set.toFinite _, forces_subst.mpr <| ih _ (h₁ i) (M.rel_trans Rxy Ryz) (hE.mono Ryz)⟩
  obtain ⟨P, hPQ, hPA, hP⟩ :=
    h Q ⟨N, y⟩ h₄ (Set.toFinite _) h₃ (forces_subst.mpr (hsE.symm ▸ hE))
  apply forces_of_extends hL (fun V hV ↦ (hLX V).mp hV) (fun i ↦ ⟨(h₁ i).le, (h₁ i).ne'⟩) h₂
    (fun i B ↦ forces_subst) hPQ hPA ((hLX _).mpr (X.filter_subset (P ⊧ #·))) (by simp +contextual)
  intro a ha haX
  rw [hP a ha haX]
  change y ⊩[M] iterSubstitution A X L a ↔ y ⊩[M] #a
  rw [iterSubstitution_eq_atom haX fun V hV ↦ (hLX V).mp hV]

private lemma exists_substitution_of_extends {E : Formula α} (hEX : ∀ a ∈ E.atoms, a ∉ X)
    (hAE : 𝐈𝐧𝐭 ⊢ A 🡒 E)
    (h : ∀ {n : ℕ} (Q : Fin n → PointedModel.{w} α) (P : PointedModel.{w} α),
      (∀ i, (Q i).IsFinite ∧ Q i ⊧ A) → P.IsFinite → P.Extends Q → P ⊧ E →
        ∃ P' : PointedModel.{w} α, P'.Extends Q ∧ P' ⊧ A ∧
          ∀ a ∈ A.atoms, a ∉ X → (P' ⊧ #a ↔ P ⊧ #a)) :
    ∃ s : Substitution α α, (∀ a ∉ X, s a = #a) ∧ (∀ a, 𝐈𝐧𝐭 ⊢ A 🡒 (#a 🡘 s a)) ∧
      𝐈𝐧𝐭 ⊢ A⟦s⟧ 🡘 E := by
  let L := X.powerset.toList.mergeSort fun V V' ↦ V'.card ≤ V.card
  have hL : L.Pairwise fun V V' ↦ ¬V ⊂ V' := by
    apply (List.pairwise_mergeSort _ _ _).imp
    · intro V V' h₁ h₂
      have h₃ := Finset.card_lt_card h₂
      grind
    · grind
    · grind
  have hLX : ∀ V, V ∈ L ↔ V ⊆ X := by simp [L]
  let s := iterSubstitution A X L
  have hs : ∀ a ∉ X, s a = #a := fun a ha ↦
    iterSubstitution_eq_atom ha fun V hV ↦ (hLX V).mp hV
  have hsE : E⟦s⟧ = E := (subst_congr fun a ha ↦ hs a (hEX a ha)).trans subst_id
  use s, hs
  constructor
  · intro a
    apply Logic.Int.provable_iff_forall_kripke.mpr
    intro κ M x y _ hA
    have h₁ : ∀ z, y ≼ z → (z ⊩ s a ↔ z ⊩ #a) := fun z Ryz ↦
      forces_subst_iterSubstitution (B := #a) (hA.mono Ryz)
    exact ⟨fun z Ryz ↦ (h₁ z Ryz).mpr, fun z Ryz ↦ (h₁ z Ryz).mp⟩
  · apply E_intro
    · simpa [hsE] using Logic.Int.provable_subst (s := s) hAE
    · exact provable_imp_subst_of_extends hL hLX hsE h

end

section

variable {ν π : Type*} {A : Formula (ν ⊕ π)} {E : Formula π}

/-- `A` is projective relative to `E` iff `A` implies `E` and, whenever a finite family of finite
pointed models of `A` is extended by a finite pointed model of `E`, it is extended by one of `A`
which agrees with it on the parameters.

- [MP24v2] -/
theorem exists_projectsTo_iff_extends :
    (∃ s, A.ProjectsTo s E) ↔ 𝐈𝐧𝐭 ⊢ A 🡒 E.ofParam ∧
      ∀ {n : ℕ} (Q : Fin n → PointedModel.{w} (ν ⊕ π)) (P : PointedModel.{w} (ν ⊕ π)),
        (∀ i, (Q i).IsFinite ∧ Q i ⊧ A) → P.IsFinite → P.Extends Q → P ⊧ E.ofParam →
          ∃ P' : PointedModel.{w} (ν ⊕ π), P'.IsFinite ∧ P'.Extends Q ∧ P' ⊧ A ∧
            ∀ a : π, P' ⊧ #(.inr a) ↔ P ⊧ #(.inr a) := by
  classical
  constructor
  · rintro ⟨s, h⟩
    use h.provable_imp_ofParam
    intro n Q P hQ hP hPQ hPE
    use P.subst s
    and_intros
    · exact hP
    · exact hPQ.subst fun i a ↦ models_of_provable_imp (h.provable_atom a) (hQ i).right
    · exact models_subst.mpr <| models_of_provable_imp (K_right h.subst) hPE
    · intro a
      simp [h.param]
  · rintro ⟨hAE, h⟩
    obtain ⟨s, hs, hA, hsE⟩ := exists_substitution_of_extends.{w}
      (X := A.atoms.toFinset.filter fun a ↦ a.isLeft) (by simp [Multiset.mem_bind]) hAE <| by
        intro n Q P hQ hP hPQ hPE
        obtain ⟨P', -, hP'Q, hP'A, hP'⟩ := h Q P hQ hP hPQ hPE
        use P', hP'Q, hP'A
        rintro (p | a) ha haX
        · simp [ha] at haX
        · exact hP' a
    exact ⟨s, by simp [hs], fun p ↦ hA _, hsE⟩

end

/-- `A` is projective iff every finite family of finite pointed models of `A` is extended by a
finite pointed model of `A`.

- [Moj25v3] -/
theorem projective_iff_extends {α : Type*} {A : Formula α} :
    A.Projective ↔ ∀ {n : ℕ} (Q : Fin n → PointedModel.{w} α),
      (∀ i, (Q i).IsFinite ∧ Q i ⊧ A) →
        ∃ P : PointedModel.{w} α, P.IsFinite ∧ P.Extends Q ∧ P ⊧ A := by
  classical
  constructor
  · rintro ⟨s, hsA, hs⟩ n Q hQ
    use (glue Q ∅ (by simp)).subst s
    and_intros
    · exact isFinite_subst.mpr <| IsFinite.glue fun i ↦ (hQ i).left
    · exact extends_glue.subst fun i a ↦
        models_of_provable_imp (hs a) (hQ i).right
    · exact models_subst.mpr <| Logic.Int.kripke_sound _ hsA _
  · intro h
    obtain ⟨s, -, hA, hs⟩ := exists_substitution_of_extends.{w}
      (X := A.atoms.toFinset) (E := ⊤) (by simp) (by simp) <| by
        intro n Q _ hQ _ _ _
        obtain ⟨P, -, hP, hPA⟩ := h Q hQ
        exact ⟨P, hP, hPA, by simp +contextual⟩
    exact ⟨s, K_right hs ⨀ Entailment.verum, hA⟩

end FFL.Propositional

end
