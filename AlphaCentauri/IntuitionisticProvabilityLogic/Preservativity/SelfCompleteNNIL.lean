module

public import AlphaCentauri.IntuitionisticProvabilityLogic.ExtensiblyComplete
public import AlphaCentauri.IntuitionisticProvabilityLogic.NNIL
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.Calculus
public import AlphaCentauri.IntuitionisticProvabilityLogic.Preservativity.PrimeFactorization

/-!
# Prime factorization of self-complete `NNIL` formulas

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe w

/-! ### Formulas with the extension property -/

namespace Formula

variable {α : Type*}

/-- Every non-empty finite family of rooted models in `𝓜` whose roots force `A` extends, together
with a finite family of further rooted models, by a new root that forces `A` to a model in `𝓜`.

- [Moj22] -/
def HasExtensionProperty (𝓜 : ModelClass.{w} α) (A : Formula α) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] [Nonempty ι] {κ : ι → Type w} {K : ∀ i, Model (κ i) α}
    {r : ∀ i, (K i).World}, (∀ i, 𝓜 (K i)) → (∀ i, IsRoot (r i)) → (∀ i, r i ⊩ A) →
    ∃ (ι' : Type) (_ : Finite ι') (κ' : ι' → Type w) (K' : ∀ j, Model (κ' j) α)
      (r' : ∀ j, (K' j).World) (v : Set α) (hv : ∀ a ∈ v, ∀ i, K i (r i) a),
      (∀ j, IsRoot (r' j)) ∧ 𝓜 (rootedSum K r K' r' v hv) ∧
        rootedSum.root ⊩[rootedSum K r K' r' v hv] A

end Formula

namespace Logic

/-! ### Components -/

/-- The formula `⋀Γ ⋏ ⋀(Δ.map fun p ↦ p.1 🡒 p.2)` is a component: `Γ` consists of atoms, boxed
formulas and `⊥`, and the antecedents of the implications in `Δ` are built from such formulas by `⋏`
and `⋎` and do not follow from `Γ` in `T`. [Moj22] asks that the antecedents are atoms or boxed
formulas and that the formula is in `NNIL`.

- [Moj22] -/
structure IsComponent {α : Type*} (T : Logic α) (Γ : List (Formula α))
    (Δ : List (Formula α × Formula α)) : Prop where
  mem_atomsOrBoxes : ∀ A ∈ Γ, A ∈ atomsOrBoxes
  impModalized : ∀ p ∈ Δ, p.1.ImpModalized
  unprovable : ∀ p ∈ Δ, T ⊬ ⋀Γ 🡒 p.1

variable {ν π : Type*} {T : Logic (ν ⊕ π)} {𝓜 : ModelClass.{w} (ν ⊕ π)}

section

variable {α : Type*} {T : Logic α} {A B : Formula α}

private lemma exists_forall_not_forces [Entailment.Minimal T] (hB : B.ImpModalized)
    (h : T ⊬ A 🡒 B) : ∃ l : List (Formula α), (∀ C ∈ l, T ⊬ A 🡒 □C) ∧
      ∀ ⦃κ : Type w⦄ {K : Model κ α} {x : K.World}, (∀ a, K x a → T ⊢ A 🡒 atom a) →
        (∀ C ∈ l, x ⊮ □C) → x ⊮ B := by
  induction B with
  | atom a => exact ⟨[], by simp, fun _ _ _ hx _ ha ↦ h <| hx a ha⟩
  | falsum => exact ⟨[], by simp, fun _ _ _ _ _ ↦ id⟩
  | and B C ihB ihC =>
    by_cases hAB : T ⊢ A 🡒 B
    · obtain ⟨l, hl, h₁⟩ := ihC hB.2 fun hAC ↦ h <| CK_of_C_of_C hAB hAC
      exact ⟨l, hl, fun _ _ _ hx hx' h₂ ↦ h₁ hx hx' h₂.2⟩
    · obtain ⟨l, hl, h₁⟩ := ihB hB.1 hAB
      exact ⟨l, hl, fun _ _ _ hx hx' h₂ ↦ h₁ hx hx' h₂.1⟩
  | or B C ihB ihC =>
    obtain ⟨l₁, hl₁, h₁⟩ := ihB hB.1 fun h' ↦ h <| C_trans h' or₁
    obtain ⟨l₂, hl₂, h₂⟩ := ihC hB.2 fun h' ↦ h <| C_trans h' or₂
    use l₁ ++ l₂
    grind
  | imp => exact hB.elim
  | box B => exact ⟨[B], by simpa using h, by simp⟩

end

private lemma exists_forall_forces_iff {V : Set ν} {θ : VarSubstitution ν π}
    {X : List (Formula (ν ⊕ π))} (hX : ∀ A ∈ X, A.IsNNIL ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) :
    ∃ A : Formula (ν ⊕ π), (A.IsNNIL ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) ∧
      ∀ ⦃κ : Type w⦄ {K : Model κ (ν ⊕ π)} {x : K.World},
        x ⊩ A.gödelTranslation.substVar θ ↔ ∀ B ∈ X, x ⊩ B.gödelTranslation.substVar θ := by
  induction X with
  | nil => exact ⟨⊤, by simp, by simp [forces_and, forces_box]⟩
  | cons B X ih =>
    obtain ⟨A, hA, h⟩ := ih (by grind)
    exact ⟨B ⋏ A, by grind, by simp [forces_and, h]⟩

namespace ExtensiblyComplete

variable (hT : T.ExtensiblyComplete 𝓜) {A B C : Formula (ν ⊕ π)}

include hT

private lemma exists_isRoot_of_unprovable (h : T ⊬ A 🡒 B) :
    ∃ (κ : Type w) (K : Model κ (ν ⊕ π)) (r : K.World), 𝓜 K ∧ IsRoot r ∧ r ⊩ A ∧ r ⊮ B := by
  rw [Entailment.Unprovable, hT.isCharacterizedBy] at h
  simp only [models_iff, forces_imp] at h
  push Not at h
  obtain ⟨κ, K, hK, -, x, -, hA, hB⟩ := h
  have := hT.isTrans hK
  exact ⟨_, K.cone x, ⟨x, reaches_refl x⟩, hT.cone hK x, isRoot_cone, forces_cone.mpr hA,
    forces_cone.not.mpr hB⟩

/-- - [Moj22] -/
theorem isPrime_of_hasExtensionProperty (hA : A.HasExtensionProperty 𝓜) : IsPrime T A := by
  intro B C h
  by_contra! h'
  have h₁ (b : Bool) : T ⊬ A 🡒 cond b B C := b.casesOn h'.2 h'.1
  choose κ K r hK hr hA' h₂ using fun b ↦ hT.exists_isRoot_of_unprovable (h₁ b)
  obtain ⟨ι', _, κ', K', r', v, hv, -, h₃, h₄⟩ := hA hK hr hA'
  have h₅ (b : Bool) : rootedSum.root ⊮[rootedSum K r K' r' v hv] cond b B C := by
    intro h₆
    apply h₂ b
    exact rootedSum.forces_inl.mp <| h₆.mono <| rootedSum.IRel.rootLeft <| (K b).iRel_refl (r b)
  rcases (hT.isCharacterizedBy _).mp h _ h₃ _ _ (Model.iRel_refl _ _) h₄ with h₆ | h₆
  · exact h₅ true h₆
  · exact h₅ false h₆

private lemma val_of_isRoot {a : ν ⊕ π} (ha : T ⊢ atom a 🡒 □(atom a)) {κ : Type w}
    {K : Model κ (ν ⊕ π)} (hK : 𝓜 K) {r : K.World} (hr : IsRoot r) (h : K r a) (x : K.World) :
    K x a := by
  rcases reaches_iff.mp (hr x) with h' | ⟨y, Rry, Ryx⟩
  · exact K.val_persistent h' h
  · exact K.val_persistent Ryx <|
      (hT.isCharacterizedBy _).mp ha K hK r r (K.iRel_refl r) h y Rry

/-- - [Moj22] -/
theorem hasExtensionProperty_of_isComponent {Γ : List (Formula (ν ⊕ π))}
    {Δ : List (Formula (ν ⊕ π) × Formula (ν ⊕ π))} (h : T.IsComponent Γ Δ)
    (hΓ : ∀ a, atom a ∈ Γ → T ⊢ atom a 🡒 □(atom a)) :
    (⋀Γ ⋏ ⋀(Δ.map fun p ↦ p.1 🡒 p.2)).HasExtensionProperty 𝓜 := by
  have := hT.isCharacterizedBy.int
  intro ι _ _ κ K r hK hr hA
  choose! l hl hl' using fun p hp ↦
    exists_forall_not_forces.{w} (h.impModalized p hp) (h.unprovable p hp)
  have h₁ (j : Fin (Δ.flatMap l).length) : ∃ (κ : Type w) (K : Model κ (ν ⊕ π)) (r : K.World),
      𝓜 K ∧ IsRoot r ∧ r ⊮ (Δ.flatMap l)[j] ∧ (∀ a, atom a ∈ Γ → K r a) ∧
        ∀ B, □B ∈ Γ → ∀ y, y = r ∨ r ⊏ y → y ⊩ B := by
    obtain ⟨p, hp, hj⟩ := List.mem_flatMap.mp <| List.getElem_mem j.isLt
    obtain ⟨κ, K, r, hK, hr, h₁, h₂⟩ := hT.exists_isRoot_of_unprovable <| hl p hp _ hj
    obtain ⟨x, Rrx, hx⟩ := not_forces_box.mp h₂
    have := hT.isTrans hK
    use {y | x ◀ y}, K.cone x, ⟨x, reaches_refl x⟩, hT.cone hK x, isRoot_cone,
      forces_cone.not.mpr hx
    constructor
    · intro a ha
      exact hT.val_of_isRoot (hΓ a ha) hK hr (forces_conj₂.mp h₁ _ ha) x
    · rintro B hB y hy
      apply forces_cone.mpr
      apply forces_conj₂.mp h₁ _ hB
      rcases hy with rfl | Rxy
      · exact Rrx
      · exact _root_.trans Rrx Rxy
  choose κ' K' r' hK' hr' h₂ h₃ h₄ using h₁
  have h₅ (i : ι) {C} (hC : C ∈ Γ) : r i ⊩ C := forces_conj₂.mp (hA i).1 C hC
  have h₆ : ∀ a ∈ {a | atom a ∈ Γ}, ∀ i x, K i x a :=
    fun a ha i ↦ hT.val_of_isRoot (hΓ a ha) (hK i) (hr i) (h₅ i ha)
  use Fin (Δ.flatMap l).length, inferInstance, κ', K', r', {a | atom a ∈ Γ},
    fun a ha i ↦ h₆ a ha i (r i), hr'
  constructor
  · exact hT.hasExtensionProperty hK hr hK' hr' h₆ fun a ha j ↦
      hT.val_of_isRoot (hΓ a ha) (hK' j) (hr' j) (h₃ j a ha)
  constructor
  · apply forces_conj₂.mpr
    intro C hC
    rcases h.mem_atomsOrBoxes C hC with rfl | ⟨a, rfl⟩ | ⟨B, rfl⟩
    · exact (h₅ (Classical.arbitrary ι) hC).elim
    · exact hC
    · intro y Ry
      rcases rootedSum.mRel_root_iff.mp Ry with ⟨i, x, Rx, rfl⟩ | ⟨j, x, hx, rfl⟩
      · exact rootedSum.forces_inl.mpr <| h₅ i hC x Rx
      · exact rootedSum.forces_inr.mpr <| h₄ j B hC x hx
  · apply forces_conj₂.mpr
    intro D hD
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hD
    intro y Ry hy
    rcases rootedSum.iRel_root_iff.mp Ry with rfl | ⟨i, x, Rx, rfl⟩
    · apply (hl' p hp _ _ hy).elim
      · exact fun a ha ↦ left_Conj₂_intro ha
      · intro C hC h₇
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem <| List.mem_flatMap_of_mem hp hC
        exact h₂ ⟨j, hj⟩ <| rootedSum.forces_inr.mp <|
          h₇ _ <| rootedSum.MRel.rootRight .refl
    · exact rootedSum.forces_inl.mpr <| forces_conj₂.mp (hA i).2 _ hD x Rx <|
        rootedSum.forces_inl.mp hy

section

variable {V : Set ν} {θ : VarSubstitution ν π} {Γ X : List (Formula (ν ⊕ π))}
  {Δ : List (Formula (ν ⊕ π) × Formula (ν ⊕ π))}

/-! In the following, the variables in `V`, which `θ` fixes, may occur outside of boxes. -/

variable (hθ : ∀ x ∈ V, θ x = atom (.inl x))
  (hV : ∀ x ∈ V, T ⊢ atom (.inl x) 🡒 □(atom (.inl x)))

include hθ hV

section

variable (hΓ : ∀ A ∈ Γ, A ∈ atomsOrBoxes ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V)

include hΓ

private lemma forces_gödelTranslation_iff (hA : A ∈ Γ) {κ : Type w} {K : Model κ (ν ⊕ π)}
    (hK : 𝓜 K) {x : K.World} :
    x ⊩ A.gödelTranslation.substVar θ ↔ x ⊩ A.substVar θ := by
  obtain ⟨rfl | ⟨y | p, rfl⟩ | ⟨C, rfl⟩, hA'⟩ := hΓ A hA
  · rfl
  · have hy := hA' y (by simp)
    have h := (hT.isCharacterizedBy _).mp (hV y hy) K hK x x (K.iRel_refl x)
    simpa [hθ y hy, forces_and] using h
  · rfl
  · rfl

private lemma forces_gödelTranslation_snd_iff {p : Formula (ν ⊕ π) × Formula (ν ⊕ π)}
    (hp : □(p.1.gödelTranslation 🡒 p.2.gödelTranslation) ∈ Γ)
    (h : T ⊢ ⋀(Γ.map (substVar θ)) 🡒 p.1.gödelTranslation.substVar θ) {κ : Type w}
    {K : Model κ (ν ⊕ π)} (hK : 𝓜 K) {x : K.World}
    (hx : ∀ A ∈ Γ, x ⊩ A.gödelTranslation.substVar θ) :
    x ⊩ p.2.gödelTranslation.substVar θ ↔ x ⊩ (p.1 🡒 p.2).gödelTranslation.substVar θ := by
  have h₁ : x ⊩ ⋀(Γ.map (substVar θ)) := forces_conj₂.mpr <| List.forall_mem_map.mpr
    fun A hA ↦ (hT.forces_gödelTranslation_iff hθ hV hΓ hA hK).mp <| hx A hA
  constructor
  · exact fun h₂ ↦ ⟨fun _ Rxy _ ↦ h₂.mono Rxy, hx _ hp⟩
  · exact fun h₂ ↦ h₂.1 x (K.iRel_refl x) <|
      (hT.isCharacterizedBy _).mp h K hK x x (K.iRel_refl x) h₁

private lemma exists_isPrime_of_forall_unprovable
    (hΔ : ∀ p ∈ Δ, (p.1 🡒 p.2).IsNNIL ∧ (∀ x, ¬(p.1 🡒 p.2).ModalizedIn (.inl x) → x ∈ V) ∧
      □(p.1.gödelTranslation 🡒 p.2.gödelTranslation) ∈ Γ)
    (h : ∀ p ∈ Δ, T ⊬ ⋀(Γ.map (substVar θ)) 🡒 p.1.gödelTranslation.substVar θ) :
    ∃ A : Formula (ν ⊕ π), (A.IsNNIL ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) ∧
      IsPrime T (A.gödelTranslation.substVar θ) ∧
      ∀ ⦃κ : Type w⦄ {K : Model κ (ν ⊕ π)} {x : K.World}, x ⊩ A.gödelTranslation.substVar θ ↔
        ∀ B ∈ Γ ++ Δ.map fun p ↦ p.1 🡒 p.2, x ⊩ B.gödelTranslation.substVar θ := by
  have := hT.isCharacterizedBy.int
  have h₁ : ∀ B ∈ Γ.map (substVar θ), B ∈ atomsOrBoxes ∧
      ∀ a, B = atom a → T ⊢ atom a 🡒 □(atom a) := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨rfl | ⟨y | p, rfl⟩ | ⟨C, rfl⟩, hA'⟩ := hΓ A hA
    · simp
    · have hy := hA' y (by simp)
      simpa [hθ y hy] using hV y hy
    · have h : T ⊢ atom (.inr p) 🡒 □(atom (.inr p)) := hT.iK4Cp_subset iK4Cp.axiomCPp
      simpa using h
    · simp
  have h₂ : T.IsComponent (Γ.map (substVar θ))
      (Δ.map fun p ↦ (p.1.gödelTranslation.substVar θ, p.2.gödelTranslation.substVar θ)) := by
    constructor
    · exact fun B hB ↦ (h₁ B hB).1
    · intro _ hp
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h₃, h₄, -⟩ := hΔ p hp'
      apply impModalized_subst.mpr
      use impModalized_gödelTranslation.mpr (isNNIL_imp.mp h₃).1
      rintro (x | q) ha
      · simp [hθ x <| h₄ x (by grind)]
      · simp
    · exact List.forall_mem_map.mpr h
  have h₃ := hT.isPrime_of_hasExtensionProperty <|
    hT.hasExtensionProperty_of_isComponent h₂ fun a ha ↦ (h₁ _ ha).2 a rfl
  obtain ⟨A, hA, h₄⟩ := exists_forall_forces_iff.{w} (θ := θ) (V := V)
    (X := Γ ++ Δ.map fun p ↦ p.1 🡒 p.2) (by grind)
  use A, hA
  constructor
  · apply (isPrime_congr _).mp h₃
    apply (hT.isCharacterizedBy _).mpr
    intro κ K hK x
    apply forces_iff.mpr
    intro y _
    have h₅ : ∀ B ∈ Γ, y ⊩ B.gödelTranslation.substVar θ ↔ y ⊩ B.substVar θ :=
      fun B hB ↦ hT.forces_gödelTranslation_iff hθ hV hΓ hB hK
    simp only [h₄, forces_and, forces_conj₂, List.map_map, List.forall_mem_map,
      List.forall_mem_append]
    grind
  · exact h₄

/-- Take the formulas in `X` apart: `Γ` collects the atoms and boxed formulas, and `Δ` the
implications, whose boxes are in `Γ`. -/
private lemma exists_forall_isPrime
    (hΔ : ∀ p ∈ Δ, (p.1 🡒 p.2).IsNNIL ∧ (∀ x, ¬(p.1 🡒 p.2).ModalizedIn (.inl x) → x ∈ V) ∧
      □(p.1.gödelTranslation 🡒 p.2.gödelTranslation) ∈ Γ)
    (hX : ∀ A ∈ X, A.IsNNIL ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) :
    ∃ l : List (Formula (ν ⊕ π)),
      (∀ A ∈ l, (A.IsNNIL ∧ ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) ∧
        IsPrime T (A.gödelTranslation.substVar θ)) ∧
      ∀ ⦃κ : Type w⦄ {K : Model κ (ν ⊕ π)}, 𝓜 K → ∀ x : K.World,
        (∀ A ∈ Γ ++ (Δ.map fun p ↦ p.1 🡒 p.2) ++ X, x ⊩ A.gödelTranslation.substVar θ) ↔
          ∃ A ∈ l, x ⊩ A.gödelTranslation.substVar θ := by
  have hpos : (A : Formula (ν ⊕ π)) → 0 < sizeOf A
    | .atom _ | .falsum | .and _ _ | .or _ _ | .imp _ _ | .box _ => by simp +arith
  have hand (A B : Formula (ν ⊕ π)) : sizeOf (A ⋏ B) = 1 + sizeOf A + sizeOf B := rfl
  have hor (A B : Formula (ν ⊕ π)) : sizeOf (A ⋎ B) = 1 + sizeOf A + sizeOf B := rfl
  have himp (A B : Formula (ν ⊕ π)) : sizeOf (A 🡒 B) = 1 + sizeOf A + sizeOf B := rfl
  induction hn : (X.map sizeOf).sum + (Δ.map fun p ↦ sizeOf p.1 + sizeOf p.2).sum
    using Nat.strong_induction_on generalizing Γ Δ X with
  | _ n ih =>
    subst hn
    rcases X with _ | ⟨C, X⟩
    · by_cases h : ∀ p ∈ Δ, T ⊬ ⋀(Γ.map (substVar θ)) 🡒 p.1.gödelTranslation.substVar θ
      · obtain ⟨A, hA, hA', h'⟩ := hT.exists_isPrime_of_forall_unprovable hθ hV hΓ hΔ h
        exact ⟨[A], by simpa using ⟨hA, hA'⟩, by simp [h']⟩
      · push Not at h
        obtain ⟨p, hp, h⟩ := h
        obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem hp
        obtain ⟨l, hl, h'⟩ := ih _ (by grind) (Γ := Γ) (Δ := Δ₁ ++ Δ₂)
          (X := [p.2]) hΓ (fun q hq ↦ hΔ q <| by grind) (by grind) rfl
        use l, hl
        intro _ K hK x
        have h₁ := hT.forces_gödelTranslation_snd_iff hθ hV hΓ (hΔ p hp).2.2 h hK (x := x)
        rw [← h' hK x]
        simp only [List.map_append, List.map_cons, List.forall_mem_append, List.forall_mem_cons]
        grind
    obtain ⟨⟨hC, hC'⟩, hX'⟩ := List.forall_mem_cons.mp hX
    cases C with
    | atom | falsum | box =>
      obtain ⟨l, hl, h⟩ := ih _ (by simp [hpos]) (Γ := _ :: Γ) (Δ := Δ) (X := X)
        (List.forall_mem_cons.mpr ⟨⟨by simp, hC'⟩, hΓ⟩) (by grind) hX' rfl
      use l, hl
      intro _ _ hK x
      rw [← h hK x]
      grind
    | and A B =>
      obtain ⟨l, hl, h⟩ := ih _ (by simp +arith [hand]) (Γ := Γ) (Δ := Δ) (X := A :: B :: X)
        hΓ hΔ (by grind) rfl
      use l, hl
      intro _ _ hK x
      rw [← h hK x]
      grind
    | or A B =>
      obtain ⟨l₁, hl₁, h₁⟩ := ih _ (by simp +arith [hor]) (Γ := Γ) (Δ := Δ) (X := A :: X)
        hΓ hΔ (by grind) rfl
      obtain ⟨l₂, hl₂, h₂⟩ := ih _ (by simp +arith [hor]) (Γ := Γ) (Δ := Δ) (X := B :: X)
        hΓ hΔ (by grind) rfl
      use l₁ ++ l₂
      constructor
      · grind
      intro _ _ hK x
      simp only [List.mem_append, or_and_right, exists_or, ← h₁ hK x, ← h₂ hK x]
      grind
    | imp A B =>
      obtain ⟨l, hl, h⟩ := ih _ (by grind)
        (Γ := □(A.gödelTranslation 🡒 B.gödelTranslation) :: Γ) (Δ := (A, B) :: Δ) (X := X)
        (by grind) (by grind) hX' rfl
      use l, hl
      intro _ _ hK x
      rw [← h hK x]
      grind

end

private lemma exists_list_iff_disj (hA : A.IsNNIL)
    (hA' : ∀ x, ¬A.ModalizedIn (.inl x) → x ∈ V) :
    ∃ l : List (Formula (ν ⊕ π)),
      (∀ E ∈ l, (∃ B : Formula (ν ⊕ π), (B.IsNNIL ∧ ∀ x, ¬B.ModalizedIn (.inl x) → x ∈ V) ∧
        B.gödelTranslation = E) ∧ IsPrime T (E.substVar θ)) ∧
      T ⊢ A.gödelTranslation.substVar θ 🡘 ⋁(l.map (substVar θ)) := by
  obtain ⟨l, hl, h⟩ := hT.exists_forall_isPrime hθ hV (Γ := []) (Δ := []) (X := [A])
    (by simp) (by simp) (by simpa using ⟨hA, hA'⟩)
  use l.map gödelTranslation
  constructor
  · intro E hE
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hE
    exact ⟨⟨B, (hl B hB).1, rfl⟩, (hl B hB).2⟩
  · apply (hT.isCharacterizedBy _).mpr
    intro κ K hK x
    apply forces_iff.mpr
    intro y _
    simpa [forces_disj₂] using h hK y

end

/-- - [Moj22] -/
theorem hasSubstitutionalPrimeFactorization_outerClosedSelfCompleteNNIL :
    T.HasSubstitutionalPrimeFactorization outerClosedSelfCompleteNNIL := by
  intro A hA θ
  rw [outerClosedSelfCompleteNNIL_eq_image] at hA
  obtain ⟨A, ⟨hA, hA'⟩, rfl⟩ := hA
  obtain ⟨l, hl, h⟩ := hT.exists_list_iff_disj (V := ∅) (θ := θ) (by simp) (by simp) hA
    fun x hx ↦ hx <| outerClosed_iff_forall_modalizedIn.mp hA' x
  use l
  constructor
  · intro E hE
    obtain ⟨⟨B, ⟨hB, hB'⟩, rfl⟩, hE⟩ := hl E hE
    use gödelTranslation_mem_outerClosedSelfCompleteNNIL.mpr
      ⟨hB, outerClosed_iff_forall_modalizedIn.mpr fun x ↦ not_not.mp <| hB' x⟩
  · exact h

/-- - [Moj22] -/
theorem hasPrimeFactorization_selfCompleteNNIL (hT' : 𝐢𝐊𝟒𝐂𝐚 ⊆ T) :
    HasPrimeFactorization T selfCompleteNNIL := by
  intro A hA
  rw [selfCompleteNNIL_eq_image] at hA
  obtain ⟨A, hA, rfl⟩ := hA
  obtain ⟨l, hl, h⟩ := hT.exists_list_iff_disj (V := Set.univ) (θ := fun x ↦ atom (.inl x))
    (by simp) (fun _ _ ↦ hT' iK4Ca.axiomCPa) hA (by simp)
  have h' : l.map (substVar fun x ↦ atom (.inl x)) = l := List.map_id'' (fun _ ↦ substVar_atom) l
  rw [h', substVar_atom] at h
  use l
  constructor
  · intro E hE
    obtain ⟨⟨B, ⟨hB, -⟩, rfl⟩, hE⟩ := hl E hE
    rw [substVar_atom] at hE
    exact ⟨gödelTranslation_mem_selfCompleteNNIL.mpr hB, hE⟩
  · exact h

end ExtensiblyComplete

end Logic

end FFL.IntuitionisticProvabilityLogic

end
