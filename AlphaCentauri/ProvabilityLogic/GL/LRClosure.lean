module

public import Foundation.ProvabilityLogic.GL.Basic

/-!
# The LR-closure is finite up to `𝐆𝐋`-equivalence
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment Formula Kripke Kripke.Model Kripke.Model.World

universe u

variable {α : Type u} {κ : Type*} [Nonempty κ] {M : Model κ α} {a : α}
  {A B C D E : Formula α} {S T : Set (Formula α)} {F : Finset (Formula α)}

namespace Logic.GL

lemma of_forces
    (h : ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsFiniteGL] (x : M.World), x ⊩ A) :
    𝐆𝐋 ⊢ A :=
  iff_valid_finite.mpr fun M _ x ↦ h M x

lemma forces_of_provable [M.IsGL] (h : 𝐆𝐋 ⊢ A) (x : M.World) : x ⊩ A :=
  sound M h x

lemma iff_of_forces
    (h : ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsFiniteGL] (x : M.World),
      x ⊩ A ↔ x ⊩ B) :
    𝐆𝐋 ⊢ A 🡘 B :=
  of_forces fun M _ x ↦ forces_iff.mpr (h M x)

lemma forces_iff_of [M.IsGL] (h : 𝐆𝐋 ⊢ A 🡘 B) (x : M.World) : x ⊩ A ↔ x ⊩ B :=
  forces_iff.mp (forces_of_provable h x)

lemma iff_refl' : 𝐆𝐋 ⊢ A 🡘 A := iff_of_forces fun _ _ _ ↦ Iff.rfl

lemma imp_congr' (h₁ : 𝐆𝐋 ⊢ A 🡘 B) (h₂ : 𝐆𝐋 ⊢ C 🡘 D) : 𝐆𝐋 ⊢ (A 🡒 C) 🡘 (B 🡒 D) :=
  iff_of_forces fun _ _ x ↦ imp_congr (forces_iff_of h₁ x) (forces_iff_of h₂ x)

lemma box_congr' (h : 𝐆𝐋 ⊢ A 🡘 B) : 𝐆𝐋 ⊢ □A 🡘 □B :=
  iff_of_forces fun _ _ _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ forces_iff_of h y

/-- Every formula in `S` is `𝐆𝐋`-equivalent to one in some finite set. -/
def FiniteUpToEquiv (S : Set (Formula α)) : Prop :=
  ∃ F : Finset (Formula α), ∀ A ∈ S, ∃ B ∈ F, 𝐆𝐋 ⊢ A 🡘 B

namespace FiniteUpToEquiv

lemma of_forall_exists (hT : FiniteUpToEquiv T) (h : ∀ A ∈ S, ∃ B ∈ T, 𝐆𝐋 ⊢ A 🡘 B) :
    FiniteUpToEquiv S := by
  obtain ⟨F, hF⟩ := hT
  use F
  intro A hA
  obtain ⟨B, hB, hAB⟩ := h A hA
  obtain ⟨C, hC, hBC⟩ := hF B hB
  use C, hC, E_trans hAB hBC

lemma of_subset (hT : FiniteUpToEquiv T) (h : S ⊆ T) : FiniteUpToEquiv S :=
  hT.of_forall_exists fun A hA ↦ ⟨A, h hA, iff_refl'⟩

lemma union (hS : FiniteUpToEquiv S) (hT : FiniteUpToEquiv T) : FiniteUpToEquiv (S ∪ T) := by
  classical
  obtain ⟨F, hF⟩ := hS
  obtain ⟨G, hG⟩ := hT
  use F ∪ G
  rintro A (hA | hA)
  · obtain ⟨B, hB, h⟩ := hF A hA
    use B, Finset.mem_union_left _ hB, h
  · obtain ⟨B, hB, h⟩ := hG A hA
    use B, Finset.mem_union_right _ hB, h

lemma iUnion_finset {ι : Type*} (I : Finset ι) {S : ι → Set (Formula α)}
    (h : ∀ i ∈ I, FiniteUpToEquiv (S i)) : FiniteUpToEquiv (⋃ i ∈ I, S i) := by
  classical
  choose F hF using h
  use I.attach.biUnion fun i ↦ F i.val i.property
  intro A hA
  obtain ⟨i, hi, hA⟩ := Set.mem_iUnion₂.mp hA
  obtain ⟨B, hB, h⟩ := hF i hi A hA
  use B, Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hB⟩, h

/-- A set finite up to `𝐆𝐋`-equivalence has representatives in itself. -/
lemma exists_finset_subset (h : FiniteUpToEquiv S) :
    ∃ F : Finset (Formula α), ↑F ⊆ S ∧ ∀ A ∈ S, ∃ B ∈ F, 𝐆𝐋 ⊢ A 🡘 B := by
  classical
  obtain ⟨F, hF⟩ := h
  let G := F.filter fun B ↦ ∃ A ∈ S, 𝐆𝐋 ⊢ A 🡘 B
  have hG {B} (hB : B ∈ G) : ∃ A ∈ S, 𝐆𝐋 ⊢ A 🡘 B := (Finset.mem_filter.mp hB).2
  use G.attach.image fun B ↦ (hG B.property).choose
  constructor
  · intro A hA
    obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hA
    exact (hG B.property).choose_spec.1
  · intro A hA
    obtain ⟨B, hB, hAB⟩ := hF A hA
    have hB' : B ∈ G := Finset.mem_filter.mpr ⟨hB, A, hA, hAB⟩
    use (hG hB').choose, Finset.mem_image.mpr ⟨⟨B, hB'⟩, Finset.mem_attach _ _, rfl⟩
    exact E_trans hAB <| iff_of_forces fun _ _ x ↦
      (forces_iff_of (hG hB').choose_spec.2 x).symm

end FiniteUpToEquiv

end Logic.GL

namespace Kripke.Model.World

variable [DecidableEq α] {x : M.World}

/-- A formula and its instance substituting `⊥` for `a` agree at a world where `a` fails at the
world and above it. -/
lemma forces_subst_bot_iff [IsTrans _ M.Rel] (h : ∀ y, x = y ∨ x ≺ y → ¬M y a) :
    x ⊩ D ↔ x ⊩ D⟦a ↦ ⊥⟧ := by
  induction D generalizing x with
  | atom b =>
    by_cases hb : b = a
    · subst hb
      simpa using h x (.inl rfl)
    · simp [hb]
  | falsum => rfl
  | imp D E ihD ihE => exact imp_congr (ihD h) (ihE h)
  | box D ih =>
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro Rxy
    apply ih
    intro z hz
    apply h z
    right
    rcases hz with rfl | Ryz
    · exact Rxy
    · exact IsTrans.trans _ _ _ Rxy Ryz

omit [DecidableEq α] in
private lemma forces_box_neg_and_box_of [M.IsGL]
    (hDE : ∀ y : M.World, (∀ z, y = z ∨ y ≺ z → ¬M z a) → (y ⊩ D ↔ y ⊩ E))
    (hx : x ⊩ □(∼(#a ⋏ □D))) : x ⊩ □(∼(#a ⋏ □E)) := by
  intro y Rxy hy
  obtain ⟨hya, hyE⟩ := forces_and.mp hy
  have hn : ∀ z, y ≺ z → ¬M z a := by
    intro z Ryz hz
    obtain ⟨t, ⟨Ryt, ht⟩, tmax⟩ := M.terminalOf {t | y ≺ t ∧ M t a} ⟨z, Ryz, hz⟩
    obtain ⟨u, Rtu, hu⟩ := not_forces_box.mp fun h ↦
      hx t (IsTrans.trans _ _ _ Rxy Ryt) (forces_and.mpr ⟨ht, h⟩)
    apply hu
    apply (hDE u _).mpr (hyE u (IsTrans.trans _ _ _ Ryt Rtu))
    intro v huv hv
    rcases huv with rfl | Ruv
    · exact tmax u ⟨IsTrans.trans _ _ _ Ryt Rtu, hv⟩ Rtu
    · exact tmax v ⟨IsTrans.trans _ _ _ (IsTrans.trans _ _ _ Ryt Rtu) Ruv, hv⟩
        (IsTrans.trans _ _ _ Rtu Ruv)
  apply hx y Rxy (forces_and.mpr ⟨hya, fun z Ryz ↦ (hDE z ?_).mpr (hyE z Ryz)⟩)
  rintro w (rfl | Rzw)
  · exact hn _ Ryz
  · exact hn w (IsTrans.trans _ _ _ Ryz Rzw)

end Kripke.Model.World

namespace Logic.GL

variable [DecidableEq α]

lemma box_neg_and_box_iff_subst_bot : 𝐆𝐋 ⊢ □(∼(#a ⋏ □D)) 🡘 □(∼(#a ⋏ □D⟦a ↦ ⊥⟧)) := by
  apply of_forces
  intro κ _ M _ x
  have h (y : M.World) (hy : ∀ z, y = z ∨ y ≺ z → ¬M z a) : y ⊩ D ↔ y ⊩ D⟦a ↦ ⊥⟧ :=
    forces_subst_bot_iff hy
  exact forces_iff.mpr
    ⟨forces_box_neg_and_box_of h, forces_box_neg_and_box_of fun y hy ↦ (h y hy).symm⟩

end Logic.GL

/-! ## Boolean combinations -/

namespace Formula

/-- The closure of `S` under `⊥` and `🡒`. -/
inductive BooleanCombination (S : Set (Formula α)) : Formula α → Prop
  | mem {A : Formula α} : A ∈ S → BooleanCombination S A
  | falsum : BooleanCombination S ⊥
  | imp {A B : Formula α} :
      BooleanCombination S A → BooleanCombination S B → BooleanCombination S (A 🡒 B)

namespace BooleanCombination

lemma neg (h : BooleanCombination S A) : BooleanCombination S (∼A) := imp h falsum

lemma top : BooleanCombination S ⊤ := imp falsum falsum

lemma and (hA : BooleanCombination S A) (hB : BooleanCombination S B) :
    BooleanCombination S (A ⋏ B) :=
  neg (imp hA (neg hB))

lemma or (hA : BooleanCombination S A) (hB : BooleanCombination S B) :
    BooleanCombination S (A ⋎ B) :=
  imp (neg hA) hB

lemma disj₂ : {l : List (Formula α)} → (∀ A ∈ l, BooleanCombination S A) →
    BooleanCombination S (⋁l)
  | [], _ => falsum
  | [A], h => h A (by simp)
  | A :: B :: l, h => or (h A (by simp)) (disj₂ (l := B :: l) fun C hC ↦ h C (by simp_all))

lemma disj (h : ∀ A ∈ F, BooleanCombination S A) : BooleanCombination S F.disj :=
  disj₂ fun A hA ↦ h A (Finset.mem_toList.mp hA)

lemma conj₂ : {l : List (Formula α)} → (∀ A ∈ l, BooleanCombination S A) →
    BooleanCombination S (⋀l)
  | [], _ => top
  | [A], h => h A (by simp)
  | A :: B :: l, h => and (h A (by simp)) (conj₂ (l := B :: l) fun C hC ↦ h C (by simp_all))

lemma conj (h : ∀ A ∈ F, BooleanCombination S A) : BooleanCombination S F.conj :=
  conj₂ fun A hA ↦ h A (Finset.mem_toList.mp hA)

open Logic.GL in
lemma exists_of_forall_exists (hST : ∀ A ∈ S, ∃ B, BooleanCombination T B ∧ 𝐆𝐋 ⊢ A 🡘 B)
    (h : BooleanCombination S A) : ∃ B, BooleanCombination T B ∧ 𝐆𝐋 ⊢ A 🡘 B := by
  induction h with
  | mem hA => exact hST _ hA
  | falsum => use ⊥, falsum, iff_refl'
  | imp _ _ ihA ihB =>
    obtain ⟨A', hA', h₁⟩ := ihA
    obtain ⟨B', hB', h₂⟩ := ihB
    use A' 🡒 B', imp hA' hB', imp_congr' h₁ h₂

open Logic.GL in
/-- A Boolean combination of a finite set of formulas is `𝐆𝐋`-equivalent to a disjunction
of the formulas fixing which members of the set hold. -/
private lemma exists_finset_powerset_of_finset [DecidableEq α] (h : BooleanCombination ↑F A) :
    ∃ 𝒯 ⊆ F.powerset, 𝐆𝐋 ⊢ A 🡘 (𝒯.image fun T ↦ T.conj ⋏ ((F \ T).image (∼·)).conj).disj := by
  classical
  have key {κ : Type u} [Nonempty κ] {M : Model κ α} (x : M.World) {𝒯 : Finset (Finset (Formula α))}
      (h𝒯 : 𝒯 ⊆ F.powerset) :
      x ⊩ (𝒯.image fun T ↦ T.conj ⋏ ((F \ T).image (∼·)).conj).disj ↔
        F.filter (Forces M x) ∈ 𝒯 := by
    rw [forces_disj]
    constructor
    · rintro ⟨C, hC, hx⟩
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨h₁, h₂⟩ := forces_and.mp hx
      convert hT
      ext B
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hB, hx⟩
        by_contra hn
        exact forces_conj.mp h₂ (∼B)
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hB, hn⟩)) hx
      · intro hB
        exact ⟨Finset.mem_powerset.mp (h𝒯 hT) hB, forces_conj.mp h₁ B hB⟩
    · intro h
      let T := F.filter (Forces M x)
      use T.conj ⋏ ((F \ T).image (∼·)).conj, Finset.mem_image_of_mem _ h
      apply forces_and.mpr
      and_intros
      · apply forces_conj.mpr
        intro B hB
        exact (Finset.mem_filter.mp hB).2
      · apply forces_conj.mpr
        intro C hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hB, hn⟩ := Finset.mem_sdiff.mp hB
        intro hx
        exact hn (Finset.mem_filter.mpr ⟨hB, hx⟩)
  induction h with
  | @mem A hA =>
    use F.powerset.filter (A ∈ ·), Finset.filter_subset _ _
    apply iff_of_forces
    intro _ _ M _ x
    rw [key x (Finset.filter_subset _ _)]
    simpa [Finset.mem_filter] using fun _ ↦ hA
  | falsum =>
    use ∅, Finset.empty_subset _
    apply iff_of_forces
    intro _ _ M _ x
    rw [key x (Finset.empty_subset _)]
    simp
  | @imp A B _ _ ihA ihB =>
    obtain ⟨𝒜, h𝒜, hA⟩ := ihA
    obtain ⟨ℬ, hℬ, hB⟩ := ihB
    use (F.powerset \ 𝒜) ∪ ℬ, Finset.union_subset Finset.sdiff_subset hℬ
    apply iff_of_forces
    intro _ _ M _ x
    rw [key x (Finset.union_subset Finset.sdiff_subset hℬ), forces_imp,
      forces_iff_of hA x, forces_iff_of hB x, key x h𝒜, key x hℬ]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_powerset, Finset.filter_subset,
      true_and]

open Logic.GL in
lemma finiteUpToEquiv (h : FiniteUpToEquiv S) :
    FiniteUpToEquiv {A | BooleanCombination S A} := by
  classical
  obtain ⟨F, hF⟩ := h
  use F.powerset.powerset.image fun 𝒯 ↦
    (𝒯.image fun T ↦ T.conj ⋏ ((F \ T).image (∼·)).conj).disj
  intro A hA
  obtain ⟨B, hB, hAB⟩ := exists_of_forall_exists (T := ↑F)
    (fun A hA ↦ (hF A hA).imp fun B hB ↦ ⟨mem hB.1, hB.2⟩) hA
  obtain ⟨𝒯, h𝒯, h⟩ := exists_finset_powerset_of_finset hB
  use (𝒯.image fun T ↦ T.conj ⋏ ((F \ T).image (∼·)).conj).disj,
    Finset.mem_image.mpr ⟨𝒯, Finset.mem_powerset.mpr h𝒯, rfl⟩, E_trans hAB h

end BooleanCombination

end Formula

namespace Logic.GL.FiniteUpToEquiv

lemma image {f : Formula α → Formula α} (hf : ∀ {A B}, 𝐆𝐋 ⊢ A 🡘 B → 𝐆𝐋 ⊢ f A 🡘 f B)
    (h : FiniteUpToEquiv S) : FiniteUpToEquiv (f '' S) := by
  classical
  obtain ⟨F, hF⟩ := h
  use F.image f
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, h⟩ := hF A hA
  use f B, Finset.mem_image_of_mem _ hB, hf h

end Logic.GL.FiniteUpToEquiv

/-! ## The LR-closure -/

/-- The LR-closure of a finite set `P` of atoms. `LRClosure P true` contains `⊥` and the atoms in
`P` and is closed under `A ↦ A ⋏ □∼B` for `B` in either part; `LRClosure P false` contains
`A ⋏ □(B 🡒 ⋁S ⋎ ⋁◇T)` for `A` in either part and `B` and the members of `S` and `T` in
`LRClosure P true`.

- [Ign91, Definition 6.2]
-/
inductive LRClosure [DecidableEq α] (P : Finset α) : Bool → Formula α → Prop
  | falsum : LRClosure P true ⊥
  | atom {a : α} : a ∈ P → LRClosure P true #a
  | and_box_neg {A B : Formula α} {b : Bool} :
      LRClosure P true A → LRClosure P b B → LRClosure P true (A ⋏ □(∼B))
  | and_box_imp {A B : Formula α} {b : Bool} {S T : Finset (Formula α)} :
      LRClosure P b A → LRClosure P true B → (∀ C ∈ S, LRClosure P true C) →
        (∀ C ∈ T, LRClosure P true C) →
        LRClosure P false (A ⋏ □(B 🡒 S.disj ⋎ (T.image (◇·)).disj))

namespace LRClosure

open Logic.GL Formula.BooleanCombination

variable [DecidableEq α] {P : Finset α} {b : Bool} {Z : Formula α} {S : Finset (Formula α)}

/-- The members of the LR-closure and the formulas `□∼A` for `A` in its first part. -/
def base (P : Finset α) : Set (Formula α) :=
  {A | ∃ b, LRClosure P b A} ∪ (fun A ↦ □(∼A)) '' {A | LRClosure P true A}

/-- Every member of the LR-closure is equivalent to `⊥` or to `#a ⋏ □D` for an atom `a ∈ P` and a
Boolean combination `D` of `base P`. -/
lemma exists_atom_and_box (h : LRClosure P b Z) :
    (𝐆𝐋 ⊢ Z 🡘 ⊥) ∨
      ∃ a ∈ P, ∃ D, BooleanCombination (base P) D ∧ 𝐆𝐋 ⊢ Z 🡘 #a ⋏ □D := by
  induction h with
  | falsum => exact .inl iff_refl'
  | @atom a ha =>
    right
    use a, ha, ⊤, top
    apply iff_of_forces
    intro _ _ _ _ x
    simp [forces_and, forces_box]
  | @and_box_neg A B b' _ hB ih _ =>
    rcases ih with h | ⟨a, ha, D, hD, h⟩
    · left
      apply iff_of_forces
      intro _ _ _ _ x
      simp [forces_and, forces_iff_of h x]
    · right
      use a, ha, D ⋏ ∼B, and hD (neg (mem (.inl ⟨b', hB⟩)))
      apply iff_of_forces
      intro _ _ _ _ x
      simp only [forces_and, forces_iff_of h x, forces_box]
      grind
  | @and_box_imp A B b' S T _ hB hS hT ih _ _ _ =>
    have hE : BooleanCombination (base P) (B 🡒 S.disj ⋎ (T.image (◇·)).disj) := by
      have h₁ : BooleanCombination (base P) B := mem (.inl ⟨true, hB⟩)
      have h₂ : BooleanCombination (base P) S.disj :=
        disj fun C hC ↦ mem (.inl ⟨true, hS C hC⟩)
      have h₃ : BooleanCombination (base P) (T.image (◇·)).disj := by
        apply disj
        intro C hC
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
        exact neg (mem (.inr ⟨D, hT D hD, rfl⟩))
      exact imp h₁ (or h₂ h₃)
    rcases ih with h | ⟨a, ha, D, hD, h⟩
    · left
      apply iff_of_forces
      intro _ _ _ _ x
      simp [forces_and, forces_iff_of h x]
    · right
      use a, ha, D ⋏ (B 🡒 S.disj ⋎ (T.image (◇·)).disj), and hD hE
      apply iff_of_forces
      intro _ _ _ _ x
      simp only [forces_and, forces_iff_of h x, forces_box]
      grind

private lemma forces_subst_disj {x : M.World} {s : Substitution α α} :
    x ⊩[M] S.disj⟦s⟧ ↔ ∃ C ∈ S, x ⊩[M] C⟦s⟧ := by
  rw [← Model.forces_subst, forces_disj]
  simp only [Model.forces_subst]

/-- Substituting `⊥` for an atom maps the LR-closure of `P` into that of `P.erase a`, up to
equivalence. -/
lemma exists_subst_bot (a : α) (h : LRClosure P b Z) :
    ∃ Z', LRClosure (P.erase a) b Z' ∧ 𝐆𝐋 ⊢ Z⟦a ↦ ⊥⟧ 🡘 Z' := by
  induction h with
  | falsum => use ⊥, falsum, iff_refl'
  | @atom c hc =>
    by_cases hca : c = a
    · subst hca
      use ⊥, falsum, by simp
    · use #c, atom (Finset.mem_erase.mpr ⟨hca, hc⟩), by simp [hca]
  | and_box_neg _ _ ihA ihB =>
    obtain ⟨A', hA', h₁⟩ := ihA
    obtain ⟨B', hB', h₂⟩ := ihB
    use A' ⋏ □(∼B'), and_box_neg hA' hB'
    apply iff_of_forces
    intro _ _ _ _ x
    simp only [subst_and, subst_box, subst_neg, forces_and, forces_iff_of h₁ x, forces_box,
      forces_neg]
    exact and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
      not_congr (forces_iff_of h₂ y)
  | @and_box_imp A B b' S T _ _ _ _ ihA ihB ihS ihT =>
    obtain ⟨A', hA', h₁⟩ := ihA
    obtain ⟨B', hB', h₂⟩ := ihB
    choose f hf hf' using ihS
    choose g hg hg' using ihT
    let S' := S.attach.image fun C ↦ f C.val C.property
    let T' := T.attach.image fun C ↦ g C.val C.property
    have hS' : ∀ C ∈ S', LRClosure (P.erase a) true C := by
      intro C hC
      obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hC
      exact hf D hD
    have hT' : ∀ C ∈ T', LRClosure (P.erase a) true C := by
      intro C hC
      obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hC
      exact hg D hD
    use A' ⋏ □(B' 🡒 S'.disj ⋎ (T'.image (◇·)).disj), and_box_imp hA' hB' hS' hT'
    apply iff_of_forces
    intro _ _ _ _ x
    simp only [subst_and, subst_box, subst_imp, subst_or, forces_and, forces_iff_of h₁ x,
      forces_box, forces_imp, forces_or, forces_subst_disj, forces_disj, S', T']
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro _
    rw [forces_iff_of h₂ y]
    apply or_congr_right
    apply or_congr
    · constructor
      · rintro ⟨C, hC, hy⟩
        use f C hC, Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, rfl⟩,
          (forces_iff_of (hf' C hC) y).mp hy
      · rintro ⟨_, hC, hy⟩
        obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hC
        use D, hD, (forces_iff_of (hf' D hD) y).mpr hy
    · simp only [Finset.mem_image, exists_exists_and_eq_and, subst_dia, forces_dia]
      constructor
      · rintro ⟨C, hC, z, Ryz, hz⟩
        use ⟨C, hC⟩, Finset.mem_attach _ _, z, Ryz, (forces_iff_of (hg' C hC) z).mp hz
      · rintro ⟨⟨C, hC⟩, -, z, Ryz, hz⟩
        use C, hC, z, Ryz, (forces_iff_of (hg' C hC) z).mpr hz

lemma exists_subst_bot_of_mem_base (a : α) (h : A ∈ base P) :
    ∃ A' ∈ base (P.erase a), 𝐆𝐋 ⊢ A⟦a ↦ ⊥⟧ 🡘 A' := by
  rcases h with ⟨b, h⟩ | ⟨A, h, rfl⟩
  · obtain ⟨A', hA', h⟩ := exists_subst_bot a h
    use A', .inl ⟨b, hA'⟩, h
  · obtain ⟨A', hA', h⟩ := exists_subst_bot a h
    use □(∼A'), .inr ⟨A', hA', rfl⟩, box_congr' (imp_congr' h iff_refl')

lemma exists_subst_bot_of_booleanCombination (a : α) (h : BooleanCombination (base P) D) :
    ∃ D', BooleanCombination (base (P.erase a)) D' ∧ 𝐆𝐋 ⊢ D⟦a ↦ ⊥⟧ 🡘 D' := by
  induction h with
  | mem hA =>
    obtain ⟨A', hA', h⟩ := exists_subst_bot_of_mem_base a hA
    use A', mem hA', h
  | falsum => use ⊥, BooleanCombination.falsum, iff_refl'
  | imp _ _ ihA ihB =>
    obtain ⟨A', hA', h₁⟩ := ihA
    obtain ⟨B', hB', h₂⟩ := ihB
    use A' 🡒 B', imp hA' hB', imp_congr' h₁ h₂

/-- The formulas `□∼A` for `A` in the LR-closure are finitely many up to equivalence, provided the
bases over `P.erase a` are. -/
private lemma finiteUpToEquiv_box_neg
    (ih : ∀ a ∈ P, FiniteUpToEquiv (base (P.erase a))) :
    FiniteUpToEquiv ((fun A ↦ □(∼A)) '' {A | ∃ b, LRClosure P b A}) := by
  have hconj {a : α} {D D' : Formula α} (h : 𝐆𝐋 ⊢ D 🡘 D') : 𝐆𝐋 ⊢ (#a ⋏ □D) 🡘 (#a ⋏ □D') :=
    iff_of_forces fun _ _ x ↦ by
      rw [forces_and, forces_and, forces_box, forces_box]
      exact and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
        forces_iff_of h y
  have hfin : FiniteUpToEquiv ({□(∼⊥)} ∪ ⋃ a ∈ P,
      (fun D ↦ □(∼(#a ⋏ □D))) '' {D | BooleanCombination (base (P.erase a)) D}) :=
    FiniteUpToEquiv.union ⟨{□(∼⊥)}, fun A hA ↦ ⟨A, by simpa using hA, iff_refl'⟩⟩ <|
      FiniteUpToEquiv.iUnion_finset P fun a ha ↦
        (BooleanCombination.finiteUpToEquiv (ih a ha)).image fun h ↦
          box_congr' <| imp_congr' (hconj h) iff_refl'
  apply hfin.of_forall_exists
  rintro _ ⟨Z, ⟨b, hZ⟩, rfl⟩
  rcases exists_atom_and_box hZ with h | ⟨a, ha, D, hD, h⟩
  · use □(∼⊥), .inl rfl, box_congr' (imp_congr' h iff_refl')
  · obtain ⟨D', hD', h'⟩ := exists_subst_bot_of_booleanCombination a hD
    use □(∼(#a ⋏ □D')), .inr (Set.mem_iUnion₂.mpr ⟨a, ha, D', hD', rfl⟩)
    exact E_trans (box_congr' (imp_congr' h iff_refl')) <|
      E_trans box_neg_and_box_iff_subst_bot <| box_congr' <| imp_congr' (hconj h') iff_refl'

/-- - [Ign91, Lemma 6.3] -/
theorem finiteUpToEquiv_base (P : Finset α) : FiniteUpToEquiv (base P) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
  obtain ⟨F, hF⟩ := finiteUpToEquiv_box_neg fun a ha ↦ ih _ (Finset.erase_ssubset ha)
  have hL : ∀ {b Z}, LRClosure P b Z → b = true →
      ∃ B ∈ insert ⊥ (P.biUnion fun a ↦ F.powerset.image fun X ↦ #a ⋏ X.conj), 𝐆𝐋 ⊢ Z 🡘 B := by
    intro b Z h
    induction h with
    | falsum =>
      intro _
      use ⊥, Finset.mem_insert_self _ _, iff_refl'
    | @atom a ha =>
      intro _
      use #a ⋏ (∅ : Finset (Formula α)).conj, Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨∅, by simp, rfl⟩⟩
      apply iff_of_forces
      intro _ _ _ _ x
      simp [forces_and]
    | @and_box_neg A B b' _ hB ihA _ =>
      intro _
      obtain ⟨E, hE, hBE⟩ := hF _ ⟨B, ⟨b', hB⟩, rfl⟩
      obtain ⟨A', hA', hAA'⟩ := ihA rfl
      rcases Finset.mem_insert.mp hA' with rfl | hA'
      · use ⊥, Finset.mem_insert_self _ _
        apply iff_of_forces
        intro _ _ _ _ x
        simp [forces_and, forces_iff_of hAA' x]
      · obtain ⟨a, ha, hX⟩ := Finset.mem_biUnion.mp hA'
        obtain ⟨X, hX', rfl⟩ := Finset.mem_image.mp hX
        use #a ⋏ (insert E X).conj, Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_image.mpr ⟨insert E X, Finset.mem_powerset.mpr <|
            Finset.insert_subset hE (Finset.mem_powerset.mp hX'), rfl⟩⟩
        apply iff_of_forces
        intro _ _ _ _ x
        simp only [forces_and, forces_iff_of hAA' x, forces_conj, Finset.mem_insert,
          forall_eq_or_imp, ← forces_iff_of hBE x]
        tauto
    | and_box_imp =>
      intro h
      cases h
  obtain ⟨G, hGsub, hG⟩ := FiniteUpToEquiv.exists_finset_subset
    (S := {Z | LRClosure P true Z}) ⟨_, fun Z hZ ↦ hL hZ rfl⟩
  let H := (G ×ˢ (G.powerset ×ˢ G.powerset)).image fun p ↦
    □(p.1 🡒 p.2.1.disj ⋎ (p.2.2.image (◇·)).disj)
  have hR : ∀ {b Z}, LRClosure P b Z → b = false →
      ∃ l ∈ G, ∃ Y ⊆ H, 𝐆𝐋 ⊢ Z 🡘 l ⋏ Y.conj := by
    intro b Z h
    induction h with
    | falsum | atom | and_box_neg =>
      intro h
      cases h
    | @and_box_imp A B b' S T hA hB hS hT ihA _ _ _ =>
      intro _
      obtain ⟨B', hB', hBB'⟩ := hG B hB
      choose f hf hf' using fun C (hC : C ∈ S) ↦ hG C (hS C hC)
      choose g hg hg' using fun C (hC : C ∈ T) ↦ hG C (hT C hC)
      let S' := S.attach.image fun C ↦ f C.val C.property
      let T' := T.attach.image fun C ↦ g C.val C.property
      have hS' : S' ⊆ G := by
        intro C hC
        obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hC
        exact hf D hD
      have hT' : T' ⊆ G := by
        intro C hC
        obtain ⟨⟨D, hD⟩, -, rfl⟩ := Finset.mem_image.mp hC
        exact hg D hD
      have hc : □(B' 🡒 S'.disj ⋎ (T'.image (◇·)).disj) ∈ H :=
        Finset.mem_image.mpr ⟨(B', S', T'), Finset.mem_product.mpr ⟨hB',
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hS', Finset.mem_powerset.mpr hT'⟩⟩, rfl⟩
      have hbox : ∀ {κ : Type u} [Nonempty κ] (M : Model κ α) [M.IsFiniteGL] (x : M.World),
          x ⊩ □(B 🡒 S.disj ⋎ (T.image (◇·)).disj) ↔
            x ⊩ □(B' 🡒 S'.disj ⋎ (T'.image (◇·)).disj) := by
        intro κ _ M _ x
        simp only [forces_box, forces_imp, forces_or, forces_disj, Finset.mem_image,
          exists_exists_and_eq_and, forces_dia, S', T']
        apply forall_congr'
        intro y
        apply imp_congr_right
        intro _
        rw [forces_iff_of hBB' y]
        apply or_congr_right
        apply or_congr <;> constructor
        · rintro ⟨C, hC, hy⟩
          use ⟨C, hC⟩, Finset.mem_attach _ _, (forces_iff_of (hf' C hC) y).mp hy
        · rintro ⟨⟨C, hC⟩, -, hy⟩
          use C, hC, (forces_iff_of (hf' C hC) y).mpr hy
        · rintro ⟨C, hC, z, Ryz, hz⟩
          use ⟨C, hC⟩, Finset.mem_attach _ _, z, Ryz, (forces_iff_of (hg' C hC) z).mp hz
        · rintro ⟨⟨C, hC⟩, -, z, Ryz, hz⟩
          use C, hC, z, Ryz, (forces_iff_of (hg' C hC) z).mpr hz
      cases b' with
      | true =>
        obtain ⟨l, hl, hAl⟩ := hG A hA
        use l, hl, {□(B' 🡒 S'.disj ⋎ (T'.image (◇·)).disj)}, Finset.singleton_subset_iff.mpr hc
        apply iff_of_forces
        intro _ _ M _ x
        simp only [forces_and, forces_iff_of hAl x, Finset.conj_singleton, hbox M x]
      | false =>
        obtain ⟨l, hl, Y, hY, hAY⟩ := ihA rfl
        use l, hl, insert (□(B' 🡒 S'.disj ⋎ (T'.image (◇·)).disj)) Y, Finset.insert_subset hc hY
        apply iff_of_forces
        intro _ _ M _ x
        simp only [forces_and, forces_iff_of hAY x, forces_conj, Finset.mem_insert,
          forall_eq_or_imp, hbox M x]
        tauto
  use G ∪ (G ×ˢ H.powerset).image (fun p ↦ p.1 ⋏ p.2.conj) ∪ F
  rintro Z (⟨b, hZ⟩ | ⟨A, hA, rfl⟩)
  · cases b with
    | true =>
      obtain ⟨l, hl, h⟩ := hG Z hZ
      use l, Finset.mem_union_left _ (Finset.mem_union_left _ hl), h
    | false =>
      obtain ⟨l, hl, Y, hY, h⟩ := hR hZ rfl
      use l ⋏ Y.conj, Finset.mem_union_left _ <| Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(l, Y), Finset.mem_product.mpr ⟨hl, Finset.mem_powerset.mpr hY⟩, rfl⟩, h
  · obtain ⟨E, hE, h⟩ := hF _ ⟨A, ⟨true, hA⟩, rfl⟩
    use E, Finset.mem_union_right _ hE, h

/-- - [Ign91, Lemma 6.3] -/
theorem finiteUpToEquiv (P : Finset α) (b : Bool) :
    FiniteUpToEquiv {Z | LRClosure P b Z} :=
  (finiteUpToEquiv_base P).of_subset fun _ hZ ↦ .inl ⟨b, hZ⟩

/-! ## The `□`-subformulas of the LR-closure -/

private lemma box_mem_subfmls_disj₂ :
    {l : List (Formula α)} → □E ∈ (⋁l).subfmls → ∃ C ∈ l, □E ∈ C.subfmls
  | [], h => by simp [subfmls] at h
  | [A], h => ⟨A, by simp, h⟩
  | A :: B :: l, h => by
    change □E ∈ (A ⋎ ⋁(B :: l)).subfmls at h
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false] at h
    rcases h with h | h
    · use A, by simp, h
    · obtain ⟨C, hC, h⟩ := box_mem_subfmls_disj₂ h
      use C, by simp_all, h

lemma box_mem_subfmls_disj (h : □E ∈ S.disj.subfmls) : ∃ C ∈ S, □E ∈ C.subfmls := by
  obtain ⟨C, hC, h⟩ := box_mem_subfmls_disj₂ h
  use C, Finset.mem_toList.mp hC, h

/-- The bodies of the `□`-formulas occurring in the LR-closure: `∼B` for `B` in the closure, and
`B 🡒 ⋁S ⋎ ⋁◇T` for `B` and the members of `S` and `T` in its first part. -/
def IsBoxBody (P : Finset α) (E : Formula α) : Prop :=
  (∃ B b, LRClosure P b B ∧ E = ∼B) ∨
    ∃ B, ∃ S T : Finset (Formula α), LRClosure P true B ∧ (∀ C ∈ S, LRClosure P true C) ∧
      (∀ C ∈ T, LRClosure P true C) ∧ E = B 🡒 S.disj ⋎ (T.image (◇·)).disj

lemma isBoxBody_of_box_mem_subfmls (h : LRClosure P b Z) (hE : □E ∈ Z.subfmls) : IsBoxBody P E := by
  induction h with
  | falsum => simp [subfmls] at hE
  | atom => simp [subfmls] at hE
  | @and_box_neg A B b' _ hB ihA ihB =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false, box_inj] at hE
    rcases hE with hE | rfl | hE
    · exact ihA hE
    · exact .inl ⟨B, b', hB, rfl⟩
    · exact ihB hE
  | @and_box_imp A B b' S T _ hB hS hT ihA ihB ihS ihT =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false, box_inj] at hE
    rcases hE with hE | rfl | hE | hE | hE
    · exact ihA hE
    · exact .inr ⟨B, S, T, hB, hS, hT, rfl⟩
    · exact ihB hE
    · obtain ⟨C, hC, h⟩ := box_mem_subfmls_disj hE
      exact ihS C hC h
    · obtain ⟨C, hC, h⟩ := box_mem_subfmls_disj hE
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false, box_inj] at h
      rcases h with rfl | h
      · exact .inl ⟨D, true, hT D hD, rfl⟩
      · exact ihT D hD h

private lemma atom_mem_subfmls_disj₂ :
    {l : List (Formula α)} → #a ∈ (⋁l).subfmls → ∃ C ∈ l, #a ∈ C.subfmls
  | [], h => by simp [subfmls] at h
  | [A], h => ⟨A, by simp, h⟩
  | A :: B :: l, h => by
    change #a ∈ (A ⋎ ⋁(B :: l)).subfmls at h
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false] at h
    rcases h with h | h
    · use A, by simp, h
    · obtain ⟨C, hC, h⟩ := atom_mem_subfmls_disj₂ h
      use C, by simp_all, h

lemma atom_mem_subfmls_disj (h : #a ∈ S.disj.subfmls) : ∃ C ∈ S, #a ∈ C.subfmls := by
  obtain ⟨C, hC, h⟩ := atom_mem_subfmls_disj₂ h
  use C, Finset.mem_toList.mp hC, h

lemma mem_of_atom_mem_subfmls (h : LRClosure P b Z) (ha : #a ∈ Z.subfmls) : a ∈ P := by
  induction h with
  | falsum => simp [subfmls] at ha
  | atom hc =>
    cases Finset.mem_singleton.mp ha
    exact hc
  | and_box_neg _ _ ihA ihB =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false] at ha
    rcases ha with ha | ha
    · exact ihA ha
    · exact ihB ha
  | @and_box_imp A B b' S T _ _ _ _ ihA ihB ihS ihT =>
    simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      reduceCtorEq, false_or, or_false] at ha
    rcases ha with ha | ha | ha | ha
    · exact ihA ha
    · exact ihB ha
    · obtain ⟨C, hC, h⟩ := atom_mem_subfmls_disj ha
      exact ihS C hC h
    · obtain ⟨C, hC, h⟩ := atom_mem_subfmls_disj ha
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      simp only [subfmls, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        reduceCtorEq, false_or, or_false] at h
      exact ihT D hD h

end LRClosure

end FFL.ProvabilityLogic
