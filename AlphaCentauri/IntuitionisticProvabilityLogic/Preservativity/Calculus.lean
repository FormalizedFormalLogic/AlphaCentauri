module

public import AlphaCentauri.IntuitionisticProvabilityLogic.Parameters

/-!
# Calculi for preservativity

The calculi that derive preservativity statements between two modal formulas, with Visser's scheme,
the disjunction rule and Montagna's rule, and the further axioms from `A` to `□A`.

- [Moj22]
-/

@[expose] public section

namespace FFL.IntuitionisticProvabilityLogic

open Entailment Formula

variable {α β ν π : Type*}

namespace Formula

/-! ### Atoms, boxed formulas and `⊥` -/

/-- The atoms, the boxed formulas and `⊥`, written `vpb` in the literature. -/
def atomsOrBoxes : Set (Formula α) := {A | A = ⊥ ∨ (∃ a, A = atom a) ∨ ∃ B, A = □B}

/-- The parameters, the boxed formulas and `⊥`, written `pb` in the literature. -/
def parametersOrBoxes : Set (Formula (ν ⊕ π)) :=
  {A | A = ⊥ ∨ (∃ p, A = atom (.inr p)) ∨ ∃ B, A = □B}

section

variable {A B : Formula α} {a : α}

@[simp, grind .] lemma atom_mem_atomsOrBoxes : atom a ∈ atomsOrBoxes := by simp [atomsOrBoxes]
@[simp, grind .]
lemma bot_mem_atomsOrBoxes : (⊥ : Formula α) ∈ atomsOrBoxes := by simp [atomsOrBoxes]
@[simp, grind .] lemma box_mem_atomsOrBoxes : □A ∈ atomsOrBoxes := by simp [atomsOrBoxes]
@[simp, grind .]
lemma and_notMem_atomsOrBoxes : A ⋏ B ∉ atomsOrBoxes := by simp [atomsOrBoxes]
@[simp, grind .]
lemma or_notMem_atomsOrBoxes : A ⋎ B ∉ atomsOrBoxes := by simp [atomsOrBoxes]
@[simp, grind .]
lemma imp_notMem_atomsOrBoxes : A 🡒 B ∉ atomsOrBoxes := by simp [atomsOrBoxes]

@[grind →]
lemma impModalized_of_mem_atomsOrBoxes (h : A ∈ atomsOrBoxes) : A.ImpModalized := by
  cases A <;> simp_all

end

section

variable {A : Formula (ν ⊕ π)} {θ : VarSubstitution ν π}

@[grind =]
lemma mem_parametersOrBoxes_iff : A ∈ parametersOrBoxes ↔ A ∈ atomsOrBoxes ∧ A.OuterClosed := by
  cases A with
  | atom a => cases a <;> simp [parametersOrBoxes, atomsOrBoxes]
  | _ => simp [parametersOrBoxes, atomsOrBoxes]

@[grind ←]
lemma substVar_mem_parametersOrBoxes (h : A ∈ parametersOrBoxes) :
    A.substVar θ ∈ parametersOrBoxes := by
  cases A with
  | atom a => cases a <;> simp_all [parametersOrBoxes]
  | _ => simp_all [parametersOrBoxes]

lemma substOuter_mem_parametersOrBoxes (hθ : ∀ x, θ x ∈ parametersOrBoxes)
    (h : A ∈ atomsOrBoxes) : A.substOuter θ ∈ parametersOrBoxes := by
  cases A with
  | atom a => cases a <;> simp_all [parametersOrBoxes]
  | _ => simp_all [parametersOrBoxes]

end

/-! ### Implication relative to a set of formulas -/

open scoped Classical in
/-- The implication `B 🡒 E`, replaced by `E` if `E ∈ Δ`. -/
noncomputable def impUnlessMem (Δ : Set (Formula α)) (B E : Formula α) : Formula α :=
  if E ∈ Δ then E else B 🡒 E

section

variable {Δ : Set (Formula α)} {Δ' : Set (Formula β)} {B E : Formula α}
  {f : Formula α →ˡᶜ Formula β} {T : Logic β}

@[simp, grind =]
lemma impUnlessMem_of_mem (h : E ∈ Δ) : impUnlessMem Δ B E = E := ite_eq_left h

@[simp, grind =]
lemma impUnlessMem_of_notMem (h : E ∉ Δ) : impUnlessMem Δ B E = B 🡒 E := ite_eq_right h

lemma provable_impUnlessMem_map [Entailment.Minimal T] (h : E ∈ Δ → f E ∈ Δ') :
    T ⊢ impUnlessMem Δ' (f B) (f E) 🡒 f (impUnlessMem Δ B E) := by
  by_cases hE : E ∈ Δ
  · simp [hE, h hE]
  · by_cases hE' : f E ∈ Δ' <;> simp [hE, hE']

end

end Formula

namespace Logic

/-! ### The calculi -/

/-- Visser's scheme for `Δ`. Each pair `(E, F)` of `X` stands for the implication `E 🡒 F`.

- [Moj22] -/
def visserAxioms (Δ : Set (Formula α)) : Set (Formula α × Formula α) :=
  {P | ∃ (X : List (Formula α × Formula α)) (Y : List (Formula α)),
    P = ((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 ⋁Y,
      ⋁((X.map Prod.fst ++ Y).map (impUnlessMem Δ (⋀(X.map fun p ↦ p.1 🡒 p.2)))))}

@[simp, grind .]
lemma mem_visserAxioms {Δ : Set (Formula α)} (X : List (Formula α × Formula α))
    (Y : List (Formula α)) :
    ((⋀(X.map fun p ↦ p.1 🡒 p.2)) 🡒 ⋁Y,
      ⋁((X.map Prod.fst ++ Y).map (impUnlessMem Δ (⋀(X.map fun p ↦ p.1 🡒 p.2))))) ∈
      visserAxioms Δ := ⟨X, Y, rfl⟩

/-- The pairs of `A` and `□A`, the axiom `Le` of the literature. -/
def leAxioms : Set (Formula α × Formula α) := {P | P.2 = □P.1}

@[simp, grind =]
lemma mem_leAxioms_iff {A B : Formula α} : (A, B) ∈ leAxioms ↔ B = □A := Iff.rfl

/-- The pairs of `A` and `A.substOuter θ`, the axiom `A` of the literature. -/
def substOuterAxioms : Set (Formula (ν ⊕ π) × Formula (ν ⊕ π)) :=
  {P | ∃ θ : VarSubstitution ν π, P.2 = P.1.substOuter θ}

@[simp, grind =]
lemma mem_substOuterAxioms_iff {A B : Formula (ν ⊕ π)} :
    (A, B) ∈ substOuterAxioms ↔ ∃ θ : VarSubstitution ν π, B = A.substOuter θ := Iff.rfl

/-- The calculus with the axioms `𝔸`, the implications provable in `T`, conjunction, cut, the
disjunction rule, and Montagna's rule for the formulas in `Δ`. The calculus `⟦T, Δ⟧` of the
literature is the case `𝔸 = visserAxioms Δ`.

- [Moj22] -/
inductive PreservativityDerivable (T : Logic α) (Δ : Set (Formula α))
    (𝔸 : Set (Formula α × Formula α)) : Formula α → Formula α → Prop
  | imp {A B} : T ⊢ A 🡒 B → PreservativityDerivable T Δ 𝔸 A B
  | axm {A B} : (A, B) ∈ 𝔸 → PreservativityDerivable T Δ 𝔸 A B
  | conj {A B C} : PreservativityDerivable T Δ 𝔸 A B → PreservativityDerivable T Δ 𝔸 A C →
    PreservativityDerivable T Δ 𝔸 A (B ⋏ C)
  | cut {A B C} : PreservativityDerivable T Δ 𝔸 A B → PreservativityDerivable T Δ 𝔸 B C →
    PreservativityDerivable T Δ 𝔸 A C
  | disj {A B C} : PreservativityDerivable T Δ 𝔸 B A → PreservativityDerivable T Δ 𝔸 C A →
    PreservativityDerivable T Δ 𝔸 (B ⋎ C) A
  | mont {A B C} : C ∈ Δ → PreservativityDerivable T Δ 𝔸 A B →
    PreservativityDerivable T Δ 𝔸 (C 🡒 A) (C 🡒 B)

namespace PreservativityDerivable

section

variable {T : Logic α} {Δ : Set (Formula α)} {𝔸 : Set (Formula α × Formula α)} {A B : Formula α}

@[refl, simp, grind .]
protected lemma refl [Entailment.Minimal T] (A : Formula α) : T.PreservativityDerivable Δ 𝔸 A A :=
  imp C_id

instance : Trans (T.PreservativityDerivable Δ 𝔸) (T.PreservativityDerivable Δ 𝔸)
  (T.PreservativityDerivable Δ 𝔸) := ⟨cut⟩

/-- Without axioms, the calculus derives only the implications provable in `T`.

- [Moj22] -/
@[simp, grind =]
theorem empty_iff_provable_imp [Entailment.Minimal T] :
    T.PreservativityDerivable Δ ∅ A B ↔ T ⊢ A 🡒 B := by
  constructor
  · intro h
    induction h with
    | imp h => exact h
    | axm h => exact h.elim
    | conj _ _ ih₁ ih₂ => exact CK_of_C_of_C ih₁ ih₂
    | cut _ _ ih₁ ih₂ => exact C_trans ih₁ ih₂
    | disj _ _ ih₁ ih₂ => exact left_A_intro ih₁ ih₂
    | mont _ _ ih => exact CCC_of_C_right ih
  · exact imp

lemma disj₂ [Entailment.Int T] {l : List (Formula α)}
    (h : ∀ A ∈ l, T.PreservativityDerivable Δ 𝔸 A B) : T.PreservativityDerivable Δ 𝔸 (⋁l) B := by
  induction l using List.induction_with_singleton with
  | hnil => exact imp efq
  | hsingle => simpa using h
  | hcons A l hl ih =>
    rw [List.disj₂_cons_nonempty hl]
    exact disj (h A List.mem_cons_self) (ih fun C hC ↦ h C <| List.mem_cons_of_mem _ hC)

lemma mont_of_impModalized [Entailment.Minimal T] {C : Formula α} (h₁ : ⊥ ∈ Δ)
    (h₂ : ∀ D, □D ∈ Δ) (h₃ : ∀ a, ¬C.ModalizedIn a → atom a ∈ Δ) (hC : C.ImpModalized)
    (h : T.PreservativityDerivable Δ 𝔸 A B) :
    T.PreservativityDerivable Δ 𝔸 (C 🡒 A) (C 🡒 B) := by
  induction C generalizing A B with
  | atom a => exact mont (h₃ a <| by simp) h
  | falsum => exact mont h₁ h
  | box D => exact mont (h₂ D) h
  | and C D ihC ihD =>
    exact cut (imp <| K_left ECKCC) <|
      cut (ihC (by grind) hC.1 <| ihD (by grind) hC.2 h) <| imp <| K_right ECKCC
  | or C D ihC ihD =>
    have h₄ : T ⊢ (C 🡒 B) ⋏ (D 🡒 B) 🡒 C ⋎ D 🡒 B := CK_iff_CC.mpr or₃
    exact cut (conj (cut (imp <| CCC_of_C_left or₁) <| ihC (by grind) hC.1 h)
      (cut (imp <| CCC_of_C_left or₂) <| ihD (by grind) hC.2 h)) (imp h₄)
  | imp => exact hC.elim

end

section

variable {T : Logic α} {T' : Logic β} {Δ : Set (Formula α)} {Δ' : Set (Formula β)}
  {𝔸 : Set (Formula α × Formula α)} {𝔸' : Set (Formula β × Formula β)} {A B : Formula α}
  {f : Formula α →ˡᶜ Formula β}

lemma map (hT : ∀ A, T ⊢ A → T' ⊢ f A) (hΔ : ∀ C ∈ Δ, f C ∈ Δ')
    (h𝔸 : ∀ A B, (A, B) ∈ 𝔸 → T'.PreservativityDerivable Δ' 𝔸' (f A) (f B))
    (h : T.PreservativityDerivable Δ 𝔸 A B) : T'.PreservativityDerivable Δ' 𝔸' (f A) (f B) := by
  induction h with
  | imp h => exact imp <| by simpa using hT _ h
  | axm h => exact h𝔸 _ _ h
  | conj _ _ ih₁ ih₂ => simpa using conj ih₁ ih₂
  | cut _ _ ih₁ ih₂ => exact cut ih₁ ih₂
  | disj _ _ ih₁ ih₂ => simpa using disj ih₁ ih₂
  | mont hC _ ih => simpa using mont (hΔ _ hC) ih

lemma exists_mem_visserAxioms_map [Entailment.Int T'] (hΔ : ∀ C ∈ Δ, f C ∈ Δ')
    (h : (A, B) ∈ visserAxioms Δ) : ∃ C, (f A, C) ∈ visserAxioms Δ' ∧ T' ⊢ C 🡒 f B := by
  obtain ⟨X, Y, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have h₁ := mem_visserAxioms (Δ := Δ') (X.map fun p ↦ (f p.1, f p.2)) (Y.map f)
  have h₂ : ⋀((X.map fun p ↦ (f p.1, f p.2)).map fun p ↦ p.1 🡒 p.2) =
      f (⋀(X.map fun p ↦ p.1 🡒 p.2)) := by
    simp [List.map_conj₂, Function.comp_def]
  have h₃ : (X.map fun p ↦ (f p.1, f p.2)).map Prod.fst ++ Y.map f =
      (X.map Prod.fst ++ Y).map f := by
    simp [Function.comp_def]
  rw [h₂, h₃] at h₁
  rw [LogicalConnective.HomClass.map_imply, List.map_disj₂, List.map_disj₂]
  constructor
  use h₁
  apply left_Disj₂_intro
  intro C hC
  obtain ⟨_, h₄, rfl⟩ := List.mem_map.mp hC
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp h₄
  apply C_trans <| provable_impUnlessMem_map <| hΔ E
  exact right_Disj₂_intro _ <| List.mem_map_of_mem <| List.mem_map_of_mem hE

lemma map_visserAxioms_union [Entailment.Int T'] (hT : ∀ A, T ⊢ A → T' ⊢ f A)
    (hΔ : ∀ C ∈ Δ, f C ∈ Δ')
    (h𝔸 : ∀ A B, (A, B) ∈ 𝔸 →
      T'.PreservativityDerivable Δ' (visserAxioms Δ' ∪ 𝔸') (f A) (f B))
    (h : T.PreservativityDerivable Δ (visserAxioms Δ ∪ 𝔸) A B) :
    T'.PreservativityDerivable Δ' (visserAxioms Δ' ∪ 𝔸') (f A) (f B) := by
  apply map hT hΔ _ h
  rintro _ _ (h | h)
  · obtain ⟨C, h₁, h₂⟩ := exists_mem_visserAxioms_map (T' := T') hΔ h
    exact cut (axm <| .inl h₁) (imp h₂)
  · exact h𝔸 _ _ h

lemma map_visserAxioms [Entailment.Int T'] (hT : ∀ A, T ⊢ A → T' ⊢ f A)
    (hΔ : ∀ C ∈ Δ, f C ∈ Δ') (h : T.PreservativityDerivable Δ (visserAxioms Δ) A B) :
    T'.PreservativityDerivable Δ' (visserAxioms Δ') (f A) (f B) := by
  simpa using map_visserAxioms_union (𝔸 := ∅) (𝔸' := ∅) hT hΔ (by simp) <| by simpa using h

end

section

variable {T T' : Logic α} {Δ Δ' : Set (Formula α)} {𝔸 𝔸' : Set (Formula α × Formula α)}
  {A B : Formula α}

lemma mono (hT : T ⊆ T') (hΔ : Δ ⊆ Δ') (h𝔸 : 𝔸 ⊆ 𝔸') (h : T.PreservativityDerivable Δ 𝔸 A B) :
    T'.PreservativityDerivable Δ' 𝔸' A B :=
  map (f := .id) (fun _ h ↦ hT h) (fun _ h ↦ hΔ h) (fun _ _ h ↦ axm <| h𝔸 h) h

/-- The calculus with Visser's scheme and the further axioms `𝔸` is monotone in `T` and `Δ`.

- [Moj22] -/
theorem mono_visserAxioms_union [Entailment.Int T'] (hT : T ⊆ T') (hΔ : Δ ⊆ Δ')
    (h : T.PreservativityDerivable Δ (visserAxioms Δ ∪ 𝔸) A B) :
    T'.PreservativityDerivable Δ' (visserAxioms Δ' ∪ 𝔸) A B :=
  map_visserAxioms_union (f := .id) (fun _ h ↦ hT h) (fun _ h ↦ hΔ h)
    (fun _ _ h ↦ axm <| .inr h) h

lemma mono_visserAxioms [Entailment.Int T'] (hT : T ⊆ T') (hΔ : Δ ⊆ Δ')
    (h : T.PreservativityDerivable Δ (visserAxioms Δ) A B) :
    T'.PreservativityDerivable Δ' (visserAxioms Δ') A B :=
  map_visserAxioms (f := .id) (fun _ h ↦ hT h) (fun _ h ↦ hΔ h) h

end

/-- The calculus with Visser's scheme for the parameters, the boxed formulas and `⊥` and the axioms
from `A` to `□A` is closed under every substitution under which `T` is closed.

- [Moj22] -/
theorem substVar {T : Logic (ν ⊕ π)} [Entailment.Int T] {θ : VarSubstitution ν π}
    {A B : Formula (ν ⊕ π)} (hT : ∀ A, T ⊢ A → T ⊢ A.substVar θ)
    (h : T.PreservativityDerivable parametersOrBoxes
      (visserAxioms parametersOrBoxes ∪ leAxioms) A B) :
    T.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes ∪ leAxioms)
      (A.substVar θ) (B.substVar θ) := by
  apply map_visserAxioms_union (f := substHom _) hT (fun _ ↦ substVar_mem_parametersOrBoxes) _ h
  intro A B hB
  obtain rfl : B = □A := hB
  exact axm <| .inr rfl

/-- If `A` and `B` have no variables outside of boxes, then a derivation from Visser's scheme for
atoms, boxed formulas and `⊥` gives one from the scheme for parameters, boxed formulas and `⊥`. -/
lemma of_outerClosed {T : Logic (ν ⊕ π)} [Entailment.Int T] {A B : Formula (ν ⊕ π)}
    (hT : ∀ A, T ⊢ A → T ⊢ A.substOuter fun _ ↦ ⊥) (hA : A.OuterClosed) (hB : B.OuterClosed)
    (h : T.PreservativityDerivable atomsOrBoxes (visserAxioms atomsOrBoxes) A B) :
    T.PreservativityDerivable parametersOrBoxes (visserAxioms parametersOrBoxes) A B := by
  have h₁ := map_visserAxioms (T' := T) (Δ' := parametersOrBoxes) (f := substOuterHom fun _ ↦ ⊥)
    hT (fun _ ↦ substOuter_mem_parametersOrBoxes (by grind)) h
  simpa [hA.substOuter_eq, hB.substOuter_eq] using h₁

end PreservativityDerivable

end Logic

end FFL.IntuitionisticProvabilityLogic

end
