module

public import AlphaCentauri.Bootstrapping.Proof.CutFree
public import AlphaCentauri.Bootstrapping.Proof.FvSubst
public import AlphaCentauri.Bootstrapping.Proof.InductionAxiom
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.InfinitaryProof.Sequent
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Definability
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.HFS.CourseOfValues
public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.OrdinalNotation.StepDownArgument.Exponentiation

/-!
# Pre-proofs of the infinitary proof system $Z_\infty$

Term notations for infinitary pre-proofs, with their end-sequents, ordinal tags, cut ranks and
accumulation ranks.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic
namespace Bootstrapping
namespace InfinitaryProof

open OrdinalNotation StepDownArgument
open Arithmetic (numeral)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PreProof

variable {c d e j k m s A M X D Γ p q α : V}

/-! ## Constructors -/

/-- A pre-proof code with tag `t`, data `D` and immediate subterms `p` and `q`. -/
noncomputable def node (t D p q : V) : V := t ∷ ⟪D, p, q⟫

/-- The data of a pre-proof code. -/
noncomputable def data (c : V) : V := π₁ (sndIdx c)

/-- The first immediate subterm of a pre-proof code. -/
noncomputable def left (c : V) : V := π₁ (π₂ (sndIdx c))

/-- The second immediate subterm of a pre-proof code. -/
noncomputable def right (c : V) : V := π₂ (π₂ (sndIdx c))

instance data_definable : 𝚺ᴬ₁-Function₁ (data : V → V) := by unfold data; definability

instance left_definable : 𝚺ᴬ₁-Function₁ (left : V → V) := by unfold left; definability

instance right_definable : 𝚺ᴬ₁-Function₁ (right : V → V) := by unfold right; definability

@[simp] lemma fstIdx_node (t D p q : V) : fstIdx (node t D p q) = t := by simp [node]

@[simp] lemma data_node (t D p q : V) : data (node t D p q) = D := by simp [node, data]

@[simp] lemma left_node (t D p q : V) : left (node t D p q) = p := by simp [node, left]

@[simp] lemma right_node (t D p q : V) : right (node t D p q) = q := by simp [node, right]

lemma left_lt (hc : c ≠ 0) : left c < c := lt_of_le_of_lt (pi₁_le_self _) (pi₂_sndIdx_lt hc)

lemma right_lt (hc : c ≠ 0) : right c < c := lt_of_le_of_lt (pi₂_le_self _) (pi₂_sndIdx_lt hc)

@[simp] lemma node_ne_zero (t D p q : V) : node t D p q ≠ 0 := by simp [node]

/-- The embedding $[d]_{(M, e)}$ of a cut-free derivation `d`, whose free variables are evaluated
by the numerals `e`, hiding the formulas listed in the first components of `X`, with cut rank
`c`.
- [Fre15, Definition 2.4] -/
noncomputable def embedding (d M e X c : V) : V := node 1 ⟪d, M, e, X, c⟫ 0 0

/-- The axiom $\mathrm{Ax}^\alpha_\Gamma$.
- [Fre15, Definition 2.4] -/
noncomputable def axiomLeaf (α Γ : V) : V := node 2 ⟪α, Γ⟫ 0 0

/-- The accumulation $\mathrm{Acc}_{m, s} p$.
- [Fre15, Definition 2.4] -/
noncomputable def accumulation (m s p : V) : V := node 3 ⟪m, s⟫ p 0

/-- The cut $\mathrm{Cut}_A p q$ of rank `k`, where `p` contains the complement of `A`.
- [Fre15, Definition 2.4] -/
noncomputable def cut (k A p q : V) : V := node 4 ⟪k, A⟫ p q

/-- The inversion of the universal formula `A` at `m`.
- [Fre15, Definition 2.4] -/
noncomputable def inversionAll (A m p : V) : V := node 5 ⟪A, m⟫ p 0

/-- The inversion of the conjunction `A` to its `j`-th conjunct. -/
noncomputable def inversionAnd (A j p : V) : V := node 6 ⟪A, j⟫ p 0

/-- The inversion of the disjunction `A` to both disjuncts. -/
noncomputable def inversionOr (A p : V) : V := node 7 A p 0

/-- The reduction $R_A p q$ of rank `k`.
- [Fre15, Definition 2.4] -/
noncomputable def reduction (k A p q : V) : V := node 8 ⟪k, A⟫ p q

/-- The cut elimination $E_0$ for ordinal tags below $\omega^2$.
- [Fre15, Definition 2.4] -/
noncomputable def cutEliminationZero (p : V) : V := node 9 0 p 0

/-- The cut elimination $E$.
- [Fre15, Definition 2.4] -/
noncomputable def cutElimination (p : V) : V := node 10 0 p 0

instance node_definable : 𝚺ᴬ₁-Function₄ (node : V → V → V → V → V) := by
  unfold node
  definability

instance axiomLeaf_definable : 𝚺ᴬ₁-Function₂ (axiomLeaf : V → V → V) := by
  unfold axiomLeaf
  definability

instance accumulation_definable : 𝚺ᴬ₁-Function₃ (accumulation : V → V → V → V) := by
  unfold accumulation
  definability

instance cut_definable : 𝚺ᴬ₁-Function₄ (cut : V → V → V → V → V) := by
  unfold cut
  definability

instance inversionAll_definable : 𝚺ᴬ₁-Function₃ (inversionAll : V → V → V → V) := by
  unfold inversionAll
  definability

instance inversionAnd_definable : 𝚺ᴬ₁-Function₃ (inversionAnd : V → V → V → V) := by
  unfold inversionAnd
  definability

instance inversionOr_definable : 𝚺ᴬ₁-Function₂ (inversionOr : V → V → V) := by
  unfold inversionOr
  definability

instance reduction_definable : 𝚺ᴬ₁-Function₄ (reduction : V → V → V → V → V) := by
  unfold reduction
  definability

instance cutEliminationZero_definable : 𝚺ᴬ₁-Function₁ (cutEliminationZero : V → V) := by
  unfold cutEliminationZero
  definability

instance cutElimination_definable : 𝚺ᴬ₁-Function₁ (cutElimination : V → V) := by
  unfold cutElimination
  definability

lemma lt_accumulation (m s p : V) : p < accumulation m s p := by
  simpa [accumulation] using left_lt (node_ne_zero 3 ⟪m, s⟫ p 0)

lemma lt_cut_left (k A p q : V) : p < cut k A p q := by
  simpa [cut] using left_lt (node_ne_zero 4 ⟪k, A⟫ p q)

lemma lt_cut_right (k A p q : V) : q < cut k A p q := by
  simpa [cut] using right_lt (node_ne_zero 4 ⟪k, A⟫ p q)

lemma lt_inversionAll (A m p : V) : p < inversionAll A m p := by
  simpa [inversionAll] using left_lt (node_ne_zero 5 ⟪A, m⟫ p 0)

lemma lt_inversionAnd (A j p : V) : p < inversionAnd A j p := by
  simpa [inversionAnd] using left_lt (node_ne_zero 6 ⟪A, j⟫ p 0)

lemma lt_inversionOr (A p : V) : p < inversionOr A p := by
  simpa [inversionOr] using left_lt (node_ne_zero 7 A p 0)

lemma lt_reduction_left (k A p q : V) : p < reduction k A p q := by
  simpa [reduction] using left_lt (node_ne_zero 8 ⟪k, A⟫ p q)

lemma lt_reduction_right (k A p q : V) : q < reduction k A p q := by
  simpa [reduction] using right_lt (node_ne_zero 8 ⟪k, A⟫ p q)

lemma lt_cutEliminationZero (p : V) : p < cutEliminationZero p := by
  simpa [cutEliminationZero] using left_lt (node_ne_zero 9 0 p 0)

lemma lt_cutElimination (p : V) : p < cutElimination p := by
  simpa [cutElimination] using left_lt (node_ne_zero 10 0 p 0)

/-- The values of the recursion `step` on pre-proof codes along their immediate subterms. -/
noncomputable abbrev recursion (step : V → V → V → V) [𝚺ᴬ₁-Function₃ step] : V → V :=
  CourseOfValues.TreeRec.result left right step

lemma recursion_eq (step : V → V → V → V) [𝚺ᴬ₁-Function₃ step] (t D p q : V) :
    recursion step (node t D p q) = step (node t D p q) (recursion step p) (recursion step q) := by
  have := CourseOfValues.TreeRec.result_eq_of_lt (l := left) (r := right) (step := step)
    (left_lt (node_ne_zero t D p q)) (right_lt (node_ne_zero t D p q))
  simpa only [left_node, right_node] using this

/-! ## End-sequents -/

open Classical in
/-- The formula `ψ` of an embedded derivation, or $M \notin \mathrm{N}$ if `ψ` is listed in the
first components of `X`. -/
noncomputable def hide (X M ψ : V) : V := if ∃ x ∈ X, π₁ x = ψ then natNotMem M else ψ

open Classical in
instance hide_definable : 𝚺ᴬ₁-Function₃ (hide : V → V → V → V) := by
  unfold hide
  apply definableFunction_ite <;> definability

/-- The closed normal form of a formula `p` of an embedded derivation, whose free variables are
evaluated by the numerals `e`, or $M \notin \mathrm{N}$ if it is listed in `X`. -/
noncomputable def embeddedFormula (e X M p : V) : V := hide X M (nf (fvSubst ℒₒᵣ e p))

instance embeddedFormula_definable :
    𝚺ᴬ₁-Function₄ (embeddedFormula : V → V → V → V → V) := by
  unfold embeddedFormula
  definability

/-- The end-sequent of the embedding $[d]_{(M, e)}$: the closed normal forms of the formulas of
the end-sequent of `d` that are not listed in `X`, together with $M \notin \mathrm{N}$.
- [Fre15, Definition 2.5] -/
noncomputable def embeddingEndSequent (d M e X : V) : V :=
  letI : 𝚺ᴬ₁-Function₁ (embeddedFormula e X M) := by definability
  insert (natNotMem M) (hfsImage (embeddedFormula e X M) (fstIdx d))

lemma mem_embeddingEndSequent_iff {ψ : V} :
    ψ ∈ embeddingEndSequent d M e X ↔
      ψ = natNotMem M ∨ ∃ p ∈ fstIdx d, ψ = embeddedFormula e X M p := by
  let _ : 𝚺ᴬ₁-Function₁ (embeddedFormula e X M) := by definability
  simp [embeddingEndSequent, mem_hfsImage_iff]

instance embeddingEndSequent_definable :
    𝚺ᴬ₁-Function₄ (embeddingEndSequent : V → V → V → V → V) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ natNotMem (v 2) ∈ v 0 ∧
      (∀ ψ ∈ v 0, ψ = natNotMem (v 2) ∨
        ∃ p ∈ fstIdx (v 1), ψ = embeddedFormula (v 3) (v 4) (v 2) p) ∧
      ∀ p ∈ fstIdx (v 1), embeddedFormula (v 3) (v 4) (v 2) p ∈ v 0)
  · definability
  · intro v
    constructor
    · rintro h
      rw [h]
      simp only [mem_embeddingEndSequent_iff]
      and_intros
      · exact Or.inl rfl
      · intro ψ hψ
        exact hψ
      · intro p hp
        exact Or.inr ⟨p, hp, rfl⟩
    · rintro ⟨h₁, h₂, h₃⟩
      apply mem_ext
      intro ψ
      rw [mem_embeddingEndSequent_iff]
      constructor
      · exact h₂ ψ
      · rintro (rfl | ⟨p, hp, rfl⟩)
        · exact h₁
        · exact h₃ p hp

/-- `embeddingEndSequent` read off the data `⟪d, M, e, X, c⟫` of an embedding. -/
noncomputable def embeddingEndSequentOfData (D : V) : V :=
  embeddingEndSequent (π₁ D) (π₁ (π₂ D)) (π₁ (π₂ (π₂ D))) (π₁ (π₂ (π₂ (π₂ D))))

instance embeddingEndSequentOfData_definable :
    𝚺ᴬ₁-Function₁ (embeddingEndSequentOfData : V → V) :=
  Bounding.HierarchySymbol.DefinableFunction₄.comp (F := embeddingEndSequent)
    (by definability) (by definability) (by definability) (by definability)

@[simp]
lemma embeddingEndSequentOfData_eq (d M e X c : V) :
    embeddingEndSequentOfData ⟪d, M, e, X, c⟫ = embeddingEndSequent d M e X := by
  simp [embeddingEndSequentOfData]

/-- The instance $B(m)$ of a universal formula $A \equiv \forall x\, B(x)$, in normal form. -/
noncomputable def allInstance (A m : V) : V := nf (substs1 ℒₒᵣ (numeral m) (sndIdx A))

instance allInstance_definable : 𝚺ᴬ₁-Function₂ (allInstance : V → V → V) := by
  unfold allInstance
  definability

/-- The end-sequent $\Gamma \setminus \{\neg A\} \cup \Delta \setminus \{A\}$ of a cut on `A`. -/
noncomputable def cutEndSequent (A Γ Δ : V) : V := bitRemove (complement A) Γ ∪ bitRemove A Δ

instance cutEndSequent_definable : 𝚺ᴬ₁-Function₃ (cutEndSequent : V → V → V → V) := by
  unfold cutEndSequent
  definability

/-- The end-sequent $\{m \notin \mathrm{N}, B(m)\} \cup \Gamma \setminus \{A\}$ of the inversion of
$A \equiv \forall x\, B(x)$ at `m`. -/
noncomputable def inversionAllEndSequent (A m Γ : V) : V :=
  insert (natNotMem m) (insert (allInstance A m) (bitRemove A Γ))

instance inversionAllEndSequent_definable :
    𝚺ᴬ₁-Function₃ (inversionAllEndSequent : V → V → V → V) := by
  unfold inversionAllEndSequent
  definability

/-- The end-sequent $\{A_j\} \cup \Gamma \setminus \{A\}$ of the inversion of
$A \equiv A_0 \land A_1$ to $A_j$. -/
noncomputable def inversionAndEndSequent (A j Γ : V) : V :=
  insert (if j = 0 then π₁ (sndIdx A) else π₂ (sndIdx A)) (bitRemove A Γ)

instance inversionAndEndSequent_definable :
    𝚺ᴬ₁-Function₃ (inversionAndEndSequent : V → V → V → V) := by
  apply Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v ↦ (v 2 = 0 ∧ v 0 = insert (π₁ (sndIdx (v 1))) (bitRemove (v 1) (v 3))) ∨
      (v 2 ≠ 0 ∧ v 0 = insert (π₂ (sndIdx (v 1))) (bitRemove (v 1) (v 3))))
  · definability
  · intro v
    by_cases h : v 2 = 0 <;> simp [inversionAndEndSequent, h]

/-- The end-sequent $\{A_0, A_1\} \cup \Gamma \setminus \{A\}$ of the inversion of
$A \equiv A_0 \lor A_1$. -/
noncomputable def inversionOrEndSequent (A Γ : V) : V :=
  insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (bitRemove A Γ))

instance inversionOrEndSequent_definable :
    𝚺ᴬ₁-Function₂ (inversionOrEndSequent : V → V → V) := by
  unfold inversionOrEndSequent
  definability

/-- The value of `endSequent c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def endSequentStep (c r s : V) : V :=
  if fstIdx c = 1 then embeddingEndSequentOfData (data c)
  else if fstIdx c = 2 then π₂ (data c)
  else if fstIdx c = 3 ∧ π₁ (data c) = 0 then r
  else if fstIdx c = 3 then insert (natNotMem (π₁ (data c) - 1)) r
  else if fstIdx c = 4 ∨ fstIdx c = 8 then cutEndSequent (π₂ (data c)) r s
  else if fstIdx c = 5 then inversionAllEndSequent (π₁ (data c)) (π₂ (data c)) r
  else if fstIdx c = 6 then inversionAndEndSequent (π₁ (data c)) (π₂ (data c)) r
  else if fstIdx c = 7 then inversionOrEndSequent (data c) r
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r
  else ∅

open Classical in
instance endSequentStep_definable : 𝚺ᴬ₁-Function₃ (endSequentStep : V → V → V → V) := by
  unfold endSequentStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability)
    (Bounding.HierarchySymbol.DefinableFunction₃.comp (F := inversionAndEndSequent)
      (by definability) (by definability) (by definability))
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The end-sequent of a pre-proof.
- [Fre15, Definition 2.5] -/
noncomputable def endSequent : V → V := recursion endSequentStep

instance endSequent_definable : 𝚺ᴬ₁-Function₁ (endSequent : V → V) := by
  unfold endSequent
  infer_instance

@[simp]
lemma endSequent_embedding (d M e X c : V) :
    endSequent (embedding d M e X c) = embeddingEndSequent d M e X := by
  simp [endSequent, embedding, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_axiomLeaf (α Γ : V) : endSequent (axiomLeaf α Γ) = Γ := by
  simp [endSequent, axiomLeaf, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_accumulation_zero (s p : V) :
    endSequent (accumulation 0 s p) = endSequent p := by
  simp [endSequent, accumulation, recursion_eq, endSequentStep]

lemma endSequent_accumulation (hm : m ≠ 0) (s p : V) :
    endSequent (accumulation m s p) = insert (natNotMem (m - 1)) (endSequent p) := by
  simp [endSequent, accumulation, recursion_eq, endSequentStep, hm]

@[simp]
lemma endSequent_cut (k A p q : V) :
    endSequent (cut k A p q) =
      bitRemove (complement A) (endSequent p) ∪ bitRemove A (endSequent q) := by
  simp [endSequent, cut, recursion_eq, endSequentStep, cutEndSequent]

@[simp]
lemma endSequent_inversionAll (A m p : V) :
    endSequent (inversionAll A m p) =
      insert (natNotMem m) (insert (allInstance A m) (bitRemove A (endSequent p))) := by
  simp [endSequent, inversionAll, recursion_eq, endSequentStep, inversionAllEndSequent]

lemma endSequent_inversionAnd (A j p : V) :
    endSequent (inversionAnd A j p) =
      insert (if j = 0 then π₁ (sndIdx A) else π₂ (sndIdx A)) (bitRemove A (endSequent p)) := by
  simp [endSequent, inversionAnd, recursion_eq, endSequentStep, inversionAndEndSequent]

@[simp]
lemma endSequent_inversionAnd_qqAnd (A₀ A₁ j p : V) :
    endSequent (inversionAnd (A₀ ^⋏ A₁) j p) =
      insert (if j = 0 then A₀ else A₁) (bitRemove (A₀ ^⋏ A₁) (endSequent p)) := by
  simp [endSequent_inversionAnd, qqAnd, sndIdx]

lemma endSequent_inversionOr (A p : V) :
    endSequent (inversionOr A p) =
      insert (π₁ (sndIdx A)) (insert (π₂ (sndIdx A)) (bitRemove A (endSequent p))) := by
  simp [endSequent, inversionOr, recursion_eq, endSequentStep, inversionOrEndSequent]

@[simp]
lemma endSequent_inversionOr_qqOr (A₀ A₁ p : V) :
    endSequent (inversionOr (A₀ ^⋎ A₁) p) =
      insert A₀ (insert A₁ (bitRemove (A₀ ^⋎ A₁) (endSequent p))) := by
  simp [endSequent_inversionOr, qqOr, sndIdx]

@[simp]
lemma endSequent_reduction (k A p q : V) :
    endSequent (reduction k A p q) =
      bitRemove (complement A) (endSequent p) ∪ bitRemove A (endSequent q) := by
  simp [endSequent, reduction, recursion_eq, endSequentStep, cutEndSequent]

@[simp]
lemma endSequent_cutEliminationZero (p : V) :
    endSequent (cutEliminationZero p) = endSequent p := by
  simp [endSequent, cutEliminationZero, recursion_eq, endSequentStep]

@[simp]
lemma endSequent_cutElimination (p : V) : endSequent (cutElimination p) = endSequent p := by
  simp [endSequent, cutElimination, recursion_eq, endSequentStep]

/-! ## Ordinal tags -/

/-- The value of `ordinalTag c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def ordinalTagStep (c r s : V) : V :=
  if fstIdx c = 1 then oadd (oadd 0 1 0) (2 * π₁ (data c) + 1) 0
  else if fstIdx c = 2 then π₁ (data c)
  else if fstIdx c = 3 then top (π₂ (data c))
  else if fstIdx c = 4 then addTerm r 0 1
  else if fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 then r
  else if fstIdx c = 8 then meshingSum r s
  else if fstIdx c = 9 then ordinalThreePow r
  else if fstIdx c = 10 then oadd r 1 0
  else 0

open Classical in
instance ordinalTagStep_definable : 𝚺ᴬ₁-Function₃ (ordinalTagStep : V → V → V → V) := by
  unfold ordinalTagStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The ordinal tag of a pre-proof. The embedding of a derivation `d` gets $\omega \cdot (2d + 1)$,
the code `d` bounding the height of the derivation.
- [Fre15, Definition 2.5] -/
noncomputable def ordinalTag : V → V := recursion ordinalTagStep

instance ordinalTag_definable : 𝚺ᴬ₁-Function₁ (ordinalTag : V → V) := by
  unfold ordinalTag
  infer_instance

@[simp]
lemma ordinalTag_embedding (d M e X c : V) :
    ordinalTag (embedding d M e X c) = oadd (oadd 0 1 0) (2 * d + 1) 0 := by
  simp [ordinalTag, embedding, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_axiomLeaf (α Γ : V) : ordinalTag (axiomLeaf α Γ) = α := by
  simp [ordinalTag, axiomLeaf, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_accumulation (m s p : V) : ordinalTag (accumulation m s p) = top s := by
  simp [ordinalTag, accumulation, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cut (k A p q : V) : ordinalTag (cut k A p q) = addTerm (ordinalTag p) 0 1 := by
  simp [ordinalTag, cut, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionAll (A m p : V) : ordinalTag (inversionAll A m p) = ordinalTag p := by
  simp [ordinalTag, inversionAll, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionAnd (A j p : V) : ordinalTag (inversionAnd A j p) = ordinalTag p := by
  simp [ordinalTag, inversionAnd, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_inversionOr (A p : V) : ordinalTag (inversionOr A p) = ordinalTag p := by
  simp [ordinalTag, inversionOr, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_reduction (k A p q : V) :
    ordinalTag (reduction k A p q) = meshingSum (ordinalTag p) (ordinalTag q) := by
  simp [ordinalTag, reduction, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cutEliminationZero (p : V) :
    ordinalTag (cutEliminationZero p) = ordinalThreePow (ordinalTag p) := by
  simp [ordinalTag, cutEliminationZero, recursion_eq, ordinalTagStep]

@[simp]
lemma ordinalTag_cutElimination (p : V) :
    ordinalTag (cutElimination p) = oadd (ordinalTag p) 1 0 := by
  simp [ordinalTag, cutElimination, recursion_eq, ordinalTagStep]

/-! ## Cut ranks and accumulation ranks -/

/-- The value of `cutRank c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def cutRankStep (c r s : V) : V :=
  if fstIdx c = 1 then π₂ (π₂ (π₂ (π₂ (data c))))
  else if fstIdx c = 3 ∨ fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 then r
  else if fstIdx c = 4 then max (π₁ (data c)) (max r s)
  else if fstIdx c = 8 then max (π₁ (data c) - 1) (max r s)
  else if fstIdx c = 9 ∨ fstIdx c = 10 then r - 1
  else 0

open Classical in
instance cutRankStep_definable : 𝚺ᴬ₁-Function₃ (cutRankStep : V → V → V → V) := by
  unfold cutRankStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The cut rank of a pre-proof.
- [Fre15, Definition 2.5] -/
noncomputable def cutRank : V → V := recursion cutRankStep

instance cutRank_definable : 𝚺ᴬ₁-Function₁ (cutRank : V → V) := by
  unfold cutRank
  infer_instance

@[simp]
lemma cutRank_embedding (d M e X c : V) : cutRank (embedding d M e X c) = c := by
  simp [cutRank, embedding, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_axiomLeaf (α Γ : V) : cutRank (axiomLeaf α Γ) = 0 := by
  simp [cutRank, axiomLeaf, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_accumulation (m s p : V) : cutRank (accumulation m s p) = cutRank p := by
  simp [cutRank, accumulation, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cut (k A p q : V) :
    cutRank (cut k A p q) = max k (max (cutRank p) (cutRank q)) := by
  simp [cutRank, cut, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionAll (A m p : V) : cutRank (inversionAll A m p) = cutRank p := by
  simp [cutRank, inversionAll, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionAnd (A j p : V) : cutRank (inversionAnd A j p) = cutRank p := by
  simp [cutRank, inversionAnd, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_inversionOr (A p : V) : cutRank (inversionOr A p) = cutRank p := by
  simp [cutRank, inversionOr, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_reduction (k A p q : V) :
    cutRank (reduction k A p q) = max (k - 1) (max (cutRank p) (cutRank q)) := by
  simp [cutRank, reduction, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cutEliminationZero (p : V) :
    cutRank (cutEliminationZero p) = cutRank p - 1 := by
  simp [cutRank, cutEliminationZero, recursion_eq, cutRankStep]

@[simp]
lemma cutRank_cutElimination (p : V) : cutRank (cutElimination p) = cutRank p - 1 := by
  simp [cutRank, cutElimination, recursion_eq, cutRankStep]

/-- The value of `accumulationRank c`, given its values `r` and `s` at the immediate subterms. -/
noncomputable def accumulationRankStep (c r s : V) : V :=
  if fstIdx c = 3 ∨ fstIdx c = 5 ∨ fstIdx c = 6 ∨ fstIdx c = 7 then r
  else if fstIdx c = 4 then max r s
  else if fstIdx c = 8 ∨ fstIdx c = 9 ∨ fstIdx c = 10 then 1
  else 0

open Classical in
instance accumulationRankStep_definable :
    𝚺ᴬ₁-Function₃ (accumulationRankStep : V → V → V → V) := by
  unfold accumulationRankStep
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  apply definableFunction_ite (by definability) (by definability)
  definability

/-- The accumulation rank of a pre-proof. Unlike [Fre15], inversions keep the accumulation rank.
- [Fre15, Definition 2.5] -/
noncomputable def accumulationRank : V → V := recursion accumulationRankStep

instance accumulationRank_definable : 𝚺ᴬ₁-Function₁ (accumulationRank : V → V) := by
  unfold accumulationRank
  infer_instance

@[simp]
lemma accumulationRank_embedding (d M e X c : V) :
    accumulationRank (embedding d M e X c) = 0 := by
  simp [accumulationRank, embedding, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_axiomLeaf (α Γ : V) : accumulationRank (axiomLeaf α Γ) = 0 := by
  simp [accumulationRank, axiomLeaf, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_accumulation (m s p : V) :
    accumulationRank (accumulation m s p) = accumulationRank p := by
  simp [accumulationRank, accumulation, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cut (k A p q : V) :
    accumulationRank (cut k A p q) = max (accumulationRank p) (accumulationRank q) := by
  simp [accumulationRank, cut, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionAll (A m p : V) :
    accumulationRank (inversionAll A m p) = accumulationRank p := by
  simp [accumulationRank, inversionAll, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionAnd (A j p : V) :
    accumulationRank (inversionAnd A j p) = accumulationRank p := by
  simp [accumulationRank, inversionAnd, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_inversionOr (A p : V) :
    accumulationRank (inversionOr A p) = accumulationRank p := by
  simp [accumulationRank, inversionOr, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_reduction (k A p q : V) : accumulationRank (reduction k A p q) = 1 := by
  simp [accumulationRank, reduction, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cutEliminationZero (p : V) :
    accumulationRank (cutEliminationZero p) = 1 := by
  simp [accumulationRank, cutEliminationZero, recursion_eq, accumulationRankStep]

@[simp]
lemma accumulationRank_cutElimination (p : V) : accumulationRank (cutElimination p) = 1 := by
  simp [accumulationRank, cutElimination, recursion_eq, accumulationRankStep]

end PreProof

end InfinitaryProof
end Bootstrapping
end FFL.FirstOrder.Arithmetic
