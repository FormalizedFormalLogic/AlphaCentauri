module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Hierarchy
public import AlphaCentauri.FirstOrder.Arithmetic.Schemata
public import AlphaCentauri.FirstOrder.Tarski.Elementary
public import AlphaCentauri.FirstOrder.Tarski.EndExtension
public import AlphaCentauri.FirstOrder.Tarski.Type
public import AlphaCentauri.FirstOrder.Tarski.DefinableElement
public import Foundation.FirstOrder.Arithmetic.Collection.Basic
public import Foundation.FirstOrder.Arithmetic.Definability.PrenexDefinable
public import Foundation.FirstOrder.Arithmetic.Exponential.Bit
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic
public import Foundation.FirstOrder.Arithmetic.Schema.DeltaInduction
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness

/-! # End extensions, cuts and elementary embeddings of models of arithmetic

-/

@[expose] public section

namespace FFL.FirstOrder

universe u v w

open Semiformula Tarski.Structure Arithmetic

/-! ## End extensions -/

/-- An end extension of `ℒₒᵣ`-structures: an embedding with nothing new below its image.
- [HP98, Definition IV.1.3(2)]
- [vO99, §3.1] -/
notation:50 M " ⊆ₑ " N => EndExtension ℬ[<, ℒₒᵣ] M N

/-- A proper end extension of `ℒₒᵣ`-structures: an end extension which is not surjective.
- [HP98, Definition IV.1.14]
- [vO99, §3.2] -/
notation:50 M " ⊂ₑ " N => ProperEndExtension ℬ[<, ℒₒᵣ] M N

namespace EndExtension

section

variable {M : Type u} {N : Type v} [ORingStructure M] [ORingStructure N] (e : M ⊆ₑ N)

@[simp, grind =]
lemma emb_lt_emb {x y : M} : e x < e y ↔ x < y :=
  EmbeddingClass.map_lt_map_iff e.emb

lemma mem_range_of_lt {a : M} {b : N} (h : b < e a) : b ∈ Set.range e.emb :=
  e.isInitial.initial (R := Semiformula.Operator.LT.lt) (Set.mem_singleton _) a b (by simpa using h)

/-- The end extension given by an embedding whose image is closed downward under `<`.
- [Kay91, Definition 2.6] -/
def ofInitial (ι : M ↪ₛ[ℒₒᵣ] N) (hι : ∀ x y, y < ι x → y ∈ Set.range ι) : M ⊆ₑ N where
  emb := ι
  isInitial := {
    operator_iff := by
      intro R hR a b
      obtain rfl := Set.mem_singleton_iff.mp hR
      simp
    initial := by
      intro R hR a b hb
      obtain rfl := Set.mem_singleton_iff.mp hR
      exact hι a b (by simpa using hb)
  }

include e

/-- A structure with an end extension modelling `𝗣𝗔⁻` is itself a model of `𝗣𝗔⁻`.
- [vO99, Exercise 40] -/
theorem models_peanoMinus [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_theory_iff.mpr <| by
  intro σ hσ
  rcases hσ
  case equal hσ =>
    have h₁ : M↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory) := inferInstance
    exact models_theory_iff.mp h₁ _ hσ
  case addZero | addAssoc | addComm | mulZero | mulOne | mulAssoc | mulComm | distr =>
    simp [← e.emb_eq_emb, add_comm, add_left_comm, mul_comm, mul_left_comm, mul_add]
  case addEqOfLt =>
    suffices ∀ x y : M, x < y → ∃ z < y + 1, x + z = y by
      simpa [Semiformula.eval_bexsLTSucc] using this
    intro x y h
    obtain ⟨z, hz, hzeq⟩ :=
      Arithmetic.add_eq_of_lt_bounded (e x) (e y) (by simpa using h)
    have h₁ : z ≤ e y := hzeq ▸ le_add_self
    obtain ⟨w, rfl⟩ : z ∈ Set.range e :=
      h₁.lt_or_eq.elim e.mem_range_of_lt fun h₂ ↦ ⟨y, h₂.symm⟩
    use w
    and_intros
    · exact e.emb_lt_emb.mp (by simpa using hz)
    · exact e.emb_injective (by simpa using hzeq)
  case zeroLe =>
    suffices ∀ x : M, 0 ≤ x by simpa [le_iff_of_eq_of_lt, le_def] using this
    intro x
    rcases le_def.mp (Arithmetic.zero_le (e x)) with h | h
    · exact le_def.mpr <| Or.inl <| e.emb_injective (by simpa using h)
    · exact le_def.mpr <| Or.inr <| e.emb_lt_emb.mp (by simpa using h)
  case zeroLtOne =>
    suffices (0 : M) < 1 by simpa using this
    exact e.emb_lt_emb.mp (by simp)
  case oneLeOfZeroLt =>
    suffices ∀ x : M, 0 < x → 1 ≤ x by
      simpa [le_iff_of_eq_of_lt, le_def] using this
    intro x h
    have h₁ : (0 : N) < e x := by simpa using e.emb_lt_emb.mpr h
    rcases le_def.mp (one_le_of_zero_lt _ h₁) with h₂ | h₂
    · exact le_def.mpr <| Or.inl <| e.emb_injective (by simpa using h₂)
    · exact le_def.mpr <| Or.inr <| e.emb_lt_emb.mp (by simpa using h₂)
  case addLtAdd =>
    suffices ∀ x y z : M, x < y → x + z < y + z by simpa using this
    intro x y z h
    exact e.emb_lt_emb.mp (by simpa using add_lt_add _ _ (e z) (e.emb_lt_emb.mpr h))
  case mulLtMul =>
    suffices ∀ x y z : M, x < y → 0 < z → x * z < y * z by simpa using this
    intro x y z h hz
    have h₁ : (0 : N) < e z := by simpa using e.emb_lt_emb.mpr hz
    exact e.emb_lt_emb.mp (by simpa using mul_lt_mul _ _ (e z) (e.emb_lt_emb.mpr h) h₁)
  case ltIrrefl =>
    suffices ∀ x : M, ¬x < x by simpa using this
    intro x h
    exact Arithmetic.lt_irrefl (e x) (by grind)
  case ltTrans =>
    simpa using fun x y z : M ↦ Arithmetic.lt_trans (e x) (e y) (e z)
  case ltTri =>
    simpa [e.emb_eq_emb] using fun x y : M ↦ lt_tri (e x) (e y)

/-- A structure with an end extension modelling `𝗜𝚺₀` is itself a model of `𝗜𝚺₀`.
- [HP98, Remark IV.1.21(2)] -/
theorem models_ISigma0 [N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := e.models_peanoMinus
  have hind {φ : ArithmeticSemiformula ℕ 1} (hφ : ℬ[<, ℒₒᵣ].Closure φ) (v : ℕ → M)
      (h0 : φ.Eval ![0] v) (hs : ∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) (a : M) :
      φ.Eval ![a] v := by
    have h₁ : ∀ x : M, φ.Eval ![x] v ↔ φ.Eval ![e x] (e.emb ∘ v) := by
      intro x
      simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using
        Bounding.bounded_absolute e.emb hφ ![x] v
    have h₂ : ∀ y : N, y < e a + 1 → φ.Eval ![y] (e.emb ∘ v) := by
      intro y
      induction y using InductionScheme.succ_induction' (V := N) (C := ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0) with
      | definable =>
        exact ⟨(e a + 1) :>ₙ fun j ↦ e (v j),
          “#0 < &0” 🡒 (Rew.rewriteMap Nat.succ ▹ φ), by simp [hφ.hierarchy],
          by intro x; simp [Semiformula.eval_rewriteMap, Function.comp_def]⟩
      | zero => intro _; simpa using (h₁ 0).mp h0
      | succ y ih =>
        intro hy
        have h₃ : y < e a := lt_of_lt_of_le (lt_add_one y) (lt_succ_iff_le.mp hy)
        obtain ⟨x, rfl⟩ := e.mem_range_of_lt h₃
        simpa using (h₁ (x + 1)).mp (hs x ((h₁ x).mpr (ih (lt_trans h₃ (lt_add_one _)))))
    exact (h₁ a).mpr (h₂ (e a) (by simp))
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs]
      using hind (Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ)

end

end EndExtension

namespace Arithmetic

/-! ## Nonstandard elements -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- `c` is nonstandard: above every natural number. -/
def IsNonstandardElement (c : M) : Prop := ∀ m : ℕ, (m : M) < c

variable (M) in
/-- The nonstandard elements of `M`. -/
def NonstandardElement : Type _ := {c : M // IsNonstandardElement c}

variable (M) in
/-- `M` is nonstandard: it has a nonstandard element. -/
abbrev IsNonstandard : Prop := Nonempty (NonstandardElement M)

instance : CoeOut (NonstandardElement M) M := ⟨Subtype.val⟩

@[simp]
lemma NonstandardElement.natCast_lt (a : NonstandardElement M) (m : ℕ) : (m : M) < a := a.property m

lemma isNonstandardElement_iff_not_mem_range {c : M} :
    IsNonstandardElement c ↔ c ∉ Set.range (Nat.cast : ℕ → M) := by
  constructor
  · rintro h ⟨n, rfl⟩
    exact Arithmetic.lt_irrefl _ (h n)
  · intro h m
    by_contra! hc
    obtain ⟨n, rfl⟩ := eq_nat_of_le_nat hc
    exact h ⟨n, rfl⟩

variable (M) in
/-- The natural numbers as a proper end extension of a nonstandard model. -/
def natCastProperEndExtension [IsNonstandard M] : ℕ ⊂ₑ M where
  emb := natCastEmbedding M
  isInitial := inferInstance
  not_surjective := by
    intro h
    obtain ⟨c, hc⟩ := Classical.arbitrary (NonstandardElement M)
    exact isNonstandardElement_iff_not_mem_range.mp hc (h c)

end

/-! ## Overspill -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

variable (M) in
/-- `M` satisfies overspill for `𝚺ᴬ₀` formulas and the standard cut.
- [Kay91, Theorem 11.8] -/
def Delta0Overspill : Prop :=
  ∀ P : M → Prop, 𝚺ᴬ₀.DefinablePred P → (∀ n : ℕ, P n) →
    ∃ c : NonstandardElement M, ∀ x ≤ (c : M), P x

end

/-! ## Cuts -/

section

variable {M : Type u} [ORingStructure M]

/-- A cut of `M`: a subset closed under successor and downward closed under `<`.
- [HP98, Definition IV.1.14] -/
@[ext]
structure Cut (M : Type u) [ORingStructure M] where
  carrier : Set M
  succ_mem {a : M} : a ∈ carrier → a + 1 ∈ carrier
  mem_of_lt {a b : M} : a < b → b ∈ carrier → a ∈ carrier

namespace Cut

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (I : Cut M) {a b : M}

lemma mem_of_le (h : a ≤ b) (hb : b ∈ I.carrier) : a ∈ I.carrier := by
  rcases h.eq_or_lt with rfl | h
  · exact hb
  · exact I.mem_of_lt h hb

lemma lt_of_mem_of_not_mem (ha : a ∈ I.carrier) (hb : b ∉ I.carrier) : a < b := by
  by_contra! h
  exact hb <| I.mem_of_le h ha

end Cut

/-- A cut closed under the operations of `ℒₒᵣ`, hence a substructure of `M`.
- [HP98, Definition IV.2.8(2)] -/
@[ext]
structure ClosedCut (M : Type u) [ORingStructure M] extends Cut M where
  zero_mem : (0 : M) ∈ carrier
  one_mem : (1 : M) ∈ carrier
  add_mem {a b : M} : a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem {a b : M} : a ∈ carrier → b ∈ carrier → a * b ∈ carrier

namespace ClosedCut

variable (I : ClosedCut M)

instance oringStructure : ORingStructure I.carrier where
  zero := ⟨0, I.zero_mem⟩
  one := ⟨1, I.one_mem⟩
  add a b := ⟨a.val + b.val, I.add_mem a.property b.property⟩
  mul a b := ⟨a.val * b.val, I.mul_mem a.property b.property⟩
  lt a b := a.val < b.val

@[simp]
lemma zero_def : (0 : I.carrier) = ⟨0, I.zero_mem⟩ := rfl

@[simp]
lemma one_def : (1 : I.carrier) = ⟨1, I.one_mem⟩ := rfl

@[simp]
lemma mk_add_mk {a b : M} (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) :
    (⟨a, ha⟩ + ⟨b, hb⟩ : I.carrier) = ⟨a + b, I.add_mem ha hb⟩ := rfl

@[simp]
lemma mk_mul_mk {a b : M} (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) :
    (⟨a, ha⟩ * ⟨b, hb⟩ : I.carrier) = ⟨a * b, I.mul_mem ha hb⟩ := rfl

@[simp]
lemma mk_lt_mk {a b : M} (ha : a ∈ I.carrier) (hb : b ∈ I.carrier) :
    (⟨a, ha⟩ : I.carrier) < ⟨b, hb⟩ ↔ a < b := Iff.rfl

/-- `M` is an end extension of each of its closed cuts.
- [HP98, Definition IV.1.3(2)] -/
def endExtension : I.carrier ⊆ₑ M :=
  .ofInitial {
    toFun := Subtype.val
    func' f v := by cases f <;> rfl
    rel' r _ := by cases r; exacts [congrArg Subtype.val, id]
    toFun_inj := Subtype.val_injective
    rel_inv' r _ := by cases r; exacts [Subtype.ext, id]
  } (by
    intro a b hb
    use ⟨b, I.mem_of_lt hb a.property⟩
    rfl)

@[simp]
lemma endExtension_apply (x : I.carrier) : I.endExtension x = x.val := rfl

@[simp]
lemma range_endExtension_emb : Set.range I.endExtension.emb = I.carrier := Subtype.range_coe

variable (M) in
/-- `M` as a closed cut of itself. -/
def univ : ClosedCut M where
  carrier := Set.univ
  succ_mem _ := Set.mem_univ _
  mem_of_lt _ _ := Set.mem_univ _
  zero_mem := Set.mem_univ _
  one_mem := Set.mem_univ _
  add_mem _ _ := Set.mem_univ _
  mul_mem _ _ := Set.mem_univ _

section

variable {N : Type v} [ORingStructure N] (ι : M ↪ₛ[ℒₒᵣ] N)

/-- An embedding with values in a closed cut, as an embedding into the cut. -/
def codRestrict (J : ClosedCut N) (hJ : ∀ x, ι x ∈ J.carrier) : M ↪ₛ[ℒₒᵣ] J.carrier where
  toFun x := ⟨ι x, hJ x⟩
  func' f w := by
    apply Subtype.ext
    cases f <;> exact HomClass.func ι _ w
  rel' r w h := by
    cases r
    · exact Subtype.ext <| congrArg ι (show w 0 = w 1 from h)
    · exact (EmbeddingClass.map_lt_map_iff ι).mpr h
  toFun_inj x y h := EmbeddingClass.map_inj ι (congrArg Subtype.val h)
  rel_inv' r w h := by
    cases r
    · exact EmbeddingClass.map_inj ι (congrArg Subtype.val h)
    · exact (EmbeddingClass.map_lt_map_iff ι).mp h

@[simp]
lemma val_codRestrict (J : ClosedCut N) (hJ : ∀ x, ι x ∈ J.carrier) (x : M) :
    (J.codRestrict ι hJ x).val = ι x := rfl

variable (hι : ∀ x y, y < ι x → y ∈ Set.range ι)

/-- The image of an embedding which is closed downward under `<`, as a closed cut. -/
def ofEmbedding : ClosedCut N where
  carrier := Set.range ι
  succ_mem := by
    rintro _ ⟨x, rfl⟩
    use x + 1
    simp
  mem_of_lt := by
    rintro y _ hy ⟨x, rfl⟩
    exact hι x y hy
  zero_mem := by
    use 0
    simp
  one_mem := by
    use 1
    simp
  add_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    use x + y
    simp
  mul_mem := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    use x * y
    simp

@[simp]
lemma carrier_ofEmbedding : (ofEmbedding ι hι).carrier = Set.range ι := rfl

/-- An embedding whose image is closed downward under `<` is an isomorphism onto its image. -/
def isoOfEmbedding : M ≃ₛ[ℒₒᵣ] (ofEmbedding ι hι).carrier where
  toEmbedding := (ofEmbedding ι hι).codRestrict ι Set.mem_range_self
  toFun_bij := by
    and_intros
    · intro x y h
      exact EmbeddingClass.map_inj ι (congrArg Subtype.val h)
    · rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩

@[simp]
lemma endExtension_isoOfEmbedding (x : M) :
    (ofEmbedding ι hι).endExtension (isoOfEmbedding ι hι x) = ι x := rfl

end

section

variable {N : Type v} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (ι : M ↪ₛ[ℒₒᵣ] N)

/-- The elements of `N` below an element of the image of an embedding, as a closed cut. -/
def downwardClosure : ClosedCut N where
  carrier := {y | ∃ x, y ≤ ι x}
  succ_mem := by
    rintro y ⟨x, hx⟩
    use x + 1
    simpa using hx
  mem_of_lt := by
    rintro y z hyz ⟨x, hx⟩
    exact ⟨x, hyz.le.trans hx⟩
  zero_mem := ⟨0, by simp⟩
  one_mem := ⟨1, by simp⟩
  add_mem := by
    rintro y z ⟨x, hx⟩ ⟨w, hw⟩
    use x + w
    simpa using add_le_add hx hw
  mul_mem := by
    rintro y z ⟨x, hx⟩ ⟨w, hw⟩
    use x * w
    simpa using mul_le_mul' hx hw

@[simp]
lemma mem_downwardClosure {y : N} : y ∈ (downwardClosure ι).carrier ↔ ∃ x, y ≤ ι x := Iff.rfl

end

end ClosedCut

/-- A cut is proper when it contains `0` and omits some element.
- [HP98, Definition IV.1.14]
- [Sla04, §1.1] -/
structure Cut.Proper (I : Cut M) : Prop where
  zero_mem : (0 : M) ∈ I.carrier
  exists_not_mem : ∃ c, c ∉ I.carrier

/-- A cut definable by a `𝚺ᴬ₀` formula with parameters is not proper.
- [HP98, Observation IV.1.15] -/
lemma Cut.not_proper_of_definable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : Cut M)
    (hI : 𝚺ᴬ₀.DefinablePred (· ∈ I.carrier)) : ¬I.Proper := by
  rintro ⟨h0, c, hc⟩
  apply hc
  clear hc
  induction c using ISigma0.succ_induction with
  | hP => exact hI
  | zero => exact h0
  | succ x hx => exact I.succ_mem hx

/-- A proper cut whose membership relation and complement are both definable by prenex `𝚺ᴬ_[n]`
formulas with parameters refutes `𝚫ᴬ_[s]` induction.
- [Sla04, §1.1] -/
lemma not_models_IDelta_of_proper_cut (I : Cut M) (n : ℕ) (hI : I.Proper)
    (hσ : PrenexDefinablePred 𝚺 n (· ∈ I.carrier))
    (hπ : PrenexDefinablePred 𝚺 n (· ∉ I.carrier)) : ¬M↓[ℒₒᵣ] ⊧* 𝗜𝚫 n := by
  intro hM
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := models_of_ss hM Set.subset_union_left
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 0)
  have : M↓[ℒₒᵣ] ⊧* DeltaInductionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n) :=
    models_of_ss hM Set.subset_union_right
  obtain ⟨e₁, φ, hφ, hφe⟩ := PrenexDefinable.exists_eval_iff hσ
  obtain ⟨e₂, ψ, hψ, hψe⟩ := PrenexDefinable.exists_eval_iff hπ
  have heven : ∀ k : ℕ, 2 * k % 2 = 0 := by intro k; omega
  have hodd : ∀ k : ℕ, (2 * k + 1) % 2 ≠ 0 := by intro k; omega
  have hhalf₁ : ∀ k : ℕ, 2 * k / 2 = k := by intro k; omega
  have hhalf₂ : ∀ k : ℕ, (2 * k + 1) / 2 = k := by intro k; omega
  let e : ℕ → M := fun k ↦ if k % 2 = 0 then e₁ (k / 2) else e₂ (k / 2)
  have h₁ : ∀ x : M, (Rew.rewriteMap (fun k : ℕ ↦ 2 * k) ▹ φ).Eval ![x] e ↔ x ∈ I.carrier := by
    intro x
    simpa [Semiformula.eval_rewriteMap, e, heven, hhalf₁] using (hφe ![x]).symm
  have h₂ : ∀ x : M, (Rew.rewriteMap (fun k : ℕ ↦ 2 * k + 1) ▹ ψ).Eval ![x] e ↔ x ∉ I.carrier := by
    intro x
    simpa [Semiformula.eval_rewriteMap, e, hodd, hhalf₂] using (hψe ![x]).symm
  obtain ⟨h0, c, hc⟩ := hI
  have hind := (models_deltaInd_iff _ _).mp
    (Theory.models (T := DeltaInductionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 n)) M
      (mem_DeltaInductionScheme_of_mem (hφ.rew _) (hψ.rew _))) e
    (by intro x; rw [h₁ x, h₂ x, not_not])
    ((h₁ 0).mpr h0) (fun x hx ↦ (h₁ (x + 1)).mpr (I.succ_mem ((h₁ x).mp hx)))
  exact hc ((h₁ c).mp (hind c))

namespace Cut.Proper

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {I : Cut M} {P : M → Prop}

/-- Overspill: a definable predicate of the induction class holding on a proper cut holds at some
element outside it.
- [Kay91] -/
lemma overspill {Γ : Polarity} {m : ℕ} [M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m] (hI : I.Proper)
    (hP : Γᴬ_[m].DefinablePred P) (h : ∀ a ∈ I.carrier, P a) : ∃ c ∉ I.carrier, P c := by
  by_contra! hc
  obtain ⟨c, hcI⟩ := hI.exists_not_mem
  have h₁ (x : M) : P x := by
    induction x using InductionOnHierarchy.succ_induction' (V := M) Γ m with
    | definable => exact hP
    | zero => exact h 0 hI.zero_mem
    | succ y hy =>
      apply h
      apply I.succ_mem
      by_contra hyI
      exact hc y hyI hy
  exact hc c hcI (h₁ c)

variable {n : ℕ}

section

variable {Γ : Polarity} [M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n]

/-- A definable predicate of the induction class unbounded in a proper cut holds at elements outside
the cut below any given one.
- [Kay91] -/
theorem exists_gt_of_unbounded (hI : I.Proper) (hP : Γᴬ_[n].DefinablePred P)
    (h : ∀ x ∈ I.carrier, ∃ y ∈ I.carrier, x ≤ y ∧ P y) {c : M} (hc : c ∉ I.carrier) :
    ∃ b < c, b ∉ I.carrier ∧ P b := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n)
  have h₁ : Γᴬ_[n].DefinablePred fun z ↦ ∃ y < c, z ≤ y ∧ P y := by
    apply Bounding.HierarchySymbol.Definable.arithmetic_bexs_blt (by simp)
    apply Bounding.HierarchySymbol.Definable.and
    · exact Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂ (by simp) (by simp)
    · exact hP.retraction ![0]
  obtain ⟨z, hz, y, hyc, hzy, hy⟩ := hI.overspill h₁ <| by
    intro x hx
    obtain ⟨y, hyI, hxy, hy⟩ := h x hx
    exact ⟨y, I.lt_of_mem_of_not_mem hyI hc, hxy, hy⟩
  exact ⟨y, hyc, fun hyI ↦ hz <| I.mem_of_le hzy hyI, hy⟩

/-- Underspill: a definable predicate of the induction class holding everywhere above a proper cut
holds from some element of the cut on.
- [Kay91] -/
theorem underspill (hI : I.Proper) (hP : Γᴬ_[n].DefinablePred P) (h : ∀ c ∉ I.carrier, P c) :
    ∃ b ∈ I.carrier, ∀ x, b ≤ x → P x := by
  by_contra! hb
  obtain ⟨c, hc⟩ := hI.exists_not_mem
  have h₁ : Γ.altᴬ_[n].DefinablePred fun x ↦ ¬P x := by definability
  obtain ⟨b, _, hbI, hPb⟩ := hI.exists_gt_of_unbounded h₁ (by grind) hc
  exact hPb <| h b hbI

/-- A definable predicate of the induction class holding at elements arbitrarily low above a proper
cut is unbounded in the cut.
- [Kay91] -/
theorem unbounded_of_forall_exists_lt (hI : I.Proper) (hP : Γᴬ_[n].DefinablePred P)
    (h : ∀ c ∉ I.carrier, ∃ x < c, x ∉ I.carrier ∧ P x) :
    ∀ b ∈ I.carrier, ∃ y ∈ I.carrier, b ≤ y ∧ P y := by
  intro b hb
  by_contra! hP'
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n)
  have h₁ : Γ.altᴬ_[n].DefinablePred fun x ↦ ¬P x := by definability
  have h₂ : Γ.altᴬ_[n].DefinablePred fun c ↦ ∀ x < c, b ≤ x → ¬P x := by
    apply Bounding.HierarchySymbol.Definable.arithmetic_ball_blt (by simp)
    apply Bounding.HierarchySymbol.Definable.imp
    · exact Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂ (by simp) (by simp)
    · exact h₁.retraction ![0]
  obtain ⟨c, hc, h₃⟩ := hI.overspill h₂ <| by
    intro a ha x hx
    exact hP' x (I.mem_of_lt hx ha)
  obtain ⟨x, hxc, hxI, hx⟩ := h c hc
  exact h₃ x hxc (I.lt_of_mem_of_not_mem hb hxI).le hx

end

section

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- `exists_gt_of_unbounded` for models of `𝗣𝗔`. -/
lemma exists_gt_of_unbounded_of_models_Peano (hI : I.Proper) (hP : 𝚺ᴬ_[n]-Predicate P)
    (h : ∀ x ∈ I.carrier, ∃ y ∈ I.carrier, x ≤ y ∧ P y) {c : M} (hc : c ∉ I.carrier) :
    ∃ b < c, b ∉ I.carrier ∧ P b :=
  hI.exists_gt_of_unbounded (Γ := 𝚺) hP h hc

/-- `underspill` for models of `𝗣𝗔`. -/
lemma underspill_of_models_Peano (hI : I.Proper) (hP : 𝚺ᴬ_[n]-Predicate P)
    (h : ∀ c ∉ I.carrier, P c) : ∃ b ∈ I.carrier, ∀ x, b ≤ x → P x :=
  hI.underspill (Γ := 𝚺) hP h

/-- `unbounded_of_forall_exists_lt` for models of `𝗣𝗔`. -/
lemma unbounded_of_forall_exists_lt_of_models_Peano (hI : I.Proper) (hP : 𝚺ᴬ_[n]-Predicate P)
    (h : ∀ c ∉ I.carrier, ∃ x < c, x ∉ I.carrier ∧ P x) :
    ∀ b ∈ I.carrier, ∃ y ∈ I.carrier, b ≤ y ∧ P y :=
  hI.unbounded_of_forall_exists_lt (Γ := 𝚺) hP h

end

end Cut.Proper

variable {N : Type v} [ORingStructure N] (e : M ⊂ₑ N)

/-- Overspill: a definable predicate of the induction class holding at every element of the base
model holds at some element outside it.
- [HP98, Corollary IV.1.16] -/
lemma overspill_definablePred (Γ : Polarity) (m : ℕ) [N↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m] {P : N → Prop}
    (hP : Γᴬ_[m].DefinablePred P) (h : ∀ a : M, P (e a)) : ∃ c : N, c ∉ Set.range e.emb ∧ P c := by
  let I := ClosedCut.ofEmbedding e.emb fun _ _ ↦ e.mem_range_of_lt
  have hI : I.toCut.Proper := ⟨I.zero_mem, not_forall.mp e.not_surjective⟩
  exact hI.overspill hP <| Set.forall_mem_range.mpr h

/-- Overspill: a formula of the induction class holding at every element of the base model holds
below some element outside it.
- [HP98, Corollary IV.1.16]
- [vO99, Lemma 3.2, Corollary 3.3] -/
theorem overspill (Γ : Polarity) (m : ℕ) [N↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ m] (φ : Γᴬ_[m].Semiformula ℕ 1)
    (f : ℕ → N) (h : ∀ a : M, φ.val.Eval ![e a] f) :
    ∃ c : N, c ∉ Set.range e.emb ∧ ∀ x < c, φ.val.Eval ![x] f := by
  obtain ⟨c, hc, h⟩ := overspill_definablePred e Γ m (P := fun c ↦ ∀ x < c, φ.val.Eval ![x] f)
    ((Bounding.definablePred_of_hierarchy (φ := (φ.val/[#0]).ballLT #0) (by simp) f).of_iff <| by
      intro x
      simp [eval_ballLT]) <| by
      intro a x hx
      obtain ⟨y, rfl⟩ := e.mem_range_of_lt hx
      exact h y
  use c

/-- Every nonstandard model of `𝗜𝚺₀` satisfies overspill for `𝚺ᴬ₀` formulas and the standard cut.
- [Kay91, Theorem 11.8] -/
lemma delta0Overspill {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [IsNonstandard M] :
    Delta0Overspill M := by
  intro P hP h
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 0 :=
    InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺 ▸ inferInstance
  obtain ⟨c, hc, hP⟩ := overspill_definablePred (natCastProperEndExtension M) 𝚺 0
    (P := fun c ↦ ∀ x ≤ c, P x) (by definability) <| by
      intro n x hx
      obtain ⟨m, rfl⟩ := eq_nat_of_le_nat hx
      exact h m
  use ⟨c, isNonstandardElement_iff_not_mem_range.mpr hc⟩

end

/-! ## Elementary embeddings of models of arithmetic -/

section

variable {S : Type u} {M : Type v} [ORingStructure S] [ORingStructure M]

/-- A `𝚫ᴬ₀`-elementary substructure of a model of `𝗣𝗔⁻` is a model of `𝗣𝗔⁻`.
- [HP98, Remark IV.1.21(2)] -/
theorem _root_.FFL.FirstOrder.IsElementary.models_peanoMinus {ι : S ↪ₛ[ℒₒᵣ] M}
    (hι : IsElementary ℬ[<, ℒₒᵣ].Closure ι) [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  have h {Γ : Polarity} {n : ℕ} {φ : ArithmeticSemiformula ℕ n}
      (hφ : ℬ[<, ℒₒᵣ].PrenexBlock Γ φ) (hΓ : Γ = 𝚷) (e : Fin n → S) (f : ℕ → S) :
      φ.Eval (ι ∘ e) (ι ∘ f) → φ.Eval e f := by
    induction hφ with
    | bounded h =>
      exact (hι h e f).mp
    | exs => simp at hΓ
    | all _ ih =>
      rw [eval_all]
      intro h₁ x
      exact ih rfl (x :> e) (by simpa [Matrix.comp_vecCons''] using h₁ (ι x))
  apply models_theory_iff.mpr
  intro σ hσ
  have h₁ := models_theory_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻) σ hσ
  simpa [models_iff] using h ((PeanoMinus.prenexBlock σ hσ).rew Rew.emb) rfl ![] (fun _ ↦ 0)
    (by simpa [models_iff] using h₁)

variable (S) in
/-- Every model of `𝗣𝗔⁻` has an elementary extension with an element above all of the model. -/
lemma exists_elementarySubstructure_forall_lt [S↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] :
    ∃ (M : Type u) (_ : ORingStructure M) (e : S ≼ₑ[ℒₒᵣ] M) (c : M), ∀ a, e a < c := by
  let p : FirstOrder.Type ℒₒᵣ S 1 := Set.range fun a ↦ “&a < #0”
  have hp : p.FinitelySatisfied S id := by
    intro s hs
    choose! f hf using fun φ (hφ : φ ∈ s) ↦ hs hφ
    use ![∑ φ ∈ s, f φ + 1]
    intro φ hφ
    rw [← hf φ hφ]
    simpa [lt_succ_iff_le] using Finset.single_le_sum (f := f) (by simp) hφ
  obtain ⟨M, _, _, e, c, hc⟩ := hp.exists_realized
  obtain ⟨_, rfl⟩ := exists_eq_standardModel M
  use M, inferInstance, e, c 0
  intro a
  simpa using hc _ ⟨a, rfl⟩

/-- If `S` embeds onto a `𝚺ᴬ_[n]`-elementary initial segment of a model `M` of `𝗣𝗔⁻`, a
`𝚷ᴬ_[n]` formula satisfiable in `S` with the parameter `c` is satisfiable in `M`, with the image of
`c` as parameter, below any element outside the image.
- [Kay91, Theorem 12.3] -/
theorem exists_lt_of_initialSegmentEmbedding [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ} {ι : S ↪ₛ[ℒₒᵣ] M}
    (hι : ∀ x y, y < ι x → y ∈ Set.range ι)
    (hel : IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι) {b : M}
    (hb : b ∉ Set.range ι) {c : S} {θ : 𝚷ᴬ_[n].Semisentence 2}
    (h : ∃ x : S, S ⊧/![x, c] θ.val) : ∃ x < b, M ⊧/![x, ι c] θ.val := by
  obtain ⟨x, hx⟩ := h
  use ι x
  and_intros
  · rcases lt_trichotomy (ι x) b with h | rfl | h
    · exact h
    · exact (hb (Set.mem_range_self x)).elim
    · exact (hb (hι x b h)).elim
  · have h₁ := hel (φ := Rewriting.emb (∼θ.val)) (θ.pi_prop.neg.rew Rew.emb) ![x, c] (fun _ ↦ c)
    simpa [Matrix.comp_vecCons''] using h₁.not.mpr (by simpa using hx)

/-- A `𝚺ᴬ_[s]`-elementary embedding preserves the truth of `𝚺ᴬ_[s]` and `𝚷ᴬ_[s]` sentences
between models of `𝗕𝚺 s`. -/
lemma _root_.FFL.FirstOrder.IsElementary.models_iff_of_hierarchy {ι : S ↪ₛ[ℒₒᵣ] M} {s : ℕ}
    (hι : IsElementary (ℬ[<, ℒₒᵣ].PrenexHierarchyLE s) ι) [S↓[ℒₒᵣ] ⊧* 𝗕𝚺s] [M↓[ℒₒᵣ] ⊧* 𝗕𝚺s]
    {Γ : Polarity} {n : ℕ} (φ : Γᴬ_[s].Semisentence n) (v : Fin n → S) :
    M ⊧/(ι ∘ v) φ.val ↔ S ⊧/v φ.val := by
  obtain ⟨φ', hφ'⟩ := exists_prenex_of_hierarchy 𝗕𝚺s φ.polarity_prop
  rw [models_iff_of_provable_allClosure hφ', models_iff_of_provable_allClosure hφ']
  have := hι ⟨s, le_rfl, Γ, (φ'.rew Rew.emb).val_prenexHierarchy⟩ v (fun _ ↦ 0)
  rwa [Bounding.Prenex.val_rew, eval_emb, eval_emb] at this

/-- A `𝚫ᴬ₀`-elementary embedding between models of `𝗜𝚺₀` preserves and reflects
`Exponential`. -/
lemma _root_.FFL.FirstOrder.IsElementary.exponential_iff {ι : S ↪ₛ[ℒₒᵣ] M}
    (hι : IsElementary ℬ[<, ℒₒᵣ].Closure ι) [S↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (x y : S) :
    Exponential (ι x) (ι y) ↔ Exponential x y := by
  have := hι (Bounding.Hierarchy.zero_iff_bounded.mp (exponentialDef.sigma_prop.rew Rew.emb))
    ![x, y] (fun _ ↦ x)
  simpa [Matrix.comp_vecCons'', eval_emb, Exponential.defined.df] using this

/-- `Exponential` agrees between a closed cut of a model of `𝗜𝚺₀` and the model. -/
lemma ClosedCut.exponential_val_iff [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (I : ClosedCut M)
    [I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (x y : I.carrier) : Exponential x.val y.val ↔ Exponential x y :=
  IsElementary.exponential_iff (ι := I.endExtension.emb)
    (fun hφ e f ↦ (Bounding.bounded_absolute _ hφ e f).symm) x y

end

/-! ## The standard system -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The set of standard natural numbers coded by `a` under Ackermann's membership.
- [Kay91, Exercise 11.4(a)] -/
def codedSet (a : V) : Set ℕ := {n | (n : V) ∈ a}

@[simp]
lemma mem_codedSet {a : V} {n : ℕ} : n ∈ codedSet a ↔ (n : V) ∈ a := Iff.rfl

variable (V) in
/-- The standard system: the subsets of `ℕ` coded by some element of `V`.
- [Kay91, §11.1, Exercise 11.4(a)] -/
def standardSystem : Set (Set ℕ) := Set.range (codedSet (V := V))

lemma mem_standardSystem_of_finite {S : Set ℕ} (hS : S.Finite) : S ∈ standardSystem V := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    use ∅
    ext
    simp
  | @insert n S _ _ ih =>
    obtain ⟨a, rfl⟩ := ih
    use insert (n : V) a
    ext
    simp

/-- The standard system of `ℕ` is the family of finite subsets of `ℕ`.
- [Kay91, Exercise 11.1] -/
lemma standardSystem_nat : standardSystem ℕ = {S | S.Finite} := by
  ext S
  constructor
  · rintro ⟨a, rfl⟩
    apply (Set.finite_lt_nat a).subset
    intro n hn
    exact lt_of_mem (by simpa using hn)
  · apply mem_standardSystem_of_finite

open Classical in
/-- Every set of natural numbers is in the standard system of some elementary extension of a given
model of `𝗜𝚺₁`. -/
lemma exists_elementarySubstructure_mem_standardSystem (M : Type u) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (S : Set ℕ) :
    ∃ (K : Type u) (_ : ORingStructure K) (_ : K↓[ℒₒᵣ] ⊧* 𝗜𝚺₁) (_ : M ≼ₑ[ℒₒᵣ] K),
      S ∈ standardSystem K := by
  let φ (n : ℕ) : ArithmeticSemiformula M 1 := if n ∈ S then “↑n ∈ #0” else “↑n ∉ #0”
  have hφ {K : Type u} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} {v : Fin 1 → K} {f : M → K} :
      (φ n).Eval v f ↔ (n ∈ codedSet (v 0) ↔ n ∈ S) := by
    by_cases hn : n ∈ S <;>
      simp [φ, hn, Semiformula.Operator.operator, Matrix.fun_eq_vec_two, operator_mem_def,
        numeral_eq_natCast]
  obtain ⟨K, _, _, e, c, hc⟩ := «Type».FinitelySatisfied.exists_realized (M := M)
    (p := Set.range φ) <| by
      intro s hs
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.mp (Set.image_univ ▸ hs)
      obtain ⟨a, ha⟩ := mem_standardSystem_of_finite (V := M) (t.finite_toSet.inter_of_left S)
      use ![a]
      intro χ hχ
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hχ
      exact hφ.mpr (by simpa [ha] using fun _ ↦ hn)
  obtain ⟨_, rfl⟩ := exists_eq_standardModel K
  have hK : K↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
    (ElementaryEquiv.of_elementarySubstructure e).modelsTheory.mp inferInstance
  exact ⟨K, inferInstance, hK, e, c 0, Set.ext fun n ↦ hφ.mp <| hc _ ⟨n, rfl⟩⟩

end

end Arithmetic

/-! ## The standard system along end extensions -/

namespace EndExtension

variable {M N : Type*} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  (e : M ⊆ₑ N)

@[simp]
lemma emb_natCast (n : ℕ) : e n = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

@[simp]
lemma emb_mem_emb_iff {i a : M} : e i ∈ e a ↔ i ∈ a := by
  simpa using (Bounding.HierarchySymbol.Defined.sigmaZero_absolute e.emb
    (bit_defined (V := M)) (bit_defined (V := N)) ![i, a]).symm

@[simp]
lemma codedSet_emb (a : M) : codedSet (e a) = codedSet a := by
  ext n
  simpa using e.emb_mem_emb_iff (i := (n : M)) (a := a)

end EndExtension

namespace Arithmetic

variable {M N : Type*} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] [N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
  (e : M ⊆ₑ N)

include e in
/-- The standard system of a model of `𝗜𝚺₁` is contained in that of an end extension which
again models `𝗜𝚺₁`.
- [Kay91, Chapter 12, p. 159] -/
lemma standardSystem_subset_of_endExtension : standardSystem M ⊆ standardSystem N := by
  rintro _ ⟨a, rfl⟩
  use e a
  exact e.codedSet_emb a

include e in
/-- A nonstandard model of `𝗜𝚺₁` and an end extension of it which again models `𝗜𝚺₁` have the same
standard system.
- [Kay91, Chapter 12, p. 159] -/
theorem standardSystem_eq_of_endExtension [IsNonstandard M] :
    standardSystem M = standardSystem N := by
  apply (standardSystem_subset_of_endExtension e).antisymm
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := Classical.arbitrary (NonstandardElement M)
  have h₁ : ∀ m : ℕ, (m : N) < e c := by
    intro m
    simpa using e.emb_lt_emb.mpr (hc m)
  have h₂ : 0 < e c := by simpa using h₁ 0
  obtain ⟨s, hs, h₃⟩ := finset_comprehension₁ (Γ := 𝚺) (P := (· ∈ a)) (by definability) (log (e c))
  obtain ⟨x, rfl⟩ := e.mem_range_of_lt (hs.trans_le (exp_log_le_self h₂))
  use x
  ext n
  rw [← e.codedSet_emb]
  apply h₃
  have h₄ : ((n + 1 : ℕ) : N) ≤ log (e c) :=
    (exp_le_iff_le_log h₂).mp (nat_cast_exp (V := N) (n + 1) ▸ (h₁ _).le)
  exact (Nat.cast_lt.mpr n.lt_succ_self).trans_le h₄

/-- A nonstandard model of `𝗜𝚺₁` embedded onto an initial segment of a model of `𝗜𝚺₁` has the same
standard system as that model.
- [Kay91, Theorem 12.3] -/
theorem standardSystem_eq_of_initialSegmentEmbedding [IsNonstandard M]
    {ι : M ↪ₛ[ℒₒᵣ] N} (hι : ∀ x y, y < ι x → y ∈ Set.range ι) :
    standardSystem M = standardSystem N :=
  standardSystem_eq_of_endExtension (.ofInitial ι hι)

end Arithmetic

end FFL.FirstOrder
