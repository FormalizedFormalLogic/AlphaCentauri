module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Model.DefinableEmbedding
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.iPeanoMinus.NegativeTranslation
public import AlphaCentauri.FirstOrder.Kripke.Definable
public import AlphaCentauri.FirstOrder.Kripke.Gluing
public import AlphaCentauri.FirstOrder.Kripke.Restriction

/-!
# Kripke models of `𝗛𝗔` definable in a model of `𝗣𝗔`

Finitely many Kripke models of `𝗛𝗔` definable in a model `M` of `𝗣𝗔` can be glued under a new root
whose structure is `M`, and the result is a Kripke model of `𝗛𝗔` definable in `M`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Kripke.Structure
open scoped FFL.FirstOrder.KripkeStructure

variable {K : Kripke.Structure ℒₒᵣ} {M : Type*} [ORingStructure M]

/-- A Kripke model of `𝗶𝗣𝗔⁻` is a model of `𝗛𝗔` if and only if, at every world, a formula is forced
at every element of the domain if it is forced at `0` and the induction step is forced. -/
lemma HeytingArithmetic.models_iff_forces_induction (hK : K ⊧* 𝗶𝗣𝗔⁻) :
    K ⊧* 𝗛𝗔 ↔ ∀ (x : K.World) (φ : Semiformulaᵢ ℒₒᵣ ℕ 1) (fv : ℕ → K.Carrier),
      (∀ i, fv i ∈ K.Domain x) → x ⊩[![]|fv] (φ/[‘0’]) → x ⊩[![]|fv] (∀¹ (φ 🡒 φ/[‘#0 + 1’])) →
        ∀ a ∈ K.Domain x, x ⊩[![a]|fv] φ := by
  constructor
  · intro h x φ fv hfv h₀ hs a ha
    have h₁ := Forces.of_univCl (h.models_set (.inr ⟨φ, trivial, rfl⟩)) x hfv
    rw [succIndᵢ_eq] at h₁
    exact h₁ x (K.rel_refl x) ⟨h₀, hs⟩ x (K.rel_refl x) a ha
  · intro h
    constructor
    rintro σ (hσ | ⟨φ, -, rfl⟩)
    · exact hK.models_set hσ
    apply models_univCl
    intro x fv hfv
    rw [succIndᵢ_eq]
    intro y hy h₁ z hz a ha
    have hfvy := fun i ↦ K.domain_monotone hy (hfv i)
    obtain ⟨h₀, hs⟩ := h₁.monotone (by simp) hfvy hz
    exact h z φ fv (fun i ↦ K.domain_monotone hz (hfvy i)) h₀ hs a ha

/-- Let `K` be definable in a model `M` of `𝗣𝗔` and `x` a least world of `K` whose domain is a copy
of `M`. Then induction holds at `x`. -/
lemma forces_of_forces_zero_of_forces_succ [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : K.DefinableNaming ℒₒᵣ M)
    {x : K.World} (hx : ∀ y, x ≼ y) (hsurj : ∀ m, ∃ a ∈ K.Domain x, h.elem x a = m)
    (h₀ : h.elem x ((K.str x).func Language.Zero.zero ![]) = 0)
    (hs : ∀ a ∈ K.Domain x,
      h.elem x ((K.str x).func Language.Add.add ![a, (K.str x).func Language.One.one ![]]) =
        h.elem x a + 1)
    {ξ : Type*} {φ : Semiformulaᵢ ℒₒᵣ ξ 1} {fv : ξ → K.Carrier} (hfv : ∀ i, fv i ∈ K.Domain x)
    (hzero : x ⊩[![]|fv] (φ/[‘0’])) (hsucc : x ⊩[![]|fv] (∀¹ (φ 🡒 φ/[‘#0 + 1’]))) :
    ∀ a ∈ K.Domain x, x ⊩[![a]|fv] φ := by
  obtain ⟨Q, hQ, hQ'⟩ := h.isDefinable_forces_of_forall_rel hx hfv φ
  have h₁ : ∀ a ∈ K.Domain x, Q ![h.world x, h.elem x a] ↔ x ⊩[![a]|fv] φ := by
    intro a ha
    simpa using hQ' x ![a] (by simpa using ha)
  suffices ∀ m, Q ![h.world x, m] from fun a ha ↦ (h₁ a ha).mp (this _)
  intro m
  induction m using Peano.succ_induction with
  | hP =>
    apply (hQ.substitution (f := ![fun _ ↦ h.world x, fun v ↦ v 0]) <|
      Fin.forall_fin_two.mpr ⟨.const _, .projection (0 : Fin 1)⟩).of_iff
    exact fun v ↦ iff_of_eq <| congrArg Q <| funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  | zero =>
    have h₂ := (Forces.subst₁ (stable_of_mem (by simp) hfv _)).mp hzero
    have h₃ : K.val x ![] fv ‘0’ = (K.str x).func Language.Zero.zero ![] :=
      congrArg _ <| Matrix.empty_eq _
    rw [← h₀, ← h₃]
    exact (h₁ _ <| val_mem (by simp) hfv _).mpr h₂
  | succ m ih =>
    obtain ⟨a, ha, rfl⟩ := hsurj m
    have h₂ := hsucc x (K.rel_refl x) a ha x (K.rel_refl x) ((h₁ a ha).mp ih)
    have h₃ := (Forces.subst₁ (stable_of_mem (by simpa using ha) hfv _)).mp h₂
    have h₄ : K.val x ![a] fv ‘#0 + 1’ =
        (K.str x).func Language.Add.add ![a, (K.str x).func Language.One.one ![]] := by
      apply congrArg ((K.str x).func Language.Add.add)
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases Fin.fin_one_eq_zero i
        exact congrArg _ <| Matrix.empty_eq _
    rw [← hs a ha, ← h₄]
    exact (h₁ _ <| val_mem (by simpa using ha) hfv _).mpr h₃

/-! ## The embedding into the structure of a world -/

section

attribute [local instance] domainStructure

private lemma domainStructure_models_toClassical (hK : K ⊧* 𝗶𝗣𝗔⁻) (x : K.World) {σ : Sentenceᵢ ℒₒᵣ}
    (hσ : σ ∈ 𝗶𝗣𝗔⁻) : (K.Domain x)↓[ℒₒᵣ] ⊧ σᶜ := by
  have h₁ : K.Represents x Subtype.val (_root_.id : K.Domain x → K.Domain x) :=
    ⟨Function.surjective_id, Subtype.range_coe.symm, fun f c ↦ ⟨_, rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩
  have h₂ := ((Represents.forces_iff_eval_and_forall (P := (· = x)) (by rintro _ rfl; exact h₁) rfl
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ) (a := ![]) (g := Empty.elim)).mp <| by
      rw [Matrix.empty_eq ((Subtype.val : K.Domain x → _) ∘ ![]),
        Empty.eq_elim ((Subtype.val : K.Domain x → _) ∘ Empty.elim)]
      exact hK.models_set hσ x).1
  simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using h₂

lemma exists_definable_embedding_domain [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hK : K ⊧* 𝗶𝗣𝗔⁻)
    (h : K.DefinableNaming ℒₒᵣ M) (x : K.World) :
    ∃ F : M → M, (ℒₒᵣ-function₁ F) ∧ (∀ a, ∃ b ∈ K.Domain x, h.elem x b = F a) ∧
      (∀ {k} (f : Language.Func ℒₒᵣ k) (v : Fin k → M) (w : Fin k → K.Carrier),
        (∀ i, w i ∈ K.Domain x) → (∀ i, h.elem x (w i) = F (v i)) →
          h.elem x ((K.str x).func f w) = F (Tarski.Structure.func f v)) ∧
      ∀ {k} (R : Language.Rel ℒₒᵣ k) (v : Fin k → M) (w : Fin k → K.Carrier),
        (∀ i, w i ∈ K.Domain x) → (∀ i, h.elem x (w i) = F (v i)) →
          ((K.str x).rel R w ↔ Tarski.Structure.rel R v) := by
  have h₁ : ∀ σ ∈ 𝗶𝗣𝗔⁻, (K.Domain x)↓[ℒₒᵣ] ⊧ σᶜ := fun _ ↦ domainStructure_models_toClassical hK x
  have : (K.Domain x)↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ := Theoryᵢ.models_toClassical_equality_iff.mp <|
    Theoryᵢ.models_toClassical_iff.mpr fun σ hσ ↦ h₁ σ (.equal σ hσ)
  obtain ⟨κ, hκ, hκ'⟩ := h.exists_definableNaming_quotEq x
  have h₂ : ∀ σ ∈ 𝗶𝗣𝗔⁻, (Tarski.Structure.Eq.QuotEq ℒₒᵣ (K.Domain x))↓[ℒₒᵣ] ⊧ σᶜ :=
    fun σ hσ ↦ Tarski.Structure.Eq.QuotEq.models_iff.mpr (h₁ σ hσ)
  have hfunc {k : ℕ} (f : Language.Func ℒₒᵣ k) (v : Fin k → K.Domain x) :=
    Tarski.Structure.Eq.QuotEq.funk_mk f v
  have hrel {k : ℕ} (R : Language.Rel ℒₒᵣ k) (v : Fin k → K.Domain x) :=
    Tarski.Structure.Eq.QuotEq.rel_mk R v
  obtain ⟨o, ho⟩ := exists_eq_standardModel (Tarski.Structure.Eq.QuotEq ℒₒᵣ (K.Domain x))
  rw [ho] at hκ h₂ hfunc hrel
  have : (Tarski.Structure.Eq.QuotEq ℒₒᵣ (K.Domain x))↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
    PeanoMinus.models_iff_toClassical.mpr <| Theoryᵢ.models_toClassical_iff.mpr h₂
  let e := hκ.embedding
  have hmk {k : ℕ} {v : Fin k → M} {w : Fin k → K.Carrier} (hw : ∀ i, w i ∈ K.Domain x)
      (h : ∀ i, h.elem x (w i) = κ (e (v i))) :
      (fun i ↦ Quotient.mk _ ⟨w i, hw i⟩) = e ∘ v :=
    funext fun i ↦ hκ.injective <| (hκ' _).trans (h i)
  use κ ∘ e, hκ.definable_embedding
  and_intros
  · intro a
    obtain ⟨b, hb⟩ := Quotient.exists_rep (e a)
    exact ⟨b, b.property, (hκ' b).symm.trans <| congrArg κ hb⟩
  · intro k f v w hw h
    calc
      _ = κ (Quotient.mk _ ⟨_, K.func_mem x f hw⟩) := (hκ' _).symm
      _ = κ (Tarski.Structure.func f (e ∘ v)) :=
        congrArg κ <| (hfunc f fun i ↦ ⟨w i, hw i⟩).symm.trans <| congrArg _ <| hmk hw h
      _ = κ (e (Tarski.Structure.func f v)) :=
        congrArg κ (Tarski.Structure.HomClass.map_func e f v).symm
  · intro k R v w hw h
    apply (hrel R fun i ↦ ⟨w i, hw i⟩).symm.trans
    rw [hmk hw h]
    exact ⟨Tarski.Structure.EmbeddingClass.map_rel_inv e R v,
      Tarski.Structure.HomClass.map_rel e R v⟩

end

section

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : K.DefinableNaming ℒₒᵣ M) (hK : K ⊧* 𝗶𝗣𝗔⁻) (x : K.World)

/-- The definable embedding of a model `M` of `𝗣𝗔` into the structure of a world `x` of a Kripke
model of `𝗶𝗣𝗔⁻` definable in `M`. The value is the name at `x` of the image, which is unique only up
to equality at `x`.

- [Tro73] -/
noncomputable def _root_.FFL.FirstOrder.Kripke.Structure.DefinableNaming.embedding : M → M :=
  (exists_definable_embedding_domain hK h x).choose

lemma definable_embedding : ℒₒᵣ-function₁ (h.embedding hK x) :=
  (exists_definable_embedding_domain hK h x).choose_spec.1

lemma exists_elem_eq_embedding (a : M) : ∃ b ∈ K.Domain x, h.elem x b = h.embedding hK x a :=
  (exists_definable_embedding_domain hK h x).choose_spec.2.1 a

variable {k : ℕ} {v : Fin k → M} {w : Fin k → K.Carrier} (hw : ∀ i, w i ∈ K.Domain x)
  (hvw : ∀ i, h.elem x (w i) = h.embedding hK x (v i))
include hw hvw

lemma elem_func_eq_embedding (f : Language.Func ℒₒᵣ k) :
    h.elem x ((K.str x).func f w) = h.embedding hK x (Tarski.Structure.func f v) :=
  (exists_definable_embedding_domain hK h x).choose_spec.2.2.1 f v w hw hvw

lemma rel_iff_of_elem_eq_embedding (R : Language.Rel ℒₒᵣ k) :
    (K.str x).rel R w ↔ Tarski.Structure.rel R v :=
  (exists_definable_embedding_domain hK h x).choose_spec.2.2.2 R v w hw hvw

end

/-! ## Gluing under a model of `𝗣𝗔` -/

section

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {ι : Type*} {K : ι → Kripke.Structure ℒₒᵣ} {r : ∀ i, (K i).World}
  (hr : ∀ i x, r i ≼ x) (hK : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻) (h : ∀ i, (K i).DefinableNaming ℒₒᵣ M)

/-- The gluing of the Kripke models `K i` under a new root whose structure is `M`, mapped into the
structures of the roots `r i` by the definable embeddings. An element of the domain of the new root
is an element of `M` together with a copy of its image in every `r i`.

- [Tro73] -/
noncomputable abbrev _root_.FFL.FirstOrder.Kripke.Structure.glueDefinable :
    Kripke.Structure ℒₒᵣ :=
  glueOver (N := M) hr {
    carrier := {c | ∀ i, c.2 i ∈ (K i).Domain (r i) ∧
      (h i).elem (r i) (c.2 i) = (h i).embedding (hK i) (r i) c.1}
    nonempty := by
      choose c hc using fun i ↦ exists_elem_eq_embedding (h i) (hK i) (r i) 0
      exact ⟨(0, c), hc⟩
    mem_domain h i := (h i).1
    func_mem f v hv i := ⟨(K i).func_mem (r i) f fun j ↦ (hv j i).1,
      elem_func_eq_embedding (h i) (hK i) (r i) (fun j ↦ (hv j i).1) (fun j ↦ (hv j i).2) f⟩ }

private lemma exists_mem_domain_none (m : M) :
    ∃ c ∈ (glueDefinable hr hK h).Domain none, c.1 = m := by
  choose c hc using fun i ↦ exists_elem_eq_embedding (h i) (hK i) (r i) m
  exact ⟨(m, c), hc, rfl⟩

private lemma rel_none_iff {k : ℕ} (R : Language.Rel ℒₒᵣ k)
    {v : Fin k → (glueDefinable hr hK h).Carrier}
    (hv : ∀ j, v j ∈ (glueDefinable hr hK h).Domain none) :
    ((glueDefinable hr hK h).str none).rel R v ↔ Tarski.Structure.rel R fun j ↦ (v j).1 := by
  constructor
  · exact And.left
  · intro h'
    exact ⟨h', fun i ↦ (rel_iff_of_elem_eq_embedding (h i) (hK i) (r i) (fun j ↦ (hv j i).1)
      (fun j ↦ (hv j i).2) R).mpr h'⟩

/-- The new root represents `M`. -/
lemma _root_.FFL.FirstOrder.Kripke.Structure.glueDefinable.represents_none :
    (glueDefinable hr hK h).Represents none
      (Subtype.val : (glueDefinable hr hK h).Domain none → _) fun c ↦ c.val.1 where
  surjective m := by
    obtain ⟨c, hc, h'⟩ := exists_mem_domain_none hr hK h m
    exact ⟨⟨c, hc⟩, h'⟩
  domain_eq := Subtype.range_coe.symm
  func f c := ⟨⟨_, (glueDefinable hr hK h).func_mem none f fun j ↦ (c j).property⟩, rfl, rfl⟩
  rel R c := rel_none_iff hr hK h R fun j ↦ (c j).property

lemma IntuitionisticPeanoMinus.models_glueDefinable : glueDefinable hr hK h ⊧* 𝗶𝗣𝗔⁻ := by
  constructor
  intro σ hσ
  have h₁ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  exact glueOver.models_of_isCoherentImplication (glueDefinable.represents_none hr hK h)
    (IntuitionisticPeanoMinus.isCoherentImplication σ hσ)
    (Theoryᵢ.models_toClassical_iff.mp (PeanoMinus.models_iff_toClassical.mp h₁) σ hσ)
    fun i ↦ (hK i).models_set hσ

variable [Finite ι]

private instance : ℒₒᵣ-function₂[M] pair := Defined.to_definable ⟨pair_defined.df⟩

variable (M ι) in
/-- Names for the indices of the glued Kripke structures. -/
private noncomputable def indexName (i : ι) : M :=
  ((Countable.exists_injective_nat ι).choose i : ℕ) + 1

private lemma indexName_injective : Function.Injective (indexName M ι) :=
  (add_left_injective 1).comp <|
    Nat.cast_injective.comp (Countable.exists_injective_nat ι).choose_spec

/-- The name of a world of the gluing. -/
private noncomputable def worldName : Option (Σ i, (K i).World) → M
  | none => ⟪0, 0⟫
  | some ⟨i, x⟩ => ⟪indexName M ι i, (h i).world x⟫

private lemma indexName_pair_ne (i : ι) (a : M) : ⟪indexName M ι i, a⟫ ≠ (⟪0, 0⟫ : M) := by
  simp [indexName]

/-- The relation given by `Q₀` at the new root and by `Q i` at the worlds of `K i`. -/
private def Cases {k : ℕ} (Q₀ : (Fin k → M) → Prop) (Q : ι → (Fin (k + 1) → M) → Prop) (a : M)
    (v : Fin k → M) : Prop :=
  (a = ⟪0, 0⟫ ∧ Q₀ v) ∨ ∃ i, ∃ b, a = ⟪indexName M ι i, b⟫ ∧ Q i (b :> v)

section

variable {k : ℕ} {Q₀ : (Fin k → M) → Prop} {Q : ι → (Fin (k + 1) → M) → Prop} {v : Fin k → M}

private lemma cases_none : Cases Q₀ Q ⟪0, 0⟫ v ↔ Q₀ v := by
  simp [Cases, (indexName_pair_ne _ _).symm]

private lemma cases_some {i : ι} {a : M} : Cases Q₀ Q ⟪indexName M ι i, a⟫ v ↔ Q i (a :> v) := by
  constructor
  · rintro (⟨h, -⟩ | ⟨j, b, h, h'⟩)
    · exact (indexName_pair_ne _ _ h).elim
    · obtain ⟨h₁, rfl⟩ := (pair_ext_iff ..).mp h
      obtain rfl := indexName_injective h₁
      exact h'
  · exact fun h ↦ .inr ⟨i, a, rfl, h⟩

private lemma definable_cases (h₀ : (ℒₒᵣ).Definable Q₀) (h : ∀ i, (ℒₒᵣ).Definable (Q i)) {l : ℕ}
    (j : Fin l) (f : Fin k → Fin l) :
    (ℒₒᵣ).Definable fun w ↦ Cases Q₀ Q (w j) fun i ↦ w (f i) := by
  apply Language.Definable.or
  · exact .and (by definability) (h₀.retraction f)
  · apply Language.Definable.fintype_exs
    intro i
    apply Language.Definable.exs
    apply Language.Definable.and (by definability)
    apply ((h i).retraction (0 :> fun i ↦ (f i).succ)).of_iff
    intro w
    exact iff_of_eq <| congrArg (Q i) <| funext <| Fin.cases rfl fun _ ↦ rfl

end

/-- The gluing is definable in `M`.

- [Tro73] -/
@[no_expose]
noncomputable def _root_.FFL.FirstOrder.Kripke.Structure.glueDefinable.definableNaming :
    (glueDefinable hr hK h).DefinableNaming ℒₒᵣ M where
  world := worldName h
  world_injective := by
    rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) hxy
    · rfl
    · exact (indexName_pair_ne _ _ hxy.symm).elim
    · exact (indexName_pair_ne _ _ hxy).elim
    · obtain ⟨h₁, h₂⟩ := (pair_ext_iff ..).mp hxy
      obtain rfl := indexName_injective h₁
      rw [(h i).world_injective h₂]
  elem
    | none => fun c ↦ c.1
    | some ⟨i, x⟩ => fun c ↦ (h i).elem x (c.2 i)
  elem_eq_iff {x a b} ha hb := by
    rcases x with _ | ⟨i, x⟩
    · exact (rel_none_iff hr hK h Language.Eq.eq (v := ![a, b]) <|
        Fin.cases ha <| Fin.cases hb finZeroElim).symm
    · apply ((h i).elem_eq_iff ha hb).trans
      exact iff_of_eq <| congrArg (((K i).str x).rel Language.Eq.eq) <| funext <|
        Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  definable_world := by
    have h₁ := fun i ↦ (h i).definable_world
    apply (definable_cases (Q₀ := fun _ ↦ True) (by simp) h₁ 0 finZeroElim).of_iff
    intro w
    constructor
    · rintro ⟨_ | ⟨i, x⟩, hx⟩
      · exact .inl ⟨hx.symm, trivial⟩
      · exact .inr ⟨i, _, hx.symm, x, rfl⟩
    · rintro (⟨hx, -⟩ | ⟨i, _, hx, x, rfl⟩)
      · exact ⟨none, hx.symm⟩
      · exact ⟨some ⟨i, x⟩, hx.symm⟩
  definable_order := by
    choose Q hQ hQ' using fun i ↦ (h i).definable_order
    use fun a b ↦ Cases (fun _ ↦ True)
      (fun i w ↦ ∃ b, w 1 = ⟪indexName M ι i, b⟫ ∧ Q i (w 0) b) a ![b]
    constructor
    · have h₁ (i) : (ℒₒᵣ).Definable fun w : Fin 2 → M ↦
          ∃ b, w 1 = ⟪indexName M ι i, b⟫ ∧ Q i (w 0) b := by
        have := hQ i
        definability
      apply (definable_cases (Q₀ := fun _ ↦ True) (by simp) h₁ 0 ![1]).of_iff
      intro w
      simp [Matrix.constant_eq_singleton]
    · rintro (_ | ⟨i, x⟩) y
      · exact cases_none.trans <| iff_of_true trivial <| .root y
      · apply cases_some.trans
        constructor
        · rintro ⟨b, hb, h'⟩
          rcases y with _ | ⟨j, y⟩
          · exact (indexName_pair_ne _ _ hb.symm).elim
          · obtain ⟨h₁, rfl⟩ := (pair_ext_iff ..).mp hb
            obtain rfl := indexName_injective h₁
            exact .lift <| (hQ' _ _ _).mp h'
        · rintro (_ | h')
          exact ⟨_, rfl, (hQ' _ _ _).mpr h'⟩
  definable_domain := by
    choose Q hQ hQ' using fun i ↦ (h i).definable_domain
    use fun c a ↦ Cases (fun _ ↦ True) (fun i w ↦ Q i (w 1) (w 0)) a ![c]
    constructor
    · apply (definable_cases (Q₀ := fun _ ↦ True) (by simp)
        (fun i ↦ (hQ i).retraction ![1, 0]) 1 ![0]).of_iff
      intro w
      simp [Matrix.constant_eq_singleton]
    · rintro (_ | ⟨i, x⟩) c
      · exact cases_none.trans <| iff_of_true trivial <| exists_mem_domain_none hr hK h c
      · apply cases_some.trans
        apply (hQ' i x c).trans
        constructor
        · rintro ⟨a, ha, h'⟩
          obtain ⟨d, hd, hd'⟩ : ∃ d ∈ (glueDefinable hr hK h).Domain (some ⟨i, x⟩), d.2 i = a :=
            glueOver.exists_mem_domain_some x ha
          exact ⟨d, hd, (congrArg _ hd').trans h'⟩
        · rintro ⟨d, hd, h'⟩
          exact ⟨d.2 i, hd, h'⟩
  definable_transition := by
    choose Q hQ hQ' using fun i ↦ (h i).definable_transition
    have hF := fun i ↦ definable_embedding (h i) (hK i) (r i)
    use fun c a b d ↦ Cases
      (fun w ↦ Cases (fun w ↦ w 0 = w 1) (fun i w ↦ Q i (w 1) ((h i).world (r i)) (w 0)
        ((h i).embedding (hK i) (r i) (w 2))) (w 0) (w ·.succ))
      (fun i w ↦ ∃ b, w 1 = ⟪indexName M ι i, b⟫ ∧ Q i (w 2) (w 0) b (w 3)) a ![b, c, d]
    constructor
    · have h₁ (i) : (ℒₒᵣ).Definable fun w : Fin 3 → M ↦
          Q i (w 1) ((h i).world (r i)) (w 0) ((h i).embedding (hK i) (r i) (w 2)) := by
        have := hQ i
        have := hF i
        definability
      have h₂ (i) : (ℒₒᵣ).Definable fun w : Fin 4 → M ↦
          ∃ b, w 1 = ⟪indexName M ι i, b⟫ ∧ Q i (w 2) (w 0) b (w 3) := by
        have := hQ i
        definability
      have h₃ : (ℒₒᵣ).Definable fun w : Fin 2 → M ↦ w 0 = w 1 := by definability
      apply (definable_cases (definable_cases h₃ h₁ 0 Fin.succ) h₂ 1 ![2, 0, 3]).of_iff
      intro w
      apply iff_of_eq
      congr 1
    · rintro (_ | ⟨i, x⟩) (_ | ⟨j, y⟩) hxy d hd c
      · exact cases_none.trans cases_none
      · apply cases_none.trans
        apply cases_some.trans
        apply Iff.trans _ (hQ' j (r j) y (hr j y) (d.2 j) (hd j).1 c)
        exact iff_of_eq <| congrArg (Q j c ((h j).world (r j)) ((h j).world y)) (hd j).2.symm
      · cases hxy
      · apply cases_some.trans
        rcases hxy with _ | hxy
        constructor
        · rintro ⟨b, hb, h'⟩
          obtain ⟨-, rfl⟩ := (pair_ext_iff ..).mp hb
          exact (hQ' i x _ hxy (d.2 i) hd c).mp h'
        · intro h'
          exact ⟨_, rfl, (hQ' i x _ hxy (d.2 i) hd c).mpr h'⟩
  definable_func {k} f := by
    obtain ⟨Q₀, hQ₀, hQ₀'⟩ := (DefinableNaming.refl ℒₒᵣ M).func f
    choose Q hQ hQ' using fun i ↦ (h i).definable_func f
    use fun w : Fin (k + 2) → M ↦ Cases Q₀
      (fun i (w : Fin (k + 2) → M) ↦ Q i (w 1 :> w 0 :> (w ·.succ.succ))) (w 1)
      (w 0 :> (w ·.succ.succ))
    constructor
    · have h₁ (i) : (ℒₒᵣ).Definable fun w : Fin (k + 2) → M ↦
          Q i (w 1 :> w 0 :> (w ·.succ.succ)) := by
        apply ((hQ i).retraction (1 :> 0 :> (·.succ.succ))).of_iff
        intro w
        exact iff_of_eq <| congrArg (Q i) <| funext <| Fin.cases rfl <| Fin.cases rfl fun _ ↦ rfl
      apply (definable_cases hQ₀ h₁ 1 (0 :> (·.succ.succ))).of_iff
      intro w
      apply iff_of_eq
      congr 1
      exact funext <| Fin.cases rfl fun _ ↦ rfl
    · rintro (_ | ⟨i, x⟩) v hv c
      · apply cases_none.trans
        exact hQ₀' c _
      · apply cases_some.trans
        apply (hQ' i x (fun j ↦ (v j).2 i) hv c).trans
        exact iff_of_eq <| congrArg (c = (h i).elem x ·) (glueOver.func_some_apply x f v).symm
  definable_rel {k} R := by
    obtain ⟨Q₀, hQ₀, hQ₀'⟩ := (DefinableNaming.refl ℒₒᵣ M).rel R
    choose Q hQ hQ' using fun i ↦ (h i).definable_rel R
    use fun w ↦ Cases Q₀ Q (w 0) (w ·.succ)
    constructor
    · exact definable_cases hQ₀ hQ 0 _
    · rintro (_ | ⟨i, x⟩) v hv
      · apply cases_none.trans
        exact (hQ₀' _).trans (rel_none_iff hr hK h R hv).symm
      · apply cases_some.trans
        exact hQ' i x _ hv

/-- Let finitely many Kripke models of `𝗛𝗔` with least worlds be definable in a model `M` of `𝗣𝗔`.
Their gluing under a new root whose structure is `M` is a Kripke model of `𝗛𝗔`.

- [Tro73] -/
theorem HeytingArithmetic.models_glueDefinable (hK : ∀ i, K i ⊧* 𝗛𝗔) :
    glueDefinable hr (fun i ↦ .of_subset (hK i) Set.subset_union_left) h ⊧* 𝗛𝗔 := by
  have hK' : ∀ i, K i ⊧* 𝗶𝗣𝗔⁻ := fun i ↦ .of_subset (hK i) Set.subset_union_left
  apply (models_iff_forces_induction <|
    IntuitionisticPeanoMinus.models_glueDefinable hr hK' h).mpr
  rintro (_ | ⟨i, x⟩) φ fv hfv h₀ hs
  · exact forces_of_forces_zero_of_forces_succ (glueDefinable.definableNaming hr hK' h)
      (fun y ↦ .root y) (exists_mem_domain_none hr hK' h) rfl (fun _ _ ↦ rfl) hfv h₀ hs
  · intro a ha
    have h₁ := glueOver.forces_some.mp h₀
    have h₂ := glueOver.forces_some.mp hs
    rw [Matrix.empty_eq fun j : Fin 0 ↦ _] at h₁ h₂
    apply glueOver.forces_some.mpr
    rw [show (fun j ↦ (![a] j).2 i) = ![a.2 i] from funext <| Fin.forall_fin_one.mpr rfl]
    exact (models_iff_forces_induction (hK' i)).mp (hK i) x φ _ hfv h₁ h₂ _ ha

end

end FFL.FirstOrder.Arithmetic
