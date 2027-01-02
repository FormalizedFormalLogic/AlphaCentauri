module

public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import AlphaCentauri.FirstOrder.ConstantExtension
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Conservativity
public import AlphaCentauri.FirstOrder.Kripke.Eq
public import AlphaCentauri.FirstOrder.Kripke.Reduct
public import AlphaCentauri.FirstOrder.Kripke.Soundness

@[expose] public section
/-!
# Models of `𝗣𝗔` extending the worlds of a Kripke model of `𝗛𝗔`

The domain of a world of a Kripke model of `𝗛𝗔` maps into a model of `𝗣𝗔` in such a way that the
world forces a `𝚺ᴬ₁`-formula if and only if the formula is true in that model. Hence facts about
`𝚺ᴬ₁`-formulas can be proved at a world by arguing in a model of `𝗣𝗔`.
-/

namespace FFL.FirstOrder.Arithmetic

open Semiformula
open scoped FFL.FirstOrder.KripkeStructure

universe u

namespace HeytingArithmetic

section

variable {K : Kripke.Structure.{0, u} ℒₒᵣ} (hK : K ⊧* 𝗛𝗔) {x : K.World}

include hK

/-- The case of formulas with parameters from the domain of the world. -/
private lemma forces_toIntuitionistic_of_forall_models_peano
    {φ ψ : ArithmeticFormula (K.Domain x)} (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (N : Type) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : K.Domain x → N),
      φ.Eval ![] f → ψ.Eval ![] f) :
    x ⊩[![]|(↑)] φⁱ → x ⊩[![]|(↑)] ψⁱ := by
  classical
  obtain ⟨a, ha⟩ := K.domain_nonempty x
  let _ : Inhabited (K.Domain x) := ⟨⟨a, ha⟩⟩
  let χ := φ ⋏ ψ
  let m := χ.fvarList.length
  let i (d : K.Domain x) : Fin (m + 1) := ⟨χ.idxOfFVar d, Nat.lt_succ_of_le List.findIdx_le_length⟩
  let e (j : Fin (m + 1)) : K.Domain x := χ.enumerateFVar j
  let ω : Rew ℒₒᵣ (K.Domain x) 0 Empty (m + 1) := Rew.bind Fin.elim0 fun d ↦ #(i d)
  have h₁ : 𝗣𝗔 ⊢ ∀¹* ((ω ▹ φ) 🡒 (ω ▹ ψ)) := by
    apply Arithmetic.complete.{0}
    intro N _ _
    rw [models_iff, eval_allClosure]
    intro v
    have h₂ := h N (v ∘ i)
    simpa [eval_rew, ω, Function.comp_def, Matrix.empty_eq] using h₂
  have h₂ := (provable_imp_of_peano (hψ.rew ω) h₁ |> K.sound_theory <| hK) x
  have h₃ : ∀ θ : ArithmeticFormula (K.Domain x), (∀ d, θ.FVar? d → χ.FVar? d) →
      (x ⊩[fun j ↦ (e j : K.Carrier)|Empty.elim] (ω ▹ θ)ⁱ ↔ x ⊩[![]|(↑)] θⁱ) := by
    intro θ hθ
    have h₄ : Rew.rewrite (fun d ↦ &(e (i d))) ▹ θ = θ :=
      rew_eq_self_of (fun j ↦ j.elim0) fun d hd ↦ by
        simp [e, i, enumerateFVar_idxOfFVar (mem_fvarList_iff_fvar?.mpr (hθ d hd))]
    conv_rhs => rw [← h₄]
    rw [toIntuitionistic_rew, toIntuitionistic_rew,
      Kripke.Structure.Forces.rew (fun j ↦ j.elim0) (by simp [ω]),
      Kripke.Structure.Forces.rew (fun j ↦ j.elim0) (by simp)]
    simp [ω, Matrix.empty_eq]
  intro hφ
  have h₄ := Kripke.Structure.Forces.of_allClosure h₂ (bv := fun j ↦ e j) fun j ↦ (e j).property
  exact (h₃ ψ (by simp +contextual [χ])).mp <|
    h₄ x (K.rel_refl x) <| (h₃ φ (by simp +contextual [χ])).mpr hφ

omit hK in
variable (x) in
/-- The `𝚺ᴬ₁`-formulas with parameters forced at `x`, and the negations of those not forced. -/
private def sigma1Diagram : Set (ArithmeticFormula (K.Domain x)) :=
  {χ | ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 χ ∧ x ⊩[![]|(↑)] χⁱ} ∪
    {χ | ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∼χ) ∧ x ⊮[![]|(↑)] (∼χ)ⁱ}

private lemma exists_models_peano_of_finset (s : Finset (ArithmeticFormula (K.Domain x))) :
    ↑s ⊆ sigma1Diagram x → ∀ φ ψ : ArithmeticFormula (K.Domain x), x ⊩[![]|(↑)] φⁱ →
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ → x ⊮[![]|(↑)] ψⁱ →
      ∃ (N : Type) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔)
        (f : K.Domain x → N), φ.Eval ![] f ∧ ¬ψ.Eval ![] f ∧ ∀ χ ∈ s, χ.Eval ![] f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ φ ψ hφ hψ hn
    by_contra! h
    apply hn
    apply forces_toIntuitionistic_of_forall_models_peano hK hψ _ hφ
    intro N _ hN f hf
    by_contra hf'
    obtain ⟨χ, hχ, -⟩ := h N inferInstance hN f hf hf'
    simp at hχ
  | insert χ s _ ih =>
    intro hs φ ψ hφ hψ hn
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    rcases hs.1 with h | h
    · obtain ⟨N, _, hN, f, h₁, h₂, h₃⟩ := ih hs.2 (φ ⋏ χ) ψ ⟨hφ, h.2⟩ hψ hn
      exact ⟨N, inferInstance, hN, f, h₁.1, h₂, by simpa using ⟨h₁.2, h₃⟩⟩
    · obtain ⟨N, _, hN, f, h₁, h₂, h₃⟩ := ih hs.2 φ (ψ ⋎ ∼χ) hφ (hψ.or h.1) fun h' ↦
        h'.elim hn h.2
      have h₂ : ¬ψ.Eval ![] f ∧ χ.Eval ![] f := by simpa using h₂
      exact ⟨N, inferInstance, hN, f, h₁, h₂.1, by simpa using ⟨h₂.2, h₃⟩⟩

omit hK in
/-- Compactness for the formulas with free variables true in a model of `𝗣𝗔`. -/
private lemma exists_models_peano_of_compact {ξ : Type u} [Nonempty ξ]
    {p : Set (ArithmeticFormula ξ)}
    (h : ∀ s : Finset (ArithmeticFormula ξ), ↑s ⊆ p → ∃ (N : Type) (_ : ORingStructure N)
      (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔) (f : ξ → N), ∀ χ ∈ s, χ.Eval ![] f) :
    ∃ (N : Type u) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔) (f : ξ → N),
      ∀ χ ∈ p, χ.Eval ![] f := by
  classical
  obtain ⟨N, _, _, _, f, hPA, hp⟩ : ∃ (N : Type u) (_ : Nonempty N) (_ : Tarski.Structure ℒₒᵣ N)
      (_ : Tarski.Structure.Eq ℒₒᵣ N) (f : ξ → N),
        N↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ ∀ χ ∈ p, χ.Eval ![] f := by
    let L' := Language.add ℒₒᵣ (Language.constant ξ)
    let B : Theory L' := 𝗘𝗤 L' ∪ Theory.lMap (Language.Hom.add₁ _ _) 𝗣𝗔
    have h₂ : Entailment.Consistent (B ∪ liftParameters '' p) := by
      apply Entailment.consistent_compact.mpr
      intro F hF hfin
      obtain ⟨t, htp, htfin, ht⟩ := Set.exists_subset_image_finite_and
        (f := liftParameters) (s := p) (p := fun u ↦ F ⊆ B ∪ u) |>.mp <| by
          use F \ B
          and_intros
          · rintro σ ⟨hσ, hσB⟩
            exact (hF hσ).resolve_left hσB
          · exact Set.Finite.sdiff hfin
          · intro σ hσ
            by_cases hσB : σ ∈ B
            · exact Or.inl hσB
            · exact Or.inr ⟨hσ, hσB⟩
      obtain ⟨N, _, hN, f, hf⟩ := h htfin.toFinset (by simpa using htp)
      apply Theory.consistent_of_satisfiable
      use strucOfTuple N f
      apply Semantics.modelsSet_iff.mpr
      intro σ hσ
      rcases ht hσ with (hσ | hσ) | ⟨χ, hχ, rfl⟩
      · exact Semantics.modelsSet_iff.mp (strucOfTuple_models_eq N f) hσ
      · exact Semantics.modelsSet_iff.mp (strucOfTuple_models_lMap_image N f hN) hσ
      · exact (eval_strucOfTuple_liftParameters N f χ _).mpr <| hf χ <| by simpa using hχ
    have : 𝗘𝗤 L' ⪯ B ∪ liftParameters '' p := Entailment.WeakerThan.ofSubset <|
      Set.subset_union_left.trans Set.subset_union_left
    obtain ⟨N, _, s, _, hN⟩ := satisfiable_iff_eq.mp <|
      Theory.satisfiable_iff_consistent.{u, u}.mpr h₂
    have hN := Semantics.modelsSet_iff.mp hN
    let _ : Tarski.Structure ℒₒᵣ N := s.toStruc.reduct.struc
    exact ⟨N, inferInstance, inferInstance,
      ⟨Tarski.Structure.Eq.eq (L := L') (M := N)⟩, s.toStruc.cstVal,
      Semantics.modelsSet_iff.mpr fun σ hσ ↦
        (s.toStruc.models_lMap_iff σ).mp <| hN <| .inl <| .inr ⟨σ, hσ, rfl⟩,
      fun χ hχ ↦ (s.toStruc.eval_liftParameters_iff χ _).mp <| hN <| .inr ⟨χ, hχ, rfl⟩⟩
  obtain ⟨_, rfl⟩ := exists_eq_standardModel N
  exact ⟨N, inferInstance, hPA, f, hp⟩

variable (x) in
/-- The domain of a world of a Kripke model of `𝗛𝗔` maps into a model of `𝗣𝗔` in such a way that the
world forces a `𝚺ᴬ₁`-formula if and only if the formula is true in that model. -/
theorem exists_models_peano : ∃ (N : Type u) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔)
    (f : K.Domain x → N), ∀ {n : ℕ} {φ : ArithmeticSemisentence n},
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ → ∀ v : Fin n → K.Domain x,
        x ⊩[fun i ↦ v i|Empty.elim] φⁱ ↔ N ⊧/(f ∘ v) φ := by
  have : Nonempty (K.Domain x) := (K.domain_nonempty x).to_subtype
  obtain ⟨N, _, hPA, f, hp⟩ := exists_models_peano_of_compact (p := sigma1Diagram x) fun s hs ↦ by
    obtain ⟨N, i, hN, f, -, -, hf⟩ := exists_models_peano_of_finset hK (x := x) s hs ⊤ ⊥ (by simp)
      (by simp) (by simp)
    exact ⟨N, i, hN, f, hf⟩
  use N, inferInstance, hPA, f
  intro n φ hφ v
  let ω : Rew ℒₒᵣ Empty n (K.Domain x) 0 := Rew.bind (fun i ↦ &(v i)) Empty.elim
  have h₃ : x ⊩[![]|(↑)] (ω ▹ φ)ⁱ ↔ x ⊩[fun i ↦ v i|Empty.elim] φⁱ := by
    rw [toIntuitionistic_rew, Kripke.Structure.Forces.rew (by simp [ω]) fun i ↦ i.elim]
    simp [ω, Empty.eq_elim]
  have h₄ : (ω ▹ φ).Eval ![] f ↔ N ⊧/(f ∘ v) φ := by
    simp [eval_rew, ω, Function.comp_def, Empty.eq_elim]
  rw [← h₃, ← h₄]
  constructor
  · intro h₅
    exact hp _ <| .inl ⟨hφ.rew ω, h₅⟩
  · intro h₅
    by_contra h₆
    exact (by simpa using hp (∼(ω ▹ φ)) <| .inr (by simpa using ⟨hφ, h₆⟩) :
      ¬(ω ▹ φ).Eval ![] f) h₅

end

end HeytingArithmetic

open Kripke.Structure

/-- The intuitionistic reading of `φ` in a language extending `ℒₒᵣ`. -/
abbrev liftᵢ (L : Language) [L.ORing] {n : ℕ} (φ : ArithmeticSemisentence n) : Semisentenceᵢ L n :=
  Semiformulaᵢ.lMap (Language.ORing.embedding L) φⁱ

variable {L : Language} [L.ORing] {K : Kripke.Structure.{0, u} L}

variable (K) in
/-- At every world `x` of `K` a model of `𝗣𝗔` and a map of the domain of `x` into it, such that `x`
forces a `𝚺ᴬ₁`-formula if and only if the formula is true in the model. The values of the maps
outside of the domains have no meaning. -/
structure PeanoExtension where
  Model : K.World → Type u
  [oringStructure : ∀ x, ORingStructure (Model x)]
  [models_peano : ∀ x, (Model x)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  toModel : ∀ x, K.Carrier → Model x
  forces_iff {x : K.World} {n : ℕ} {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {v : Fin n → K.Carrier} (hv : ∀ i, v i ∈ K.Domain x) :
      x ⊩[v|Empty.elim] (Semiformulaᵢ.lMap (Language.ORing.embedding L) φⁱ) ↔
        (Model x) ⊧/(toModel x ∘ v) φ

lemma PeanoExtension.exists_of_models (hK : K.lMap (Language.ORing.embedding L) ⊧* 𝗛𝗔) :
    Nonempty (PeanoExtension K) := by
  classical
  choose N i hN f hf using HeytingArithmetic.exists_models_peano hK
  exact ⟨{
    Model := N
    oringStructure := i
    models_peano := hN
    toModel := fun x a ↦ f x <| if h : a ∈ K.Domain x then ⟨a, h⟩ else
      ⟨_, (K.domain_nonempty x).some_mem⟩
    forces_iff := by
      intro x n φ hφ v hv
      rw [Forces.lMap]
      apply (hf x hφ fun i ↦ ⟨v i, hv i⟩).trans
      simp [Function.comp_def, hv] }⟩

namespace PeanoExtension

attribute [instance] oringStructure models_peano

variable (P : PeanoExtension K) {x y : K.World} {a b : K.Carrier} {n : ℕ}
  {φ : ArithmeticSemisentence n} {v : Fin n → K.Carrier}

instance : (P.Model x)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
  models_of_subtheory (P.models_peano x)

/-- `𝚺ᴬ₁`-formulas are preserved along the order. -/
lemma models_mono (hxy : x ≼ y) (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (hv : ∀ i, v i ∈ K.Domain x)
    (h : (P.Model x) ⊧/(P.toModel x ∘ v) φ) : (P.Model y) ⊧/(P.toModel y ∘ v) φ :=
  (P.forces_iff hφ fun i ↦ K.domain_monotone hxy (hv i)).mp <|
    ((P.forces_iff hφ hv).mpr h).monotone hv (fun i ↦ i.elim) hxy

lemma exists_models {φ : ArithmeticSemisentence (n + 1)} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    (hv : ∀ i, v i ∈ K.Domain x) (h : ∃ c, (P.Model x) ⊧/(c :> P.toModel x ∘ v) φ) :
    ∃ a ∈ K.Domain x, (P.Model x) ⊧/(P.toModel x ∘ (a :> v)) φ := by
  obtain ⟨a, ha, h⟩ := (P.forces_iff (φ := ∃¹ φ) hφ.exs hv).mpr (by simpa using h)
  exact ⟨a, ha, (P.forces_iff hφ (Fin.cases ha hv)).mp h⟩

lemma exists_models₂ {φ : ArithmeticSemisentence (n + 2)} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    (hv : ∀ i, v i ∈ K.Domain x) (h : ∃ c d, (P.Model x) ⊧/(c :> d :> P.toModel x ∘ v) φ) :
    ∃ a ∈ K.Domain x, ∃ b ∈ K.Domain x,
      (P.Model x) ⊧/(P.toModel x ∘ (a :> b :> v)) φ := by
  obtain ⟨c, d, h⟩ := h
  obtain ⟨b, hb, h⟩ := P.exists_models (φ := ∃¹ φ) hφ.exs hv ⟨d, c, h⟩
  obtain ⟨a, ha, h⟩ := P.exists_models hφ (v := b :> v) (Fin.cases hb hv) <| by
    simpa [Matrix.comp_vecCons''] using h
  exact ⟨a, ha, b, hb, h⟩

/-- The value of a `𝚺ᴬ₁`-function is the image of one element at all later worlds. -/
lemma exists_forall_toModel_eq {φ : ArithmeticSemisentence (n + 1)}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {F : ∀ y, (Fin n → P.Model y) → P.Model y}
    (hF : ∀ y c w, (P.Model y) ⊧/(c :> w) φ ↔ c = F y w) (hv : ∀ i, v i ∈ K.Domain x) :
    ∃ a ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y a = F y (P.toModel y ∘ v) := by
  obtain ⟨a, ha, h⟩ := P.exists_models hφ hv ⟨_, (hF x _ _).mpr rfl⟩
  use a, ha
  intro y hy
  have h := P.models_mono hy hφ (Fin.cases ha hv) h
  rw [Matrix.comp_vecCons''] at h
  exact (hF y _ _).mp h

lemma exists_forall_toModel_eq₁ {φ : ArithmeticSemisentence 2} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    {f : ∀ y, P.Model y → P.Model y} (hf : ∀ y c d, (P.Model y) ⊧/![c, d] φ ↔ c = f y d)
    (ha : a ∈ K.Domain x) : ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = f y (P.toModel y a) :=
  P.exists_forall_toModel_eq hφ (v := ![a]) (F := fun y w ↦ f y (w 0))
    (fun y c w ↦ by simpa [← Matrix.fun_eq_vec_one] using hf y c (w 0)) (by simpa using ha)

lemma exists_forall_toModel_eq₂ {φ : ArithmeticSemisentence 3} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    {f : ∀ y, P.Model y → P.Model y → P.Model y}
    (hf : ∀ y c d e, (P.Model y) ⊧/![c, d, e] φ ↔ c = f y d e) (ha : a ∈ K.Domain x)
    (hb : b ∈ K.Domain x) :
    ∃ c ∈ K.Domain x, ∀ y, x ≼ y → P.toModel y c = f y (P.toModel y a) (P.toModel y b) :=
  P.exists_forall_toModel_eq hφ (v := ![a, b]) (F := fun y w ↦ f y (w 0) (w 1))
    (fun y c w ↦ by simpa [← Matrix.fun_eq_vec_two] using hf y c (w 0) (w 1))
    (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

lemma rel_eq_iff (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) :
    (K.str x).rel Language.Eq.eq ![a, b] ↔ P.toModel x a = P.toModel x b := by
  have h := P.forces_iff (φ := .rel Language.Eq.eq ![#0, #1]) (v := ![a, b]) (x := x)
    (.rel _ _ _ _) (by simp [Fin.forall_fin_two, ha, hb])
  simpa [Matrix.fun_eq_vec_two, Matrix.comp_vecCons''] using h

@[grind →]
lemma toModel_eq_mono (hxy : x ≼ y) (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x)
    (h : P.toModel x a = P.toModel x b) : P.toModel y a = P.toModel y b :=
  (P.rel_eq_iff (K.domain_monotone hxy ha) (K.domain_monotone hxy hb)).mp <|
    K.rel_monotone hxy _ <| (P.rel_eq_iff ha hb).mpr h

lemma rel_lt_iff (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) :
    (K.str x).rel Language.LT.lt ![a, b] ↔ P.toModel x a < P.toModel x b := by
  have h := P.forces_iff (φ := .rel Language.LT.lt ![#0, #1]) (v := ![a, b]) (x := x)
    (.rel _ _ _ _) (by simp [Fin.forall_fin_two, ha, hb])
  simpa [Matrix.fun_eq_vec_two, Matrix.comp_vecCons''] using h

lemma toModel_val (hv : ∀ i, v i ∈ K.Domain x) (t : ClosedSemiterm ℒₒᵣ n) :
    P.toModel x (K.val x v Empty.elim (t.lMap (Language.ORing.embedding L))) =
      t.valb (P.toModel x ∘ v) := by
  let c := K.val x v Empty.elim (t.lMap (Language.ORing.embedding L))
  have hc : c ∈ K.Domain x := val_mem hv (fun i ↦ i.elim) _
  have h := P.forces_iff (φ := .rel Language.Eq.eq ![#0, Rew.bShift t]) (v := c :> v) (x := x)
    (.rel _ _ _ _) (Fin.cases hc hv)
  have h₁ : (K.str x).rel Language.Eq.eq ![c, c] := (P.rel_eq_iff hc hc).mpr rfl
  have h₂ : (K.lMap (Language.ORing.embedding L)).val x (c :> v) Empty.elim (Rew.bShift t) = c :=
    (Semiterm.val_bShift c t).trans (val_lMap _ t).symm
  have h₃ : (fun i ↦ (K.lMap (Language.ORing.embedding L)).val x (c :> v) Empty.elim
      ((![#0, Rew.bShift t] : Fin 2 → ClosedSemiterm ℒₒᵣ (n + 1)) i)) = ![c, c] :=
    funext <| Fin.forall_fin_two.mpr ⟨rfl, h₂⟩
  have h₄ := h.mp <| (Forces.lMap _).mpr <|
    (congrArg ((K.str x).rel Language.Eq.eq) h₃).mpr h₁
  have h₅ : P.toModel x c = t.valb (P.toModel x ∘ v) := by
    simpa [Matrix.fun_eq_vec_two, Matrix.comp_vecCons''] using h₄
  exact h₅

section

variable {ξ : Type*} {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}
  (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x) (hxy : x ≼ y)

include hbv hfv hxy

lemma toModel_val_zero : P.toModel y (K.val x bv fv ‘0’) = 0 := by
  have h := P.toModel_val (x := y) (v := ![]) (fun i ↦ i.elim0) ‘0’
  rw [← val_eq_of_rel hxy hbv hfv]
  have : K.val y bv fv ‘0’ =
      K.val y ![] Empty.elim ((‘0’ : ClosedSemiterm ℒₒᵣ 0).lMap (Language.ORing.embedding L)) := by
    simp [val, Semiterm.Operator.operator, Semiterm.Operator.numeral_zero,
      Semiterm.Operator.Zero.term_eq, Rew.func, Semiterm.lMap_func, Semiterm.val_func,
      Matrix.empty_eq]
  rw [this, h]
  simp

lemma toModel_val_add_one (t : Semiterm L ξ n) :
    P.toModel y (K.val x bv fv ‘!!t + 1’) = P.toModel y (K.val x bv fv t) + 1 := by
  have hc : K.val y bv fv t ∈ K.Domain y :=
    val_mem (fun i ↦ K.domain_monotone hxy (hbv i)) (fun i ↦ K.domain_monotone hxy (hfv i)) t
  have h := P.toModel_val (x := y) (v := ![K.val y bv fv t]) (by simpa using hc) ‘#0 + 1’
  rw [← val_eq_of_rel hxy hbv hfv, ← val_eq_of_rel hxy hbv hfv]
  have : K.val y bv fv ‘!!t + 1’ = K.val y ![K.val y bv fv t] Empty.elim
      ((‘#0 + 1’ : ClosedSemiterm ℒₒᵣ 1).lMap (Language.ORing.embedding L)) := by
    simp [val, Semiterm.Operator.operator, Semiterm.Operator.numeral_one,
      Semiterm.Operator.One.term_eq, Semiterm.Operator.Add.term_eq, Rew.func, Semiterm.lMap_func,
      Semiterm.val_func, Matrix.fun_eq_vec_two, Matrix.empty_eq]
  rw [this, h]
  simp

end

/-- Forcing does not distinguish elements of the domain of a world with the same image in the
model. -/
lemma forces_congr (hEq : K ⊧* 𝗘𝗤ᵢ L) {ψ : Semisentenceᵢ L n} {v w : Fin n → K.Carrier}
    (hv : ∀ i, v i ∈ K.Domain x) (hw : ∀ i, w i ∈ K.Domain x)
    (h : ∀ i, P.toModel x (v i) = P.toModel x (w i)) :
    x ⊩[v|Empty.elim] ψ ↔ x ⊩[w|Empty.elim] ψ :=
  Forces.congr_of_eq hEq hv hw (fun i ↦ i.elim) fun i ↦ (P.rel_eq_iff (hv i) (hw i)).mpr (h i)

/-- Order induction at the worlds of a Kripke model of the induction scheme. -/
lemma order_induction (hInd : K ⊧* InductionSchemeᵢ L fun _ ↦ True)
    {ψ : Semisentenceᵢ L (n + 1)} (hv : ∀ i, v i ∈ K.Domain x)
    (h : ∀ y, x ≼ y → ∀ a ∈ K.Domain y,
      (∀ z, y ≼ z → ∀ b ∈ K.Domain z, P.toModel z b < P.toModel z a →
        z ⊩[b :> v|Empty.elim] ψ) → y ⊩[a :> v|Empty.elim] ψ) :
    ∀ a ∈ K.Domain x, x ⊩[a :> v|Empty.elim] ψ := by
  intro a ha
  let fv (i : ℕ) : K.Carrier := if h : i < n then v ⟨i, h⟩ else a
  have hfv : ∀ i, fv i ∈ K.Domain x := by
    intro i
    by_cases h : i < n <;> simp [fv, h, ha, hv]
  let ω : Rew L Empty (n + 1) ℕ 2 := Rew.bind (#0 :> fun i ↦ &i) Empty.elim
  let χ : Semiformulaᵢ L ℕ 1 := ∀¹ (.rel Language.LT.lt ![#0, #1] 🡒 (ω ▹ ψ))
  have hχ : ∀ y, x ≼ y → ∀ c ∈ K.Domain y, (y ⊩[![c]|fv] χ ↔
      ∀ z, y ≼ z → ∀ b ∈ K.Domain z, P.toModel z b < P.toModel z c →
        z ⊩[b :> v|Empty.elim] ψ) := by
    intro y hy c hc
    have hω : ∀ z, ∀ b, (z ⊩[b :> ![c]|fv] (ω ▹ ψ) ↔ z ⊩[b :> v|Empty.elim] ψ) := by
      intro z b
      apply (Forces.rew (Fin.cases (by simp [ω]) fun i ↦ by simp [ω]) fun i ↦ i.elim).trans
      apply iff_of_eq
      congr 1
      · funext i
        cases i using Fin.cases <;> simp [ω, val, fv]
      · funext i
        exact i.elim
    have hr : ∀ z, y ≼ z → ∀ b ∈ K.Domain z,
        (z ⊩[b :> ![c]|fv] (.rel Language.LT.lt ![#0, #1]) ↔
          P.toModel z b < P.toModel z c) := by
      intro z hz b hb
      rw [← P.rel_lt_iff hb (K.domain_monotone hz hc), Forces.rel]
      simp [val, Matrix.fun_eq_vec_two]
    simp only [χ, Forces.all, Forces.imply, hω]
    constructor
    · intro h z hz b hb hbc
      exact h z hz b hb z (K.rel_refl z) <| (hr z hz b hb).mpr hbc
    · intro h z hz b hb w hw hbc
      have hz' := K.rel_trans hz hw
      have hb' := K.domain_monotone hw hb
      exact h w hz' b hb' <| (hr w hz' b hb').mp hbc
  have hsucc := Forces.of_univCl (hInd.models_set ⟨χ, trivial, rfl⟩) x hfv
  rw [succIndᵢ_eq] at hsucc
  have h₀ (z) (hz : x ≼ z) : P.toModel z (K.val x ![] fv ‘0’) = 0 :=
    P.toModel_val_zero (fun i ↦ i.elim0) hfv hz
  have h₁ (y) (hy : x ≼ y) (c) (hc : c ∈ K.Domain y) (z) (hz : y ≼ z) :
      P.toModel z (K.val y ![c] fv ‘#0 + 1’) = P.toModel z c + 1 :=
    P.toModel_val_add_one (by simpa using hc) (fun i ↦ K.domain_monotone hy (hfv i)) hz #0
  have h₂ : x ⊩[![]|fv] (∀¹ χ) := by
    apply hsucc x (K.rel_refl x)
    constructor
    · have hz : ∀ i : Fin 0, (![] : Fin 0 → K.Carrier) i ∈ K.Domain x := fun i ↦ i.elim0
      apply (Forces.subst₁ (stable_of_mem hz hfv _)).mpr
      apply (hχ x (K.rel_refl x) _ (val_mem hz hfv _)).mpr
      intro z hz b _ hb
      rw [h₀ z hz] at hb
      simp at hb
    · intro y hy c hc w hw hcw
      have hyw := K.rel_trans hy hw
      have hc := K.domain_monotone hw hc
      have hfvw := fun i ↦ K.domain_monotone hyw (hfv i)
      have hcv : ∀ i, (c :> ![]) i ∈ K.Domain w := by simpa using hc
      apply (Forces.subst₁ (stable_of_mem hcv hfvw _)).mpr
      apply (hχ w hyw _ (val_mem hcv hfvw _)).mpr
      intro z hz b hb hbc
      rw [h₁ w hyw c hc z hz] at hbc
      have hxz := K.rel_trans hyw hz
      apply h z hxz b hb
      intro z' hz' b' hb' hbb'
      apply (hχ w hyw c hc).mp hcw z' (K.rel_trans hz hz') b' hb'
      apply lt_of_lt_of_le hbb'
      have := P.models_mono (φ := “#0 < #1 + 1”) (v := ![b, c]) hz' (by simp)
        (by simp [Fin.forall_fin_two, hb, K.domain_monotone hz hc]) (by simpa using hbc)
      exact le_iff_lt_succ.mpr <| by simpa using this
  exact h x (K.rel_refl x) a ha <|
    (hχ x (K.rel_refl x) a ha).mp <| h₂ x (K.rel_refl x) a ha

/-! ## Unfolding of forcing for formulas with `𝚺ᴬ₁`-conditions -/

section

variable {bv : Fin n → K.Carrier}

omit [L.ORing] in
lemma forces_all_iff {φ : Semisentenceᵢ L (n + 1)} {G : K.World → K.Carrier → Prop}
    (hbv : ∀ i, bv i ∈ K.Domain x)
    (h : ∀ y, x ≼ y → ∀ a, (∀ i, (a :> bv) i ∈ K.Domain y) →
      (y ⊩[a :> bv|Empty.elim] φ ↔ ∀ z, y ≼ z → G z a)) :
    x ⊩[bv|Empty.elim] (∀¹ φ) ↔ ∀ z, x ≼ z → ∀ a ∈ K.Domain z, G z a := by
  have h (y) (hy : x ≼ y) (a) (ha : a ∈ K.Domain y) :=
    h y hy a (Fin.cases ha fun i ↦ K.domain_monotone hy (hbv i))
  constructor
  · intro h' z hz a ha
    exact (h z hz a ha).mp (h' z hz a ha) z (K.rel_refl z)
  · intro h' y hy a ha
    exact (h y hy a ha).mpr fun z hz ↦ h' z (K.rel_trans hy hz) a (K.domain_monotone hz ha)

omit [L.ORing] in
lemma forces_iff_forall {φ : Semisentenceᵢ L n} (hbv : ∀ i, bv i ∈ K.Domain x) :
    x ⊩[bv|Empty.elim] φ ↔ ∀ y, x ≼ y → y ⊩[bv|Empty.elim] φ :=
  ⟨fun h _ hy ↦ h.monotone hbv (fun i ↦ i.elim) hy, fun h ↦ h x (K.rel_refl x)⟩

omit [L.ORing] in
lemma forces_subst_iff {φ : Semisentenceᵢ L 2} {i j : Fin n} :
    x ⊩[bv|Empty.elim] (φ ⇜ ![#i, #j]) ↔ x ⊩[![bv i, bv j]|Empty.elim] φ := by
  apply (Forces.rew (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) fun i ↦ i.elim).trans
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases <;> simp [val]

lemma forces_lift_imp_iff {φ : ArithmeticSemisentence n} {ψ : Semisentenceᵢ L n}
    {C G : K.World → Prop} (hbv : ∀ i, bv i ∈ K.Domain x) (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    (hC : ∀ y, (P.Model y) ⊧/(P.toModel y ∘ bv) φ ↔ C y)
    (h : ∀ y, x ≼ y → (y ⊩[bv|Empty.elim] ψ ↔ ∀ z, y ≼ z → G z)) :
    x ⊩[bv|Empty.elim] (liftᵢ L φ 🡒 ψ) ↔ ∀ z, x ≼ z → C z → G z := by
  have hφ (z) (hz : x ≼ z) := (P.forces_iff hφ fun i ↦ K.domain_monotone hz (hbv i)).trans (hC z)
  constructor
  · intro h' z hz hz'
    exact (h z hz).mp (h' z hz ((hφ z hz).mpr hz')) z (K.rel_refl z)
  · intro h' y hy hy'
    apply (h y hy).mpr
    intro z hz
    apply h' z (K.rel_trans hy hz)
    exact (hφ z (K.rel_trans hy hz)).mp <|
      hy'.monotone (fun i ↦ K.domain_monotone hy (hbv i)) (fun i ↦ i.elim) hz

lemma forces_lift_iff {φ : ArithmeticSemisentence n} {C : Prop}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) (hbv : ∀ i, bv i ∈ K.Domain x)
    (hC : (P.Model x) ⊧/(P.toModel x ∘ bv) φ ↔ C) :
    x ⊩[bv|Empty.elim] (liftᵢ L φ) ↔ C := (P.forces_iff hφ hbv).trans hC

end

end PeanoExtension

end FFL.FirstOrder.Arithmetic
