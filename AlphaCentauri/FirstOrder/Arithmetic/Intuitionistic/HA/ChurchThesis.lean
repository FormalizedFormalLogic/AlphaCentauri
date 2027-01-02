module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Realizability.KleeneRealizability

/-!
# Church's thesis over `𝗛𝗔`

- [TvD88]
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping Kripke.Structure Semiformulaᵢ
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

namespace Arithmetic

/-- Church's thesis for `φ`: if every `x` has a `y` with `φ(x, y)`, then a total function with an
index gives such a `y` for every `x`. The free variables of `φ` are parameters.

- [TvD88] -/
noncomputable def churchThesis {ξ : Type*} (φ : Semiformulaᵢ ℒₒᵣ ξ 2) : Formulaᵢ ℒₒᵣ ξ :=
  ᵢ“(∀ x, ∃ y, !φ x y) → ∃ e, ∀ x, ∃ y, !(Rewriting.emb kleeneApp.valⁱ) e x y ∧ !φ x y”

/-- The universal closures of Church's thesis for all formulas.

- [TvD88] -/
def ChurchThesisScheme : Set (Sentenceᵢ ℒₒᵣ) :=
  {σ | ∃ φ : Semiformulaᵢ ℒₒᵣ ℕ 2, σ = (churchThesis φ).univCl}

@[inherit_doc]
notation "𝗖𝗧₀" => ChurchThesisScheme

/-- The partial function with index `x` is defined at `x`. -/
noncomputable def kleeneHalting : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “x. ∃ u, !kleeneApp.val x x u”

instance (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Predicate (fun x : V ↦ ∃ u, KleeneApp x x u) via kleeneHalting := .mk fun v ↦ by
  simp [kleeneHalting]

end Arithmetic

/-! ## Church's thesis at the worlds of a Kripke model -/

namespace Kripke.Structure

variable {K : Kripke.Structure ℒₒᵣ} {x : K.World} {ξ : Type*} {q : Bool}
  {fv : ξ → K.Carrier} {a b e u : K.Carrier}

private lemma forces_emb_subst {κ : ArithmeticSemisentence 3} (he : e ∈ K.Domain x)
    (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) :
    x ⊩[![b, a, e]|fv] ((Rewriting.emb κⁱ : Semiformulaᵢ ℒₒᵣ ξ 3) ⇜ ![#2, #1, #0]) ↔
      K.Holds x κ ![e, a, b] := by
  rw [Rewriting.subst, Rewriting.emb, ← TransitiveRewriting.comp_app, ← Rew.embSubsts_eq_id,
    Rew.subst_comp_embSubsts]
  exact forces_holds (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
    (by simpa [Fin.forall_fin_succ] using ⟨he, ha, hb⟩)

@[grind =]
lemma forces_churchThesis_iff {φ : Semiformulaᵢ ℒₒᵣ ξ 2} :
    x ⊩[![]|fv] churchThesis φ ↔ ∀ y, x ≼ y →
      (∀ w, y ≼ w → ∀ a ∈ K.Domain w, ∃ b ∈ K.Domain w, w ⊩[![a, b]|fv] φ) →
        ∃ e ∈ K.Domain y, ∀ w, y ≼ w → ∀ a ∈ K.Domain w,
          ∃ b, K.Applies w e a b ∧ w ⊩[![a, b]|fv] φ := by
  have h₁ {n : ℕ} {w : K.World} {a b} {bv : Fin n → K.Carrier} :
      w ⊩[b :> a :> bv|fv] (φ ⇜ ![#1, #0]) ↔ w ⊩[![a, b]|fv] φ :=
    Forces.subst (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])
  simp only [churchThesis, Forces.imply, Forces.all, Forces.ex, Forces.and, h₁]
  apply forall₃_congr
  intro y _ _
  apply exists_congr
  intro e
  apply and_congr_right
  intro he
  apply forall₄_congr
  intro w hw a ha
  constructor
  · rintro ⟨b, hb, h, h'⟩
    exact ⟨b, (forces_emb_subst (K.domain_monotone hw he) ha hb).mp h, h'⟩
  · rintro ⟨b, h, h'⟩
    have hb := h.mem_right
    exact ⟨b, hb, (forces_emb_subst (K.domain_monotone hw he) ha hb).mpr h, h'⟩

private lemma forces_realizer_rename {n k : ℕ} {φ : Semiformulaᵢ ℒₒᵣ ξ k} {bv : Fin n → K.Carrier}
    {bv' : Fin k → K.Carrier} {t : Fin k → Semiterm ℒₒᵣ ξ n} (ht : ∀ i, K.Stable x bv fv (t i))
    (h : ∀ i, K.val x bv fv (t i) = bv' i) :
    x ⊩[u :> bv|fv] realizer q (φ ⇜ t) ↔ x ⊩[u :> bv'|fv] realizer q φ := by
  rw [Rewriting.subst, realizer_rew]
  apply (Forces.rew (Fin.cases (by simp) fun i ↦ by simpa using (ht i).bShift u)
    fun i ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [← h, val, Semiterm.val_bShift]

private lemma forces_realizer_emb_subst {κ : Semisentenceᵢ ℒₒᵣ 3} :
    x ⊩[![u, b, a, e]|fv] realizer q ((Rewriting.emb κ : Semiformulaᵢ ℒₒᵣ ξ 3) ⇜ ![#2, #1, #0]) ↔
      x ⊩[![u, e, a, b]|Empty.elim] realizer q κ := by
  apply (forces_realizer_rename (bv' := ![e, a, b]) (by simp [Fin.forall_fin_succ])
    (by simp [Fin.forall_fin_succ])).trans
  rw [Rewriting.emb, realizer_rew, Rew.q_emb]
  apply (Forces.rew (fun i ↦ by simp) fun i ↦ i.elim).trans
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

/-- An index of the partial function `⟪⟪z, a⟫, c⟫ ↦ {a}(c)`. -/
private lemma exists_computes_snd_applies : ∃ f, ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ}, K ⊧* 𝗛𝗔 →
    ∀ {x : K.World} {p z a r c b}, K.IsPair x p z a → K.IsPair x r p c → K.Applies x a c b →
      K.Computes x f r b := by
  use KleeneIndex.comp (KleeneIndex.pair (KleeneIndex.comp KleeneIndex.fst KleeneIndex.snd)
    KleeneIndex.snd) KleeneIndex.eval
  intro K hK x p z a r c b hp hr hb
  obtain ⟨p', hp'⟩ := exists_isPair hK hp.mem_right hr.mem_right
  exact (((hr.fst hK).comp hK (hp.snd hK)).pair hK (hr.snd hK) hp').comp hK (hb.eval hK hp')

-- Stated for any `κ` because unification and the kernel would unfold `kleeneApp`.
private lemma isRealizedSequent_of_isSelfRealizing {κ : ArithmeticSemisentence 3}
    (hκ : IsSelfRealizing false κⁱ)
    (h : ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {e a b},
      K.Applies x e a b → K.Holds x κ ![e, a, b]) (φ : Semiformulaᵢ ℒₒᵣ ℕ 2) :
    IsRealizedSequent false 0
      (some ᵢ“(∀ x, ∃ y, !φ x y) → ∃ e, ∀ x, ∃ y, !(Rewriting.emb κⁱ) e x y ∧ !φ x y”) := by
  intro v _
  obtain ⟨f, hf⟩ := exists_computes_snd_applies
  obtain ⟨t, ht⟩ := hκ ![KleeneIndex.comp KleeneIndex.fst
    (KleeneIndex.curry (KleeneIndex.comp f KleeneIndex.fst)), KleeneIndex.snd,
      KleeneIndex.comp f KleeneIndex.fst]
  use KleeneIndex.curry <| KleeneIndex.pair
    (KleeneIndex.curry (KleeneIndex.comp f KleeneIndex.fst)) <| KleeneIndex.curry <|
      KleeneIndex.pair (KleeneIndex.comp f KleeneIndex.fst) <|
        KleeneIndex.pair t (KleeneIndex.comp f KleeneIndex.snd)
  intro K hK x z fv hv _
  apply Realizes.imp hK (hv 0).mem_left _ (by simp)
  intro y hy a p hp ha
  obtain ⟨e, he, he'⟩ := exists_computes_curry (e := KleeneIndex.comp f KleeneIndex.fst) hK hp.mem
  obtain ⟨s, hs, hs'⟩ := exists_computes_curry (e := KleeneIndex.pair
    (KleeneIndex.comp f KleeneIndex.fst) <| KleeneIndex.pair t (KleeneIndex.comp f KleeneIndex.snd))
      hK hp.mem
  obtain ⟨u, hu⟩ := exists_isPair hK he.mem_right hs.mem_right
  use u, he.pair hK hs hu
  apply (forces_realizer_exs hu.mem).mpr
  use e, s, hu
  apply (forces_realizer_all hs.mem_right).mpr
  intro w hw c hc
  obtain ⟨r, hr⟩ := exists_isPair hK (K.domain_monotone hw hp.mem) hc
  obtain ⟨m, hm, hφ⟩ := (forces_realizer_all hp.mem_right).mp ha w hw c hc
  obtain ⟨b, d, hm', hφ⟩ := (forces_realizer_exs hm.mem_right).mp hφ
  have hr' := hf hK (hp.mono hw) hr hm
  have hb := hr'.comp hK (hm'.fst hK)
  obtain ⟨l, hl, hκ⟩ := ht hK (bv := ![e, c, b]) hr.mem (by
    simpa [Fin.forall_fin_succ] using ⟨(hr.fst hK).comp hK (he.mono hw), hr.snd hK, hb⟩)
    (h (he' hw hr hb)).2
  obtain ⟨p₁, hp₁⟩ := exists_isPair hK hl.mem_right hm'.mem_right
  obtain ⟨p₂, hp₂⟩ := exists_isPair hK hb.mem_right hp₁.mem
  use p₂, hs' hw hr (hb.pair hK (hl.pair hK (hr'.comp hK (hm'.snd hK)) hp₁) hp₂)
  apply (forces_realizer_exs hp₂.mem).mpr
  use b, p₁, hp₂
  apply (forces_realizer_and hp₁.mem).mpr
  use l, d, hp₁
  constructor
  · exact forces_realizer_emb_subst.mpr hκ
  · exact (forces_realizer_rename (bv' := ![c, b]) (by simp [Fin.forall_fin_succ])
      (by simp [Fin.forall_fin_succ])).mpr <| (forces_realizer_rename (bv' := ![c, b])
        (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])).mp hφ

@[grind .]
lemma isRealizedSequent_churchThesis (φ : Semiformulaᵢ ℒₒᵣ ℕ 2) :
    IsRealizedSequent false 0 (some (churchThesis φ)) :=
  isRealizedSequent_of_isSelfRealizing (.of_sigma1 (by simp)) (fun h ↦ h) φ

private lemma exists_diagonal_graph : ∃ δ : 𝚺ᴬ₁.Semisentence 2, ∀ (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : M), (∃ d, M ⊧/![e, d] δ.val) ∧ ∀ d, M ⊧/![e, d] δ.val →
      (M ⊧/![d] kleeneHalting.val ↔ M ⊧/![e, d, 0] kleeneApp.val) := by
  let θ : 𝚺ᴬ₁.Semisentence 2 :=
    .mkSigma “p u. ∃ s c, !pairDef.val p s c ∧ !kleeneApp.val s c u ∧ u = 0”
  have hθ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s c : M) :
      (∃ u, KleeneApp (kleeneIndex θ : M) ⟪s, c⟫ u) ↔ KleeneApp s c 0 := by
    simp [θ]
  generalize kleeneIndex θ = n at hθ
  use .mkSigma “e d. !kleeneSmnDef.val d ↑n e”
  intro M _ _ e
  constructor
  · simp
  · intro d hd
    obtain rfl : d = kleeneSmn (n : M) e := by simpa using hd
    simp [hθ]

/-- For a function with index `e` there is some `d` at which the function with index `d` is defined
if `e` gives `d` the value `0`, and not defined if `e` gives it another value. -/
private lemma exists_diagonal {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {e : K.Carrier}
    (hK : K ⊧* 𝗛𝗔) (he : e ∈ K.Domain x) :
    ∃ d ∈ K.Domain x, ∀ y, x ≼ y → ∀ b, K.Applies y e d b →
      (K.IsZero y b → y ⊩[![d]|Empty.elim] kleeneHalting.valⁱ) ∧
        (K.IsPositive y b → y ⊮[![d]|Empty.elim] kleeneHalting.valⁱ) := by
  obtain ⟨δ, hδ⟩ := exists_diagonal_graph
  have hP : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 kleeneHalting.val := kleeneHalting.sigma_prop
  generalize kleeneHalting.val = P at hδ hP ⊢
  obtain ⟨-, d, hd, h⟩ := Holds.of_models (φ := ⊤) (ψ := ∃¹ (δ.val ⇜ ![#1, #0])) (x := x)
    (bv := ![e]) hK (by simp) (fun M _ _ v _ ↦ by simpa using (hδ M (v 0)).1)
      ⟨by simpa using he, Forces.verum⟩
  replace h : x ⊩[![e, d]|Empty.elim] δ.valⁱ := (Forces.toIntuitionistic_subst_of_val_eq
    (by simp [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])).mp h
  use d, hd
  intro y hy b hb
  have hm : ∀ i, ![e, d, b] i ∈ K.Domain y := hb.1
  have h₁ : y ⊩[![e, d, b]|Empty.elim] (δ.val ⇜ ![#0, #1])ⁱ :=
    (Forces.toIntuitionistic_subst_of_val_eq (by simp [Fin.forall_fin_succ])
      (by simp [Fin.forall_fin_succ])).mpr
        (h.monotone (Fin.forall_fin_two.mpr ⟨he, hd⟩) (fun i ↦ i.elim) hy)
  have h₂ {χ : ArithmeticSemisentence 1} (i : Fin 3) :
      y ⊩[![e, d, b]|Empty.elim] (χ ⇜ ![#i])ⁱ ↔ y ⊩[![![e, d, b] i]|Empty.elim] χⁱ :=
    Forces.toIntuitionistic_subst_of_val_eq (by simp) (by simp)
  constructor
  · intro h₀
    apply (h₂ 1).mp
    apply (Holds.of_models
      (φ := δ.val ⇜ ![#0, #1] ⋏ kleeneApp.val ⋏ (“z. z = 0” : ArithmeticSemisentence 1) ⇜ ![#2])
      hK (by simpa using hP) _ ⟨hm, by
        simp only [Semiformula.toIntuitionistic_and]
        exact ⟨h₁, hb.2, (h₂ 2).mpr h₀.2⟩⟩).2
    intro M _ _ v
    have h := (hδ M (v 0)).2 (v 1)
    obtain ⟨a, d, b, rfl⟩ : ∃ a d b, v = ![a, d, b] :=
      ⟨v 0, v 1, v 2, funext <| by simp [Fin.forall_fin_succ]⟩
    simp at h ⊢
    grind
  · intro h₀ h'
    apply (Holds.of_models (ψ := ⊥) (φ := δ.val ⇜ ![#0, #1] ⋏ kleeneApp.val ⋏
      (“z. ¬z = 0” : ArithmeticSemisentence 1) ⇜ ![#2] ⋏ P ⇜ ![#1])
      hK (by simp) _ ⟨hm, by
        simp only [Semiformula.toIntuitionistic_and]
        exact ⟨h₁, hb.2, (h₂ 2).mpr h₀.2, (h₂ 1).mpr h'⟩⟩).2
    intro M _ _ v
    have h := (hδ M (v 0)).2 (v 1)
    obtain ⟨a, d, b, rfl⟩ : ∃ a d b, v = ![a, d, b] :=
      ⟨v 0, v 1, v 2, funext <| by simp [Fin.forall_fin_succ]⟩
    simp at h ⊢
    grind

end Kripke.Structure

namespace Arithmetic.HeytingArithmetic

/-- `𝗛𝗔` proves that every instance of Church's thesis is realized.

- [TvD88] -/
theorem exists_provable_kleeneRealizer_churchThesis (φ : Semiformulaᵢ ℒₒᵣ ℕ 2) :
    ∃ n : ℕ, 𝗛𝗔 ⊢ (churchThesis φ).univCl.kleeneRealizer/[↑n] :=
  exists_provable_realizer_of_isRealizedSequent (isRealizedSequent_churchThesis φ).univCl

/-- `𝗛𝗔` together with Church's thesis is consistent.

- [TvD88] -/
theorem unprovable_falsum_of_churchThesis : 𝗛𝗔 ∪ 𝗖𝗧₀ ⊬ ⊥ := by
  apply unprovable_falsum_of_realized
  rintro _ ⟨φ, rfl⟩
  exact exists_provable_kleeneRealizer_churchThesis φ

private lemma provable_not_all_of_exists_diagonal {P : Semisentenceᵢ ℒₒᵣ 1}
    (hP : ∀ {K : Kripke.Structure.{0, 0} ℒₒᵣ} {x : K.World} {e}, K ⊧* 𝗛𝗔 → e ∈ K.Domain x →
      ∃ d ∈ K.Domain x, ∀ y, x ≼ y → ∀ b, K.Applies y e d b →
        (K.IsZero y b → y ⊩[![d]|Empty.elim] P) ∧ (K.IsPositive y b → y ⊮[![d]|Empty.elim] P)) :
    𝗛𝗔 ∪ 𝗖𝗧₀ ⊢ ᵢ“¬∀ x, ¬!P x ∨ ¬¬!P x” := by
  apply Theoryᵢ.complete.{0}
  intro K hK x y _ h
  have hHA : K ⊧* 𝗛𝗔 := hK.of_subset Set.subset_union_left
  let ψ : Semisentenceᵢ ℒₒᵣ 2 :=
    ((“z. z = 0” : ArithmeticSemisentence 1)ⁱ ⇜ ![#1] ⋏ ∼(P ⇜ ![#0])) ⋎
      ((“z. ¬z = 0” : ArithmeticSemisentence 1)ⁱ ⇜ ![#1] ⋏ ∼∼(P ⇜ ![#0]))
  have hψ {w : K.World} {a b} (hb : b ∈ K.Domain w) {fv : ℕ → K.Carrier} :
      w ⊩[![a, b]|fv] (Rewriting.emb ψ : Semiformulaᵢ ℒₒᵣ ℕ 2) ↔
        K.IsZero w b ∧ w ⊩[![a]|Empty.elim] (∼P) ∨ K.IsPositive w b ∧
          w ⊩[![a]|Empty.elim] (∼∼P) := by
    have h₁ {v : K.World} {χ : Semisentenceᵢ ℒₒᵣ 1} (i : Fin 2) :
        v ⊩[![a, b]|Empty.elim] (χ ⇜ ![#i]) ↔ v ⊩[![![a, b] i]|Empty.elim] χ :=
      Forces.subst (by simp) (by simp)
    have h₂ : ∀ i, ![b] i ∈ K.Domain w := by simpa using hb
    rw [Forces.emb]
    simp only [ψ, Forces.or, Forces.and, Forces.not, h₁, IsZero, IsPositive, Holds,
      and_iff_right h₂]
    exact Iff.rfl
  obtain ⟨c, hc⟩ := K.domain_nonempty y
  have h₁ : y ⊩[![]|fun _ ↦ c] churchThesis (Rewriting.emb ψ) :=
    Forces.of_univCl (hK.models_set (.inr ⟨_, rfl⟩)) y fun _ ↦ hc
  obtain ⟨e, he, h₁⟩ := forces_churchThesis_iff.mp h₁ y (K.rel_refl y) <| by
    intro w hw a ha
    have h₂ {v : K.World} : v ⊩[![a]|Empty.elim] (P ⇜ ![#0]) ↔ v ⊩[![a]|Empty.elim] P :=
      Forces.subst (by simp) (by simp)
    rcases h w hw a ha with h | h
    · obtain ⟨-, b, -, -, hb⟩ := exists_computes_inl hHA ha
      exact ⟨b, hb.1 0, (hψ (hb.1 0)).mpr (.inl ⟨hb, fun v hv h' ↦ h v hv (h₂.mpr h')⟩)⟩
    · obtain ⟨-, b, -, -, hb⟩ := exists_computes_inr hHA ha
      exact ⟨b, hb.1 0, (hψ (hb.1 0)).mpr (.inr ⟨hb, fun v hv h' ↦
        h v hv fun u hu h'' ↦ h' u hu (h₂.mp h'')⟩)⟩
  obtain ⟨d, hd', hd⟩ := hP hHA he
  obtain ⟨b, hb, h₁⟩ := h₁ y (K.rel_refl y) d hd'
  rcases (hψ hb.mem_right).mp h₁ with ⟨h₀, h₂⟩ | ⟨h₀, h₂⟩
  · exact h₂ y (K.rel_refl y) ((hd y (K.rel_refl y) b hb).1 h₀)
  · apply h₂ y (K.rel_refl y)
    intro w hw
    exact (hd w hw b (Holds.mono hb hw)).2 (Holds.mono h₀ hw)

/-- `𝗛𝗔` together with Church's thesis refutes the excluded middle for the formulas `∼K(x)`, where
`K` is `kleeneHalting`.

- [TvD88] -/
theorem provable_not_all_wlem_kleeneHalting :
    𝗛𝗔 ∪ 𝗖𝗧₀ ⊢ ᵢ“¬∀ x, ¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x” :=
  provable_not_all_of_exists_diagonal exists_diagonal

private lemma provable_all_not_not_or (P : Semisentenceᵢ ℒₒᵣ 1) :
    𝗛𝗔 ⊢ ᵢ“∀ x, ¬¬(¬!P x ∨ ¬¬!P x)” := by
  apply Theoryᵢ.complete.{0}
  intro K _ x y _ a ha z hz h
  have hP : z ⊩[![a]|Empty.elim] (∼(P ⇜ ![#0])) := by
    intro w hw hP
    apply h w hw
    right
    intro v hv h'
    exact h' v (K.rel_refl v)
      (hP.monotone (by simpa using K.domain_monotone (K.rel_trans hz hw) ha) (fun i ↦ i.elim) hv)
  exact h z (K.rel_refl z) (.inl hP)

instance : 𝗛𝗔 ⪯ 𝗛𝗔 ∪ 𝗖𝗧₀ := Entailment.WeakerThan.ofSubset Set.subset_union_left

/-- `𝗛𝗔` together with Church's thesis does not prove the excluded middle for the formulas `∼K(x)`,
where `K` is the `𝚺ᴬ₁` formula `kleeneHalting`. -/
theorem unprovable_all_wlem_kleeneHalting_of_churchThesis :
    𝗛𝗔 ∪ 𝗖𝗧₀ ⊬ ᵢ“∀ x, ¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x” := by
  by_contra h
  exact unprovable_falsum_of_churchThesis <| provable_not_all_wlem_kleeneHalting ⨀ h

/-- `𝗛𝗔` does not prove the excluded middle for the formulas `∼K(x)`, where `K` is `kleeneHalting`.

- [TvD88] -/
theorem unprovable_all_wlem_kleeneHalting :
    𝗛𝗔 ⊬ ᵢ“∀ x, ¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x” := by
  by_contra h
  exact unprovable_all_wlem_kleeneHalting_of_churchThesis <| Entailment.WeakerThan.pbl h

/-- `𝗛𝗔` together with Church's thesis does not prove the double negation shift for
`∼K(x) ⋎ ∼∼K(x)`, where `K` is the `𝚺ᴬ₁` formula `kleeneHalting`. -/
theorem unprovable_doubleNegationShift_kleeneHalting_of_churchThesis :
    𝗛𝗔 ∪ 𝗖𝗧₀ ⊬ ᵢ“(∀ x, ¬¬(¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x)) →
      ¬¬∀ x, ¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x” := by
  by_contra h
  exact unprovable_falsum_of_churchThesis <|
    (h ⨀ Entailment.WeakerThan.pbl (provable_all_not_not_or _)) ⨀
      provable_not_all_wlem_kleeneHalting

/-- `𝗛𝗔` does not prove the double negation shift for `∼K(x) ⋎ ∼∼K(x)`, where `K` is
`kleeneHalting`.

- [TvD88] -/
theorem unprovable_doubleNegationShift_kleeneHalting :
    𝗛𝗔 ⊬ ᵢ“(∀ x, ¬¬(¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x)) →
      ¬¬∀ x, ¬!kleeneHalting.valⁱ x ∨ ¬¬!kleeneHalting.valⁱ x” := by
  by_contra h
  exact unprovable_doubleNegationShift_kleeneHalting_of_churchThesis <|
    Entailment.WeakerThan.pbl h

end Arithmetic.HeytingArithmetic

end FFL.FirstOrder
