module

public import AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import AlphaCentauri.FirstOrder.Arithmetic.Basic.Model
public import Mathlib.Order.Ideal

/-! # Initial segment embeddings

The embedding theorem for countable nonstandard models of `𝗣𝗔`, Friedman's self-embedding theorem,
and the conditions for one model to be isomorphic to initial segments of another.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bootstrapping
open FFL.FirstOrder.Bounding (HierarchySymbol)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M N : Type*} [ORingStructure M] [ORingStructure N] {n l : ℕ} {b : N}

/-! ## Tuples with the same `𝚷ᴬ_[n]` properties -/

/-- Every `𝚷ᴬ_[n]` formula with a witness in `M` for the parameters `u` has a witness in `N` below
`b` for the parameters `v`.
- [Kay91, Theorem 12.3] -/
def PiWitnessBelow (n : ℕ) (b : N) (u : Fin l → M) (v : Fin l → N) : Prop :=
  ∀ θ : 𝚷ᴬ_[n].Semisentence (l + 1),
    (∃ x : M, M ⊧/(x :> u) θ.val) → ∃ x < b, N ⊧/(x :> v) θ.val

/-- `φ` with a dummy variable inserted after the first two. -/
private def insertThird (φ : ArithmeticSemisentence (l + 2)) : ArithmeticSemisentence (l + 3) :=
  φ ⇜ (#0 :> #1 :> fun i ↦ #i.succ.succ.succ)

@[simp]
private lemma hierarchy_insertThird_iff {Γ : Polarity} {φ : ArithmeticSemisentence (l + 2)} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ n (insertThird φ) ↔ ℬ[<, ℒₒᵣ].Hierarchy Γ n φ := by
  simp [insertThird]

@[simp]
private lemma eval_insertThird (φ : ArithmeticSemisentence (l + 2)) (z x y : M) (u : Fin l → M) :
    M ⊧/(z :> x :> y :> u) (insertThird φ) ↔ M ⊧/(z :> x :> u) φ := by
  have h : Semiterm.val (z :> x :> y :> u) Empty.elim ∘ (#0 :> #1 :> fun i ↦ #i.succ.succ.succ :
      Fin (l + 2) → ClosedSemiterm ℒₒᵣ (l + 3)) = z :> x :> u := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases <;> simp
  rw [insertThird, Semiformula.eval_substs, h]

private lemma prenexFormulaSatisfied_adjoin_iff [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {Γ : Polarity}
    (ψ : ℬ[<, ℒₒᵣ].Prenex Γ n Empty (l + 2)) (z x : M) (u : Fin l → M) :
    PrenexFormulaSatisfied Γ n (z ∷ x ∷ matrixToVec u) ⌜ψ.val⌝ ↔ M ⊧/(z :> x :> u) ψ.val := by
  simpa using PrenexFormulaSatisfied.quote_iff ψ (z :> x :> u)

namespace PiWitnessBelow

variable {u : Fin l → M} {v : Fin l → N} (h : PiWitnessBelow n b u v)
include h

lemma comp {k : ℕ} (f : Fin k → Fin l) : PiWitnessBelow n b (u ∘ f) (v ∘ f) := by
  intro θ
  simpa [Semiformula.eval_rew_q, Function.comp_def] using h (θ.rew (Rew.subst fun i ↦ #(f i)).q)

lemma models (θ : 𝚷ᴬ_[n].Semisentence l) (hu : M ⊧/u θ.val) : N ⊧/v θ.val := by
  obtain ⟨x, -, hx⟩ := h (θ.rew Rew.bShift) <| by
    use 0
    simpa using hu
  simpa using hx

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard M] [IsNonstandard N]
  (hSSy : standardSystem M = standardSystem N)
include hSSy

/-- [Kay91, Theorem 12.3] -/
lemma exists_forth (x : M) : ∃ y : N, PiWitnessBelow n b (x :> u) (y :> v) := by
  have hA := hSSy ▸ setOf_prenexHierarchy_mem_standardSystem 𝚷 n (l + 2) (m := n + 1)
    (P := fun e ↦ ∃ z, PrenexFormulaSatisfied 𝚷 n (z ∷ x ∷ matrixToVec u) e) (by definability)
  obtain ⟨y, hy⟩ := exists_forall_of_setOf_mem_standardSystem (m := n + 1) hA
    (R := fun y e ↦ ∃ z < b, PrenexFormulaSatisfied 𝚷 n (z ∷ y ∷ matrixToVec v) e)
    (by definability) <| by
      intro s hs
      choose! z hz using hs
      let θ : 𝚷ᴬ_[n].Semisentence (l + 1) :=
        .mkPi ((⩕ φ ∈ s, (insertThird φ.val).bexsLTSucc #1).bexsLTSucc #0)
      obtain ⟨w, hw, hθ⟩ : ∃ w < b, ∃ y ≤ w, ∀ φ ∈ s, ∃ z ≤ w, N ⊧/(z :> y :> v) φ.val := by
        simpa [θ, Semiformula.eval_bexsLTSucc, lt_succ_iff_le] using h θ <| by
            use x + ∑ φ ∈ s, z φ
            suffices ∃ y ≤ x + ∑ φ ∈ s, z φ, ∀ φ ∈ s, ∃ w ≤ x + ∑ φ ∈ s, z φ,
                M ⊧/(w :> y :> u) φ.val by
              simpa [θ, Semiformula.eval_bexsLTSucc, lt_succ_iff_le] using this
            use x
            and_intros
            · exact le_self_add
            · intro φ hφ
              use z φ
              and_intros
              · exact le_add_left (Finset.single_le_sum (by simp) hφ)
              · exact (prenexFormulaSatisfied_adjoin_iff φ _ _ _).mp (hz φ hφ)
      obtain ⟨y, -, hy⟩ := hθ
      use y
      intro φ hφ
      obtain ⟨z, hz, hφz⟩ := hy φ hφ
      use z
      and_intros
      · exact hz.trans_lt hw
      · exact (prenexFormulaSatisfied_adjoin_iff φ _ _ _).mpr hφz
  use y
  rintro θ ⟨w, hw⟩
  obtain ⟨ψ, hθψ⟩ := exists_prenex_of_hierarchy 𝗣𝗔 θ.pi_prop
  obtain ⟨z, hz, h₁⟩ := hy ψ <| by
    use w
    exact (prenexFormulaSatisfied_adjoin_iff ψ _ _ _).mpr <|
      (models_iff_of_provable_allClosure hθψ _).mp hw
  use z
  and_intros
  · exact hz
  · exact (models_iff_of_provable_allClosure hθψ _).mpr <|
      (prenexFormulaSatisfied_adjoin_iff ψ _ _ _).mp h₁

/-- [Kay91, Theorem 12.3] -/
lemma exists_back {y : N} {i : Fin l} (hy : y ≤ v i) :
    ∃ x : M, PiWitnessBelow n b (x :> u) (y :> v) := by
  have hB := hSSy.symm ▸ setOf_prenexHierarchy_mem_standardSystem 𝚺 n (l + 2) (m := n + 1)
    (P := fun e ↦ ∀ z < b, PrenexFormulaSatisfied 𝚺 n (z ∷ y ∷ matrixToVec v) e) (by definability)
  have hR : 𝚺ᴬ_[n + 4].DefinableRel fun x e : M ↦
      ∀ z, PrenexFormulaSatisfied 𝚺 n (z ∷ x ∷ matrixToVec u) e := by
    have : 𝚷ᴬ_[n + 3].DefinableRel (PrenexFormulaSatisfied 𝚺 n : M → M → Prop) :=
      (PrenexFormulaSatisfied.definable 𝚺 n).of_lt (by simp)
    apply HierarchySymbol.Definable.of_lt (C := 𝚷ᴬ_[n + 3]) _ (by simp)
    definability
  obtain ⟨x, hx⟩ := exists_forall_of_setOf_mem_standardSystem hB hR <| by
    intro s hs
    obtain ⟨x, -, hx⟩ : ∃ x ≤ u i, ∀ z, ∀ φ ∈ s, M ⊧/(z :> x :> u) φ.val := by
      by_contra! hc
      let χ : 𝚷ᴬ_[n].Semisentence (l + 2) := .mkPi (⩖ φ ∈ s, ∼φ.val)
      let θ : 𝚷ᴬ_[n].Semisentence (l + 1) :=
        .mkPi (((insertThird χ.val).bexsLT #1).ballLTSucc #i.succ)
      have hχR : 𝚺ᴬ_[n + 1].DefinableRel fun x z : M ↦ M ⊧/(z :> x :> u) χ.val := by
        apply (Bounding.definableRel_of_hierarchy
          ((χ.pi_prop.accum 𝚺).rew (Rew.bind (#1 :> #0 :> fun i ↦ &i) Empty.elim)) u).of_iff
        intro p
        have h₁ : Semiterm.val ![p 0, p 1] u ∘ (Rew.bind (#1 :> #0 :> fun i ↦ &i) Empty.elim :
            Rew ℒₒᵣ Empty (l + 2) (Fin l) 2) ∘ Semiterm.bvar = p 1 :> p 0 :> u := by
          funext j
          cases j using Fin.cases with
          | zero => simp
          | succ j => cases j using Fin.cases <;> simp
        simp only [Semiformula.eval_rew, h₁]
        rw [Subsingleton.elim (_ ∘ _ ∘ Semiterm.fvar) Empty.elim]
      obtain ⟨t, ht⟩ := IBroadSigma.collection hχR (u i + 1) <| by
        simpa [χ, lt_succ_iff_le] using hc
      obtain ⟨t, htb, ht⟩ : ∃ t < b, ∀ x ≤ v i, ∃ z < t, N ⊧/(z :> x :> v) χ.val := by
        simpa [θ, Semiformula.eval_ballLTSucc, lt_succ_iff_le] using h θ <| by
          use t
          simpa [θ, Semiformula.eval_ballLTSucc, lt_succ_iff_le] using ht
      obtain ⟨z, hz, hχz⟩ := ht y hy
      obtain ⟨φ, hφ, hφz⟩ : ∃ φ ∈ s, ¬N ⊧/(z :> y :> v) φ.val := by simpa [χ] using hχz
      exact hφz <| (prenexFormulaSatisfied_adjoin_iff φ z y v).mp <| hs φ hφ z (hz.trans htb)
    use x
    intro φ hφ z
    exact (prenexFormulaSatisfied_adjoin_iff φ _ _ _).mpr (hx z φ hφ)
  use x
  rintro θ ⟨w, hw⟩
  by_contra! hc
  obtain ⟨ψ, hθψ⟩ := exists_prenex_of_hierarchy (Γ := 𝚺) 𝗣𝗔 θ.pi_prop.neg
  have h₁ : M ⊧/(w :> x :> u) (∼θ.val) := by
    apply (models_iff_of_provable_allClosure hθψ _).mpr
    apply (prenexFormulaSatisfied_adjoin_iff ψ _ _ _).mp
    apply hx ψ
    intro z hz
    apply (prenexFormulaSatisfied_adjoin_iff ψ _ _ _).mpr
    apply (models_iff_of_provable_allClosure hθψ _).mp
    simpa using hc z hz
  simp [hw] at h₁

end PiWitnessBelow

variable (n) in
/-- In a nonstandard model of `𝗣𝗔` a single element bounds witnesses for all the `𝚷ᴬ_[n]` formulas
satisfiable with given parameters. -/
lemma exists_piWitnessBelow [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard N] (v : Fin l → N) :
    ∃ b, PiWitnessBelow n b v v := by
  have hv (z : N) (ψ : ℬ[<, ℒₒᵣ].Prenex 𝚷 n Empty (l + 1)) :
      PrenexFormulaSatisfied 𝚷 n (z ∷ matrixToVec v) ⌜ψ.val⌝ ↔ N ⊧/(z :> v) ψ.val := by
    simpa using PrenexFormulaSatisfied.quote_iff ψ (z :> v)
  obtain ⟨b, hb⟩ := exists_forall_of_setOf_mem_standardSystem (m := n + 1)
    (setOf_prenexHierarchy_mem_standardSystem 𝚷 n (l + 1) (m := n + 1)
      (P := fun e : N ↦ ∃ z, PrenexFormulaSatisfied 𝚷 n (z ∷ matrixToVec v) e) (by definability))
    (R := fun b e ↦ ∃ z < b, PrenexFormulaSatisfied 𝚷 n (z ∷ matrixToVec v) e)
    (by definability) <| by
      intro s hs
      choose! z hz using hs
      use ∑ φ ∈ s, z φ + 1
      intro φ hφ
      exact ⟨z φ, lt_succ_iff_le.mpr (Finset.single_le_sum (by simp) hφ), hz φ hφ⟩
  use b
  rintro θ ⟨x, hx⟩
  obtain ⟨ψ, hθψ⟩ := exists_prenex_of_hierarchy 𝗣𝗔 θ.pi_prop
  simp only [models_iff_of_provable_allClosure hθψ, ← hv] at hx ⊢
  exact hb ψ ⟨x, hx⟩

/-! ## The embedding -/

variable (M n b) in
/-- A tuple of `M` and a tuple of `N` such that every `𝚷ᴬ_[n]` formula with a witness in `M` for the
former has a witness in `N` below `b` for the latter. -/
structure PartialInitialEmbedding where
  length : ℕ
  source : Fin length → M
  target : Fin length → N
  piWitnessBelow : PiWitnessBelow n b source target

namespace PartialInitialEmbedding

variable (p : PartialInitialEmbedding M n b)

/-- The graph of a partial embedding. -/
def graph : Set (M × N) := Set.range fun i ↦ (p.source i, p.target i)

instance : Preorder (PartialInitialEmbedding M n b) := Preorder.lift graph

lemma piWitnessBelow_of_mem_graph {u : Fin l → M} {v : Fin l → N}
    (h : ∀ i, (u i, v i) ∈ p.graph) : PiWitnessBelow n b u v := by
  choose f hf using h
  obtain ⟨rfl, rfl⟩ : p.source ∘ f = u ∧ p.target ∘ f = v := by
    and_intros <;> funext i
    · exact congrArg Prod.fst (hf i)
    · exact congrArg Prod.snd (hf i)
  exact p.piWitnessBelow.comp f

end PartialInitialEmbedding

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M] [Countable N] [IsNonstandard M]
  [IsNonstandard N]

/-- [Kay91, Theorem 12.3] -/
private lemma exists_piWitnessBelow_comp (hSSy : standardSystem M = standardSystem N) {c : M}
    {a : N} (h : PiWitnessBelow n b ![c] ![a]) :
    ∃ f : M → N, f c = a ∧ (∀ x y, y < f x → y ∈ Set.range f) ∧
      ∀ {l : ℕ} (u : Fin l → M), PiWitnessBelow n b u (f ∘ u) := by
  have := Encodable.ofCountable (M × N)
  let 𝒟 (e : M × N) : Order.Cofinal (PartialInitialEmbedding M n b) := {
    carrier := {p | ∃ y, (e.1, y) ∈ p.graph ∧ (e.2 < y → ∃ x, (x, e.2) ∈ p.graph)}
    isCofinal := by
      intro p
      have hle {x : M} {y : N} (q : PartialInitialEmbedding M n b)
          (hxy : PiWitnessBelow n b (x :> q.source) (y :> q.target)) :
          ∃ r, q ≤ r ∧ (x, y) ∈ r.graph := by
        use ⟨_, _, _, hxy⟩
        and_intros
        · rintro _ ⟨i, rfl⟩
          use i.succ
          simp
        · use 0
          simp
      obtain ⟨y, hy⟩ := p.piWitnessBelow.exists_forth hSSy e.1
      obtain ⟨q, hpq, hq⟩ := hle p hy
      by_cases hey : e.2 < y
      · obtain ⟨i, hi⟩ := hq
        have hi' : q.target i = y := congrArg Prod.snd hi
        obtain ⟨x, hx⟩ := q.piWitnessBelow.exists_back hSSy (hi' ▸ hey.le)
        obtain ⟨r, hqr, hr⟩ := hle q hx
        use r
        and_intros
        · use y
          and_intros
          · exact hqr ⟨i, hi⟩
          · intro _
            use x
        · exact hpq.trans hqr
      · use q
        and_intros
        · use y
          and_intros
          · exact hq
          · intro h
            exact (hey h).elim
        · exact hpq }
  let p₀ : PartialInitialEmbedding M n b := ⟨1, ![c], ![a], h⟩
  let G : Set (M × N) := ⋃ p ∈ Order.idealOfCofinals p₀ 𝒟, p.graph
  have hG {l : ℕ} {u : Fin l → M} {v : Fin l → N} (hu : ∀ i, (u i, v i) ∈ G) :
      PiWitnessBelow n b u v := by
    simp only [G, Set.mem_iUnion] at hu
    choose p hp hpu using hu
    choose k hk using hp
    obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
    exact (Order.sequenceOfCofinals p₀ 𝒟 m).piWitnessBelow_of_mem_graph fun i ↦
      (hk i).trans (Order.sequenceOfCofinals.monotone p₀ 𝒟 (hm ⟨i, rfl⟩)) (hpu i)
  have hD (x : M) (y : N) : ∃ z, (x, z) ∈ G ∧ (y < z → ∃ x', (x', y) ∈ G) := by
    obtain ⟨p, ⟨z, hz, h⟩, hp⟩ := Order.cofinal_meets_idealOfCofinals p₀ 𝒟 (x, y)
    use z
    have : p.graph ⊆ G := Set.subset_biUnion_of_mem hp
    grind
  have huniq {x : M} {y y' : N} (hy : (x, y) ∈ G) (hy' : (x, y') ∈ G) : y = y' := by
    simpa using (hG (u := ![x, x]) (v := ![y, y']) (by simp [Fin.forall_fin_two, hy, hy'])).models
      (.mkPi “x y. x = y”) (by simp)
  choose f hf using fun x ↦ (hD x 0).imp fun _ ↦ And.left
  use f
  and_intros
  · apply huniq (hf c)
    apply Set.mem_biUnion (Order.mem_idealOfCofinals p₀ 𝒟)
    use 0
    simp [p₀]
  · intro x y hy
    obtain ⟨z, hz, h⟩ := hD x y
    obtain ⟨x', hx'⟩ := h (huniq (hf x) hz ▸ hy)
    use x'
    exact huniq (hf x') hx'
  · intro l u
    exact hG fun i ↦ hf (u i)

/-- Let `M` and `N` be countable nonstandard models of `𝗣𝗔` with the same standard system. If every
`𝚷ᴬ_[n]` formula satisfiable in `M` with the parameter `c` is satisfiable in `N`, with the parameter
`a`, below `b`, then `M` embeds onto a `𝚺ᴬ_[n]`-elementary initial segment of `N` which does not
contain `b`, with `c` sent to `a`.
- [Kay91, Theorem 12.3] -/
theorem exists_initialSegmentEmbedding (n : ℕ) (a b : N) (c : M)
    (hSSy : standardSystem M = standardSystem N) (h : ∀ θ : 𝚷ᴬ_[n].Semisentence 2,
      (∃ x : M, M ⊧/![x, c] θ.val) → ∃ x < b, N ⊧/![x, a] θ.val) :
    ∃ ι : M ↪ₛ[ℒₒᵣ] N, (∀ x y, y < ι x → y ∈ Set.range ι) ∧
      IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι ∧ ι c = a ∧ b ∉ Set.range ι := by
  obtain ⟨f, hfc, hfi, hf⟩ := exists_piWitnessBelow_comp hSSy h
  have hΓ {l : ℕ} (θ : 𝚺ᴬ_[n].Semisentence l) (u : Fin l → M) :
      N ⊧/(f ∘ u) θ.val ↔ M ⊧/u θ.val := by
    constructor
    · contrapose
      intro hu
      simpa using (hf u).models θ.negSigma (by simpa using hu)
    · intro hu
      cases n with
      | zero =>
        exact (hf u).models (θ.ofZero _) (by simpa using hu)
      | succ n =>
        obtain ⟨ψ, hθψ⟩ := exists_prenex_of_hierarchy 𝗣𝗔 θ.sigma_prop
        obtain ⟨x, -, hx⟩ := hf u (.mkPi ψ.sigmaInv.val (ψ.sigmaInv.val_hierarchy.accum 𝚷)) <|
          (ψ.models_sigmaInv u).mp <| (models_iff_of_provable_allClosure hθψ u).mp hu
        apply (models_iff_of_provable_allClosure hθψ _).mpr
        apply (ψ.models_sigmaInv _).mpr
        use x
        exact hx
  have heq (x y : M) : f x = f y ↔ x = y := by
    simpa using hΓ (.mkSigma “x y. x = y”) ![x, y]
  have hlt (x y : M) : f x < f y ↔ x < y := by
    simpa using hΓ (.mkSigma “x y. x < y”) ![x, y]
  let ι : M ↪ₛ[ℒₒᵣ] N := {
    toFun := f
    func' g w := by
      cases g with
      | zero =>
        change f 0 = 0
        simpa using (hΓ (.mkSigma “x. x = 0”) ![0]).mpr (by simp)
      | one =>
        change f 1 = 1
        simpa using (hΓ (.mkSigma “x. x = 1”) ![1]).mpr (by simp)
      | add =>
        change f (w 0 + w 1) = f (w 0) + f (w 1)
        simpa using (hΓ (.mkSigma “z x y. z = x + y”) ![w 0 + w 1, w 0, w 1]).mpr (by simp)
      | mul =>
        change f (w 0 * w 1) = f (w 0) * f (w 1)
        simpa using (hΓ (.mkSigma “z x y. z = x * y”) ![w 0 * w 1, w 0, w 1]).mpr (by simp)
    rel' r w := by
      cases r
      · exact (heq _ _).mpr
      · exact (hlt _ _).mpr
    toFun_inj x y := (heq x y).mp
    rel_inv' r w := by
      cases r
      · exact (heq _ _).mp
      · exact (hlt _ _).mp }
  use ι
  and_intros
  · exact hfi
  · apply IsElementary.of_rew
    intro k m φ hφ ω u
    exact hΓ (.mkSigma (ω ▹ φ) (hφ.rew ω)) u
  · exact hfc
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy, h₁⟩ := hf ![x] (.mkPi “y x. y = x”) ⟨x, by simp⟩
    obtain rfl : y = f x := by simpa using h₁
    exact lt_irrefl _ hy

/-- Let `M` and `N` be countable nonstandard models of `𝗣𝗔` with the same standard system. If every
`𝚷ᴬ_[n]` formula satisfiable in `M` with the parameter `c` is satisfiable in `N` with the parameter
`a`, then `M` embeds onto a proper `𝚺ᴬ_[n]`-elementary initial segment of `N`, with `c` sent to
`a`. -/
lemma exists_properInitialSegmentEmbedding (n : ℕ) (a : N) (c : M)
    (hSSy : standardSystem M = standardSystem N) (h : ∀ θ : 𝚷ᴬ_[n].Semisentence 2,
      (∃ x : M, M ⊧/![x, c] θ.val) → ∃ x : N, N ⊧/![x, a] θ.val) :
    ∃ ι : M ↪ₛ[ℒₒᵣ] N, (∀ x y, y < ι x → y ∈ Set.range ι) ∧ ¬Function.Surjective ι ∧
      IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι ∧ ι c = a := by
  obtain ⟨b, hb⟩ := exists_piWitnessBelow n ![a]
  obtain ⟨ι, hι, hel, hc, hιb⟩ := exists_initialSegmentEmbedding n a b c hSSy fun θ hθ ↦
    hb θ (h θ hθ)
  exact ⟨ι, hι, fun hs ↦ hιb (hs b), hel, hc⟩

/-- Friedman's theorem: every countable nonstandard model of `𝗣𝗔` embeds onto a proper
`𝚺ᴬ_[n]`-elementary initial segment of itself containing a given element.
- [Kay91, Theorem 12.4] -/
theorem exists_selfEmbedding_onto_properInitialSegment (n : ℕ) (a : M) :
    ∃ ι : M ↪ₛ[ℒₒᵣ] M, (∀ x y, y < ι x → y ∈ Set.range ι) ∧ ¬Function.Surjective ι ∧
      IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι ∧ a ∈ Set.range ι := by
  obtain ⟨ι, hι, hs, hel, ha⟩ := exists_properInitialSegmentEmbedding n a a rfl fun _ ↦ id
  exact ⟨ι, hι, hs, hel, a, ha⟩

/-- Friedman's theorem for cuts: every countable nonstandard model of `𝗣𝗔` is isomorphic to a proper
closed cut of itself which contains a given element and is a `𝚺ᴬ_[n]`-elementary substructure.
- [Kay91, Theorem 12.4] -/
theorem exists_proper_closedCut_iso (n : ℕ) (a : M) : ∃ I : ClosedCut M, I.Proper ∧ a ∈ I.carrier ∧
    IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) I.endExtension.emb ∧
    Nonempty (M ≃ₛ[ℒₒᵣ] I.carrier) := by
  obtain ⟨ι, hι, hsurj, hel, ha⟩ := exists_selfEmbedding_onto_properInitialSegment n a
  use .ofEmbedding ι hι
  and_intros
  · constructor
    · exact (ClosedCut.ofEmbedding ι hι).zero_mem
    · simpa [Function.Surjective] using hsurj
  · exact ha
  · exact hel.of_comp_iso (ClosedCut.isoOfEmbedding ι hι) <|
      ClosedCut.endExtension_isoOfEmbedding ι hι
  · exact ⟨ClosedCut.isoOfEmbedding ι hι⟩

/-! ## Isomorphism with initial segments of another model -/

/-- A countable nonstandard model `M` of `𝗣𝗔` is isomorphic to a `𝚺ᴬ_[n]`-elementary initial
segment of another, `N`, if and only if they have the same standard system and `N` satisfies every
`𝚺ᴬ_[n + 1]` sentence true in `M`.
- [Kay91] -/
theorem exists_initialSegmentEmbedding_iff (n : ℕ) :
    (∃ ι : M ↪ₛ[ℒₒᵣ] N, (∀ x y, y < ι x → y ∈ Set.range ι) ∧
      IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι) ↔
    standardSystem M = standardSystem N ∧
      ∀ σ : 𝚺ᴬ_[n + 1].Sentence, M↓[ℒₒᵣ] ⊧ σ.val → N↓[ℒₒᵣ] ⊧ σ.val := by
  constructor
  · rintro ⟨ι, hι, hel⟩
    use standardSystem_eq_of_initialSegmentEmbedding hι
    intro σ hσ
    simpa [models_iff, Matrix.empty_eq] using
      IsElementary.models_of_sigma_succ hel.prenexHierarchyLE σ (models_iff.mp hσ)
  · rintro ⟨hSSy, h⟩
    obtain ⟨ι, hι, -, hel, -⟩ := exists_properInitialSegmentEmbedding n (0 : N) (0 : M) hSSy <| by
      intro θ hθ
      simpa [models_iff] using h (.mkSigma “∃ x, !θ.val x 0” (by simp [θ.pi_prop.accum 𝚺])) <| by
        simpa [models_iff] using hθ
    use ι

/-- A countable nonstandard model `M` of `𝗣𝗔` is isomorphic to `𝚺ᴬ_[n]`-elementary initial segments
of another, `N`, containing any given element of `N`, if and only if they have the same standard
system and `N` satisfies every `𝚷ᴬ_[n + 2]` sentence true in `M`.
- [Kay91] -/
theorem forall_exists_initialSegmentEmbedding_iff (n : ℕ) :
    (∀ a : N, ∃ ι : M ↪ₛ[ℒₒᵣ] N, (∀ x y, y < ι x → y ∈ Set.range ι) ∧
      IsElementary (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 n) ι ∧ a ∈ Set.range ι) ↔
    standardSystem M = standardSystem N ∧
      ∀ σ : 𝚷ᴬ_[n + 2].Sentence, M↓[ℒₒᵣ] ⊧ σ.val → N↓[ℒₒᵣ] ⊧ σ.val := by
  constructor
  · intro h
    obtain ⟨ι, hι, -⟩ := h 0
    use standardSystem_eq_of_initialSegmentEmbedding hι
    intro σ hσ
    obtain ⟨ψ, hψ⟩ := exists_prenex_of_hierarchy 𝗣𝗔 σ.pi_prop
    rw [models_iff, models_iff_of_provable_allClosure hψ, ψ.models_piInv] at hσ ⊢
    intro a
    obtain ⟨ι, -, hel, c, rfl⟩ := h a
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using
      IsElementary.models_of_sigma_succ hel.prenexHierarchyLE
        (.mkSigma ψ.piInv.val ψ.piInv.val_hierarchy) (hσ c)
  · rintro ⟨hSSy, h⟩ a
    obtain ⟨c, hc⟩ : ∃ c : M, ∀ φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 1,
        N ⊧/![a] φ.val → M ⊧/![c] φ.val := by
      have hR (c : M) (φ : ℬ[<, ℒₒᵣ].Prenex 𝚷 (n + 1) Empty 1) :
          PrenexFormulaSatisfied 𝚷 (n + 1) (c ∷ (0 : M)) ⌜φ.val⌝ ↔ M ⊧/![c] φ.val := by
        simpa [-Bounding.Prenex.val_piInv] using PrenexFormulaSatisfied.quote_iff φ ![c]
      simp only [← hR]
      apply exists_forall_of_setOf_mem_standardSystem (m := n + 2)
        (hSSy ▸ mem_standardSystem_hierarchyType 𝚷 (n + 1) ![a])
        (R := fun c e ↦ PrenexFormulaSatisfied 𝚷 (n + 1) (c ∷ (0 : M)) e) (by definability)
      intro s hs
      simp only [hR]
      by_contra! hM
      have h₁ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (n + 2) (∀¹ ⩖ φ ∈ s, ∼φ.val) := by
        simpa [-Bounding.Prenex.val_piInv] using fun φ _ ↦ φ.val_hierarchy.accum 𝚺
      have h₂ : ∀ x : N, ∃ φ ∈ s, ¬N ⊧/![x] φ.val := by
        simpa [models_iff] using h (.mkPi _ h₁) (by simpa [models_iff] using hM)
      obtain ⟨φ, hφ, hφa⟩ := h₂ a
      exact hφa (hs φ hφ)
    obtain ⟨ι, hι, -, hel, hca⟩ := exists_properInitialSegmentEmbedding n a c hSSy <| by
      intro θ
      contrapose!
      intro hθ
      obtain ⟨ψ, hψ⟩ := exists_prenex_of_hierarchy (Γ := 𝚷) (s := n + 1) 𝗣𝗔
        (φ := “y. ∀ x, ¬!θ.val x y”) (by simp [θ.pi_prop.accum 𝚺])
      simpa using (models_iff_of_provable_allClosure hψ _).mpr <| hc ψ <|
        (models_iff_of_provable_allClosure hψ _).mp <| by simpa using hθ
    exact ⟨ι, hι, hel, c, hca⟩

end FFL.FirstOrder.Arithmetic
