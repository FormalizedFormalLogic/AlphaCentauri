module

public import AlphaCentauri.FirstOrder.Kripke.Represents

/-!
# Gluing of Kripke structures under a new root

Given Kripke structures `K i` with roots `r i` and a structure `N`, the Kripke structure
`Kripke.Structure.glueOver` has a new root below the disjoint sum of the `K i`. An element of the
domain of the new root is an element of `N` together with an element of the domain of every `r i`.

- [Tro73]
-/

@[expose] public section

namespace FFL.FirstOrder.Kripke.Structure

open scoped FFL.FirstOrder.KripkeStructure

variable {L : Language} {ι : Type*} (K : ι → Kripke.Structure L) (r : ∀ i, (K i).World)
  {N : Type*} [Tarski.Structure L N]

/-- The order of the gluing: the new root `none` is below every world, and the worlds of the `K i`
are ordered as in `K i`. -/
inductive GlueRel : Option (Σ i, (K i).World) → Option (Σ i, (K i).World) → Prop
  | root (z) : GlueRel none z
  | lift {i} {x y : (K i).World} : x ≼ y → GlueRel (some ⟨i, x⟩) (some ⟨i, y⟩)

lemma GlueRel.refl : ∀ z, GlueRel K z z
  | none => .root _
  | some ⟨i, x⟩ => .lift ((K i).rel_refl x)

lemma GlueRel.trans {a b c : Option (Σ i, (K i).World)} (hab : GlueRel K a b)
    (hbc : GlueRel K b c) : GlueRel K a c := by
  cases hab with
  | root => exact .root _
  | lift h =>
    cases hbc with
    | lift h' => exact .lift ((K _).rel_trans h h')

/-- The structure of the new root of a gluing: functions are computed in `N` and at every `r i`,
and a relation holds if it holds in `N` and at every `r i`. -/
@[instance_reducible]
def glueStructure (N : Type*) [Tarski.Structure L N] :
    Tarski.Structure L (N × ∀ i, (K i).Carrier) where
  func _ f a := (Tarski.Structure.func f fun j ↦ (a j).1,
    fun i ↦ ((K i).str (r i)).func f fun j ↦ (a j).2 i)
  rel _ R a := Tarski.Structure.rel R (fun j ↦ (a j).1) ∧
    ∀ i, ((K i).str (r i)).rel R fun j ↦ (a j).2 i

/-- A domain for the new root of a gluing: a set closed under the functions whose elements consist
of an element of `N` and an element of the domain of every `r i`. -/
structure GlueDomain (N : Type*) [Tarski.Structure L N] where
  carrier : Set (N × ∀ i, (K i).Carrier)
  nonempty : carrier.Nonempty
  mem_domain {c} : c ∈ carrier → ∀ i, c.2 i ∈ (K i).Domain (r i)
  func_mem {k} (f : L.Func k) {v : Fin k → N × ∀ i, (K i).Carrier} : (∀ j, v j ∈ carrier) →
    (glueStructure K r N).func f v ∈ carrier

variable {K r}

open Classical in
/-- The gluing of the Kripke structures `K i` at their roots `r i` under a new root with the domain
`S`. An element of the domain of a world of `K i` is one whose `i`-th component is in the domain of
that world of `K i`. -/
noncomputable def glueOver (hr : ∀ i x, r i ≼ x) (S : GlueDomain K r N) :
    Kripke.Structure L where
  World := Option (Σ i, (K i).World)
  Rel' := GlueRel K
  rel_refl := GlueRel.refl K
  rel_trans := GlueRel.trans K
  Carrier := N × ∀ i, (K i).Carrier
  Domain
    | none => S.carrier
    | some ⟨i, x⟩ => {c | c.2 i ∈ (K i).Domain x}
  domain_nonempty
    | none => S.nonempty
    | some ⟨i, x⟩ =>
      have ⟨c, hc⟩ := S.nonempty
      ⟨c, (K i).domain_monotone (hr i x) (S.mem_domain hc i)⟩
  domain_monotone {a b} h := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · exact subset_rfl
      exact fun c hc ↦ (K i).domain_monotone (hr i x) (S.mem_domain hc i)
    | lift h => exact fun _ hc ↦ (K _).domain_monotone h hc
  str
    | none => glueStructure K r N
    | some ⟨i, x⟩ =>
      { func := fun _ f a ↦ (Tarski.Structure.func f fun j ↦ (a j).1,
          Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (a j).2 k) i
            (((K i).str x).func f fun j ↦ (a j).2 i))
        rel := fun _ R a ↦ ((K i).str x).rel R fun j ↦ (a j).2 i }
  func_mem z k f a ha := by
    rcases z with _ | ⟨i, x⟩
    · exact S.func_mem f ha
    · change Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (a j).2 k) i
        (((K i).str x).func f fun j ↦ (a j).2 i) i ∈ (K i).Domain x
      rw [Function.update_self]
      exact (K i).func_mem x f ha
  func_eq {a b} h k f c hc := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · rfl
      apply Prod.ext
      · rfl
      funext k
      change Function.update (fun k ↦ ((K k).str (r k)).func f fun j ↦ (c j).2 k) i
        (((K i).str x).func f fun j ↦ (c j).2 i) k = ((K k).str (r k)).func f fun j ↦ (c j).2 k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        exact (K k).func_eq (hr k x) f fun j ↦ S.mem_domain (hc j) k
      · rw [Function.update_of_ne hk]
    | lift h =>
      exact Prod.ext rfl (congrArg (Function.update _ _) ((K _).func_eq h f hc))
  rel_monotone {a b} h k R c hc := by
    cases h with
    | root =>
      rcases b with _ | ⟨i, x⟩
      · exact hc
      exact (K i).rel_monotone (hr i x) R (hc.2 i)
    | lift h => exact (K _).rel_monotone h R hc

namespace glueOver

variable {hr : ∀ i x, r i ≼ x} {S : GlueDomain K r N} {ξ : Type*} {n : ℕ} {i : ι}

lemma eq_none_or_exists_rel : ∀ z : (glueOver hr S).World, z = none ∨ ∃ i, some ⟨i, r i⟩ ≼ z
  | none => .inl rfl
  | some ⟨i, x⟩ => .inr ⟨i, .lift (hr i x)⟩

@[simp]
lemma func_some_apply (x : (K i).World) {k : ℕ} (f : L.Func k)
    (v : Fin k → (glueOver hr S).Carrier) :
    (((glueOver hr S).str (some ⟨i, x⟩)).func f v).2 i =
      ((K i).str x).func f fun j ↦ (v j).2 i := by
  classical
  change Function.update (fun m ↦ ((K m).str (r m)).func f fun j ↦ (v j).2 m) i
    (((K i).str x).func f fun j ↦ (v j).2 i) i = _
  rw [Function.update_self]

@[simp]
lemma val_apply (x : (K i).World) (bv : Fin n → (glueOver hr S).Carrier)
    (fv : ξ → (glueOver hr S).Carrier) (t : Semiterm L ξ n) :
    ((glueOver hr S).val (some ⟨i, x⟩) bv fv t).2 i =
      (K i).val x (fun j ↦ (bv j).2 i) (fun j ↦ (fv j).2 i) t := by
  classical
  induction t with
  | bvar => rfl
  | fvar => rfl
  | @func k f v ih =>
    exact (func_some_apply x f _).trans <| congrArg (((K i).str x).func f) (funext ih)

lemma exists_mem_domain_some (x : (K i).World) {c : (K i).Carrier} (hc : c ∈ (K i).Domain x) :
    ∃ d ∈ (glueOver hr S).Domain (some ⟨i, x⟩), d.2 i = c := by
  classical
  obtain ⟨d, -⟩ := S.nonempty
  have h : Function.update d.2 i c i = c := Function.update_self ..
  exact ⟨(d.1, Function.update d.2 i c), (congrArg (· ∈ (K i).Domain x) h).mpr hc, h⟩

lemma forces_some {x : (K i).World} {bv : Fin n → (glueOver hr S).Carrier}
    {fv : ξ → (glueOver hr S).Carrier} {φ : Semiformulaᵢ L ξ n} :
    (some ⟨i, x⟩ : (glueOver hr S).World) ⊩[glueOver hr S][bv|fv] φ ↔
      x ⊩[K i][fun j ↦ (bv j).2 i|fun j ↦ (fv j).2 i] φ := by
  have hcons : ∀ {m} (c : (glueOver hr S).Carrier) (b : Fin m → (glueOver hr S).Carrier),
      (fun j ↦ ((c :> b) j).2 i) = c.2 i :> fun j ↦ (b j).2 i :=
    fun c b ↦ Matrix.comp_vecCons' (fun d : (glueOver hr S).Carrier ↦ d.2 i) c b
  have hle : ∀ (x : (K i).World) (P : (glueOver hr S).World → Prop),
      (∀ z, (glueOver hr S).Rel (some ⟨i, x⟩) z → P z) ↔ ∀ y, x ≼ y → P (some ⟨i, y⟩) := by
    intro x P
    constructor
    · intro h y hy
      exact h _ (.lift hy)
    · intro h z hz
      cases hz with
      | lift hz => exact h _ hz
  induction φ using Semiformulaᵢ.rec' generalizing x with
  | hRel R t =>
    have e : (fun j ↦ ((glueOver hr S).val (some ⟨i, x⟩) bv fv (t j)).2 i) =
        fun j ↦ (K i).val x (fun j ↦ (bv j).2 i) (fun j ↦ (fv j).2 i) (t j) :=
      funext fun j ↦ val_apply x bv fv (t j)
    exact iff_of_eq <| congrArg (((K i).str x).rel R) e
  | hFalsum => exact iff_of_false Forces.falsum Forces.falsum
  | hAnd φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | hOr φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | hImp φ ψ ihφ ihψ =>
    exact (hle x _).trans <| forall₂_congr fun y _ ↦ imp_congr ihφ ihψ
  | hAll φ ih =>
    apply (hle x fun z ↦ ∀ d ∈ (glueOver hr S).Domain z, z ⊩[glueOver hr S][d :> bv|fv] φ).trans
    apply forall₂_congr
    intro y _
    constructor
    · intro h c hc
      obtain ⟨d, hd, rfl⟩ := exists_mem_domain_some (hr := hr) (S := S) y hc
      rw [← hcons]
      exact ih.mp (h d hd)
    · intro h d hd
      apply ih.mpr
      rw [hcons]
      exact h _ hd
  | hExs φ ih =>
    constructor
    · rintro ⟨d, hd, h⟩
      use d.2 i, hd
      rw [← hcons]
      exact ih.mp h
    · rintro ⟨c, hc, h⟩
      obtain ⟨d, hd, rfl⟩ := exists_mem_domain_some (hr := hr) (S := S) x hc
      use d, hd
      apply ih.mpr
      rwa [hcons]

/-- A world of `K i` forces a sentence in the gluing if and only if it forces it in `K i`. -/
@[simp, grind =]
lemma forces_some_iff {x : (K i).World} {σ : Sentenceᵢ L} :
    (some ⟨i, x⟩ : (glueOver hr S).World) ⊩[glueOver hr S] σ ↔ x ⊩[K i] σ := by
  apply forces_some.trans
  apply iff_of_eq
  congr 1
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/-- If the new root of a gluing represents `N`, an implication between coherent formulas that is
true in `N` and holds in every `K i` holds in the gluing. -/
lemma models_of_isCoherentImplication [Nonempty N] {A : Type*} {e : A → (glueOver hr S).Carrier}
    {v : A → N} (h : (glueOver hr S).Represents none e v) {σ : Sentenceᵢ L}
    (hσ : σ.IsCoherentImplication) (hN : N↓[L] ⊧ σᶜ) (hK : ∀ i, K i ⊧ σ) : glueOver hr S ⊧ σ := by
  rintro (_ | ⟨i, x⟩)
  swap
  · exact forces_some_iff.mpr <| hK i x
  have h₁ := Represents.forces_iff_eval_and_forall (K := glueOver hr S) (P := (· = none))
    (by rintro _ rfl; exact h) rfl hσ (a := ![]) (g := Empty.elim)
  rw [Matrix.empty_eq (e ∘ ![]), Empty.eq_elim (e ∘ Empty.elim)] at h₁
  apply h₁.mpr
  use by simpa [models_iff, Matrix.empty_eq, Empty.eq_elim] using hN
  rintro (_ | ⟨i, x⟩) _ hy
  · exact (hy rfl).elim
  · exact forces_some_iff.mpr <| hK i x

end glueOver

end FFL.FirstOrder.Kripke.Structure
