/-
Released under Apache 2.0 license by its authors.

Adapted from `PaperLib/Computability/Halting/CreativeProductive.lean` in
https://github.com/google-deepmind/formal-papers at commit
8391c739c56881e15eedc60678b787bd7d558f9f, with changes.
-/
module

public import AlphaCentauri.ToMathlib.Computability.ComputableIsomorphism
public import AlphaCentauri.ToMathlib.Computability.InjectiveChoice
public import AlphaCentauri.ToMathlib.Computability.PartrecCode
public import Foundation.Vorspiel.Computability

/-!
# Productive and creative sets

- [Pos44]
- [Myh55]
- [Rog67]
-/

@[expose] public section

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Set

variable {p : ℕ → Prop}

section Primcodable

variable {α β : Type*} [Primcodable α] [Primcodable β] {P C : Set α} {Q : Set β}

variable (P) in
/-- `P` is productive if a computable function finds, for every r.e. subset of `P`, an element of
`P` outside of it.

- [Rog67]
-/
def IsProductive : Prop :=
  ∃ f : Code → α, Computable f ∧ ∀ c : Code, c.domain ⊆ P → f c ∈ P \ c.domain

variable (C) in
/-- An r.e. set is creative if its complement is productive.

- [Pos44]
- [Rog67]
-/
def IsCreative : Prop := REPred (· ∈ C) ∧ Cᶜ.IsProductive

lemma IsProductive.of_manyOneReducible (hP : P.IsProductive) (h : (· ∈ P) ≤₀ (· ∈ Q)) :
    Q.IsProductive := by
  obtain ⟨r, hrc, hr⟩ := h
  obtain ⟨f, hfc, hf⟩ := hP
  obtain ⟨s, hsc, hs⟩ := exists_computable_domain_eq (R := fun (c : Code) (a : α) ↦ r a ∈ c.domain)
    (eval_part.comp .fst (Computable.encode.comp <| hrc.comp .snd)).dom_re
  refine ⟨fun c ↦ r (f (s c)), hrc.comp (hfc.comp hsc), ?_⟩
  intro c hc
  obtain ⟨h₂, h₃⟩ := hf (s c) <| by
    rw [hs]
    exact fun a ha ↦ (hr a).mpr (hc ha)
  rw [hs] at h₃
  exact ⟨(hr _).mp h₂, h₃⟩

lemma IsCreative.preimage (hC : C.IsCreative) {r : β → α} {s : α → β} (hr : Computable r)
    (hs : Computable s) (h : Function.LeftInverse r s) : (r ⁻¹' C).IsCreative := by
  refine ⟨hC.1.comp hr, hC.2.of_manyOneReducible ⟨s, hs, ?_⟩⟩
  intro a
  simp [h a]

end Primcodable

lemma exists_isCreative : ∃ C : Set ℕ, C.IsCreative := by
  refine ⟨{n | ((ofNat Code n).eval n).Dom}, (eval_part.comp (Computable.ofNat Code) .id).dom_re,
    encode, Computable.encode, ?_⟩
  intro c hc
  have h : encode c ∉ c.domain := fun h ↦ hc h (by simpa using h)
  exact ⟨by simpa using h, h⟩

section Nat

variable {P C : Set ℕ}

section

variable (hP : P.IsProductive)

include hP

lemma IsProductive.exists_computable₂_injective :
    ∃ u : Code → ℕ → ℕ, Computable₂ u ∧
      ∀ c, c.domain ⊆ P → Function.Injective (u c) ∧ ∀ k, u c k ∈ P \ c.domain := by
  obtain ⟨f, hfc, hf⟩ := hP
  -- `s c` enumerates `f c` in addition to what `c` enumerates
  obtain ⟨s, hsc, hs⟩ := exists_computable_domain_eq
    (R := fun (c : Code) (a : ℕ) ↦ a = f c ∨ a ∈ c.domain) <| REPred.or
      (Computable.computablePred <| Primrec.eq.decide.to_comp.comp .snd (hfc.comp .fst)).to_re
      (eval_part.comp .fst (Computable.encode.comp .snd)).dom_re
  replace hs (c : Code) : (s c).domain = insert (f c) (c.domain : Set ℕ) := hs c
  have h : Computable₂ fun (c : Code) (k : ℕ) ↦ s^[k] c :=
    Computable.nat_iterate .snd .fst (hsc.comp .snd).to₂
  refine ⟨fun c k ↦ f (s^[k] c), hfc.comp h, ?_⟩
  intro c hc
  have h₁ : Monotone fun k ↦ ((s^[k] c).domain : Set ℕ) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [Function.iterate_succ_apply', hs]
    exact Set.subset_insert _ _
  have h₂ (k : ℕ) : (s^[k] c).domain ⊆ P := by
    induction k with
    | zero => exact hc
    | succ k ih =>
      rw [Function.iterate_succ_apply', hs]
      exact Set.insert_subset (hf _ ih).1 ih
  constructor
  · apply Function.Injective.of_lt_imp_ne
    intro i j hij (h : f (s^[i] c) = f (s^[j] c))
    have h₃ : f (s^[i] c) ∈ ((s^[i + 1] c).domain : Set ℕ) := by
      rw [Function.iterate_succ_apply', hs]
      exact Set.mem_insert _ _
    exact (hf _ (h₂ j)).2 (h ▸ h₁ hij h₃)
  · intro k
    exact ⟨(hf _ (h₂ k)).1, fun h ↦ (hf _ (h₂ k)).2 (h₁ (Nat.zero_le k) h)⟩

lemma IsProductive.exists_injective :
    ∃ g : Code → ℕ, Computable g ∧ g.Injective ∧ ∀ c, c.domain ⊆ P → g c ∈ P \ c.domain := by
  obtain ⟨u, huc, hu⟩ := hP.exists_computable₂_injective
  obtain ⟨w, hwc, hwi, hw⟩ := Computable₂.exists_injective_choice
    (v := fun n k ↦ u (ofNat Code n) k) (huc.comp ((Computable.ofNat Code).comp .fst) .snd)
  refine ⟨fun c ↦ w (encode c), hwc.comp Computable.encode, hwi.comp encode_injective, ?_⟩
  intro c hc
  obtain ⟨hinj, hmem⟩ := hu c hc
  obtain ⟨k, -, h⟩ := hw (encode c) (by simpa using hinj.injOn)
  simpa [h] using hmem k

end

end Nat

section Denumerable

variable {α β : Type*} [Denumerable α] [Denumerable β] {C : Set α} {D : Set β}

/-- Every r.e. predicate is one-one reducible to a creative set. -/
lemma IsCreative.oneOne_complete (hC : C.IsCreative) (hp : REPred p) : p ≤₁ (· ∈ C) := by
  obtain ⟨g, hgc, hgi, hg⟩ :=
    (hC.preimage (Computable.ofNat α) Computable.encode ofNat_encode).2.exists_injective
  obtain ⟨v, hv⟩ := rePred_mem_iff_exists_domain_eq
      (W := {z : (Code × ℕ) × ℕ | z.2 = g (curry z.1.1 (encode z.1)) ∧ p z.1.2}) |>.mp <|
    REPred.and
      (Computable.computablePred <| Primrec.eq.decide.to_comp.comp .snd <| hgc.comp <|
        primrec₂_curry.to_comp.comp (Computable.fst.comp .fst) (Computable.encode.comp .fst)).to_re
      (hp.comp <| Computable.snd.comp .fst)
  -- the recursion theorem, with `a` as a parameter
  let s (a : ℕ) : Code := curry v (encode (v, a))
  have hs (a : ℕ) : ((s a).domain : Set ℕ) = {x | x = g (s a) ∧ p a} := by
    ext x
    rw [mem_domain, eval_curry]
    exact Set.ext_iff.mp hv ((v, a), x)
  have hsc : Computable s := primrec₂_curry.to_comp.comp (.const v) <|
    Computable.encode.comp <| (Computable.const v).pair .id
  have hsi : s.Injective := fun a b h ↦ (Prod.mk.inj <| encode_injective (curry_inj h).2).2
  refine ⟨fun a ↦ ofNat α (g (s a)), (Computable.ofNat α).comp (hgc.comp hsc),
    (Denumerable.eqv α).symm.injective.comp (hgi.comp hsi), ?_⟩
  intro a
  have h₁ (h : ofNat α (g (s a)) ∈ C → ¬p a) : (s a).domain ⊆ (ofNat α ⁻¹' C)ᶜ := by
    rw [hs]
    rintro x ⟨rfl, ha⟩ hx
    exact h hx ha
  constructor
  · intro ha
    by_contra h
    apply (hg _ <| h₁ fun h' ↦ absurd h' h).2
    rw [hs]
    exact ⟨rfl, ha⟩
  · intro h
    by_contra ha
    exact (hg _ <| h₁ fun _ ↦ ha).1 h

variable (hC : C.IsCreative) (hD : D.IsCreative)

include hC hD

lemma IsCreative.oneOneReducible : (· ∈ C) ≤₁ (· ∈ D) :=
  (OneOneEquiv.of_equiv (Computable.eqv α).symm).2.trans <|
    hD.oneOne_complete <| hC.1.comp (Computable.ofNat α)

/-- Any two creative sets are computably isomorphic.

- [Myh55]
-/
theorem IsCreative.exists_computable_equiv :
    ∃ e : α ≃ β, e.Computable ∧ ∀ a, a ∈ C ↔ e a ∈ D :=
  oneOneEquiv_iff_exists_computable_equiv.mp
    ⟨hC.oneOneReducible hD, hD.oneOneReducible hC⟩

end Denumerable

section Primcodable

variable {α : Type*} [Primcodable α] {C : Set α}

lemma IsCreative.manyOne_complete (hC : C.IsCreative) (hp : REPred p) : p ≤₀ (· ∈ C) := by
  obtain ⟨f, -, hf⟩ := hC.2
  obtain ⟨c, hc⟩ := rePred_mem_iff_exists_domain_eq (W := (∅ : Set α)) |>.mp (REPred.const False)
  -- `f c` lies outside `C`, so it serves as the value off the range of `encode`
  let r (n : ℕ) : α := (decode n).getD (f c)
  have hr : Computable r := Computable.option_getD Computable.decode (.const _)
  have h : (r ⁻¹' C).IsCreative := hC.preimage hr Computable.encode fun a ↦ by simp [r]
  exact (h.oneOne_complete hp).to_many_one.trans ⟨r, hr, fun _ ↦ Iff.rfl⟩

lemma isCreative_of_manyOne_complete (hre : REPred (· ∈ C))
    (h : ∀ p : ℕ → Prop, REPred p → p ≤₀ (· ∈ C)) : C.IsCreative := by
  obtain ⟨K, hK⟩ := exists_isCreative
  obtain ⟨r, hrc, hr⟩ := h _ hK.1
  exact ⟨hre, hK.2.of_manyOneReducible ⟨r, hrc, fun n ↦ (hr n).not⟩⟩

/-- An r.e. set is creative if and only if it is many-one complete.

- [Myh55]
-/
theorem isCreative_iff_manyOne_complete :
    C.IsCreative ↔ REPred (· ∈ C) ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ (· ∈ C) :=
  ⟨fun h ↦ ⟨h.1, fun _ ↦ h.manyOne_complete⟩, fun h ↦ isCreative_of_manyOne_complete h.1 h.2⟩

end Primcodable

section Denumerable

variable {α : Type*} [Denumerable α] {C : Set α}

/-- An r.e. set is creative if and only if it is one-one complete.

- [Myh55]
-/
theorem isCreative_iff_oneOne_complete :
    C.IsCreative ↔ REPred (· ∈ C) ∧ ∀ p : ℕ → Prop, REPred p → p ≤₁ (· ∈ C) :=
  ⟨fun h ↦ ⟨h.1, fun _ hp ↦ h.oneOne_complete hp⟩,
    fun h ↦ isCreative_of_manyOne_complete h.1 fun p hp ↦ (h.2 p hp).to_many_one⟩

end Denumerable

end Set
