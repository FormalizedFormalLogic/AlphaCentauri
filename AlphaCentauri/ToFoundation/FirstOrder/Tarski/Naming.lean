module

public import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Pairing
public import Foundation.FirstOrder.Syntax.Classical.Coding

/-!
# Naming the elements of a structure by numbers
-/

@[expose] public section

namespace FFL.FirstOrder.Tarski.Structure

open Encodable Arithmetic

/-- The name of the witness of the existential formula with the kernel of code `p`. -/
abbrev witnessName (p s : ℕ) : ℕ := mkPair (mkPair 0 p) s

/-- The name of the value of the function symbol of code `f` and arity `k`. -/
abbrev funcName (k f d : ℕ) : ℕ := mkPair (mkPair 1 (mkPair k f)) d

variable {L : Language} [L.Encodable] {V : Type*} [Tarski.Structure L V] {val : ℕ → V}
  {a b n s : ℕ}

variable (L) in
/--
`val` names the elements of `V` by the numbers: it maps the names of witnesses to witnesses and
the names of values to values.
-/
structure IsNaming (val : ℕ → V) : Prop where
  witness {n : ℕ} (φ : Semisentence L (n + 1)) (v : Fin n → ℕ) :
    (∃ a, V ⊧/(a :> val ∘ v) φ) → V ⊧/(val (witnessName (encode φ) (envCode v)) :> val ∘ v) φ
  func {k : ℕ} (f : L.Func k) (v : Fin k → ℕ) :
    val (funcName k (encode f) (envCode v)) = Tarski.Structure.func f (val ∘ v)

variable (L V) in
lemma exists_isNaming [Nonempty V] : ∃ val : ℕ → V, IsNaming L val := by
  classical
  have (e : ℕ) (u : ℕ → V) : ∃ b : V,
      (∀ n (φ : Semisentence L (n + 1)) (v : Fin n → ℕ), e = witnessName (encode φ) (envCode v) →
        (∃ a, V ⊧/(a :> u ∘ v) φ) → V ⊧/(b :> u ∘ v) φ) ∧
      ∀ k (f : L.Func k) (v : Fin k → ℕ), e = funcName k (encode f) (envCode v) →
        b = Tarski.Structure.func f (u ∘ v) := by
    by_cases h₁ : ∃ n, ∃ (φ : Semisentence L (n + 1)) (v : Fin n → ℕ),
        e = witnessName (encode φ) (envCode v)
    · obtain ⟨n, φ, v, rfl⟩ := h₁
      use if h : ∃ a, V ⊧/(a :> u ∘ v) φ then h.choose else Classical.arbitrary V
      and_intros
      · intro n' φ' v' h hφ
        rw [mkPair_inj, mkPair_inj, eq_self_iff_true, true_and] at h
        obtain rfl := eq_of_envCode_eq h.2
        obtain rfl := encode_injective h.1
        obtain rfl := envCode_injective h.2
        simpa [hφ] using hφ.choose_spec
      · intro k f v' h
        simp at h
    by_cases h₂ : ∃ k, ∃ (f : L.Func k) (v : Fin k → ℕ), e = funcName k (encode f) (envCode v)
    · obtain ⟨k, f, v, rfl⟩ := h₂
      use Tarski.Structure.func f (u ∘ v)
      and_intros
      · intro n φ v h
        exact absurd ⟨n, φ, v, h⟩ h₁
      · intro k' f' v' h
        rw [mkPair_inj, mkPair_inj, mkPair_inj, eq_self_iff_true, true_and] at h
        obtain ⟨⟨rfl, hf⟩, hv⟩ := h
        obtain rfl := encode_injective hf
        obtain rfl := envCode_injective hv
        rfl
    · use Classical.arbitrary V
      and_intros
      · intro n φ v h
        exact absurd ⟨n, φ, v, h⟩ h₁
      · intro k f v h
        exact absurd ⟨k, f, v, h⟩ h₂
  choose g hg₁ hg₂ using this
  let val : ℕ → V := Nat.lt_wfRel.wf.fix fun e ih ↦
    g e fun i ↦ if h : i < e then ih i h else Classical.arbitrary V
  have hval (e : ℕ) : val e = g e fun i ↦ if i < e then val i else Classical.arbitrary V :=
    Nat.lt_wfRel.wf.fix_eq _ e
  have comp {n : ℕ} (v : Fin n → ℕ) (e : ℕ) (h : envCode v < e) :
      (fun i ↦ if i < e then val i else Classical.arbitrary V) ∘ v = val ∘ v := by
    funext i
    simp [(lt_envCode i).trans h]
  use val
  constructor
  · intro n φ v h
    have := comp v (witnessName (encode φ) (envCode v)) <| right_lt_mkPair _ _
    rw [hval, ← this]
    apply hg₁ _ _ n φ v rfl
    rwa [this]
  · intro k f v
    have := comp v (funcName k (encode f) (envCode v)) <| right_lt_mkPair _ _
    rw [hval, ← this]
    exact hg₂ _ _ k f v rfl

/-- `a` is the least name of an element. -/
def IsCanonical (val : ℕ → V) (a : ℕ) : Prop := ∀ b < a, val b ≠ val a

/-- `s` codes an environment of `n` least names. -/
def IsEnv (val : ℕ → V) (n s : ℕ) : Prop :=
  ∃ v : Fin n → ℕ, (∀ i, IsCanonical val (v i)) ∧ s = envCode v

@[grind .]
lemma IsCanonical.zero : IsCanonical val 0 := by
  simp [IsCanonical]

lemma IsCanonical.eq (ha : IsCanonical val a) (hb : IsCanonical val b) (h : val a = val b) :
    a = b := by
  grind [IsCanonical]

variable (val) in
lemma exists_isCanonical (a : ℕ) : ∃ b ≤ a, IsCanonical val b ∧ val b = val a := by
  classical
  have h : ∃ b, val b = val a := ⟨a, rfl⟩
  use Nat.find h
  and_intros
  · exact Nat.find_min' h rfl
  · intro b hb H
    exact Nat.find_min h hb <| H.trans <| Nat.find_spec h
  · exact Nat.find_spec h

variable (val) in
lemma exists_isCanonical_le [Finite V] : ∃ D, ∀ a, IsCanonical val a → a ≤ D := by
  have : {a | IsCanonical val a}.Finite :=
    Set.Finite.of_finite_image (Set.toFinite (val '' _)) fun a ha b hb ↦ IsCanonical.eq ha hb
  exact this.bddAbove

lemma IsEnv.cons (ha : IsCanonical val a) (hs : IsEnv val n s) :
    IsEnv val (n + 1) (mkPair a s) := by
  obtain ⟨v, hv, rfl⟩ := hs
  use a :> v
  simpa [Fin.forall_fin_succ] using ⟨ha, hv⟩

variable (val) in
lemma exists_isEnv_le [Finite V] (N : ℕ) : ∃ B, ∀ n ≤ N, ∀ s, IsEnv val n s → s ≤ B := by
  obtain ⟨D, hD⟩ := exists_isCanonical_le val
  have (n : ℕ) : ∃ B, ∀ s, IsEnv val n s → s ≤ B := by
    induction n with
    | zero =>
      use 0
      rintro _ ⟨v, -, rfl⟩
      simp
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      use mkPair D B
      rintro _ ⟨v, hv, rfl⟩
      exact mkPair_le_mkPair (hD _ <| hv 0) <| hB _ ⟨_, fun i ↦ hv i.succ, rfl⟩
  choose B hB using this
  use (Finset.range (N + 1)).sup B
  intro n hn s hs
  exact (hB n s hs).trans <| Finset.le_sup (f := B) <| Finset.mem_range.mpr <| Nat.lt_succ_of_le hn

end FFL.FirstOrder.Tarski.Structure
