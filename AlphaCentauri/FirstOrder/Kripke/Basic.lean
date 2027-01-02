module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.LJ.Basic
public import Foundation.FirstOrder.Tarski.Basic
public import Foundation.Logic.Semantics

@[expose] public section
/-!
# Kripke semantics for intuitionistic first-order logic with function symbols

Kripke structures on a preorder `≼`, where `x ≼ y` says that `y` is accessible from `x`, and
forcing.
-/

namespace FFL.FirstOrder

set_option linter.checkUnivs false in
/-- A Kripke model for intuitionistic first-order logic over an arbitrary language: a preorder
`Rel'` of worlds, a domain at each world, growing along the order, and a classical structure at each
world. Function symbols agree along the order on the domain and relation symbols
are monotone. -/
structure Kripke.Structure (L : Language) where
  /-- The worlds. -/
  World : Type*
  [nonempty : Nonempty World]
  /-- The accessibility of worlds. -/
  Rel' : World → World → Prop
  rel_refl : ∀ x, Rel' x x
  rel_trans : ∀ {x y z}, Rel' x y → Rel' y z → Rel' x z
  /-- The type containing all the domains. -/
  Carrier : Type*
  /-- The domain of a world. -/
  Domain : World → Set Carrier
  domain_nonempty : ∀ x, (Domain x).Nonempty
  domain_monotone : ∀ {x y : World}, Rel' x y → Domain x ⊆ Domain y
  /-- The classical structure of a world. -/
  str : World → Tarski.Structure L Carrier
  func_mem : ∀ (x : World) {k} (f : L.Func k) {a : Fin k → Carrier}, (∀ i, a i ∈ Domain x) →
    (str x).func f a ∈ Domain x
  func_eq : ∀ {x y : World}, Rel' x y → ∀ {k} (f : L.Func k) {a : Fin k → Carrier},
    (∀ i, a i ∈ Domain x) → (str y).func f a = (str x).func f a
  rel_monotone : ∀ {x y : World}, Rel' x y → ∀ {k} (R : L.Rel k) {a : Fin k → Carrier},
    (str x).rel R a → (str y).rel R a

namespace Kripke.Structure

variable {L : Language}

instance (K : Kripke.Structure L) : Nonempty K.World := K.nonempty

abbrev Rel {K : Kripke.Structure L} : K.World → K.World → Prop := K.Rel'

/-- `x ≼ y` says that the world `y` is accessible from `x`. -/
scoped[FFL.FirstOrder.KripkeStructure]
  infix:60 " ≼ " => FFL.FirstOrder.Kripke.Structure.Rel

open scoped FFL.FirstOrder.KripkeStructure

instance (K : Kripke.Structure L) : Std.Refl K.Rel := ⟨K.rel_refl⟩

instance (K : Kripke.Structure L) : IsTrans _ K.Rel := ⟨fun _ _ _ ↦ K.rel_trans⟩

variable {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {x y : K.World}
  {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}

/-! ## Values of terms -/

/-- The value of a term in the structure of the world `x`. -/
abbrev val {ξ n} (x : K.World) (bv : Fin n → K.Carrier) (fv : ξ → K.Carrier)
    (t : Semiterm L ξ n) : K.Carrier :=
  t.val (s := K.str x) bv fv

@[grind .]
lemma val_mem (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x)
    (t : Semiterm L ξ n) : K.val x bv fv t ∈ K.Domain x := by
  induction t with
  | bvar i => exact hbv i
  | fvar i => exact hfv i
  | func f _ ih => exact K.func_mem x f ih

lemma val_eq_of_rel (h : x ≼ y) (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x)
    (t : Semiterm L ξ n) : K.val y bv fv t = K.val x bv fv t := by
  induction t with
  | bvar i => rfl
  | fvar i => rfl
  | func f u ih =>
    calc K.val y bv fv (.func f u) = (K.str y).func f fun i ↦ K.val x bv fv (u i) :=
          congrArg _ (funext ih)
      _ = K.val x bv fv (.func f u) := K.func_eq h f fun i ↦ val_mem hbv hfv (u i)

/-- The value of `t` does not change at the worlds after `x`. -/
def Stable {ξ n} (x : K.World) (bv : Fin n → K.Carrier) (fv : ξ → K.Carrier)
    (t : Semiterm L ξ n) : Prop :=
  ∀ y, x ≼ y → K.val y bv fv t = K.val x bv fv t

@[simp, grind .]
lemma stable_bvar (i : Fin n) : K.Stable x bv fv (#i : Semiterm L ξ n) := fun _ _ ↦ rfl

@[simp, grind .]
lemma stable_fvar (i : ξ) : K.Stable x bv fv (&i : Semiterm L ξ n) := fun _ _ ↦ rfl

@[grind .]
lemma stable_of_mem (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x)
    (t : Semiterm L ξ n) : K.Stable x bv fv t :=
  fun _ h ↦ val_eq_of_rel h hbv hfv t

lemma Stable.mono {t : Semiterm L ξ n} (h : K.Stable x bv fv t) (hy : x ≼ y) :
    K.Stable y bv fv t :=
  fun z hz ↦ (h z (K.rel_trans hy hz)).trans (h y hy).symm

lemma Stable.bShift {t : Semiterm L ξ n} (h : K.Stable x bv fv t) (a : K.Carrier) :
    K.Stable x (a :> bv) fv (Rew.bShift t) := fun y hy ↦ by
  simpa [val, Semiterm.val_bShift] using h y hy

/-! ## Forcing -/

/-- `x ⊩[K][bv|fv] φ` says that the world `x` of `K` forces `φ` under the assignment `bv`, `fv` to
its bound and free variables. -/
def Forces {ξ} {n} (K : Kripke.Structure L) (x : K.World) (bv : Fin n → K.Carrier)
    (fv : ξ → K.Carrier) : Semiformulaᵢ L ξ n → Prop
  | .rel R t => (K.str x).rel R fun i ↦ K.val x bv fv (t i)
  |        ⊥ => False
  |    φ ⋏ ψ => Forces K x bv fv φ ∧ Forces K x bv fv ψ
  |    φ ⋎ ψ => Forces K x bv fv φ ∨ Forces K x bv fv ψ
  |    φ 🡒 ψ => ∀ y, x ≼ y → Forces K y bv fv φ → Forces K y bv fv ψ
  |     ∀¹ φ => ∀ y, x ≼ y → ∀ a ∈ K.Domain y, Forces K y (a :> bv) fv φ
  |     ∃¹ φ => ∃ a ∈ K.Domain x, Forces K x (a :> bv) fv φ

@[inherit_doc]
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊩[" K "]" "[" bv "|" fv "] " φ:56 =>
    FFL.FirstOrder.Kripke.Structure.Forces K x bv fv φ

/-- `x ⊮[K][bv|fv] φ` says that the world `x` of `K` does not force `φ` under the assignment `bv`,
`fv` to its bound and free variables. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊮[" K "]" "[" bv "|" fv "] " φ:56 =>
    ¬FFL.FirstOrder.Kripke.Structure.Forces K x bv fv φ

/-- `x ⊩[bv|fv] φ` says that the world `x` forces `φ` under the assignment `bv`, `fv` to its bound
and free variables. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊩[" bv "|" fv "] " φ:56 =>
    FFL.FirstOrder.Kripke.Structure.Forces _ x bv fv φ

/-- `x ⊮[bv|fv] φ` says that the world `x` does not force `φ` under the assignment `bv`, `fv` to
its bound and free variables. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊮[" bv "|" fv "] " φ:56 =>
    ¬FFL.FirstOrder.Kripke.Structure.Forces _ x bv fv φ

/-- `x ⊩[K] σ` says that the world `x` of `K` forces the sentence `σ`. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊩[" K "] " σ:56 =>
    FFL.FirstOrder.Kripke.Structure.Forces K x ![] Empty.elim σ

/-- `x ⊮[K] σ` says that the world `x` of `K` does not force the sentence `σ`. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊮[" K "] " σ:56 =>
    ¬FFL.FirstOrder.Kripke.Structure.Forces K x ![] Empty.elim σ

/-- `x ⊩ σ` says that the world `x` forces the sentence `σ`. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊩ " σ:56 => FFL.FirstOrder.Kripke.Structure.Forces _ x ![] Empty.elim σ

/-- `x ⊮ σ` says that the world `x` does not force the sentence `σ`. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:55 x:56 " ⊮ " σ:56 => ¬FFL.FirstOrder.Kripke.Structure.Forces _ x ![] Empty.elim σ

namespace Forces

@[simp, grind .]
lemma verum : x ⊩[bv|fv] ⊤ := fun _ _ ↦ by rintro ⟨⟩

@[simp, grind .]
lemma falsum : x ⊮[bv|fv] ⊥ := by rintro ⟨⟩

@[simp, grind =]
lemma rel {k} {R : L.Rel k} {t : Fin k → Semiterm L ξ n} :
    x ⊩[bv|fv] (.rel R t) ↔ (K.str x).rel R fun i ↦ K.val x bv fv (t i) := Iff.rfl

@[simp, grind =]
lemma and {φ ψ : Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (φ ⋏ ψ) ↔ x ⊩[bv|fv] φ ∧ x ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma or {φ ψ : Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (φ ⋎ ψ) ↔ x ⊩[bv|fv] φ ∨ x ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma imply {φ ψ : Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (φ 🡒 ψ) ↔ ∀ y, x ≼ y → y ⊩[bv|fv] φ → y ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma not {φ : Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (∼φ) ↔ ∀ y, x ≼ y → y ⊮[bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma iff {φ ψ : Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (φ 🡘 ψ) ↔ ∀ y, x ≼ y → (y ⊩[bv|fv] φ ↔ y ⊩[bv|fv] ψ) := by
  simp [LogicalConnective.iff]; grind

@[simp, grind =]
lemma all {φ : Semiformulaᵢ L ξ (n + 1)} :
    x ⊩[bv|fv] (∀¹ φ) ↔ ∀ y, x ≼ y → ∀ a ∈ K.Domain y, y ⊩[a :> bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma ex {φ : Semiformulaᵢ L ξ (n + 1)} :
    x ⊩[bv|fv] (∃¹ φ) ↔ ∃ a ∈ K.Domain x, x ⊩[a :> bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma conj' {ι} {s : Finset ι} {φ : ι → Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (⩕ i ∈ s, φ i) ↔ ∀ i ∈ s, x ⊩[bv|fv] φ i := by
  have h (l : List ι) : x ⊩[bv|fv] (l.conj' φ) ↔ ∀ i ∈ l, x ⊩[bv|fv] φ i := by
    induction l using List.induction_with_singleton' <;> simp [*]
  simpa [Finset.conj'] using h s.toList

@[simp, grind =]
lemma disj' {ι} {s : Finset ι} {φ : ι → Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (⩖ i ∈ s, φ i) ↔ ∃ i ∈ s, x ⊩[bv|fv] φ i := by
  have h (l : List ι) : x ⊩[bv|fv] (l.disj' φ) ↔ ∃ i ∈ l, x ⊩[bv|fv] φ i := by
    induction l using List.induction_with_singleton' <;> simp [*]
  simpa [Finset.disj'] using h s.toList

@[simp, grind =]
lemma matrixConj {k} {φ : Fin k → Semiformulaᵢ L ξ n} :
    x ⊩[bv|fv] (Matrix.conj φ) ↔ ∀ i, x ⊩[bv|fv] φ i := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj, Matrix.vecTail, Fin.forall_fin_succ, ih]

@[simp, grind =]
lemma conj₂ {l : List (Semiformulaᵢ L ξ n)} : x ⊩[bv|fv] (⋀l) ↔ ∀ φ ∈ l, x ⊩[bv|fv] φ := by
  induction l using List.induction_with_singleton' <;> simp [*]

@[simp, grind =]
lemma disj₂ {l : List (Semiformulaᵢ L ξ n)} : x ⊩[bv|fv] (⋁l) ↔ ∃ φ ∈ l, x ⊩[bv|fv] φ := by
  induction l using List.induction_with_singleton' <;> simp [*]

/-- Forcing under an assignment into the domain persists to later worlds. -/
lemma monotone {n} {bv : Fin n → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain x)
    (hfv : ∀ i, fv i ∈ K.Domain x) {φ : Semiformulaᵢ L ξ n} (h : x ⊩[bv|fv] φ)
    (hy : x ≼ y) : y ⊩[bv|fv] φ :=
  match φ with
  | .rel R t => by
    have : (fun i ↦ K.val y bv fv (t i)) = fun i ↦ K.val x bv fv (t i) :=
      funext fun i ↦ val_eq_of_rel hy hbv hfv (t i)
    simpa only [rel, this] using K.rel_monotone hy R h
  |        ⊥ => h.elim
  |    _ ⋏ _ => ⟨monotone hbv hfv h.1 hy, monotone hbv hfv h.2 hy⟩
  |    _ ⋎ _ => h.imp (monotone hbv hfv · hy) (monotone hbv hfv · hy)
  |    _ 🡒 _ => fun z hz ↦ h z (K.rel_trans hy hz)
  |     ∀¹ _ => fun z hz ↦ h z (K.rel_trans hy hz)
  |     ∃¹ _ => by
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a, K.domain_monotone hy ha,
      monotone (Fin.cases (by simpa using ha) (by simpa using hbv)) hfv h hy⟩

/-- A negative formula is stable under double negation. -/
lemma not_not_iff {n} {bv : Fin n → K.Carrier} {φ : Semiformulaᵢ L ξ n} (hφ : φ.IsNegative)
    (hbv : ∀ i, bv i ∈ K.Domain x) (hfv : ∀ i, fv i ∈ K.Domain x) :
    x ⊩[bv|fv] (∼∼φ) ↔ x ⊩[bv|fv] φ := by
  constructor
  swap
  · intro h y hy hn
    exact hn y (K.rel_refl y) <| h.monotone hbv hfv hy
  intro h
  induction hφ generalizing x with
  | falsum => exact h x (K.rel_refl x) fun _ _ ↦ by rintro ⟨⟩
  | and _ _ ihφ ihψ =>
    constructor
    · exact ihφ hbv hfv fun y hy hφ ↦ h y hy fun z hz hc ↦ hφ z hz hc.1
    · exact ihψ hbv hfv fun y hy hψ ↦ h y hy fun z hz hc ↦ hψ z hz hc.2
  | imply _ ih =>
    intro y hy hφ
    have hbvy := fun i ↦ K.domain_monotone hy (hbv i)
    have hfvy := fun i ↦ K.domain_monotone hy (hfv i)
    apply ih hbvy hfvy
    intro z hz hψ
    apply h z (K.rel_trans hy hz)
    intro w hw himp
    exact hψ w hw <| himp w (K.rel_refl w) <| monotone hbvy hfvy hφ (K.rel_trans hz hw)
  | all _ ih =>
    intro y hy a ha
    have hbvy : ∀ i, (a :> bv) i ∈ K.Domain y :=
      Fin.cases (by simpa using ha) fun i ↦ by simpa using K.domain_monotone hy (hbv i)
    have hfvy := fun i ↦ K.domain_monotone hy (hfv i)
    apply ih hbvy hfvy
    intro z hz hψ
    apply h z (K.rel_trans hy hz)
    intro w hw hall
    exact hψ w hw <| hall w (K.rel_refl w) a <| K.domain_monotone (K.rel_trans hz hw) ha

/-- Forcing commutes with rewriting, provided the values of the substituted terms are stable. -/
lemma rew {n₁ n₂ : ℕ} {ξ₁ ξ₂ : Type*} {x : K.World} {bv : Fin n₂ → K.Carrier}
    {fv : ξ₂ → K.Carrier} {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ i, K.Stable x bv fv (ω #i))
    (hf : ∀ i, K.Stable x bv fv (ω &i)) {φ : Semiformulaᵢ L ξ₁ n₁} :
    x ⊩[bv|fv] (ω ▹ φ) ↔
      x ⊩[fun i ↦ K.val x bv fv (ω #i)|fun i ↦ K.val x bv fv (ω &i)] φ := by
  induction φ using Semiformulaᵢ.rec' generalizing n₂ x bv with
  | hRel R t =>
    simp only [Semiformulaᵢ.rew_rel, rel]
    exact iff_of_eq <| congrArg _ <| funext fun i ↦ Semiterm.val_rew (s := K.str x) ω (t i)
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ hb hf, ihψ hb hf]
  | hOr φ ψ ihφ ihψ => simp [ihφ hb hf, ihψ hb hf]
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply, imply]
    apply forall₂_congr
    intro y hy
    have hb' := fun i ↦ (hb i).mono hy
    have hf' := fun i ↦ (hf i).mono hy
    have eb : (fun i ↦ K.val y bv fv (ω #i)) = fun i ↦ K.val x bv fv (ω #i) :=
      funext fun i ↦ hb i y hy
    have ef : (fun i ↦ K.val y bv fv (ω &i)) = fun i ↦ K.val x bv fv (ω &i) :=
      funext fun i ↦ hf i y hy
    rw [ihφ hb' hf', ihψ hb' hf', eb, ef]
  | hAll φ ih =>
    simp only [Rewriting.app_all, all]
    apply forall₂_congr
    intro y hy
    apply forall₂_congr
    intro a _
    have hb' : ∀ i, K.Stable y (a :> bv) fv (ω.q #i) :=
      Fin.cases (by simp) fun i ↦ by simpa using ((hb i).mono hy).bShift a
    have hf' : ∀ j, K.Stable y (a :> bv) fv (ω.q &j) :=
      fun j ↦ by simpa using ((hf j).mono hy).bShift a
    have eb : (fun i ↦ K.val y (a :> bv) fv (ω.q #i)) = a :> fun i ↦ K.val x bv fv (ω #i) :=
      funext <| Fin.cases (by simp [val]) fun i ↦ by
        simpa [val, Semiterm.val_bShift] using hb i y hy
    have ef : (fun j ↦ K.val y (a :> bv) fv (ω.q &j)) = fun j ↦ K.val x bv fv (ω &j) :=
      funext fun j ↦ by simpa [val, Semiterm.val_bShift] using hf j y hy
    rw [ih hb' hf', eb, ef]
  | hExs φ ih =>
    simp only [Rewriting.app_exs, ex]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    have hb' : ∀ i, K.Stable x (a :> bv) fv (ω.q #i) :=
      Fin.cases (by simp) fun i ↦ by simpa using (hb i).bShift a
    have hf' : ∀ j, K.Stable x (a :> bv) fv (ω.q &j) :=
      fun j ↦ by simpa using (hf j).bShift a
    have eb : (fun i ↦ K.val x (a :> bv) fv (ω.q #i)) = a :> fun i ↦ K.val x bv fv (ω #i) :=
      funext <| Fin.cases (by simp [val]) fun i ↦ by simp [val, Semiterm.val_bShift]
    have ef : (fun j ↦ K.val x (a :> bv) fv (ω.q &j)) = fun j ↦ K.val x bv fv (ω &j) :=
      funext fun j ↦ by simp [val, Semiterm.val_bShift]
    rw [ih hb' hf', eb, ef]

@[simp, grind =]
lemma emb {σ : Semisentenceᵢ L n} {fv : ℕ → K.Carrier} :
    x ⊩[bv|fv] (Rewriting.emb σ : Semipropositionᵢ L n) ↔ x ⊩[bv|Empty.elim] σ := by
  apply (rew (fun i ↦ by simp) fun i ↦ i.elim).trans
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

@[simp, grind =]
lemma shift {φ : Semipropositionᵢ L n} {fv : ℕ → K.Carrier} {a : K.Carrier} :
    x ⊩[bv|a :>ₙ fv] (Rewriting.shift φ) ↔ x ⊩[bv|fv] φ := by
  exact (rew (fun j ↦ by simp) fun j ↦ by simp).trans <| iff_of_eq <| by congr 1

@[simp, grind =]
lemma free {φ : Semipropositionᵢ L (n + 1)} {fv : ℕ → K.Carrier} {a : K.Carrier} :
    x ⊩[bv|a :>ₙ fv] (Rewriting.free φ) ↔ x ⊩[bv <: a|fv] φ := by
  apply (rew (Fin.lastCases (by simp) fun i ↦ by simp) fun j ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext j; cases j using Fin.lastCases <;> simp [val]

@[simp, grind =]
lemma bShift {A : Semiformulaᵢ L ξ n} {a : K.Carrier} :
    x ⊩[a :> bv|fv] (Rew.bShift ▹ A) ↔ x ⊩[bv|fv] A := by
  apply (rew (fun i ↦ by simp) fun j ↦ by simp).trans
  apply iff_of_eq
  congr 1

@[simp]
lemma rename {m : ℕ} {φ : Semiformulaᵢ L ξ m} {f : Fin m → Fin n} :
    x ⊩[bv|fv] (φ ⇜ fun i ↦ #(f i)) ↔ x ⊩[fun i ↦ bv (f i)|fv] φ := by
  apply (rew (fun i ↦ by simp) fun j ↦ by simp).trans
  apply iff_of_eq
  congr 1

@[simp, grind =]
lemma subst_nil {F : Semiformulaᵢ L ξ 0} :
    x ⊩[bv|fv] (Rew.subst ![] ▹ F) ↔ x ⊩[![]|fv] F := by
  apply (rew (fun i ↦ i.elim0) fun j ↦ by simp).trans
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

@[grind =]
lemma subst₁ {φ : Semiformulaᵢ L ξ 1} {t : Semiterm L ξ n} (ht : K.Stable x bv fv t) :
    x ⊩[bv|fv] (φ/[t]) ↔ x ⊩[![K.val x bv fv t]|fv] φ := by
  apply (rew (fun i ↦ by simpa using ht) fun i ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext i; simp [val]

lemma subst {k : ℕ} {φ : Semiformulaᵢ L ξ k} {t : Fin k → Semiterm L ξ n} {bv' : Fin k → K.Carrier}
    (ht : ∀ i, K.Stable x bv fv (t i)) (h : ∀ i, K.val x bv fv (t i) = bv' i) :
    x ⊩[bv|fv] (φ ⇜ t) ↔ x ⊩[bv'|fv] φ := by
  apply (rew (fun i ↦ by simpa using ht i) fun i ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext i
  simpa using h i

/-- A forced universal closure is forced under every assignment into the domain. -/
lemma of_allClosure {k} {φ : Semiformulaᵢ L ξ k} (h : x ⊩[![]|fv] (∀¹* φ))
    {bv : Fin k → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain x) : x ⊩[bv|fv] φ := by
  induction k with
  | zero =>
    rw [Matrix.empty_eq bv]
    exact h
  | succ k ih =>
    have := ih (φ := ∀¹ φ) h (bv := Matrix.vecTail bv) (fun i ↦ hbv i.succ) x
      (K.rel_refl x) _ (hbv 0)
    rwa [show bv 0 :> Matrix.vecTail bv = bv from Matrix.cons_head_tail bv] at this

/-- A universal closure is forced if its matrix is forced at every later world under every
assignment into the domain. -/
lemma allClosure {k} {φ : Semiformulaᵢ L ξ k}
    (h : ∀ y, x ≼ y → ∀ bv : Fin k → K.Carrier, (∀ i, bv i ∈ K.Domain y) → y ⊩[bv|fv] φ) :
    x ⊩[![]|fv] (∀¹* φ) := by
  induction k with
  | zero => exact h x (K.rel_refl x) ![] fun i ↦ i.elim0
  | succ k ih =>
    exact ih (φ := ∀¹ φ) fun y hy bv hbv z hz a ha ↦
      h z (K.rel_trans hy hz) (a :> bv) <|
        Fin.cases (by simpa using ha) fun i ↦ by simpa using K.domain_monotone hz (hbv i)

end Forces

/-! ## Models -/

instance : Semantics (Kripke.Structure L) (Sentenceᵢ L) :=
  ⟨fun K σ ↦ ∀ x : K.World, x ⊩ σ⟩

@[grind =]
lemma models_def {σ : Sentenceᵢ L} : K ⊧ σ ↔ ∀ x : K.World, x ⊩ σ := Iff.rfl

/-- If the universal closure of `φ` holds in a model, then every world forces `φ` under every
assignment into its domain. -/
lemma Forces.of_univCl {φ : Propositionᵢ L} (h : K ⊧ φ.univCl) (x : K.World) {fv : ℕ → K.Carrier}
    (hfv : ∀ i, fv i ∈ K.Domain x) : x ⊩[![]|fv] φ := by
  have h₁ := Forces.of_allClosure (h x) (bv := fun i ↦ fv i) fun i ↦ hfv i
  let g : ℕ → ℕ := fun i ↦ if i < φ.fvSup + 1 then i else 0
  have h₂ : x ⊩[![]|(fun i ↦ fv (g i))] φ := by
    apply (iff_of_eq _).mp <| (Forces.rew (fun i ↦ i.elim0) fun i ↦ by simp).mp h₁
    congr 1
    · exact Subsingleton.elim _ _
    · funext i
      by_cases hi : i < φ.fvSup + 1 <;> simp [val, g, hi]
  have h₃ : Rew.rewrite (fun i ↦ &(g i)) ▹ φ = φ :=
    (Semiformulaᵢ.rew_eq_of_funEqOn (ω₂ := Rew.id) (fun i ↦ i.elim0) fun i hi ↦ by
      simp [g, Nat.lt_succ_of_lt (Semiformulaᵢ.lt_fvSup_of_mem hi)]).trans
      (ReflectiveRewriting.id_app _)
  rw [← h₃]
  apply (Forces.rew (fun i ↦ i.elim0) fun i ↦ by simp).mpr <| (iff_of_eq _).mp h₂
  congr 1

/-- The universal closure of `φ` holds in a model if every world forces `φ` under every
assignment into its domain. -/
lemma models_univCl {φ : Propositionᵢ L}
    (h : ∀ (x : K.World) (fv : ℕ → K.Carrier), (∀ i, fv i ∈ K.Domain x) → x ⊩[![]|fv] φ) :
    K ⊧ φ.univCl := fun x ↦ by
  obtain ⟨a, ha⟩ := K.domain_nonempty x
  rw [← Forces.emb (fv := fun _ ↦ a), Semiformulaᵢ.emb_univCl]
  apply Forces.allClosure
  intro y hy bv hbv
  have hfv : ∀ _ : ℕ, a ∈ K.Domain y := fun _ ↦ K.domain_monotone hy ha
  apply (Forces.rew (fun i ↦ stable_of_mem hbv hfv _) fun i ↦ stable_of_mem hbv hfv _).mpr
  rw [Matrix.empty_eq fun i ↦ K.val y bv (fun _ ↦ a) (Rew.fixitr 0 (φ.fvSup + 1) #i)]
  exact h y _ fun i ↦ val_mem hbv hfv _

end Kripke.Structure

end FFL.FirstOrder
