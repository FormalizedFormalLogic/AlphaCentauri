module

public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables
public import Foundation.FirstOrder.LJ.Basic
public import Foundation.FirstOrder.Tarski.Basic
public import Foundation.Logic.Semantics

@[expose] public section
/-!
# Kripke semantics for intuitionistic first-order logic with function symbols

Worlds are preordered with later worlds smaller: `v ≤ w` says that `v` is accessible from `w`.
-/

namespace FFL.FirstOrder

set_option linter.checkUnivs false in
/-- A Kripke model for intuitionistic first-order logic over an arbitrary language: a preorder of
worlds (later worlds are smaller), a domain at each world, growing along the order, and a classical
structure at each world. Function symbols agree along the order on the domain and relation symbols
are monotone. -/
structure Kripke.Structure (L : Language) where
  /-- The worlds. -/
  World : Type*
  [nonempty : Nonempty World]
  [preorder : Preorder World]
  /-- The type containing all the domains. -/
  Carrier : Type*
  /-- The domain of a world. -/
  Domain : World → Set Carrier
  domain_nonempty : ∀ w, (Domain w).Nonempty
  domain_antimonotone : ∀ {w v : World}, v ≤ w → Domain w ⊆ Domain v
  /-- The classical structure of a world. -/
  str : World → Tarski.Structure L Carrier
  func_mem : ∀ (w : World) {k} (f : L.Func k) {x : Fin k → Carrier}, (∀ i, x i ∈ Domain w) →
    (str w).func f x ∈ Domain w
  func_eq : ∀ {w v : World}, v ≤ w → ∀ {k} (f : L.Func k) {x : Fin k → Carrier},
    (∀ i, x i ∈ Domain w) → (str v).func f x = (str w).func f x
  rel_monotone : ∀ {w v : World}, v ≤ w → ∀ {k} (R : L.Rel k) {x : Fin k → Carrier},
    (str w).rel R x → (str v).rel R x

namespace Kripke.Structure

variable {L : Language}

instance : CoeSort (Kripke.Structure L) (Type _) := ⟨World⟩

instance (K : Kripke.Structure L) : Nonempty K := K.nonempty

instance (K : Kripke.Structure L) : Preorder K := K.preorder

variable {K : Kripke.Structure L} {ξ : Type*} {n : ℕ} {w v : K}
  {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier}

/-! ## Values of terms -/

/-- The value of a term in the structure of the world `w`. -/
abbrev val {ξ n} (w : K) (bv : Fin n → K.Carrier) (fv : ξ → K.Carrier) (t : Semiterm L ξ n) :
    K.Carrier :=
  t.val (s := K.str w) bv fv

@[grind .]
lemma val_mem (hbv : ∀ i, bv i ∈ K.Domain w) (hfv : ∀ x, fv x ∈ K.Domain w)
    (t : Semiterm L ξ n) : K.val w bv fv t ∈ K.Domain w := by
  induction t with
  | bvar x => exact hbv x
  | fvar x => exact hfv x
  | func f _ ih => exact K.func_mem w f ih

lemma val_eq_of_le (h : v ≤ w) (hbv : ∀ i, bv i ∈ K.Domain w) (hfv : ∀ x, fv x ∈ K.Domain w)
    (t : Semiterm L ξ n) : K.val v bv fv t = K.val w bv fv t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f u ih =>
    calc K.val v bv fv (.func f u) = (K.str v).func f fun i ↦ K.val w bv fv (u i) :=
          congrArg _ (funext ih)
      _ = K.val w bv fv (.func f u) := K.func_eq h f fun i ↦ val_mem hbv hfv (u i)

/-- The value of `t` does not change at the worlds after `w`. -/
def Stable {ξ n} (w : K) (bv : Fin n → K.Carrier) (fv : ξ → K.Carrier) (t : Semiterm L ξ n) :
    Prop :=
  ∀ v ≤ w, K.val v bv fv t = K.val w bv fv t

@[simp, grind .]
lemma stable_bvar (x : Fin n) : K.Stable w bv fv (#x : Semiterm L ξ n) := fun _ _ ↦ rfl

@[simp, grind .]
lemma stable_fvar (x : ξ) : K.Stable w bv fv (&x : Semiterm L ξ n) := fun _ _ ↦ rfl

@[grind .]
lemma stable_of_mem (hbv : ∀ i, bv i ∈ K.Domain w) (hfv : ∀ x, fv x ∈ K.Domain w)
    (t : Semiterm L ξ n) : K.Stable w bv fv t :=
  fun _ h ↦ val_eq_of_le h hbv hfv t

lemma Stable.mono {t : Semiterm L ξ n} (h : K.Stable w bv fv t) (hv : v ≤ w) :
    K.Stable v bv fv t :=
  fun u hu ↦ (h u (hu.trans hv)).trans (h v hv).symm

lemma Stable.bShift {t : Semiterm L ξ n} (h : K.Stable w bv fv t) (x : K.Carrier) :
    K.Stable w (x :> bv) fv (Rew.bShift t) := fun v hv ↦ by
  simpa [val, Semiterm.val_bShift] using h v hv

/-! ## Forcing -/

/-- `w ⊩[bv|fv] φ` says that the world `w` forces `φ` under the assignment `bv`, `fv` to
its bound and free variables. -/
def Forces {ξ} {n} (w : K) (bv : Fin n → K.Carrier) (fv : ξ → K.Carrier) :
    Semiformulaᵢ L ξ n → Prop
  | .rel R t => (K.str w).rel R fun i ↦ K.val w bv fv (t i)
  |        ⊥ => False
  |    φ ⋏ ψ => Forces w bv fv φ ∧ Forces w bv fv ψ
  |    φ ⋎ ψ => Forces w bv fv φ ∨ Forces w bv fv ψ
  |    φ 🡒 ψ => ∀ v ≤ w, Forces v bv fv φ → Forces v bv fv ψ
  |     ∀¹ φ => ∀ v ≤ w, ∀ x ∈ K.Domain v, Forces v (x :> bv) fv φ
  |     ∃¹ φ => ∃ x ∈ K.Domain w, Forces w (x :> bv) fv φ

@[inherit_doc]
scoped[FFL.FirstOrder.KripkeStructure]
  notation:45 w " ⊩[" bv "|" fv "] " φ:46 => FFL.FirstOrder.Kripke.Structure.Forces w bv fv φ

/-- `w ⊮[bv|fv] φ` says that the world `w` does not force `φ` under the assignment `bv`, `fv` to
its bound and free variables. -/
scoped[FFL.FirstOrder.KripkeStructure]
  notation:45 w " ⊮[" bv "|" fv "] " φ:46 => ¬FFL.FirstOrder.Kripke.Structure.Forces w bv fv φ

open scoped FFL.FirstOrder.KripkeStructure

namespace Forces

@[simp, grind .]
lemma verum : w ⊩[bv|fv] ⊤ := fun _ _ ↦ by rintro ⟨⟩

@[simp, grind .]
lemma falsum : w ⊮[bv|fv] ⊥ := by rintro ⟨⟩

@[simp, grind =]
lemma rel {k} {R : L.Rel k} {t : Fin k → Semiterm L ξ n} :
    w ⊩[bv|fv] (.rel R t) ↔ (K.str w).rel R fun i ↦ K.val w bv fv (t i) := Iff.rfl

@[simp, grind =]
lemma and {φ ψ : Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (φ ⋏ ψ) ↔ w ⊩[bv|fv] φ ∧ w ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma or {φ ψ : Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (φ ⋎ ψ) ↔ w ⊩[bv|fv] φ ∨ w ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma imply {φ ψ : Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (φ 🡒 ψ) ↔ ∀ v ≤ w, v ⊩[bv|fv] φ → v ⊩[bv|fv] ψ := Iff.rfl

@[simp, grind =]
lemma not {φ : Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (∼φ) ↔ ∀ v ≤ w, v ⊮[bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma iff {φ ψ : Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (φ 🡘 ψ) ↔ ∀ v ≤ w, v ⊩[bv|fv] φ ↔ v ⊩[bv|fv] ψ := by
  simp [LogicalConnective.iff]; grind

@[simp, grind =]
lemma all {φ : Semiformulaᵢ L ξ (n + 1)} :
    w ⊩[bv|fv] (∀¹ φ) ↔ ∀ v ≤ w, ∀ x ∈ K.Domain v, v ⊩[x :> bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma ex {φ : Semiformulaᵢ L ξ (n + 1)} :
    w ⊩[bv|fv] (∃¹ φ) ↔ ∃ x ∈ K.Domain w, w ⊩[x :> bv|fv] φ := Iff.rfl

@[simp, grind =]
lemma conj' {ι} {s : Finset ι} {φ : ι → Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (⩕ i ∈ s, φ i) ↔ ∀ i ∈ s, w ⊩[bv|fv] φ i := by
  have h (l : List ι) : w ⊩[bv|fv] (l.conj' φ) ↔ ∀ i ∈ l, w ⊩[bv|fv] φ i := by
    induction l using List.induction_with_singleton' <;> simp [*]
  simpa [Finset.conj'] using h s.toList

@[simp, grind =]
lemma disj' {ι} {s : Finset ι} {φ : ι → Semiformulaᵢ L ξ n} :
    w ⊩[bv|fv] (⩖ i ∈ s, φ i) ↔ ∃ i ∈ s, w ⊩[bv|fv] φ i := by
  have h (l : List ι) : w ⊩[bv|fv] (l.disj' φ) ↔ ∃ i ∈ l, w ⊩[bv|fv] φ i := by
    induction l using List.induction_with_singleton' <;> simp [*]
  simpa [Finset.disj'] using h s.toList

/-- Forcing under an assignment into the domain persists to later worlds. -/
lemma monotone {n} {bv : Fin n → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain w)
    (hfv : ∀ x, fv x ∈ K.Domain w) {φ : Semiformulaᵢ L ξ n} (h : w ⊩[bv|fv] φ)
    (hv : v ≤ w) : v ⊩[bv|fv] φ :=
  match φ with
  | .rel R t => by
    have : (fun i ↦ K.val v bv fv (t i)) = fun i ↦ K.val w bv fv (t i) :=
      funext fun i ↦ val_eq_of_le hv hbv hfv (t i)
    simpa only [rel, this] using K.rel_monotone hv R h
  |        ⊥ => h.elim
  |    _ ⋏ _ => ⟨monotone hbv hfv h.1 hv, monotone hbv hfv h.2 hv⟩
  |    _ ⋎ _ => h.imp (monotone hbv hfv · hv) (monotone hbv hfv · hv)
  |    _ 🡒 _ => fun u hu ↦ h u (hu.trans hv)
  |     ∀¹ _ => fun u hu ↦ h u (hu.trans hv)
  |     ∃¹ _ => by
    obtain ⟨x, hx, h⟩ := h
    exact ⟨x, K.domain_antimonotone hv hx,
      monotone (Fin.cases (by simpa using hx) (by simpa using hbv)) hfv h hv⟩

/-- Forcing commutes with rewriting, provided the values of the substituted terms are stable. -/
lemma rew {n₁ n₂ : ℕ} {ξ₁ ξ₂ : Type*} {w : K} {bv : Fin n₂ → K.Carrier} {fv : ξ₂ → K.Carrier}
    {ω : Rew L ξ₁ n₁ ξ₂ n₂} (hb : ∀ x, K.Stable w bv fv (ω #x))
    (hf : ∀ x, K.Stable w bv fv (ω &x)) {φ : Semiformulaᵢ L ξ₁ n₁} :
    w ⊩[bv|fv] (ω ▹ φ) ↔
      w ⊩[fun x ↦ K.val w bv fv (ω #x)|fun x ↦ K.val w bv fv (ω &x)] φ := by
  induction φ using Semiformulaᵢ.rec' generalizing n₂ w bv with
  | hRel R t =>
    simp only [Semiformulaᵢ.rew_rel, rel]
    exact iff_of_eq <| congrArg _ <| funext fun i ↦ Semiterm.val_rew (s := K.str w) ω (t i)
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ hb hf, ihψ hb hf]
  | hOr φ ψ ihφ ihψ => simp [ihφ hb hf, ihψ hb hf]
  | hImp φ ψ ihφ ihψ =>
    simp only [LogicalConnective.HomClass.map_imply, imply]
    apply forall₂_congr
    intro v hv
    have hb' := fun x ↦ (hb x).mono hv
    have hf' := fun x ↦ (hf x).mono hv
    have eb : (fun x ↦ K.val v bv fv (ω #x)) = fun x ↦ K.val w bv fv (ω #x) :=
      funext fun x ↦ hb x v hv
    have ef : (fun x ↦ K.val v bv fv (ω &x)) = fun x ↦ K.val w bv fv (ω &x) :=
      funext fun x ↦ hf x v hv
    rw [ihφ hb' hf', ihψ hb' hf', eb, ef]
  | hAll φ ih =>
    simp only [Rewriting.app_all, all]
    apply forall₂_congr
    intro v hv
    apply forall₂_congr
    intro x _
    have hb' : ∀ i, K.Stable v (x :> bv) fv (ω.q #i) :=
      Fin.cases (by simp) fun i ↦ by simpa using ((hb i).mono hv).bShift x
    have hf' : ∀ y, K.Stable v (x :> bv) fv (ω.q &y) :=
      fun y ↦ by simpa using ((hf y).mono hv).bShift x
    have eb : (fun i ↦ K.val v (x :> bv) fv (ω.q #i)) = x :> fun i ↦ K.val w bv fv (ω #i) :=
      funext <| Fin.cases (by simp [val]) fun i ↦ by
        simpa [val, Semiterm.val_bShift] using hb i v hv
    have ef : (fun y ↦ K.val v (x :> bv) fv (ω.q &y)) = fun y ↦ K.val w bv fv (ω &y) :=
      funext fun y ↦ by simpa [val, Semiterm.val_bShift] using hf y v hv
    rw [ih hb' hf', eb, ef]
  | hExs φ ih =>
    simp only [Rewriting.app_exs, ex]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    have hb' : ∀ i, K.Stable w (x :> bv) fv (ω.q #i) :=
      Fin.cases (by simp) fun i ↦ by simpa using (hb i).bShift x
    have hf' : ∀ y, K.Stable w (x :> bv) fv (ω.q &y) :=
      fun y ↦ by simpa using (hf y).bShift x
    have eb : (fun i ↦ K.val w (x :> bv) fv (ω.q #i)) = x :> fun i ↦ K.val w bv fv (ω #i) :=
      funext <| Fin.cases (by simp [val]) fun i ↦ by simp [val, Semiterm.val_bShift]
    have ef : (fun y ↦ K.val w (x :> bv) fv (ω.q &y)) = fun y ↦ K.val w bv fv (ω &y) :=
      funext fun y ↦ by simp [val, Semiterm.val_bShift]
    rw [ih hb' hf', eb, ef]

@[simp, grind =]
lemma emb {σ : Semisentenceᵢ L n} {fv : ℕ → K.Carrier} :
    w ⊩[bv|fv] (Rewriting.emb σ : Semipropositionᵢ L n) ↔ w ⊩[bv|Empty.elim] σ := by
  apply (rew (fun x ↦ by simp) fun x ↦ x.elim).trans
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

@[simp, grind =]
lemma shift {φ : Semipropositionᵢ L n} {fv : ℕ → K.Carrier} {x : K.Carrier} :
    w ⊩[bv|x :>ₙ fv] (Rewriting.shift φ) ↔ w ⊩[bv|fv] φ := by
  exact (rew (fun y ↦ by simp) fun y ↦ by simp).trans <| iff_of_eq <| by congr 1

@[simp, grind =]
lemma free {φ : Semipropositionᵢ L (n + 1)} {fv : ℕ → K.Carrier} {x : K.Carrier} :
    w ⊩[bv|x :>ₙ fv] (Rewriting.free φ) ↔ w ⊩[bv <: x|fv] φ := by
  apply (rew (Fin.lastCases (by simp) fun i ↦ by simp) fun y ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext y; cases y using Fin.lastCases <;> simp [val]

@[simp, grind =]
lemma bShift {A : Semiformulaᵢ L ξ n} {x : K.Carrier} :
    w ⊩[x :> bv|fv] (Rew.bShift ▹ A) ↔ w ⊩[bv|fv] A := by
  apply (rew (fun i ↦ by simp) fun y ↦ by simp).trans
  apply iff_of_eq
  congr 1

@[simp, grind =]
lemma subst_nil {F : Semiformulaᵢ L ξ 0} :
    w ⊩[bv|fv] (Rew.subst ![] ▹ F) ↔ w ⊩[![]|fv] F := by
  apply (rew (fun i ↦ i.elim0) fun y ↦ by simp).trans
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

@[grind =]
lemma subst₁ {φ : Semiformulaᵢ L ξ 1} {t : Semiterm L ξ n} (ht : K.Stable w bv fv t) :
    w ⊩[bv|fv] (φ/[t]) ↔ w ⊩[![K.val w bv fv t]|fv] φ := by
  apply (rew (fun x ↦ by simpa using ht) fun x ↦ by simp).trans
  apply iff_of_eq
  congr 1
  funext x; simp [val]

/-- A forced universal closure is forced under every assignment into the domain. -/
lemma of_allClosure {k} {φ : Semiformulaᵢ L ξ k} (h : w ⊩[![]|fv] (∀¹* φ))
    {bv : Fin k → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain w) : w ⊩[bv|fv] φ := by
  induction k with
  | zero =>
    rw [Matrix.empty_eq bv]
    exact h
  | succ k ih =>
    have := ih (φ := ∀¹ φ) h (bv := Matrix.vecTail bv) (fun i ↦ hbv i.succ) w le_rfl _ (hbv 0)
    rwa [show bv 0 :> Matrix.vecTail bv = bv from Matrix.cons_head_tail bv] at this

/-- A universal closure is forced if its matrix is forced at every later world under every
assignment into the domain. -/
lemma allClosure {k} {φ : Semiformulaᵢ L ξ k}
    (h : ∀ v ≤ w, ∀ bv : Fin k → K.Carrier, (∀ i, bv i ∈ K.Domain v) → v ⊩[bv|fv] φ) :
    w ⊩[![]|fv] (∀¹* φ) := by
  induction k with
  | zero => exact h w le_rfl ![] fun i ↦ i.elim0
  | succ k ih =>
    exact ih (φ := ∀¹ φ) fun v hv bv hbv u hu x hx ↦
      h u (hu.trans hv) (x :> bv) <|
        Fin.cases (by simpa using hx) fun i ↦ by simpa using K.domain_antimonotone hu (hbv i)

end Forces

/-! ## Models -/

instance : Semantics (Kripke.Structure L) (Sentenceᵢ L) :=
  ⟨fun K σ ↦ ∀ w : K, w ⊩[![]|Empty.elim] σ⟩

@[grind =]
lemma models_def {σ : Sentenceᵢ L} : K ⊧ σ ↔ ∀ w : K, w ⊩[![]|Empty.elim] σ := Iff.rfl

/-- If the universal closure of `φ` holds in a model, then every world forces `φ` under every
assignment into its domain. -/
lemma Forces.of_univCl {φ : Propositionᵢ L} (h : K ⊧ φ.univCl) (w : K) {fv : ℕ → K.Carrier}
    (hfv : ∀ x, fv x ∈ K.Domain w) : w ⊩[![]|fv] φ := by
  have h₁ := Forces.of_allClosure (h w) (bv := fun i ↦ fv i) fun i ↦ hfv i
  let g : ℕ → ℕ := fun x ↦ if x < φ.fvSup + 1 then x else 0
  have h₂ : w ⊩[![]|(fun x ↦ fv (g x))] φ := by
    apply (iff_of_eq _).mp <| (Forces.rew (fun x ↦ x.elim0) fun x ↦ by simp).mp h₁
    congr 1
    · exact Subsingleton.elim _ _
    · funext x
      by_cases hx : x < φ.fvSup + 1 <;> simp [val, g, hx]
  have h₃ : Rew.rewrite (fun x ↦ &(g x)) ▹ φ = φ :=
    (Semiformulaᵢ.rew_eq_of_funEqOn (ω₂ := Rew.id) (fun x ↦ x.elim0) fun x hx ↦ by
      simp [g, Nat.lt_succ_of_lt (Semiformulaᵢ.lt_fvSup_of_mem hx)]).trans
      (ReflectiveRewriting.id_app _)
  rw [← h₃]
  apply (Forces.rew (fun x ↦ x.elim0) fun x ↦ by simp).mpr <| (iff_of_eq _).mp h₂
  congr 1

/-- The universal closure of `φ` holds in a model if every world forces `φ` under every
assignment into its domain. -/
lemma models_univCl {φ : Propositionᵢ L}
    (h : ∀ (w : K) (fv : ℕ → K.Carrier), (∀ x, fv x ∈ K.Domain w) → w ⊩[![]|fv] φ) :
    K ⊧ φ.univCl := fun w ↦ by
  obtain ⟨x, hx⟩ := K.domain_nonempty w
  rw [← Forces.emb (fv := fun _ ↦ x), Semiformulaᵢ.emb_univCl]
  apply Forces.allClosure
  intro v hv bv hbv
  have hfv : ∀ _ : ℕ, x ∈ K.Domain v := fun _ ↦ K.domain_antimonotone hv hx
  apply (Forces.rew (fun i ↦ stable_of_mem hbv hfv _) fun i ↦ stable_of_mem hbv hfv _).mpr
  rw [Matrix.empty_eq fun i ↦ K.val v bv (fun _ ↦ x) (Rew.fixitr 0 (φ.fvSup + 1) #i)]
  exact h v _ fun i ↦ val_mem hbv hfv _

end Kripke.Structure

end FFL.FirstOrder
