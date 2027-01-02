module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.KleeneApplication
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Kripke

/-!
# Kleene application in Kripke models of `𝗛𝗔`

Application of indices at the worlds of a Kripke model of `𝗛𝗔`, and the indices from which realizers
are built: composition, pairing, currying, definition by cases, and primitive recursion.
-/

@[expose] public section

namespace FFL.FirstOrder

open Arithmetic Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

/-! ## Indices -/

namespace Arithmetic

/-- The graph of the partial function with index `e`. -/
noncomputable def kleeneAppAt (e : ℕ) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “z u. !kleeneApp.val ↑e z u”

instance (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (e : ℕ) :
    𝚺ᴬ₁-Relation (KleeneApp (e : V)) via kleeneAppAt e := .mk fun v ↦ by
  simp [kleeneAppAt]

namespace KleeneIndex

variable (e₁ e₂ : ℕ)

/-- `z ↦ {e₂}({e₁}(z))` -/
noncomputable def comp : ℕ := kleeneIndex <|
  .mkSigma “z u. ∃ a, !(kleeneAppAt e₁).val z a ∧ !(kleeneAppAt e₂).val a u”

/-- `z ↦ ⟪{e₁}(z), {e₂}(z)⟫` -/
noncomputable def pair : ℕ := kleeneIndex <| .mkSigma
  “z u. ∃ a b, !(kleeneAppAt e₁).val z a ∧ !(kleeneAppAt e₂).val z b ∧ !pairDef.val u a b”

/-- `⟪a, b⟫ ↦ a` -/
noncomputable def fst : ℕ := kleeneIndex <| .mkSigma “p u. ∃ b, !pairDef.val p u b”

/-- `⟪a, b⟫ ↦ b` -/
noncomputable def snd : ℕ := kleeneIndex <| .mkSigma “p u. ∃ a, !pairDef.val p a u”

/-- `⟪s, a⟫ ↦ {s}(a)` -/
noncomputable def eval : ℕ := kleeneIndex <|
  .mkSigma “p u. ∃ s a, !pairDef.val p s a ∧ !kleeneApp.val s a u”

/-- `z ↦ s`, where `{s}(a) ≃ {e₁}(⟪z, a⟫)` -/
noncomputable def curry : ℕ := kleeneIndex <| .mkSigma “z s. !kleeneSmnDef.val s ↑e₁ z”

/-- `a ↦ ⟪0, a⟫` -/
noncomputable def inl : ℕ := kleeneIndex <| .mkSigma “a u. !pairDef.val u 0 a”

/-- `a ↦ ⟪1, a⟫` -/
noncomputable def inr : ℕ := kleeneIndex <| .mkSigma “a u. !pairDef.val u 1 a”

/-- `z ↦ {e₁}(z)` if `{e₀}(z) ≃ 0`, and `z ↦ {e₂}(z)` if `{e₀}(z)` has another value -/
noncomputable def cases (e₀ e₁ e₂ : ℕ) : ℕ := kleeneIndex <| .mkSigma
  “z u. ∃ c, !(kleeneAppAt e₀).val z c ∧ ((!(“z. z = 0”) c ∧ !(kleeneAppAt e₁).val z u) ∨
    (!(“z. ¬z = 0”) c ∧ !(kleeneAppAt e₂).val z u))”

/-- `z ↦ f({e 0}(z), …, {e (k - 1)}(z))` -/
noncomputable def func : {k : ℕ} → Language.Func ℒₒᵣ k → (Fin k → ℕ) → ℕ
  | 0, f, _ => kleeneIndex <| .mkSigma “z u. u = !!(Semiterm.func f ![])”
  | 2, f, e => kleeneIndex <| .mkSigma “z u. ∃ a b, !(kleeneAppAt (e 0)).val z a ∧
      !(kleeneAppAt (e 1)).val z b ∧ u = !!(Semiterm.func f ![#1, #0])”
  | _, _, _ => 0

/-- The value of a term, where `v i` and `w j` compute the values of its variables `#i` and
`&j`. -/
noncomputable def term {ξ : Type*} {n : ℕ} (v : Fin n → ℕ) (w : ξ → ℕ) : Semiterm ℒₒᵣ ξ n → ℕ
  | #i => v i
  | &j => w j
  | .func f t => func f fun i ↦ term v w (t i)

/-- The graph of the function with index `n` and, with `p = ⟪a, s⟫`, the values
`⟪p, 0⟫ ↦ a` and `⟪p, c + 1⟫ ↦ {{s}(c)}({n}(⟪p, c⟫))`. -/
noncomputable def recGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “n q u. ∃ p c a s,
  !pairDef.val q p c ∧ !pairDef.val p a s ∧ ((c = 0 ∧ u = a) ∨ ∃ c' v w, c = c' + 1 ∧
    (∃ r, !pairDef.val r p c' ∧ !kleeneApp.val n r w) ∧
      !kleeneApp.val s c' v ∧ !kleeneApp.val v w u)”

/-- Primitive recursion: the index of the function with the graph `recGraph`. -/
noncomputable def primrec : ℕ := kleeneRecursionIndex recGraph

end KleeneIndex

end Arithmetic

namespace Kripke.Structure

open Arithmetic.KleeneIndex

variable {K : Kripke.Structure ℒₒᵣ} {x y : K.World} {n e e₀ e₁ e₂ : ℕ}
  {a b c c' d p q q' s u v w z : K.Carrier}

/-! ## Arithmetical relations at a world -/

/-- The elements `bv` of the domain of the world `x` have, at `x`, the property that `φ` defines
in classical models. -/
def Holds (x : K.World) (φ : ArithmeticSemisentence n) (bv : Fin n → K.Carrier) : Prop :=
  (∀ i, bv i ∈ K.Domain x) ∧ x ⊩[bv|Empty.elim] φⁱ

namespace Holds

variable {φ ψ : ArithmeticSemisentence n} {bv : Fin n → K.Carrier}

lemma mono (h : K.Holds x φ bv) (hy : x ≼ y) : K.Holds y φ bv :=
  ⟨fun i ↦ K.domain_monotone hy (h.1 i), h.2.monotone h.1 (fun i ↦ i.elim) hy⟩

lemma of_models (hK : K ⊧* 𝗛𝗔) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M), M ⊧/v φ → M ⊧/v ψ)
    (hφ : K.Holds x φ bv) : K.Holds x ψ bv :=
  ⟨hφ.1, Forces.of_allClosure (K.sound_theory (HeytingArithmetic.provable_imp_of_models hψ h) hK x)
    hφ.1 x (K.rel_refl x) hφ.2⟩

lemma subst {m : ℕ} {φ : ArithmeticSemisentence m} {t : Fin m → ClosedSemiterm ℒₒᵣ n}
    (h : K.Holds x (φ ⇜ t) bv) : K.Holds x φ fun i ↦ K.val x bv Empty.elim (t i) :=
  ⟨fun i ↦ val_mem h.1 (fun i ↦ i.elim) (t i), (Forces.toIntuitionistic_subst fun i ↦
    stable_of_mem h.1 (fun i ↦ i.elim) (t i)).mp h.2⟩

end Holds

private lemma val_cons {m k : ℕ} {bv : Fin m → K.Carrier} (t : ClosedSemiterm ℒₒᵣ m)
    (w : Fin k → ClosedSemiterm ℒₒᵣ m) :
    (fun i ↦ K.val x bv Empty.elim ((t :> w) i)) =
      K.val x bv Empty.elim t :> fun i ↦ K.val x bv Empty.elim (w i) :=
  Matrix.comp_vecCons' (K.val x bv Empty.elim) t w

private lemma val_nil {m : ℕ} {bv : Fin m → K.Carrier} (w : Fin 0 → ClosedSemiterm ℒₒᵣ m) :
    (fun i ↦ K.val x bv Empty.elim (w i)) = ![] := Matrix.empty_eq _

/-- At the world `x` the partial function with index `e` has the value `u` at `a`. -/
def Computes (x : K.World) (e : ℕ) (a u : K.Carrier) : Prop := K.Holds x (kleeneAppAt e).val ![a, u]

def Applies (x : K.World) (s a u : K.Carrier) : Prop := K.Holds x kleeneApp.val ![s, a, u]

def IsPair (x : K.World) (p a b : K.Carrier) : Prop := K.Holds x pairDef.val ![p, a, b]

def IsZero (x : K.World) (a : K.Carrier) : Prop := K.Holds x “z. z = 0” ![a]

def IsPositive (x : K.World) (a : K.Carrier) : Prop := K.Holds x “z. ¬z = 0” ![a]

def IsSucc (x : K.World) (b a : K.Carrier) : Prop := K.Holds x “b a. b = a + 1” ![b, a]

/-- Forcing of the intuitionistic reading of a formula in binder notation. The full simp set does
not terminate here. -/
local macro "simp_forces" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,
    Forces.toIntuitionistic_subst, Semiformula.toIntuitionistic_exs,
    Semiformula.toIntuitionistic_and, Semiformula.toIntuitionistic_or, Forces.ex, Forces.and,
    Forces.or, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val,
    stable_bvar, IsEmpty.forall_iff, and_true, val_cons, val_nil, Semiterm.val_bvar] $[$l]?)

private lemma forall_mem₂ (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) :
    ∀ i, ![a, b] i ∈ K.Domain x := Fin.forall_fin_two.mpr ⟨ha, hb⟩

private lemma forall_mem₃ (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) (hc : c ∈ K.Domain x) :
    ∀ i, ![a, b, c] i ∈ K.Domain x := by
  simpa [Fin.forall_fin_succ] using ⟨ha, hb, hc⟩

section

variable (h : K.Computes x e a u)

include h

@[grind →]
lemma Computes.mem_left : a ∈ K.Domain x := h.1 0

@[grind →]
lemma Computes.mem_right : u ∈ K.Domain x := h.1 1

lemma Computes.mono (hy : x ≼ y) : K.Computes y e a u := Holds.mono h hy

end

section

variable (h : K.Applies x s a u)

include h

@[grind →]
lemma Applies.mem : s ∈ K.Domain x := h.1 0

@[grind →]
lemma Applies.mem_left : a ∈ K.Domain x := h.1 1

@[grind →]
lemma Applies.mem_right : u ∈ K.Domain x := h.1 2

end

section

variable (h : K.IsPair x p a b)

include h

@[grind →]
lemma IsPair.mem : p ∈ K.Domain x := h.1 0

@[grind →]
lemma IsPair.mem_left : a ∈ K.Domain x := h.1 1

@[grind →]
lemma IsPair.mem_right : b ∈ K.Domain x := h.1 2

lemma IsPair.mono (hy : x ≼ y) : K.IsPair y p a b := Holds.mono h hy

end

/-! ## Values of the indices -/

section

variable (hK : K ⊧* 𝗛𝗔)

include hK

private lemma computes_kleeneIndex {θ : 𝚺ᴬ₁.Semisentence 2}
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z u u' : M),
      M ⊧/![z, u] θ.val → M ⊧/![z, u'] θ.val → u = u')
    (hz : z ∈ K.Domain x) (hu : u ∈ K.Domain x) (hθ : x ⊩[![z, u]|Empty.elim] θ.valⁱ) :
    K.Computes x (kleeneIndex θ) z u := by
  apply Holds.of_models (φ := θ.val) hK (by simp) _ ⟨forall_mem₂ hz hu, hθ⟩
  intro M _ _ v hv
  obtain ⟨z, u, rfl⟩ : ∃ z u, v = ![z, u] := ⟨v 0, v 1, funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
  simpa using (kleeneApp_kleeneIndex_iff (h M z)).mpr hv

lemma exists_isPair (ha : a ∈ K.Domain x) (hb : b ∈ K.Domain x) : ∃ p, K.IsPair x p a b := by
  have h := Holds.of_models (φ := ⊤) (ψ := “a b. ∃ p, !pairDef.val p a b”) (x := x) (bv := ![a, b])
    hK (by simp) (fun M _ _ v _ ↦ by simp) ⟨forall_mem₂ ha hb, Forces.verum⟩
  obtain ⟨-, p, hp, h⟩ := h
  simp_forces at h
  exact ⟨p, forall_mem₃ hp ha hb, h⟩

lemma Computes.comp (h₁ : K.Computes x e₁ z a) (h₂ : K.Computes x e₂ a u) :
    K.Computes x (comp e₁ e₂) z u := by
  apply computes_kleeneIndex hK _ h₁.mem_left h₂.mem_right
  · simp_forces
    exact ⟨a, h₁.mem_right, h₁.2, h₂.2⟩
  · intro M _ _ z u u'
    simp
    grind

lemma Computes.pair (h₁ : K.Computes x e₁ z a) (h₂ : K.Computes x e₂ z b) (h₃ : K.IsPair x p a b) :
    K.Computes x (KleeneIndex.pair e₁ e₂) z p := by
  apply computes_kleeneIndex hK _ h₁.mem_left h₃.mem
  · simp_forces
    exact ⟨a, h₁.mem_right, b, h₂.mem_right, h₁.2, h₂.2, h₃.2⟩
  · intro M _ _ z u u'
    simp
    grind

lemma IsPair.fst (h : K.IsPair x p a b) : K.Computes x fst p a := by
  apply computes_kleeneIndex hK _ h.mem h.mem_left
  · simp_forces
    exact ⟨b, h.mem_right, h.2⟩
  · intro M _ _ z u u'
    simp
    grind

lemma IsPair.snd (h : K.IsPair x p a b) : K.Computes x snd p b := by
  apply computes_kleeneIndex hK _ h.mem h.mem_right
  · simp_forces
    exact ⟨a, h.mem_left, h.2⟩
  · intro M _ _ z u u'
    simp
    grind

lemma Applies.eval (h : K.Applies x s a u) (hp : K.IsPair x p s a) : K.Computes x eval p u := by
  apply computes_kleeneIndex hK _ hp.mem h.mem_right
  · simp_forces
    exact ⟨s, hp.mem_left, a, hp.mem_right, hp.2, h.2⟩
  · intro M _ _ z u u'
    simp
    grind

lemma Computes.cases (h₀ : K.Computes x e₀ z c)
    (h : K.IsZero x c ∧ K.Computes x e₁ z u ∨ K.IsPositive x c ∧ K.Computes x e₂ z u) :
    K.Computes x (cases e₀ e₁ e₂) z u := by
  have hu : u ∈ K.Domain x := h.elim (fun h ↦ h.2.mem_right) (fun h ↦ h.2.mem_right)
  apply computes_kleeneIndex hK _ h₀.mem_left hu
  · simp_forces
    exact ⟨c, h₀.mem_right, h₀.2, h.imp (fun h ↦ ⟨h.1.2, h.2.2⟩) (fun h ↦ ⟨h.1.2, h.2.2⟩)⟩
  · intro M _ _ z u u'
    simp
    grind

omit hK in
private lemma kleeneApp_kleeneIndex_iff_eq {θ : 𝚺ᴬ₁.Semisentence 2} {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {z u a : M} (h : ∀ u, M ⊧/![z, u] θ.val ↔ u = a) :
    KleeneApp (kleeneIndex θ : M) z u ↔ u = a :=
  (kleeneApp_kleeneIndex_iff fun _ _ hu hu' ↦ ((h _).mp hu).trans ((h _).mp hu').symm).trans (h u)

lemma exists_computes_curry (hz : z ∈ K.Domain x) : ∃ s, K.Computes x (curry e) z s ∧
    ∀ {y : K.World}, x ≼ y → ∀ {p a u}, K.IsPair y p z a → K.Computes y e p u →
      K.Applies y s a u := by
  have he (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z s : M) :
      KleeneApp (curry e : M) z s ↔ s = kleeneSmn (e : M) z :=
    kleeneApp_kleeneIndex_iff_eq (by simp)
  generalize curry e = e' at he
  have h := Holds.of_models (φ := ⊤) (x := x) (bv := ![z])
    (ψ := “z. ∃ s, !(kleeneAppAt e').val z s”) hK (by simp)
    (fun M _ _ v _ ↦ by simp [he]) ⟨by simpa using hz, Forces.verum⟩
  obtain ⟨-, s, hs, h⟩ := h
  simp_forces at h
  have h : K.Computes x e' z s := ⟨forall_mem₂ hz hs, h⟩
  use s, h
  intro y hy p a u h₁ h₂
  replace h := h.mono hy
  have h₃ := Holds.of_models (x := y) (bv := ![z, s, p, a, u])
    (φ := “z s p a u. !(kleeneAppAt e').val z s ∧ !pairDef.val p z a ∧ !(kleeneAppAt e).val p u”)
    (ψ := “z s p a u. !kleeneApp.val s a u”)
    hK (by simp) (fun M _ _ v ↦ by simp +contextual [he]) (by
      constructor
      · simpa [Fin.forall_fin_succ] using
          ⟨h.mem_left, h.mem_right, h₁.mem, h₁.mem_right, h₂.mem_right⟩
      · simp_forces
        exact ⟨h.2, h₁.2, h₂.2⟩)
  replace h₃ := h₃.2
  simp_forces at h₃
  exact ⟨forall_mem₃ h.mem_right h₁.mem_right h₂.mem_right, h₃⟩

lemma exists_computes_inl (ha : a ∈ K.Domain x) :
    ∃ u c, K.Computes x inl a u ∧ K.IsPair x u c a ∧ K.IsZero x c := by
  have he (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a u : M) :
      KleeneApp (inl : M) a u ↔ u = ⟪0, a⟫ := kleeneApp_kleeneIndex_iff_eq (by simp)
  generalize inl = e at he
  have h := (Holds.of_models (φ := ⊤) (x := x) (bv := ![a])
    (ψ := “a. ∃ u c, !(kleeneAppAt e).val a u ∧ !pairDef.val u c a ∧ !(“z. z = 0”) c”)
    hK (by simp) (fun M _ _ v _ ↦ by simp [he]) ⟨by simpa using ha, Forces.verum⟩).2
  simp_forces at h
  obtain ⟨u, hu, c, hc, h₁, h₂, h₃⟩ := h
  exact ⟨u, c, ⟨forall_mem₂ ha hu, h₁⟩, ⟨forall_mem₃ hu hc ha, h₂⟩, by simpa using hc, h₃⟩

lemma exists_computes_inr (ha : a ∈ K.Domain x) :
    ∃ u c, K.Computes x inr a u ∧ K.IsPair x u c a ∧ K.IsPositive x c := by
  have he (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a u : M) :
      KleeneApp (inr : M) a u ↔ u = ⟪1, a⟫ := kleeneApp_kleeneIndex_iff_eq (by simp)
  generalize inr = e at he
  have h := (Holds.of_models (φ := ⊤) (x := x) (bv := ![a])
    (ψ := “a. ∃ u c, !(kleeneAppAt e).val a u ∧ !pairDef.val u c a ∧ !(“z. ¬z = 0”) c”)
    hK (by simp) (fun M _ _ v _ ↦ by simp [he]) ⟨by simpa using ha, Forces.verum⟩).2
  simp_forces at h
  obtain ⟨u, hu, c, hc, h₁, h₂, h₃⟩ := h
  exact ⟨u, c, ⟨forall_mem₂ ha hu, h₁⟩, ⟨forall_mem₃ hu hc ha, h₂⟩, by simpa using hc, h₃⟩

lemma computes_term {ξ : Type*} {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier} {i : Fin n → ℕ}
    {j : ξ → ℕ} (hz : z ∈ K.Domain x) (hi : ∀ k, K.Computes x (i k) z (bv k))
    (hj : ∀ k, K.Computes x (j k) z (fv k)) :
    ∀ t : Semiterm ℒₒᵣ ξ n, K.Computes x (term i j t) z (K.val x bv fv t)
  | #k => hi k
  | &k => hj k
  | .func (arity := 0) f w => by
    have he (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z u : M) :
        KleeneApp (term i j (.func f w) : M) z u ↔
          u = (Semiterm.func f ![] : ClosedSemiterm ℒₒᵣ 1).val ![z] Empty.elim :=
      kleeneApp_kleeneIndex_iff_eq (by simp [Semiterm.val_func, Matrix.empty_eq])
    generalize term i j (.func f w) = e at he
    have h := (Holds.of_models (φ := ⊤) (x := x) (bv := ![z])
      (ψ := (kleeneAppAt e).val ⇜ ![#0, Semiterm.func f ![]])
      hK (by simp) (fun M _ _ v _ ↦ by simp [he, Semiterm.val_func, Matrix.empty_eq])
      ⟨by simpa using hz, Forces.verum⟩).subst
    rw [val_cons, val_cons, val_nil] at h
    have e₁ : K.val x bv fv (.func f w) = K.val x ![z] Empty.elim (.func f ![]) :=
      congrArg ((K.str x).func f) (funext fun i ↦ i.elim0)
    rw [e₁]
    exact h
  | .func (arity := 2) f w => by
    have h₁ := computes_term hz hi hj (w 0)
    have h₂ := computes_term hz hi hj (w 1)
    have he (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z u : M) :
        KleeneApp (term i j (.func f w) : M) z u ↔ ∃ a b, KleeneApp (term i j (w 0) : M) z a ∧
          KleeneApp (term i j (w 1) : M) z b ∧
            u = (Semiterm.func f ![#0, #1]).val ![a, b] Empty.elim := by
      apply (kleeneApp_kleeneIndex_iff _).trans (by simp [Semiterm.val_func])
      simp
      grind
    generalize term i j (.func f w) = e at he
    generalize term i j (w 0) = e₁ at h₁ he
    generalize term i j (w 1) = e₂ at h₂ he
    have h₃ := (Holds.of_models (x := x) (bv := ![z, K.val x bv fv (w 0), K.val x bv fv (w 1)])
      (φ := “z a b. !(kleeneAppAt e₁).val z a ∧ !(kleeneAppAt e₂).val z b”)
      (ψ := (kleeneAppAt e).val ⇜ ![#0, Semiterm.func f ![#1, #2]])
      hK (by simp) (fun M _ _ v ↦ by
        simp [he, Semiterm.val_func]
        grind) (by
        constructor
        · exact forall_mem₃ h₁.mem_left h₁.mem_right h₂.mem_right
        · simp_forces
          exact ⟨h₁.2, h₂.2⟩)).subst
    rw [val_cons, val_cons, val_nil] at h₃
    have e₁ : K.val x bv fv (.func f w) =
        K.val x ![z, K.val x bv fv (w 0), K.val x bv fv (w 1)] Empty.elim (.func f ![#1, #2]) :=
      congrArg ((K.str x).func f) (funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [e₁]
    exact h₃

omit hK in
lemma val_zero_eq {ξ₁ ξ₂ : Type*} {m : ℕ} {bv₁ : Fin n → K.Carrier} {bv₂ : Fin m → K.Carrier}
    {fv₁ : ξ₁ → K.Carrier} {fv₂ : ξ₂ → K.Carrier} :
    K.val x bv₁ fv₁ ‘0’ = K.val x bv₂ fv₂ ‘0’ :=
  congrArg ((K.str x).func _) (funext fun i ↦ i.elim0)

omit hK in
lemma val_succ_eq {ξ₁ ξ₂ : Type*} {fv₁ : ξ₁ → K.Carrier} {fv₂ : ξ₂ → K.Carrier} :
    K.val x ![a] fv₁ ‘#0 + 1’ = K.val x ![a] fv₂ ‘#0 + 1’ := by
  have h : K.val x ![a] fv₁ ‘1’ = K.val x ![a] fv₂ ‘1’ :=
    congrArg ((K.str x).func _) (funext fun i ↦ i.elim0)
  exact congrArg ((K.str x).func _) (funext <| Fin.forall_fin_two.mpr ⟨rfl, h⟩)

lemma isZero_val (hz : z ∈ K.Domain x) {ξ : Type*} {bv : Fin n → K.Carrier} {fv : ξ → K.Carrier} :
    K.IsZero x (K.val x bv fv ‘0’) := by
  have h := (Holds.of_models (φ := ⊤) (x := x) (bv := ![z])
    (ψ := (“z. z = 0” : ArithmeticSemisentence 1) ⇜ ![‘0’])
    hK (by simp) (fun M _ _ v _ ↦ by simp) ⟨by simpa using hz, Forces.verum⟩).subst
  rw [val_cons, val_nil] at h
  rw [val_zero_eq]
  exact h

lemma isSucc_val (ha : a ∈ K.Domain x) {ξ : Type*} {fv : ξ → K.Carrier} :
    K.IsSucc x (K.val x ![a] fv ‘#0 + 1’) a := by
  have h := (Holds.of_models (φ := ⊤) (x := x) (bv := ![a])
    (ψ := (“b a. b = a + 1” : ArithmeticSemisentence 2) ⇜ ![‘#0 + 1’, #0])
    hK (by simp) (fun M _ _ v _ ↦ by simp) ⟨by simpa using ha, Forces.verum⟩).subst
  rw [val_cons, val_cons, val_nil] at h
  rw [val_succ_eq]
  exact h

omit hK in
private lemma kleeneApp_primrec_iff {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {q u : M} :
    KleeneApp (primrec : M) q u ↔ ∃ p c a s, q = ⟪p, c⟫ ∧ p = ⟪a, s⟫ ∧ (c = 0 ∧ u = a ∨
      ∃ c' v w, c = c' + 1 ∧ KleeneApp (primrec : M) ⟪p, c'⟫ w ∧ KleeneApp s c' v ∧
        KleeneApp v w u) := by
  have hθ {n q u : M} :
      M ⊧/![n, q, u] recGraph.val ↔ ∃ p c a s, q = ⟪p, c⟫ ∧ p = ⟪a, s⟫ ∧ (c = 0 ∧ u = a ∨
        ∃ c' v w, c = c' + 1 ∧ KleeneApp n ⟪p, c'⟫ w ∧ KleeneApp s c' v ∧ KleeneApp v w u) := by
    simp [recGraph]
  apply (kleeneApp_kleeneRecursionIndex_iff _).trans hθ
  intro u u' h h'
  obtain ⟨p, c, a, s, rfl, rfl, h⟩ := hθ.mp h
  obtain ⟨p', c', a', s', h₁, h₂, h'⟩ := hθ.mp h'
  obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp h₁
  obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp h₂
  rcases h with ⟨rfl, rfl⟩ | ⟨d, v, w, rfl, hw, hv, hu⟩
  · simpa [eq_comm] using h'
  · rcases h' with ⟨h', -⟩ | ⟨d', v', w', hd, hw', hv', hu'⟩
    · simp at h'
    obtain rfl : d = d' := by simpa using hd
    obtain rfl := hw.functional hw'
    obtain rfl := hv.functional hv'
    exact hu.functional hu'

lemma computes_primrec_zero (hp : K.IsPair x p a s) (hq : K.IsPair x q p c) (hc : K.IsZero x c) :
    K.Computes x primrec q a := by
  have h := (Holds.of_models (x := x) (bv := ![q, p, a, s, c])
    (φ := “q p a s c. !pairDef.val p a s ∧ !pairDef.val q p c ∧ !(“z. z = 0”) c”)
    (ψ := (kleeneAppAt primrec).val ⇜ ![#0, #2])
    hK (by simp) (fun M _ _ v ↦ by
      simp
      grind [kleeneApp_primrec_iff]) (by
      constructor
      · simpa [Fin.forall_fin_succ] using ⟨hq.mem, hp.mem, hp.mem_left, hp.mem_right, hq.mem_right⟩
      · simp_forces
        exact ⟨hp.2, hq.2, hc.2⟩)).subst
  rwa [val_cons, val_cons, val_nil] at h

lemma computes_primrec_succ (hp : K.IsPair x p a s) (hq : K.IsPair x q p c)
    (hq' : K.IsPair x q' p c') (hc : K.IsSucc x c' c) (hw : K.Computes x primrec q w)
    (hv : K.Applies x s c v) (hu : K.Applies x v w u) : K.Computes x primrec q' u := by
  have h := (Holds.of_models (x := x) (bv := ![q, p, a, s, c, q', c', w, v, u])
    (φ := “q p a s c q' c' w v u. !pairDef.val p a s ∧ !pairDef.val q p c ∧
      !pairDef.val q' p c' ∧ !(“b a. b = a + 1”) c' c ∧ !(kleeneAppAt primrec).val q w ∧
        !kleeneApp.val s c v ∧ !kleeneApp.val v w u”)
    (ψ := (kleeneAppAt primrec).val ⇜ ![#5, #9])
    hK (by simp) (fun M _ _ v ↦ by
      simp
      grind [kleeneApp_primrec_iff]) (by
      constructor
      · simpa [Fin.forall_fin_succ] using
          ⟨hq.mem, hp.mem, hp.mem_left, hp.mem_right, hq.mem_right, hq'.mem, hq'.mem_right,
            hw.mem_right, hv.mem_right, hu.mem_right⟩
      · simp_forces
        exact ⟨hp.2, hq.2, hq'.2, hc.2, hw.2, hv.2, hu.2⟩)).subst
  rwa [val_cons, val_cons, val_nil] at h

end

lemma val_numeral {ξ : Type*} {m : ℕ} {bv : Fin m → K.Carrier} {fv : ξ → K.Carrier} :
    K.val x bv fv ↑e = K.val x ![] Empty.elim ↑e := by
  simp [val, Semiterm.Operator.operator, Matrix.empty_eq, Empty.eq_elim]

lemma computes_iff_applies {ξ : Type*} {fv : ξ → K.Carrier} (ha : a ∈ K.Domain x) :
    K.Computes x e a u ↔ K.Applies x (K.val x ![] fv ↑e) a u := by
  have h₁ : (kleeneAppAt e).val = kleeneApp.val ⇜ ![↑e, #0, #1] := by
    simp only [kleeneAppAt, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  have h₂ : K.val x ![a, u] Empty.elim ↑e = K.val x ![] fv ↑e := by
    rw [val_numeral, val_numeral (fv := fv)]
  have h₃ : K.val x ![] fv ↑e ∈ K.Domain x := by
    rw [val_numeral, ← val_numeral (bv := ![a]) (fv := Empty.elim)]
    exact val_mem (by simpa using ha) (fun i : Empty ↦ i.elim) _
  rw [Computes, Applies, h₁]
  generalize kleeneApp.val = φ
  have h (hu : u ∈ K.Domain x) := Forces.toIntuitionistic_subst (x := x) (bv := ![a, u])
    (φ := φ) (t := ![↑e, #0, #1]) fun i ↦ stable_of_mem (forall_mem₂ ha hu) (fun i ↦ i.elim) _
  rw [val_cons, val_cons, val_cons, val_nil, h₂] at h
  constructor
  · intro h'
    have hu := h'.1 1
    exact ⟨forall_mem₃ h₃ ha hu, (h hu).mp h'.2⟩
  · intro h'
    have hu := h'.1 2
    exact ⟨forall_mem₂ ha hu, (h hu).mpr h'.2⟩

end Kripke.Structure

end FFL.FirstOrder
