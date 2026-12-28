module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Computable
public import AlphaCentauri.FirstOrder.Tarski.RecursiveSaturation
public import AlphaCentauri.ToMathlib.Computability.Halting
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Ideal

/-!
# Homogeneity of structures

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder

open Encodable Semiformula Tarski.Structure

variable {L : Language} {M N : Type*} [Tarski.Structure L M] [Tarski.Structure L N] {k l : ℕ}

/-! ## Types of tuples -/

variable (L) in
/-- The type of the tuple `a`: the formulas without parameters which `a` satisfies. -/
def typeOf (a : Fin k → M) : FirstOrder.Type L Empty k := {φ | φ.Evalb a}

section

variable {a : Fin k → M} {b : Fin k → N}

@[simp]
lemma mem_typeOf {φ : Semisentence L k} : φ ∈ typeOf L a ↔ φ.Evalb a := Iff.rfl

lemma «Type».realizedBy_iff_subset_typeOf {p : FirstOrder.Type L Empty k} :
    p.RealizedBy Empty.elim a ↔ p ⊆ typeOf L a := Iff.rfl

lemma typeOf_eq_typeOf_iff :
    typeOf L a = typeOf L b ↔ ∀ φ : Semisentence L k, φ.Evalb a ↔ φ.Evalb b :=
  Set.ext_iff

lemma typeOf_comp_congr (h : typeOf L a = typeOf L b) (f : Fin l → Fin k) :
    typeOf L (a ∘ f) = typeOf L (b ∘ f) := by
  apply typeOf_eq_typeOf_iff.mpr
  intro φ
  simpa [eval_substs, Function.comp_def] using
    typeOf_eq_typeOf_iff.mp h (φ ⇜ fun i ↦ (#(f i) : ClosedSemiterm L k))

lemma typeOf_iso_comp (h : M ≃ₛ[L] N) (a : Fin k → M) : typeOf L (h ∘ a) = typeOf L a := by
  apply typeOf_eq_typeOf_iff.mpr
  intro φ
  exact (ElementaryEquiv.eval_iff_of_equiv (Equiv.ofBijective h h.toFun_bij) nofun
    (fun _ ↦ rfl) (fun r v _ hv ↦ funext hv ▸ (EmbeddingClass.rel h r v).symm)
    (fun f v _ hv ↦ funext hv ▸ HomClass.func h f v) φ).symm

end

/-! ## Homogeneous structures -/

variable (L M) in
/-- For any two finite tuples of the same type, every extension of the first by one element has the
type of some extension of the second.
- [Kay91] -/
def OmegaHomogeneous : Prop :=
  ∀ (k : ℕ) (a b : Fin k → M), typeOf L a = typeOf L b →
    ∀ c, ∃ d, typeOf L (c :> a) = typeOf L (d :> b)

variable (L M) in
/-- For any two finite tuples of the same type, some automorphism maps the first to the second.
Some authors call this strongly `ω`-homogeneous.
- [Kay91] -/
def Homogeneous : Prop :=
  ∀ (k : ℕ) (a b : Fin k → M), typeOf L a = typeOf L b → ∃ h : M ≃ₛ[L] M, ∀ i, h (a i) = b i

lemma Homogeneous.omegaHomogeneous (hM : Homogeneous L M) : OmegaHomogeneous L M := by
  intro k a b hab c
  obtain ⟨h, hh⟩ := hM k a b hab
  use h c
  rw [← typeOf_iso_comp h (c :> a), Matrix.comp_vecCons'']
  congr
  exact funext hh

section backAndForth

variable [L.Eq] [Tarski.Structure.Eq L M] [Tarski.Structure.Eq L N]

/-- A surjection which preserves the types of finite tuples, as an isomorphism. -/
def isoOfTypeOfComp (h : M → N) (hh : ∀ (k : ℕ) (v : Fin k → M), typeOf L (h ∘ v) = typeOf L v)
    (hs : Function.Surjective h) : M ≃ₛ[L] N :=
  have hh {k : ℕ} (v : Fin k → M) (φ : Semisentence L k) : φ.Evalb (h ∘ v) ↔ φ.Evalb v :=
    typeOf_eq_typeOf_iff.mp (hh k v) φ
  have hi : Function.Injective h := by
    intro x y hxy
    simpa [hxy] using hh ![x, y] “x y. x = y”
  have hr {k : ℕ} (r : L.Rel k) (v : Fin k → M) : rel r (h ∘ v) ↔ rel r v := by
    simpa [Function.comp_def] using hh v (.rel r fun i ↦ #i)
  { toFun := h
    func' f v := by
      simpa [Function.comp_def] using
        (hh (func f v :> v) “#0 = !!(.func f fun i ↦ #i.succ)”).mpr (by simp [Function.comp_def])
    rel' r v := (hr r v).mpr
    toFun_inj := hi
    rel_inv' r v := (hr r v).mp
    toFun_bij := ⟨hi, hs⟩ }

@[simp]
lemma coe_isoOfTypeOfComp {h : M → N}
    (hh : ∀ (k : ℕ) (v : Fin k → M), typeOf L (h ∘ v) = typeOf L v) (hs : Function.Surjective h) :
    ⇑(isoOfTypeOfComp h hh hs) = h := rfl

variable (L M N) in
/-- A pair of finite tuples of the same type, ordered by extension. -/
private structure TypePair where
  {k : ℕ}
  left : Fin k → M
  right : Fin k → N
  typeOf_eq : typeOf L left = typeOf L right

private instance : Preorder (TypePair L M N) where
  le p q := ∃ f : Fin p.k → Fin q.k, p.left = q.left ∘ f ∧ p.right = q.right ∘ f
  le_refl p := ⟨id, rfl, rfl⟩
  le_trans := by
    rintro p q r ⟨f, h₁, h₂⟩ ⟨g, h₃, h₄⟩
    exact ⟨g ∘ f, by simp [h₁, h₃, Function.comp_assoc], by simp [h₂, h₄, Function.comp_assoc]⟩

/-- Countable structures are isomorphic if every pair of finite tuples of the same type can be
extended by any element on either side. -/
lemma exists_iso_of_back_and_forth [Countable M] [Countable N]
    (hf : ∀ (k : ℕ) (a : Fin k → M) (b : Fin k → N), typeOf L a = typeOf L b →
      ∀ c, ∃ d, typeOf L (c :> a) = typeOf L (d :> b))
    (hb : ∀ (k : ℕ) (b : Fin k → N) (a : Fin k → M), typeOf L b = typeOf L a →
      ∀ d, ∃ c, typeOf L (d :> b) = typeOf L (c :> a))
    {a : Fin k → M} {b : Fin k → N} (hab : typeOf L a = typeOf L b) :
    ∃ h : M ≃ₛ[L] N, ∀ i, h (a i) = b i := by
  let D : M ⊕ N → Order.Cofinal (TypePair L M N)
    | .inl c => {
      carrier := {p | c ∈ Set.range p.left}
      isCofinal p := by
        obtain ⟨d, hd⟩ := hf _ _ _ p.typeOf_eq c
        exact ⟨⟨_, _, hd⟩, ⟨0, rfl⟩, Fin.succ, rfl, rfl⟩ }
    | .inr d => {
      carrier := {p | d ∈ Set.range p.right}
      isCofinal p := by
        obtain ⟨c, hc⟩ := hb _ _ _ p.typeOf_eq.symm d
        exact ⟨⟨_, _, hc.symm⟩, ⟨0, rfl⟩, Fin.succ, rfl, rfl⟩ }
  have : Encodable (M ⊕ N) := Encodable.ofCountable _
  let p₀ : TypePair L M N := ⟨a, b, hab⟩
  let I := Order.idealOfCofinals p₀ D
  have hp₀ : p₀ ∈ I := Order.mem_idealOfCofinals p₀ D
  let R (x : M) (y : N) : Prop := ∃ p ∈ I, ∃ i, p.left i = x ∧ p.right i = y
  have hR {k : ℕ} {v : Fin k → M} {w : Fin k → N} (h : ∀ i, R (v i) (w i)) :
      typeOf L v = typeOf L w := by
    choose p hp i hv hw using h
    have : Nonempty I := ⟨⟨p₀, hp₀⟩⟩
    obtain ⟨⟨q, _⟩, hq⟩ := I.directed.directed_val.finite_le fun j ↦ (⟨p j, hp j⟩ : I)
    choose f hf₁ hf₂ using hq
    convert typeOf_comp_congr q.typeOf_eq fun j ↦ f j (i j) using 2 <;> funext j
    · simpa [hv] using congrFun (hf₁ j) (i j)
    · simpa [hw] using congrFun (hf₂ j) (i j)
  have hu {x : M} {y z : N} (hy : R x y) (hz : R x z) : y = z := by
    have := hR (v := ![x, x]) (w := ![y, z]) (by simp [Fin.forall_fin_two, hy, hz])
    simpa using (typeOf_eq_typeOf_iff.mp this “x y. x = y”).mp (by simp)
  have hl (x : M) : ∃ y, R x y := by
    obtain ⟨p, ⟨i, hi⟩, hp⟩ := Order.cofinal_meets_idealOfCofinals p₀ D (.inl x)
    exact ⟨_, p, hp, i, hi, rfl⟩
  choose h hh using hl
  use isoOfTypeOfComp h (fun _ v ↦ (hR fun i ↦ hh (v i)).symm) <| by
    intro y
    obtain ⟨p, ⟨i, hi⟩, hp⟩ := Order.cofinal_meets_idealOfCofinals p₀ D (.inr y)
    exact ⟨_, hu (hh _) ⟨p, hp, i, rfl, hi⟩⟩
  exact fun i ↦ hu (hh _) ⟨p₀, hp₀, i, rfl, rfl⟩

/-- A countable `ω`-homogeneous structure is homogeneous.
- [Kay91] -/
theorem OmegaHomogeneous.homogeneous [Countable M] (hM : OmegaHomogeneous L M) :
    Homogeneous L M :=
  fun _ _ _ ↦ exists_iso_of_back_and_forth hM hM

end backAndForth

/-! ## Recursively saturated structures -/

section

variable [L.Encodable] [L.Primcodable]

/-- Over a recursively saturated structure, a pair of tuples of the same type can be extended by an
element on the left if the type of the extended tuple is realized on the right.
- [Kay91] -/
lemma RecursivelySaturated.exists_typeOf_vecCons_eq (hN : RecursivelySaturated L N)
    {a : Fin k → M} {b : Fin k → N} (hab : typeOf L a = typeOf L b) {c : M}
    (hc : typeOf L (c :> a) ∈ Set.range (typeOf L (M := N) (k := k + 1))) :
    ∃ d, typeOf L (c :> a) = typeOf L (d :> b) := by
  classical
  obtain ⟨e, he⟩ := hc
  let F (φ : Semisentence L (k + 1)) : Semiformula L (Fin (k + 1 + k)) 1 :=
    Rew.bind (fun i ↦ &(i.castAdd k)) Empty.elim ▹ ∼φ ⋎
      Rew.bind (#0 :> fun i ↦ &(i.natAdd (k + 1))) Empty.elim ▹ φ
  have hF (φ : Semisentence L (k + 1)) (d : N) :
      (F φ).Eval ![d] (Fin.append e b) ↔ (φ.Evalb e → φ.Evalb (d :> b)) := by
    simp [F, eval_rew, Function.comp_def, Matrix.comp_vecCons', imp_iff_not_or, Empty.eq_elim]
  have hp : REPred (· ∈ encode '' Set.range F) := by
    have hF : Computable F := primrec₂_or.to_comp.comp
      ((computable_rew _).comp computable_neg) (computable_rew _)
    apply (ComputablePred.rePred_exists (p := fun n φ ↦ encode (F φ) = n) _).of_eq (by simp)
    exact ComputablePred.computable_iff.mpr ⟨_, Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp <| hF.comp .snd) .fst, by simp⟩
  obtain ⟨d, hd⟩ := hN.realized_of_rePred (b := Fin.append e b) hp <| by
    intro s hs
    obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.mp (Set.image_univ ▸ hs)
    let χ : Semisentence L (k + 1) := ⋀(t.filter (·.Evalb e)).toList
    have hχ : (∃¹ χ).Evalb a := by
      simpa [χ] using ⟨c, fun φ _ hφ ↦ (typeOf_eq_typeOf_iff.mp he φ).mp hφ⟩
    obtain ⟨d, hd⟩ : ∃ d, ∀ φ ∈ t, φ.Evalb e → φ.Evalb (d :> b) := by
      simpa [χ] using (typeOf_eq_typeOf_iff.mp hab _).mp hχ
    use ![d]
    simpa [«Type».RealizedBy, hF] using hd
  use d 0
  have h (φ : Semisentence L (k + 1)) : φ.Evalb e → φ.Evalb (d 0 :> b) :=
    (hF φ (d 0)).mp <| Matrix.fun_eq_vec_one (v := d) ▸ hd _ ⟨φ, rfl⟩
  rw [← he]
  apply typeOf_eq_typeOf_iff.mpr
  intro φ
  exact ⟨h φ, by simpa using mt (h (∼φ))⟩

/-- Every recursively saturated structure for a recursive language is `ω`-homogeneous.
- [Kay91] -/
theorem RecursivelySaturated.omegaHomogeneous (hM : RecursivelySaturated L M) :
    OmegaHomogeneous L M :=
  fun _ _ _ hab _ ↦ hM.exists_typeOf_vecCons_eq hab ⟨_, rfl⟩

/-- Two countable recursively saturated structures for a recursive language are isomorphic if and
only if they realize the same types of finite tuples. The types of the empty tuple are the theories
of the structures.
- [Kay91] -/
theorem RecursivelySaturated.nonempty_iso_iff [L.Eq] [Tarski.Structure.Eq L M]
    [Tarski.Structure.Eq L N] [Countable M] [Countable N] (hM : RecursivelySaturated L M)
    (hN : RecursivelySaturated L N) :
    Nonempty (M ≃ₛ[L] N) ↔
      ∀ k, Set.range (typeOf L (k := k) (M := M)) = Set.range (typeOf L (k := k) (M := N)) := by
  constructor
  · rintro ⟨h⟩ k
    rw [← h.toFun_bij.2.comp_left.range_comp]
    exact congrArg Set.range <| funext fun a ↦ (typeOf_iso_comp h a).symm
  · intro h
    replace h {k : ℕ} (p : FirstOrder.Type L Empty k) :
        p ∈ Set.range (typeOf L (M := M)) ↔ p ∈ Set.range (typeOf L (M := N)) := by rw [h k]
    obtain ⟨b, hb⟩ := (h (typeOf L ![])).mp ⟨_, rfl⟩
    obtain ⟨e, -⟩ := exists_iso_of_back_and_forth
      (fun _ _ _ hab _ ↦ hN.exists_typeOf_vecCons_eq hab <| (h _).mp ⟨_, rfl⟩)
      (fun _ _ _ hab _ ↦ hM.exists_typeOf_vecCons_eq hab <| (h _).mpr ⟨_, rfl⟩) hb.symm
    exact ⟨e⟩

end

end FFL.FirstOrder
