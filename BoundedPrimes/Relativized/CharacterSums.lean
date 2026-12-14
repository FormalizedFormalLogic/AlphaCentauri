import BoundedPrimes.Relativized.Polynomials

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section Character

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p u u' v x y : V}

namespace WordField

variable (F : WordField p)

theorem solve_mul (hx : x < p) (ne : x ≠ 0) (hy : y < p) :
    ∃! v, v < p ∧ F.mul x v = y := by
  let X : FieldWord p := ⟨x, hx⟩
  let Y : FieldWord p := ⟨y, hy⟩
  obtain ⟨r, hr⟩ := F.algebra.inverse X (fun e => ne (congrArg Subtype.val e))
  let v := F.closed.times r Y
  have e : F.closed.times X v = Y := by
    unfold v
    rw [← F.algebra.assocM, hr, F.algebra.mc, F.algebra.mi]
  have ok : F.mul x v = y := congrArg Subtype.val e
  exact ⟨_, ⟨v.2, ok⟩, fun _ h => F.cancel hx h.1 v.2 ne (h.2.trans ok.symm)⟩

noncomputable def charBit (u v : V) := digit 0 (F.mul u v)

theorem char_defined : Graph₂ F.charBit := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold charBit
  definability

instance char_bounded : Bounded₂ F.charBit := F.char_defined.1
instance char_formula : Relativized.level.DefinableFunction₂ F.charBit := F.char_defined.2

lemma char_linear (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit (fieldAdd p u u') v = 1 ↔ F.charBit u v ≠ F.charBit u' v := by
  have hp := exponential_of_pow2 F.pow
  have pos : 0 < log p := lt_of_not_ge fun h => by
    rw [le_antisymm h (Arithmetic.zero_le _)] at hp
    exact F.closed.size.ne (Exponential.uniq (by simp : Exponential (0 : V) 1) hp)
  have e : F.mul (fieldAdd p u u') v = fieldAdd p (F.mul u v) (F.mul u' v) :=
    congrArg Subtype.val (F.algebra.dist' ⟨u,hu⟩ ⟨u',hu'⟩ ⟨v,hv⟩)
  unfold charBit
  rw [e]
  exact (field_add_spec hp (F.closed.mul_lt _ hu _ hv) _).2 0 pos

lemma char_equal (hu : u < p) (hu' : u' < p) (hv : v < p) :
    F.charBit u v = F.charBit u' v ↔ F.mul (fieldAdd p u u') v % 2 = 0 := by
  have e := F.char_linear hu hu' hv
  unfold charBit at *
  rw [digit_eq (by simp : Exponential (0 : V) 1), div_one] at e
  have small : F.mul (fieldAdd p u u') v % 2 ≤ 1 := by
    apply lt_succ_iff_le.mp
    rw [one_add_one_eq_two]
    exact mod_lt _ zero_lt_two
  rcases le_one_iff_eq_zero_or_one.mp small with z | z <;> simp [z] at e ⊢ <;> exact e

end WordField

end Character

section CharacterBalance

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p u u' X : V} {d : ℕ}

namespace WordField

variable (F : WordField p)

theorem character_balance (room : CountRoom X d) (short : p ≤ (log X)^d)
    (hu : u < p) (hu' : u' < p) (ne : u ≠ u') :
    CountOf p (fun v => F.charBit u v = F.charBit u' v) (p/2) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let a := fieldAdd p u u'
  have ha := F.closed.add_lt u hu u' hu'
  have nz : a ≠ 0 := fun h =>
    F.algebra.sum_ne (a := ⟨u,hu⟩) (b := ⟨u',hu'⟩)
      (fun e => ne (congrArg Subtype.val e)) (Subtype.ext h)
  let G := fun i v => F.mul a v = 2*i
  have dg : Relativized.level.DefinableRel G := by unfold G; definability
  have half := F.pow.two_mul_div_two F.closed.size.ne'
  apply count_image (G := G) room ((div_le p 2).trans short) short
  · intro i hi
    exact F.solve_mul ha nz ((mul_lt_mul_of_pos_left hi zero_lt_two).trans_eq half)
  · intro i _ v hv h
    apply (F.char_equal hu hu' hv).mpr
    change F.mul a v % 2 = 0
    rw [show F.mul a v = 2*i from h, mod_mul_self_right]
  · intro v hv e
    have z : F.mul a v % 2 = 0 := (F.char_equal hu hu' hv).mp e
    have eq := div_add_mod (F.mul a v) 2
    rw [z, add_zero] at eq
    refine ⟨F.mul a v/2, ⟨?_, eq.symm⟩, ?_⟩
    · apply (mul_lt_mul_iff_right₀ zero_lt_two).mp
      rw [eq, half]
      exact F.closed.mul_lt _ ha _ hv
    · rintro i ⟨_, hi⟩
      change F.mul a v = 2*i at hi
      rw [hi, div_mul_right _ zero_lt_two]

end WordField

end CharacterBalance

section PolynomialCharacter

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {p w K n a b t X r : V} {d : ℕ}

lemma count_tail {P : V → Prop} [Relativized.level.DefinablePred P] (room : CountRoom X d)
    (short : p ≤ (log X)^d) (pos : 1 ≤ p) (h : CountOf p P r) :
    ∃ k ≤ r, CountOf (p-1) (fun t => P (1+t)) k := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have dt : Relativized.level.DefinablePred (fun t => P (1+t)) := by definability
  obtain ⟨k, hk, _⟩ := count_exists (P := fun t => P (1+t)) room ((sub_le_self p 1).trans short)
  obtain ⟨j, hj, _⟩ := count_exists (P := P) room (pos.trans short)
  have whole : CountOf (1+(p-1)) P r := by rwa [add_comm, sub_add_self_of_le pos]
  have e := sum_append whole hj hk
  exact ⟨k, e.symm ▸ (show k ≤ j+k from le_add_self), hk⟩

namespace WordField

variable (F : WordField p)

def SameChar (w K n a b t v : V) : Prop :=
  ∃ x < p, ∃ y < p, F.Evaluates w K n a t x ∧ F.Evaluates w K n b t y ∧
    F.charBit x v = F.charBit y v

instance same_char_defined (w K n : V) : Relativized.level.DefinableRel₄ (F.SameChar w K n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold SameChar
  definability

theorem character_row (hp : Exponential w p) (hK : Exponential (w*n) K)
    (room : CountRoom X d) (short : p ≤ (log X)^d) (ht : t < p) (a b : V) :
    CountOf p (F.SameChar w K n a b t) (p/2 + p/2*truthBit (F.Common w K n a b t)) := by
  obtain ⟨x, ⟨hx, ex⟩, ux⟩ := F.evaluate_unique hp hK le_rfl ht a
  obtain ⟨y, ⟨hy, ey⟩, uy⟩ := F.evaluate_unique hp hK le_rfl ht b
  have eq (v : V) : F.SameChar w K n a b t v ↔ F.charBit x v = F.charBit y v := by
    constructor
    · rintro ⟨i, hi, j, hj, ei, ej, e⟩
      rwa [ux i ⟨hi,ei⟩, uy j ⟨hj,ej⟩] at e
    · exact fun e => ⟨x, hx, y, hy, ex, ey, e⟩
  have common : F.Common w K n a b t ↔ x = y := by
    constructor
    · rintro ⟨i, hi, ei, ej⟩
      exact (ux i ⟨hi,ei⟩).symm.trans (uy i ⟨hi,ej⟩)
    · rintro rfl
      exact ⟨x, hx, ex, ey⟩
  by_cases ne : x = y
  · have all : Sums p (fun _ => 1) p := by simpa using sum_constant p 1
    have size : p/2+p/2*truthBit (F.Common w K n a b t) = p := by
      rw [show (truthBit (F.Common w K n a b t) : V) = 1 from by simp [truthBit, common, ne],
        mul_one, ← two_mul, F.pow.two_mul_div_two F.closed.size.ne']
    rw [size]
    exact all.congr (fun v _ => by simp [truthBit, eq, ne])
  · have size : p/2+p/2*truthBit (F.Common w K n a b t) = p/2 := by simp [truthBit, common, ne]
    rw [size]
    exact Sums.congr (F.character_balance room short hx hy ne) (fun v _ => by rw [eq])

end WordField

end PolynomialCharacter

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
