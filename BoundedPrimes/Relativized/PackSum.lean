import BoundedPrimes.Relativized.Totals

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSectionVars false

section PackSum

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}

theorem Brief.pack (l : Brief m) (r : Brief n) (df : Graph₁ f) :
    total (m*n) f = total n (fun j => total m (fun i => f (i+m*j))) := by
  obtain ⟨u,h,e⟩ := (l.mul r).tot df
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := df.1
  have := df.2
  have := h.bounded
  have := h.formula
  have db : Graph₁ (fun j => u (m*j)) := by definability
  symm
  apply Sums.total_eq
  refine ⟨fun j => u (m*j),⟨db.1,db.2,by simp [h.zero],?_⟩,e⟩
  intro j hj
  have top : m*(j+1) ≤ m*n := Arithmetic.mul_le_mul_left (succ_le_iff_lt.mpr hj)
  rw [mul_add,mul_one] at top
  rw [mul_add,mul_one]
  have line : Graph₁ (fun i => f (i+m*j)) := by definability
  exact sum_append (h.restrict top).sums (h.restrict (le_self_add.trans top)).sums
    ((l.tot line).congr fun i _ => congrArg f (add_comm _ _))

lemma low_pack (hi : a < m) (j : V) : (a+m*j)%m = a := by
  rw [add_comm,mul_comm m,mod_mul_add_of_lt _ _ hi]

lemma high_pack (hi : a < m) (j : V) : (a+m*j)/m = j := by
  rw [div_add_mul_self' _ _ ((Arithmetic.zero_le a).trans_lt hi),div_eq_zero_of_lt _ hi,zero_add]

theorem Brief.unpack (l : Brief m) (r : Brief n) (df : Graph₁ f)
    {q : V → V → V} (dq : Graph₂ q)
    (e : ∀ i < m, ∀ j < n, f (i+m*j) = q j i) :
    total (m*n) f = total n (fun j => total m (q j)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  rw [l.pack r df]
  apply r.identify (l.family dq)
  intro j hj
  symm
  apply l.identify (f := fun i => q j i) (by definability)
  exact fun i hi => (e i hi j hj).symm

end PackSum

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
