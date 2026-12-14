import BoundedPrimes.FourSquares.Slots
import BoundedPrimes.RelationalPigeonhole

/-! The 6p-to-5p contradiction. Only the graph of the compression needs definability. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {p a b c d x y z u v w i j k m n r s t : V}


def Routing (p a z : V) : Prop :=
  (∃ i < 4, ∃ x < p, ∃ s < p, a=i*p+x ∧ Signed p x s ∧ z=i*p+s) ∨
  (∃ i < 2, ∃ x < p, a=4*p+(i*p+x) ∧ Extra p i x z)

lemma routing_defined (p : V) : 𝚺ᴬ₀.DefinableRel (Routing p) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have : 𝚺ᴬ₀.DefinableRel₃ (Extra p) := by
    unfold Extra Side Hole
    definability
  unfold Routing Signed
  definability

lemma routing_total (hp : IsPrime p) (odd : 2 < p) (bad : Missing p)
    (la : a < 6*p) : ∃ z < 5*p, Routing p a z := by
  have pos := zero_lt_one.trans hp.1
  rcases lt_or_ge a (4*p) with lt|le
  · have l := mod_lt a pos
    obtain ⟨s,ls,h⟩ := signed_exists hp odd (a%p)
    have r := div_lt_of_lt_mul lt
    have lim : 4*p ≤ 5*p := by rw [show 5*p=4*p+p by grind only]; exact le_self_add
    exact ⟨_,(stripe_lt r ls).trans_le lim,
      .inl ⟨a/p,r,a%p,l,s,ls,by rw [mul_comm,div_add_mod],h,rfl⟩⟩
  obtain ⟨b,rfl⟩ := le_iff_exists_add.mp le
  rw [show 6*p=4*p+2*p by grind only] at la
  have lb := (add_lt_add_iff_left _).mp la
  have r := div_lt_of_lt_mul lb
  obtain ⟨z,lz,h⟩ := extra_total hp odd bad r (b%p)
  exact ⟨z,lz,.inr ⟨b/p,r,b%p,mod_lt b pos,by rw [mul_comm (b/p),div_add_mod],h⟩⟩

lemma routing_disjoint (hp : IsPrime p) (odd : 2 < p) (bad : Missing p)
    (f : Routing p a z) (g : Routing p b z) : a=b := by
  rcases f with ⟨i,hi,x,lx,s,ls,rfl,h,eq⟩|⟨i,hi,x,lx,rfl,h⟩ <;>
      rcases g with ⟨k,hk,y,ly,t,lt,rfl,w,et⟩|⟨k,hk,y,ly,rfl,w⟩
  · obtain ⟨rfl,rfl⟩ := stripe_unique ls lt (eq.symm.trans et)
    rw [Signed.unique hp bad lx ly h w]
  · exact (base_extra hp bad hi lx ls h (eq ▸ w)).elim
  · exact (base_extra hp bad hk ly lt w (et ▸ h)).elim
  · obtain ⟨rfl,rfl⟩ := extra_unique hp odd hi hk lx ly h w
    rfl

theorem six_into_five (hp : IsPrime p) (odd : 2 < p) (bad : Missing p) :
    ∃ f, Compression (6*p) (5*p) f :=
  relational_compression (routing_defined p) (fun _ l => routing_total hp odd bad l)
    (fun _ _ _ _ _ _ => routing_disjoint hp odd bad)

theorem minus_one (hp : IsPrime p) (odd : 2 < p) :
    ∃ x y : V, p ∣ x*x+y*y+1 := by
  by_contra fail
  have bad : Missing p := fun x y h => fail ⟨x,y,h⟩
  obtain ⟨_,cf⟩ := six_into_five hp odd bad
  have h := weak_pigeonhole cf (standard_brief 6)
  rw [Nat.cast_ofNat] at h
  have impossible : (6+1)*(5*p) < 6*(6*p) := calc
    _ < (6+1)*(5*p)+p := lt_add_of_pos_right _ (zero_lt_one.trans hp.1)
    _ = _ := by grind only
  exact impossible.not_ge h

end FFL.FirstOrder.Arithmetic.BoundedPrimes.FourSquares
