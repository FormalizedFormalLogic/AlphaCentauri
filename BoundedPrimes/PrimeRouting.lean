import BoundedPrimes.SlotTransport

/-! Separate the marked rows from the transported slots. Either output recovers both input coordinates. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


theorem transport_unique (pos : 0 < x) (li : i < a) (lr : r < a)
    (c : Transport a x i j z) (c' : Transport a x r s z) : i=r ∧ j=s := by
  obtain ⟨p,_,v,_,M,_,h,lh,k,_,d,ld,N,_,t,e,f,w,u,g⟩ := c
  obtain ⟨q,_,v',_,M',_,h',lh',k',_,d',ld',N',_,t',e',f',w',u',g'⟩ := c'
  obtain ⟨eq,slot⟩ := stripe_unique (carried_bound u w.1 ld lh) (carried_bound u' w'.1 ld' lh')
    (g.symm.trans g')
  have ed : d=d' := by
    rw [← sub_add_self_of_le (pos_iff_one_le.mp w.1),eq,sub_add_self_of_le (pos_iff_one_le.mp w'.1)]
  subst d'
  obtain ⟨rfl,rfl,rfl⟩ := prime_slot_injective w.1 u u' lh lh' slot
  have ek := f.unique f'
  subst k'
  have ei := w.unique (t.2.2.1.step t.1).1 li lr w'
  subst r
  have em := t.2.1.unique (pos.trans_le le_self_add) t'.2.1
  subst M'
  exact ⟨rfl,e.trans e'.symm⟩

noncomputable def boundary (a : V) : V := (a/2+1)*(9*log a)

def MarkCode (a x i j y : V) : Prop :=
  ∃ p ≤ a, IsPrime p ∧ FirstRow a x p i ∧
    ∃ c ≤ a/2, PrimeCode p c ∧ y=c*(9*log a)+j

def Route (a x i j y : V) : Prop :=
  MarkCode a x i j y ∨ ∃ z < a*(2*log a), Transport a x i j z ∧ y=boundary a+z

lemma route_defined (a x : V) : 𝚺ᴬ₀.DefinableRel₃ (Route a x) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := first_defined a x
  have := transport_defined a x
  unfold Route MarkCode PrimeCode boundary
  definability

lemma MarkCode.lt (m : MarkCode a x i j y) (l : j < 9*log a) : y < boundary a := by
  obtain ⟨_,_,_,_,_,lc,_,rfl⟩ := m
  exact stripe_lt (lt_succ_iff_le.mpr lc) l

lemma MarkCode.unique (m : MarkCode a x i j y) (n : MarkCode a x r s y)
    (lj : j < 9*log a) (ls : s < 9*log a) : i=r ∧ j=s := by
  obtain ⟨p,_,_,fp,c,_,pc,eq⟩ := m
  obtain ⟨q,_,_,fq,t,_,qt,et⟩ := n
  obtain ⟨ec,ej⟩ := stripe_unique lj ls (eq.symm.trans et)
  subst t
  have ep := pc.unique qt
  subst q
  exact ⟨fp.unique fq,ej⟩

theorem route_unique (pos : 0 < x) (li : i < a) (lr : r < a)
    (lj : j < 9*log a) (ls : s < 9*log a)
    (m : Route a x i j y) (n : Route a x r s y) : i=r ∧ j=s := by
  rcases m with m|⟨z,_,u,e⟩ <;> rcases n with n|⟨z',_,v,e'⟩
  · exact m.unique n lj ls
  · exact (m.lt lj).not_ge (le_self_add.trans_eq e'.symm) |>.elim
  · exact (n.lt ls).not_ge (le_self_add.trans_eq e.symm) |>.elim
  · have eq := add_left_cancel (e.symm.trans e')
    subst z'
    exact transport_unique pos li lr u v

theorem route_exists (pos : 0 < x) (li : i < a) (lj : j < 9*log a)
    (room : 9*log a ≤ log (x+i)) (size : ∀ p ≤ x+i, IsPrime p → p ≤ a) :
    ∃ y < boundary a + a*(2*log a), Route a x i j y := by
  by_cases mark : MarkedRow a x i
  · obtain ⟨p,lp,hp,f⟩ := mark
    obtain ⟨c,lc,pc⟩ := prime_code hp lp
    have h : MarkCode a x i j (c*(9*log a)+j) := ⟨p,lp,hp,f,c,lc,pc,rfl⟩
    exact ⟨_,(h.lt lj).trans_le le_self_add,.inl h⟩
  obtain ⟨z,lz,t⟩ := transport_exists pos li (lj.trans_le room) size mark
  exact ⟨boundary a+z,add_lt_add_right lz _,.inr ⟨z,lz,t,rfl⟩⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
