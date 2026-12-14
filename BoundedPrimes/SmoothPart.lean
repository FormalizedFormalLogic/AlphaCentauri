import BoundedPrimes.PowerOrder

/-! The greatest divisor supported below a cutoff, and splitting off the cutoff prime. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p q r s y x z a b c d i j k m n h w u v t l g A H B C D M N P R X Y : V}


def BelowPrime (p x : V) : Prop := ∀ r ≤ x, IsPrime r → r ∣ x → r < p

def PriorPart (y p M : V) : Prop :=
  0 < M ∧ M ∣ y ∧ BelowPrime p M ∧ ∀ x ≤ y, x ∣ y → BelowPrime p x → x ≤ M

lemma prior_exists (pos : 0 < y) (p : V) : ∃ M ≤ y, PriorPart y p M := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun x => x ∣ y ∧ BelowPrime p x) := by
    unfold BelowPrime
    definability
  have h : BelowPrime p 1 := fun _ le hp => (hp.1.not_ge le).elim
  obtain ⟨M,l,⟨dv,b⟩,max⟩ := greatest_below d (pos_iff_one_le.mp pos) ⟨one_dvd _,h⟩
  exact ⟨M,l,pos_iff_one_le.mpr (max 1 (pos_iff_one_le.mp pos) ⟨one_dvd _,h⟩),dv,b,
    fun x lx dx bx => max x lx ⟨dx,bx⟩⟩

lemma PriorPart.unique (pos : 0 < y) (a : PriorPart y p M) (b : PriorPart y p N) : M=N :=
  le_antisymm (b.2.2.2 _ (Arithmetic.le_of_dvd pos a.2.1) a.2.1 a.2.2.1)
    (a.2.2.2 _ (Arithmetic.le_of_dvd pos b.2.1) b.2.1 b.2.2.1)

lemma PriorPart.avoids (a : PriorPart y p M) (hp : IsPrime p) : ¬p ∣ M :=
  fun d => (lt_irrefl p) (a.2.2.1 p (Arithmetic.le_of_dvd a.1 d) hp d)

lemma prior_extend (hp : IsPrime p) (a : PriorPart y p M) (hu : PurePower p u)
    (du : u ∣ y) : M*u ∣ y :=
  hu.combine hp (a.avoids hp) a.2.1 du

lemma prior_before (pos : 0 < y) (hp : IsPrime p) (a : PriorPart y p M)
    (b : PriorPart y q N) (lt : p < q) (hu : PurePower p u) (du : u ∣ y) :
    M*u ≤ N := by
  have dv := prior_extend hp a hu du
  apply b.2.2.2 _ (Arithmetic.le_of_dvd pos dv) dv
  intro r _ hr dr
  rcases prime_product hr dr with e|e
  · exact (a.2.2.1 _ (Arithmetic.le_of_dvd a.1 e) hr e).trans lt
  · rwa [hu.2 _ (Arithmetic.le_of_dvd hu.1 e) hr e]

lemma strip_prime (pos : 0 < x) (hp : IsPrime p) (b : BelowPrime (p+1) x) :
    ∃ u ≤ x, PurePower p u ∧ u ∣ x ∧ ∃ t, x=t*u ∧ BelowPrime p t := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : 𝚺ᴬ₀.DefinablePred (fun u => PurePower p u ∧ u ∣ x) := by
    unfold PurePower
    definability
  obtain ⟨u,l,⟨hu,du⟩,max⟩ := greatest_below d (pos_iff_one_le.mp pos) ⟨pure_one p,one_dvd _⟩
  obtain ⟨t,e⟩ := du
  refine ⟨u,l,hu,⟨t,e⟩,t,e.trans (mul_comm _ _),?_⟩
  have dt : t ∣ x := by rw [e]; exact dvd_mul_left _ _
  intro r _ hr dr
  have dx := dvd_trans dr dt
  have le := lt_succ_iff_le.mp (b r (Arithmetic.le_of_dvd pos dx) hr dx)
  apply lt_of_le_of_ne le
  intro eq
  rw [eq] at dr
  have d' : p*u ∣ x := by rw [e,mul_comm p]; exact mul_dvd_mul_left _ dr
  exact (lt_mul_of_one_lt_left hu.1 hp.1).not_ge
    (max _ (Arithmetic.le_of_dvd pos d') ⟨hu.step hp,d'⟩)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
