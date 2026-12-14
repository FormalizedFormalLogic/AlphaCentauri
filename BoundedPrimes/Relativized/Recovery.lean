import BoundedPrimes.Relativized.Main
import BoundedPrimes.Relativized.Specialization

/-! Recover the original arithmetic schemas with their original binder order.
The new derivations go through the two unrestricted oracle theorems. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem recovered_pigeon_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ pigeonSentence φ d :=
  pigeon_schema_of_quantitative quantitative_provable hφ d

theorem recovered_double_pigeonhole_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ doublePigeon φ :=
  double_pigeonhole_idelta0_of_doubling doubling_provable hφ

theorem recovered_weak_pigeonhole {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {m r : V} {f : V → V} {p : V} (cf : Compression m p f) (short : Brief r) :
    r*m ≤ (r+1)*p :=
  weak_pigeonhole_of_quantitative quantitative_provable cf short

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
