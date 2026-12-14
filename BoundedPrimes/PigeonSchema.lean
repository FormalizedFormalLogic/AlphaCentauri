import BoundedPrimes.RelationalPigeonhole

/-! The original arithmetic schemas follow by interpreting the binary
predicate as the given bounded formula, with all its parameters. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem pigeon_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚫₀ ⊢ pigeonSentence φ d :=
  Relativized.recovered_pigeon_idelta0 hφ d

theorem pigeon_provable {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) (d : ℕ) :
    𝗜𝚺₀ ⊢ pigeonSentence φ d :=
  (idelta0_iff_isigma0 _).mp (pigeon_idelta0 hφ d)

theorem double_pigeonhole_idelta0 {φ : ArithmeticSemiformula ℕ 2}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ) :
    𝗜𝚫₀ ⊢ doublePigeon φ :=
  Relativized.recovered_double_pigeonhole_idelta0 hφ

end FFL.FirstOrder.Arithmetic.BoundedPrimes
