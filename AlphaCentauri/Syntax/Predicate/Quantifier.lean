module

public import Foundation.Syntax.Predicate.Quantifier
public import Mathlib.Basic.Countable.Defs

/-!
# Polarities
-/

@[expose] public section

namespace FFL.Polarity

instance : Nonempty Polarity := ⟨𝚺⟩

instance : Countable Polarity := ⟨(match · with | 𝚺 => 0 | 𝚷 => 1), by rintro ⟨⟩ ⟨⟩ <;> simp⟩

end FFL.Polarity
