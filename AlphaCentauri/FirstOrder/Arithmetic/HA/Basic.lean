module

public import AlphaCentauri.FirstOrder.Arithmetic.iPeanoMinus.Basic
public import AlphaCentauri.FirstOrder.LJ.Induction.Rewrite

@[expose] public section
/-!
# Heyting arithmetic

Heyting arithmetic as the system `LJI` over `𝗶𝗣𝗔⁻` with the induction rule for every formula.
-/

namespace FFL.FirstOrder.Arithmetic

/-- Heyting arithmetic: `𝗶𝗣𝗔⁻` with the induction rule for every formula. -/
def HeytingArithmetic : LJI := 𝐋𝐉𝐈[𝗶𝗣𝗔⁻, fun _ ↦ True]

@[inherit_doc]
notation "𝗛𝗔" => HeytingArithmetic

instance : RewriteClosedᵢ 𝗛𝗔.inductionClass := ⟨fun _ _ _ ↦ trivial⟩

end FFL.FirstOrder.Arithmetic
