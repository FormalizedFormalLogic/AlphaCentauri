module

public import Lean.EnvExtension

/-!
# The registry of total function symbols

The environment extension recording, for each function of models of `𝗜𝚺₁` registered by the
command `total_function`, its symbol and its arity.
-/

@[expose] public section

open Lean

namespace FFL.FirstOrder.Arithmetic

/-- The registered functions: the name of a function, the name of its symbol, and its arity. -/
initialize totalFunctionExt :
    SimplePersistentEnvExtension (Name × Name × Nat) (NameMap (Name × Nat)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (f, s, k) ↦ m.insert f (s, k)
    addImportedFn := fun as ↦
      as.foldl (fun m a ↦ a.foldl (fun m (f, s, k) ↦ m.insert f (s, k)) m) {} }

end FFL.FirstOrder.Arithmetic
