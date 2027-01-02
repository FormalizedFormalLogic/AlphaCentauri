module

public import Lean.Attributes

/-!
# The record of the facts drawn in the theory zoo
-/

@[expose] public section

open Lean

namespace AlphaCentauri

/-- The declarations tagged `@[zoo]`. -/
initialize zooExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
  }

/--
`@[zoo]` draws a relation `T ⪯ U`, `T ⪱ U` or `T ≊ U` between two theories in the theory zoo.
It takes no statement with binders, and may tag an imported declaration.
-/
initialize registerBuiltinAttribute {
  name := `zoo
  descr := "a relation between two theories drawn in the theory zoo"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwAttrMustBeGlobal `zoo kind
    let type := (← getConstInfo decl).type
    let relations := #[`FFL.Entailment.WeakerThan, `FFL.Entailment.StrictlyWeakerThan,
      `FFL.Entailment.Equiv]
    unless relations.any type.getAppFn.isConstOf do
      throwError "`@[zoo]` expects `⪯`, `⪱` or `≊` without binders, but `{decl}` states{indentExpr type}"
    modifyEnv (zooExt.addEntry · decl)
}

end AlphaCentauri
