module

public import AlphaCentauriZoo.Basic
public import AlphaCentauri.Zoo.Attribute
public import Lean

/-!
# Arithmetic theory zoo

Executable collecting the `⪯`, `⪱` and `≊` between two `ArithmeticTheory`s stated by the
declarations tagged `@[zoo]`, and writing the resulting diagram to a JSON file.

`AlphaCentauri` is imported at run time rather than by this module: linking an executable against it
would force the whole of `Foundation` and `Mathlib` to be compiled to native code.
-/

@[expose] public section

open Lean Meta

namespace Zoo

/-- Classes stating a relation between two theories, and the relation each of them states. -/
def relationClasses : Array (Name × EdgeType) :=
  #[(`FFL.Entailment.WeakerThan, .sub),
    (`FFL.Entailment.StrictlyWeakerThan, .ssub),
    (`FFL.Entailment.Equiv, .eq)]

/-- Type of the theories the zoo is about. -/
def vertexType : Name := `FFL.FirstOrder.ArithmeticTheory

/-- The theories related by `type`, and how, if `type` relates two theories. -/
def relationOf? (vertex : Expr) (type : Expr) : MetaM (Option (Expr × Expr × EdgeType)) :=
  withNewMCtxDepth do
    let .const c _ := type.getAppFn | return none
    let some (_, edgeType) := relationClasses.find? (·.1 == c) | return none
    let args := type.getAppArgs
    unless args.size ≥ 2 do return none
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    unless ← isDefEq (← inferType a) vertex do return none
    unless ← isDefEq (← inferType b) vertex do return none
    return some (a, b, edgeType)

/-- A relation between two theories, and the constant stating it. -/
structure Relation where
  src : Expr
  dst : Expr
  type : EdgeType
  source : Name

/-- The relations stated by the declarations tagged `@[zoo]`. -/
def relations : MetaM (Array Relation) := do
  let vertex ← mkConstWithLevelParams vertexType
  -- Report a renamed class instead of an untagged declaration.
  for (c, _) in relationClasses do discard <| getConstInfo c
  let env ← getEnv
  let mut found := #[]
  for i in [:env.header.moduleNames.size] do
    for name in AlphaCentauri.zooExt.getModuleEntries env i do
      let some (a, b, t) ← relationOf? vertex (← getConstInfo name).type
        | throwError "`{name}` does not relate two arithmetic theories"
      found := found.push ⟨a, b, t, name⟩
  return found

/--
The theories of `relations`, identified up to unfolding of reducible definitions, so that `𝗜𝗡𝗗 𝚺 1`
and `𝗜𝚺₁` are one vertex.
-/
def vertices (relations : Array Relation) : MetaM (Array Expr) := do
  let mut vs : Array Expr := #[]
  for r in relations do
    for e in [r.src, r.dst] do
      unless ← vs.anyM (withReducible <| isDefEq e ·) do vs := vs.push e
  return vs

/--
The axioms recorded as open problems in the ledger `forgive.yml`: those whose entry carries a
comment `# An open problem`.
-/
def openProblems (ledger : String) : Std.HashSet Name := Id.run do
  let mut entry : Option Name := none
  let mut found : Std.HashSet Name := ∅
  for line in ledger.splitOn "\n" do
    -- An entry of the `declaration` section is a key indented by two spaces.
    if line.startsWith "  " && !line.startsWith "   " && line.endsWith ":" then
      entry := some (line.trimAscii.dropEnd 1).toString.toName
    else if line.trimAscii.startsWith "# An open problem" then
      if let some n := entry then found := found.insert n
  return found

/-- The theory as pretty-printed, on one line since it names a vertex. -/
def render (e : Expr) : MetaM String :=
  return (← ppExpr e).pretty (width := 1000)

/-- The zoo of the environment, given the axioms that are open problems. -/
def diagram (openProblems : Std.HashSet Name) : MetaM Diagram := do
  let rels ← relations
  let vs ← vertices rels
  let mut names : Array String := #[]
  for v in vs do names := names.push (← render v)
  let nameOf (e : Expr) : MetaM String := do
    for (v, n) in vs.zip names do
      if ← withReducible <| isDefEq e v then return n
    throwError "{e} is not a vertex"
  let mut proved : Edges := ∅
  let mut conjectured : Edges := ∅
  for r in rels do
    let (a, b) := (← nameOf r.src, ← nameOf r.dst)
    -- A theory strictly weaker than itself is kept, for `Edges.diagram` to report.
    if a == b && r.type != .ssub then continue
    if (← collectAxioms r.source).any openProblems.contains then
      conjectured := conjectured.insert ⟨a, b, r.type⟩
    else
      proved := proved.insert ⟨a, b, r.type⟩
  match proved.diagram conjectured with
  | .ok d => return d
  | .error msg => throwError msg

end Zoo

/--
`zoo_arithmetic [OUTPUT [LEDGER]]` writes the zoo to `OUTPUT`, reading the open problems from the
ledger `LEDGER`.
-/
public def main (args : List String) : IO Unit := do
  let output : String := args[0]?.getD "AlphaCentauriZoo/arithmetic.json"
  let ledger ← IO.FS.readFile (args[1]?.getD "forgive.yml" : String)
  initSearchPath (← findSysroot)
  -- Required by `importModules (loadExts := true)`, and by the delaborators naming the vertices.
  unsafe enableInitializersExecution
  let env ← importModules (loadExts := true) (#[{ module := `AlphaCentauri }]) {}
  let (diagram, _, _) ← (Zoo.diagram (Zoo.openProblems ledger)).toIO
    { fileName := "<zoo>", fileMap := default } { env }
  IO.FS.writeFile output diagram.toJson.pretty
