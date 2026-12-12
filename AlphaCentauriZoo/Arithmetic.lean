module

public import AlphaCentauriZoo.Basic
public import Lean

/-!
# Arithmetic theory zoo

Executable collecting every `⪯`, `⪱` and `≊` between two `ArithmeticTheory`s stated by a constant
of `Foundation` or `AlphaCentauri`, and writing the resulting diagram to a JSON file.

A statement quantified over indices, such as `∀ n, 𝗜𝚺 n ⪱ 𝗕𝚺 (n + 1)`, is drawn through its
instances at the indices up to `maxIndex`.

`Foundation` is imported at run time rather than by this module: linking an executable against it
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

/--
The modules whose constants are scanned, and the type whose inhabitants are the vertices.
`AlphaCentauri` imports only the part of `Foundation` it needs, so `Foundation` is scanned too.
-/
def rootModules : Array Name := #[`Foundation, `AlphaCentauri]

/-- Type of the theories the zoo is about. -/
def vertexType : Name := `FFL.FirstOrder.ArithmeticTheory

/-- The largest index at which a statement quantified over `ℕ` is instantiated. -/
def maxIndex : Nat := 2

/--
`x` run with a fresh budget of heartbeats, or `fallback` if it fails, even by running out of
heartbeats, which `try` alone does not catch.
-/
def attempt {α : Type} (x : MetaM α) (fallback : α) : MetaM α :=
  withCurrHeartbeats <| tryCatchRuntimeEx x fun _ => pure fallback

/--
Whether the proposition `p` holds: decided if it is decidable, found by type class resolution if it
is a class, as the consistency of a theory, and otherwise closed by `simp`, as that a class of
sentences contains `⊥`.
-/
def holds (p : Expr) : MetaM Bool := do
  if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) then
    let b ← withDefault <| whnf (mkApp2 (mkConst ``Decidable.decide) p inst)
    if b.isConstOf ``Bool.true then return true
  if p.hasExprMVar then return false
  if (← isClass? p).isSome then return (← synthInstance? p).isSome
  attempt (fallback := false) do
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
      (congrTheorems := ← getSimpCongrTheorems)
    let (r, _) ← simpGoal (← mkFreshExprMVar p).mvarId! ctx
    return r.isNone

/--
The instances of `type` obtained by instantiating each of its binders: a natural number by the
indices up to `maxIndex`, an instance by the one found by type class resolution, and a decidable
hypothesis by nothing if it holds. A binder of any other kind leaves no instance: a family over
anything but indices is drawn by `familyRelations`, between theories that are vertices already.
-/
partial def instantiations (type : Expr) : MetaM (Array Expr) := do
  let .forallE _ d b bi := type | return #[type]
  if d.isConstOf ``Nat then
    return ← (Array.range (maxIndex + 1)).flatMapM fun i =>
      instantiations (b.instantiate1 (mkNatLit i))
  if bi.isInstImplicit then
    let some inst ← synthInstance? d | return #[]
    return ← instantiations (b.instantiate1 inst)
  if ← isProp d then
    if b.hasLooseBVar 0 || !(← holds d) then return #[]
    return ← instantiations (b.lowerLooseBVars 1 1)
  return #[]

/-- `e` with every closed arithmetic expression of type `ℕ`, such as `2 + 1`, evaluated. -/
def normalizeIndices (e : Expr) : MetaM Expr :=
  transform e (post := fun e => do
    unless e.isApp && e.getAppArgs[0]?.any (·.isConstOf ``Nat) do return .continue
    match ← (evalNat e).run with
    | some n => return .done (mkNatLit n)
    | none => return .continue)

/-- The classes of prenex formulas. -/
def prenexHierarchy : Name := `FFL.FirstOrder.Bounding.PrenexHierarchy

/-- The classes of the hierarchy of formulas. -/
def hierarchy : Name := `FFL.FirstOrder.Bounding.Hierarchy

/-- The classes of formulas given by a polarity and a level. -/
def hierarchyClasses : Array Name := #[prenexHierarchy, hierarchy]

/--
Whether `e` mentions a natural number exceeding `maxIndex`, apart from the level of a class of
formulas: the level `n + 2` in `𝗜𝚺 n ≊ 𝗘𝗔 ∪ 𝗥𝗙𝗡[𝚷 (n + 2)] 𝗘𝗔` is not an index of a theory.
-/
partial def exceedsMaxIndex (e : Expr) : Bool :=
  if hierarchyClasses.any e.isAppOf then false else
  match e with
  | .lit (.natVal n) => n > maxIndex
  | .app f a => exceedsMaxIndex f || exceedsMaxIndex a
  | .lam _ d b _ | .forallE _ d b _ => exceedsMaxIndex d || exceedsMaxIndex b
  | .letE _ t v b _ => exceedsMaxIndex t || exceedsMaxIndex v || exceedsMaxIndex b
  | .mdata _ e | .proj _ _ e => exceedsMaxIndex e
  | _ => false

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

/-- Every relation between two theories stated by a constant of the environment. -/
def relations : MetaM (Array Relation) := do
  let vertex ← mkConstWithLevelParams vertexType
  -- Report a renamed class instead of quietly producing a zoo with no edge of that kind.
  for (c, _) in relationClasses do discard <| getConstInfo c
  let mut found := #[]
  for (name, ci) in (← getEnv).constants do
    if ci.isUnsafe || name.isInternal then continue
    -- Most constants are discarded here, before anything is instantiated.
    let .const c _ := ci.type.getForallBody.getAppFn | continue
    unless relationClasses.any (·.1 == c) do continue
    let quantified := ci.type.isForall
    let types ← attempt (instantiations ci.type) #[]
    for type in types do
      let some (a, b, t) ← attempt (do relationOf? vertex (← normalizeIndices type)) none
        | continue
      if quantified && (exceedsMaxIndex a || exceedsMaxIndex b) then continue
      found := found.push ⟨a, b, t, name⟩
  return found

/--
Whether the binders `xs` left unassigned are instantiated as by `instantiations`: an instance by the
one found by type class resolution, and a hypothesis by nothing if it holds.
-/
def bindersHold (xs : Array Expr) (bis : Array BinderInfo) : MetaM Bool := do
  for (x, bi) in xs.zip bis do
    if ← x.mvarId!.isAssigned then continue
    let d ← instantiateMVars (← inferType x)
    if bi.isInstImplicit then
      let some inst ← synthInstance? d | return false
      unless ← isDefEq x inst do return false
    else if ← isProp d then
      unless ← holds d do return false
  return true

/--
The relations between `v` and a theory `w` of `vs` that instantiate the quantified statement `ci`,
with `v` as its source, if `isSrc`, or else as its target. The binders left are instantiated as by
`instantiations`, after the other side is unified with a theory `w` of `vs`. If what `v` leaves open
on the other side is only natural numbers, it is unified with every `w`, so that
`T ∪ 𝗥𝗳𝗻[𝚷 s] T ⪯ T ∪ 𝗥𝗳𝗻[𝚷 s'] T` for `s ≤ s'` relates every two levels that are vertices;
otherwise only with the first `w` it unifies with, once the binders are instantiated.
-/
def relationsAt (vertex : Expr) (vs : Array Expr) (ci : ConstantInfo) (v : Expr) (isSrc : Bool) :
    MetaM (Array (Expr × Expr × EdgeType)) := withNewMCtxDepth do
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let (xs, bis, body) ← forallMetaTelescopeReducing (ci.instantiateTypeLevelParams us)
  let some (a, b, t) ← relationOf? vertex body | return #[]
  unless ← withReducible <| isDefEq (if isSrc then a else b) v do return #[]
  let other ← instantiateMVars (if isSrc then b else a)
  let pair (w : Expr) := if isSrc then (v, w, t) else (w, v, t)
  let holes ← getMVars other
  unless ← (pure !holes.isEmpty) <&&> holes.allM fun m => return (← m.getType').isConstOf ``Nat do
    unless ← bindersHold xs bis do return #[]
    let some w ← vs.findM? (withReducible <| isDefEq other ·) | return #[]
    return #[pair w]
  let mut found := #[]
  for w in vs do
    let matched ← withoutModifyingState do
      unless ← withReducible <| isDefEq other w do return false
      bindersHold xs bis
    if matched then found := found.push (pair w)
  return found

/--
The relations between two theories of `vs` stated by a constant quantified over a family, such as
`𝗜𝚺₀ ⪯ 𝗪𝗣𝗛𝗣 Γ s` over the polarities `Γ`, found by unifying either side with a theory of `vs`.
-/
def familyRelations (vs : Array Expr) : MetaM (Array Relation) := do
  let vertex ← mkConstWithLevelParams vertexType
  let mut found := #[]
  for (name, ci) in (← getEnv).constants do
    if ci.isUnsafe || name.isInternal || !ci.type.isForall then continue
    let .const c _ := ci.type.getForallBody.getAppFn | continue
    unless relationClasses.any (·.1 == c) do continue
    for v in vs do
      for isSrc in [true, false] do
        for (a, b, t) in ← attempt (relationsAt vertex vs ci v isSrc) #[] do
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

/-- The theories `T` and `U` of the union `T ∪ U`, which elaborates to `max T U`. -/
def unionParts? (e : Expr) : Option (Expr × Expr) := do
  let_expr Max.max _ _ a b := e | none
  return (a, b)

/-- `T` is weaker than `T ∪ U` and `U ∪ T`, for the unions `us` and the theories `T` among `vs`. -/
def unionRelations (us vs : Array Expr) : MetaM (Array Relation) := do
  let mut found := #[]
  for v in us do
    let some (a, b) := unionParts? v | continue
    for e in [a, b] do
      if let some w ← vs.findM? (withReducible <| isDefEq e ·) then
        found := found.push ⟨w, v, .sub, `Set.subset_union_left⟩
  return found

/-- The unions `T ∪ U` among `us` of two theories of `vs`, as the indices in `vs` of the three. -/
def unions (us vs : Array Expr) : MetaM (Array (Nat × Nat × Nat)) := do
  let index (e : Expr) := (List.range vs.size).findM? (withReducible <| isDefEq e vs[·]!)
  let mut found := #[]
  for u in us do
    let some (a, b) := unionParts? u | continue
    let (some i, some j, some k) := (← index u, ← index a, ← index b) | continue
    found := found.push (i, j, k)
  return found

/--
Theories drawn as no vertex, by their head symbol: the equality axioms below every theory, and the
ways of writing a theory that stand for another one, such as a finite axiomatization or the single
axiom of `𝗣𝗔⁻`. Relations through them still count.
-/
def omittedHeads : Array Name :=
  #[`FFL.FirstOrder.Theory.Eq,
    `FFL.FirstOrder.Arithmetic.ISigma.finiteAxiomatization,
    ``Singleton.singleton,
    ``Insert.insert]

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

/-- The bounding `ℬ[<, L]` of the prenex hierarchy of arithmetic. -/
def boundingLt : Name := `FFL.FirstOrder.Bounding.lt

/--
The polarity and the level of `Γ`, if `Γ` is a class `ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2` of prenex
formulas, or `ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2` of formulas, of every arity or of sentences: an implicit
binder over the arity, as in the uniform reflection schema `𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔`,
or none, as in the local reflection principle `𝗥𝗳𝗻[ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1] 𝗜𝚺₁`.
-/
def hierarchyClass? (Γ : Expr) : Option (Expr × Expr) := do
  let body := match Γ with
    | .lam _ _ body .implicit => body.eta
    | _ => Γ.eta
  guard <| hierarchyClasses.any body.isAppOf
  let args := body.getAppArgs
  let #[ℬ, p, s] := args.extract (args.size - 3) | none
  guard <| ℬ.isAppOf boundingLt && !p.hasLooseBVars && !s.hasLooseBVars
  return (p, s)

/-- Whether `Γ` is the class of all sentences, `fun _ ↦ True`. -/
def isAllClass (Γ : Expr) : Bool :=
  match Γ with
  | .lam _ _ (.const ``True _) _ => true
  | _ => false

/--
The theory as pretty-printed, on one line since it names a vertex. A class of formulas, which Lean
prints as `fun {k} => ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2`, is named by its polarity and level, so that
`𝗥𝗙𝗡[ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚷 2] 𝗘𝗔` is named `𝗥𝗙𝗡[𝚷 2] 𝗘𝗔`, and the class of all sentences
is named `ω`.
-/
partial def render (e : Expr) (depth : Nat := 0) : MetaM String := do
  let some Γ := e.find? fun Γ => (hierarchyClass? Γ).isSome || isAllClass Γ
    | return (← ppExpr e).pretty (width := 1000)
  let label ← match hierarchyClass? Γ with
    | some (p, s) => pure s!"{(← ppExpr p).pretty} {(← ppExpr s).pretty}"
    | none => pure "ω"
  -- The class is printed as a local variable standing for it, whose name is then replaced.
  let placeholder := s!"zooClass{depth}_"
  withLocalDeclD (.mkSimple placeholder) (← inferType Γ) fun x => do
    let name ← render (e.replace fun f => if f == Γ then some x else none) (depth + 1)
    return name.replace placeholder label

/-- The reflection principles `𝗥𝗳𝗻[Γ] T` and `𝗥𝗙𝗡[Γ] T` on a class `Γ` of formulas. -/
def reflectionPrinciples : Array Name :=
  #[`FFL.FirstOrder.Theory.localReflectionOn, `FFL.FirstOrder.Theory.uniformReflectionOn]

/--
The theories obtained from `e` by lowering the level `s` of the class of formulas a reflection
principle in it is on to every level from `1` to `s - 1`, such as `𝗘𝗔 ∪ 𝗥𝗙𝗡[𝚷 1] 𝗘𝗔` and `𝗘𝗔 ∪ 𝗥𝗙𝗡[𝚷 2] 𝗘𝗔` from
`𝗘𝗔 ∪ 𝗥𝗙𝗡[𝚷 3] 𝗘𝗔`.
-/
def lowerLevels (e : Expr) : Array Expr := Id.run do
  -- Only the class a reflection principle is on: the theory `𝗜𝚺 n` is built on one too.
  let isOnClass (r : Expr) : Bool :=
    reflectionPrinciples.any r.isAppOf && (hierarchyClass? r.appArg!).isSome
  let some r := e.find? isOnClass | return #[]
  let Γ := r.appArg!
  let some (_, s) := hierarchyClass? Γ | return #[]
  let some n := s.nat? | return #[]
  return (Array.range' 1 (n - 1)).map fun j =>
    let Γ' := Γ.replace fun f => if f == s then some (mkNatLit j) else none
    e.replace fun f => if f == Γ then some Γ' else none

/-- `vs` with the theories of `es` that are not among them, up to unfolding of reducible ones. -/
def addVertices (vs es : Array Expr) : MetaM (Array Expr) :=
  es.foldlM (init := vs) fun vs e => do
    if ← vs.anyM (withReducible <| isDefEq e ·) then return vs else return vs.push e

/-- The zoo of the environment, given the axioms that are open problems. -/
def diagram (openProblems : Std.HashSet Name) : MetaM Diagram := do
  for c in omittedHeads ++ hierarchyClasses ++ reflectionPrinciples |>.push boundingLt do
    discard <| getConstInfo c
  let rels ← relations
  -- A theory stated only to relate it to a theory drawn as no vertex, such as `𝗘𝗤 ℒₒᵣ ⪯ T` to
  -- interpret `T`, gets no relation from a family or from the parts of a union, and so is drawn as
  -- no vertex either.
  let drawn (e : Expr) : Bool := !omittedHeads.any e.isAppOf
  let stated ← vertices <| rels.filter fun r => drawn r.src && drawn r.dst
  -- A theory built on a class of formulas comes with the same theory on every lower level.
  let lowered := stated.flatMap lowerLevels
  let stated ← addVertices stated lowered
  let vs ← addVertices (← vertices rels) lowered
  let rels := rels ++ (← familyRelations stated) ++ (← unionRelations stated vs)
  let mut names : Array String := #[]
  for v in vs do names := names.push (← render v)
  let nameOf (e : Expr) : MetaM String := do
    if let some i := vs.idxOf? e then return names[i]!
    for (v, n) in vs.zip names do
      if ← withReducible <| isDefEq e v then return n
    throwError "{e} is not a vertex"
  let mut proved : Edges := ∅
  let mut conjectured : Edges := ∅
  for r in rels do
    -- The heartbeats are counted from the start of the program unless the count is restarted.
    let (a, b) ← withCurrHeartbeats do return (← nameOf r.src, ← nameOf r.dst)
    -- A theory strictly weaker than itself is kept, for `Edges.diagram` to report.
    if a == b && r.type != .ssub then continue
    if (← collectAxioms r.source).any openProblems.contains then
      conjectured := conjectured.insert ⟨a, b, r.type⟩
    else
      proved := proved.insert ⟨a, b, r.type⟩
  let omitted := (vs.zip names).filterMap fun (v, n) =>
    if omittedHeads.any v.isAppOf then some n else none
  proved := proved.withUnions <|
    (← unions stated vs).map fun (i, j, k) => (names[i]!, names[j]!, names[k]!)
  match proved.diagram conjectured (!omitted.contains ·) with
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
  let env ← importModules (loadExts := true) (Zoo.rootModules.map fun m => { module := m }) {}
  let (diagram, _, _) ← (Zoo.diagram (Zoo.openProblems ledger)).toIO
    { fileName := "<zoo>", fileMap := default } { env }
  IO.FS.writeFile output diagram.toJson.pretty
