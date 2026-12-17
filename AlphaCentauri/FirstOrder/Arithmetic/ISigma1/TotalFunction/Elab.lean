module

public import AlphaCentauri.FirstOrder.Arithmetic.ISigma1.TotalFunction.Basic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import AlphaCentauri.FirstOrder.Arithmetic.ISigma1.TotalFunction.Registry

/-!
# Reading functions of models of `𝗜𝚺₁` as terms

The command `total_function` registers a function with a `𝚺ᴬ₁` (or `𝚺ᴬ₀`) graph as a symbol, the
elaborator `total%` reads a function built from registered ones as a term, and the tactic
`total_defined` proves that the graph of the term defines the function.
-/

public meta section

open Lean Meta Elab Term Command

namespace FFL.FirstOrder.Arithmetic.TotalFunctionElab

/-- Unfolds the type of a definability instance to `DefinedFunction g φ`. -/
partial def toDefinedFunction (ty : Expr) : MetaM Expr := do
  let ty := ty.headBeta
  if ty.isAppOf `FFL.FirstOrder.Bounding.HierarchySymbol.DefinedFunction then return ty
  match ← unfoldDefinition? ty with
  | some ty => toDefinedFunction ty
  | none => throwError "total_function: not a definability instance of a function: {ty}"

/-- The function, its arity, its graph, and whether the graph is `𝚺ᴬ₀`, of a definability
instance. -/
def analyze (inst : Name) : TermElabM (Name × Nat × Name × Bool) := do
  let info ← getConstInfo inst
  forallTelescopeReducing info.type fun _ ty ↦ do
    let ty ← toDefinedFunction ty
    let args := ty.getAppArgs
    let g := args[args.size - 2]!
    let φ := args[args.size - 1]!
    let some φName := φ.getAppFn.constName? |
      throwError "total_function: the graph {φ} is not a constant"
    let k ← match ← (evalNat (← inferType g).bindingDomain!.bindingDomain!.appArg!).run with
      | some k => pure k
      | none => throwError "total_function: unknown arity"
    let head ← lambdaTelescope g fun _ b ↦ do
      let some c := b.getAppFn.constName? | throwError "total_function: {g} is not a constant"
      pure c
    let level := (← inferType φ).getAppArgs.toList.filterMap fun a ↦ a.getAppArgs.toList.getLast?
    let zero ← level.anyM fun a ↦ do return (← (evalNat a).run) == some 0
    return (head, k, φName, zero)

/-- `total_function inst` registers the function defined by the instance `inst` as a symbol. -/
elab "total_function " inst:ident : command => do
  let instName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo inst
  let (head, k, φName, zero) ← liftTermElabM <| analyze instName
  let sym := mkIdent (`_root_ ++ instName ++ `symbol)
  let val := mkIdent (`_root_ ++ instName ++ `value_symbol)
  let headId := mkCIdent head
  let vs ← (List.range k).toArray.mapM fun i ↦ `((v $(quote i)))
  let g ← `(fun v ↦ $headId $vs*)
  let φ ← if zero then `(($(mkCIdent φName)).ofZero _) else `($(mkCIdent φName))
  let pf ← if zero then `(($(mkCIdent instName)).of_zero) else `($(mkCIdent instName))
  elabCommand <| ← `(/-- The symbol of a registered function. -/
    def $sym : TotalFunction $(quote k) := TotalFunction.ofDefined $φ fun _ _ _ ↦ ⟨$g, $pf⟩
    @[simp]
    lemma $val {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin $(quote k) → V) :
        ($sym).value v = $headId $vs* :=
      TotalFunction.value_eq_of_defined (g := $g) $pf v)
  modifyEnv fun env ↦ totalFunctionExt.addEntry env (head, instName ++ `symbol, k)

/-- The entries of a vector `![a₁, …, aₖ]`. -/
partial def vectorEntries (e : Expr) : Option (Array Expr) :=
  if e.isAppOfArity ``Matrix.vecCons 4 then
    (vectorEntries e.appArg!).map (#[e.appFn!.appArg!] ++ ·)
  else if e.isAppOf ``Matrix.vecEmpty then some #[]
  else none

mutual

/-- Reads `if c then t else u` as a term, given the terms `t` and `u`. -/
partial def reifyIte (xs : Array Expr) (k : Nat) (c : Expr) (t u : Lean.Term) :
    TermElabM Lean.Term := do
  let c ← whnfR (← instantiateMVars c)
  let args := c.getAppArgs
  match c.getAppFn.constName? with
  | some ``Eq => `(TotalTerm.ifEq $(← reify xs k args[1]!) $(← reify xs k args[2]!) $t $u)
  | some ``Not => reifyIte xs k args[0]! u t
  | some ``LT.lt => `(TotalTerm.ifLt $(← reify xs k args[2]!) $(← reify xs k args[3]!) $t $u)
  | some ``LE.le => `(TotalTerm.ifLt $(← reify xs k args[3]!) $(← reify xs k args[2]!) $u $t)
  | some ``And => reifyIte xs k args[0]! (← reifyIte xs k args[1]! t u) u
  | some ``Or => reifyIte xs k args[0]! t (← reifyIte xs k args[1]! t u)
  | _ => throwError "total%: cannot read the condition {c}"

/-- Reads an expression over the bound variables `xs` as a term with `k` variables. -/
partial def reify (xs : Array Expr) (k : Nat) (e : Expr) : TermElabM Lean.Term := do
  let e := (← instantiateMVars e).headBeta
  if e.isFVar then
    match xs.idxOf? e with
    | some i => return ← `((Semiterm.bvar ($(quote i) : Fin $(quote k)) : TotalTerm $(quote k)))
    | none => throwError "total%: unexpected free variable {e}"
  if let .letE _ _ v b _ := e then return ← reify xs k (b.instantiate1 v)
  let args := e.getAppArgs
  if let some c := e.getAppFn.constName? then
    if c == ``ite && args.size == 5 then
      return ← reifyIte xs k args[1]! (← reify xs k args[3]!) (← reify xs k args[4]!)
    if c == ``HAdd.hAdd && args.size == 6 then
      return ← `($(← reify xs k args[4]!) + $(← reify xs k args[5]!))
    if c == ``HSub.hSub && args.size == 6 then
      return ← `($(← reify xs k args[4]!) - $(← reify xs k args[5]!))
    if c == ``HMul.hMul && args.size == 6 then
      return ← `($(← reify xs k args[4]!) * $(← reify xs k args[5]!))
    if c == ``OfNat.ofNat && args.size == 3 then
      if let some m := args[1]!.rawNatLit? then return ← `(TotalTerm.numeral $(quote m))
    if c == `FFL.FirstOrder.Arithmetic.TotalFunction.value && args.size == 6 &&
        !args[4]!.hasFVar && !args[4]!.hasMVar then
      if let some vs := vectorEntries args[5]! then
        let ts ← vs.mapM (reify xs k)
        return ← `(Semiterm.func $(← exprToSyntax args[4]!) ![$ts,*])
    if let some (sym, arity) := (totalFunctionExt.getState (← getEnv)).find? c then
      if arity ≤ args.size then
        let ts ← (args.extract (args.size - arity) args.size).mapM (reify xs k)
        return ← `(Semiterm.func $(mkCIdent sym) ![$ts,*])
  if let some e' ← unfoldDefinition? e then return ← reify xs k e'
  throwError "total%: cannot read {e} as a term"

end

/-- `total% f` is the total function of arity `k` computed by `f : V → ⋯ → V`, read as a term,
where `k` comes from the expected type `TotalFunction k`. -/
elab "total% " f:term:max : term <= expectedType => do
  let expectedType ← tryPostponeIfHasMVars (some expectedType) "total%: the arity is not known"
  let some k ← (evalNat (← whnfR expectedType).appArg!).run | throwError "total%: unknown arity"
  let t ← withLocalDeclD `V (mkSort Level.one) fun V ↦ do
    let Vs ← exprToSyntax V
    withLocalDecl `inst .instImplicit (← elabType (← `(ORingStructure $Vs))) fun _ ↦ do
    withLocalDecl `model .instImplicit (← elabType (← `($Vs↓[ℒₒᵣ] ⊧* 𝗜𝚺₁))) fun _ ↦ do
      let ty := (List.range k).foldr (fun _ ty ↦ mkForall `x .default V ty) V
      let e ← elabTermEnsuringType f ty
      synthesizeSyntheticMVarsNoPostponing
      let e ← etaExpand (← instantiateMVars e)
      lambdaTelescope e fun xs b ↦ reify xs k b
  elabTerm (← `(TotalTerm.toFunction ($t : TotalTerm $(quote k)))) expectedType

end FFL.FirstOrder.Arithmetic.TotalFunctionElab

/-- `total_defined [f₁, …]` proves that the graph of a term read by `total%` defines the function,
unfolding `f₁, …`. -/
syntax "total_defined" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| total_defined [$fs,*]) =>
    `(tactic| (
      apply FFL.FirstOrder.Arithmetic.TotalTerm.defined_of_eq
      intro v
      simp [$fs,*] <;> split_ifs <;> simp_all))
