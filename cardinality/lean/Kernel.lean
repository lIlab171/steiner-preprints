/- Adapted from the project verifiers for Gilbert–Pollak and Chung–Gilbert. -/
import Lean.Replay
import Lean.Util.Path

/-!
Additional, separate verifier. Read proof terms from the modules, compute the
full transitive closure of all project theorems including their types, then
check the declarations again using Lean's kernel in an empty environment.
No project code is imported by the verifier itself.
-/
open Lean

abbrev Declarations := Std.HashMap Name ConstantInfo

def closureOf (src : Environment) (roots : List Name) : IO Declarations := do
  let mut todo := roots
  let mut ds : Declarations := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if ds.contains n then continue
    let some ci := src.find? n | throw <| IO.userError s!"Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency {n}"
    if ci.isAxiom then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom {n}"
    ds := ds.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      unless ds.contains dep do todo := dep :: todo
    if let .inductInfo v := ci then
      for k in v.all do
        unless ds.contains k do todo := k :: todo
  return ds

-- Bound the stack used by interpreted loops over the imported module graph.
def batches {α : Type} (xs : Array α) : Array (Array α) :=
  (Array.range ((xs.size + 255) / 256)).map fun j => xs.extract (256*j) (256*j+256)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules : Array Import := #[{module := `NP.Main}]
  let src ← importModules modules {} (loadExts := false)
  let statements := [
    (`NP.exactRatio, `NP.Result),
    (`NP.cardinality, `NP.N001),
    (`NP.dimension, `NP.N002),
    (`NP.quantitative, `NP.N002Loss)]
  let roots := statements.map Prod.fst
  for (n, expected) in statements do
    let some (.thmInfo info) := src.find? n | throw <| IO.userError s!"Not a theorem: {n}"
    unless info.levelParams.isEmpty && info.type == mkConst expected do
      throw <| IO.userError s!"Unexpected statement: {n}"
    IO.println s!"Literal type {n} : {expected}"
  IO.println s!"Roots {roots}"
  let mut own := []
  let mut mods := 0
  for chunk in batches (src.header.moduleNames.zip src.header.moduleData) do
    for (m,d) in chunk do
      if (`NP).isPrefixOf m || (`CG).isPrefixOf m || (`ST).isPrefixOf m then
        mods := mods + 1
        for ci in d.constants do
          if ci.isAxiom then throw <| IO.userError s!"Axiom in {m}: {ci.name}"
          if ci.isTheorem then own := ci.name :: own
  IO.println s!"Project modules {mods}, theorem declarations {own.length} (including auxiliary)"
  let ds ← closureOf src (roots ++ own)
  IO.println s!"Transitive declarations {ds.size}"
  let empty ← mkEmptyEnvironment 0
  let base ← Environment.replay (← closureOf src [`Eq, `Nat, `Bool]) empty
  -- The four quotient constants are created together by the kernel.
  let base ← match base.addDeclCore 0 .quotDecl (cancelTk? := none) with
    | .ok e => pure e
    | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
  let more := ds.filter (fun n _ => !base.contains n)
  IO.println s!"Checking {more.size} further declarations"
  -- Private names such as _proof_1 are local to a module. Re-enter the
  -- checked kernel environment between batches to reset the frontend's
  -- module-local table of normalized names.
  let mut dst := base
  let mut count := 0
  for chunk in batches (src.header.moduleData) do
    for mod in chunk do
      let mut batch : Declarations := {}
      for n in mod.constNames do
        if let some ci := more[n]? then
          unless dst.contains n do batch := batch.insert n ci
      if !batch.isEmpty then
        let checked ← Environment.replay batch (Environment.ofKernelEnv dst.toKernelEnv)
        dst := Environment.ofKernelEnv checked.toKernelEnv
        count := count + 1
  IO.println s!"Replayed {count} nonempty batches"
  for (n, ci) in ds do
    let some checked := dst.find? n | throw <| IO.userError s!"Not replayed: {n}"
    unless checked.type == ci.type do throw <| IO.userError s!"Type mismatch: {n}"
    if let .thmInfo original := ci then
      let .thmInfo replayed := checked | throw <| IO.userError s!"Not a theorem: {n}"
      unless replayed.value == original.value do
        throw <| IO.userError s!"Proof term mismatch: {n}"
  for (n, expected) in statements do
    let some (.thmInfo info) := dst.find? n | throw <| IO.userError s!"Not a theorem: {n}"
    unless info.levelParams.isEmpty && info.type == mkConst expected do
      throw <| IO.userError s!"Wrong type after replay: {n}"
    IO.println s!"Kernel accepted {n}"
  -- Negative control on a temporary environment. The kernel must actually
  -- reject a declaration with the requested type but an unrelated proof.
  let bad : TheoremVal := {
    name := `NPInvalidControl
    levelParams := []
    type := mkConst `NP.Result
    value := mkConst `True.intro
  }
  match dst.addDeclCore 0 (.thmDecl bad) (cancelTk? := none) with
  | .error (.declTypeMismatch ..) => IO.println "Kernel rejected invalid proof (negative control)"
  | .ok _ => throw <| IO.userError "Kernel unexpectedly accepted invalid proof"
  | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
  IO.println "Replay complete"
