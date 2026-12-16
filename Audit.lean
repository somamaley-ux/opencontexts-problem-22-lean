module
import Lean
import all Lean.Util.CollectAxioms

/-!
# Axiom audit for Lean 4.36.0

From the project root with the compiled modules on LEAN_PATH, run

    lean --run Audit.lean OC22.Core OC22.Register OC22.Forced

Pass every project module to cover the entire project. This inspects kernel
declarations from the requested .olean files, including private and generated
declarations. Counts are per module entry, including identical copies of
shared equation lemmas. It does not recompile sources or replay the kernel.

Exit 0 means every requested declaration passed. Exit 1 signals rejection,
including any axiom declaration, unsafe declaration, sorry, or dependency
outside the three permitted axioms. Invalid arguments or imports also fail.

The default shares Lean's axiom collector cache across declarations. The
optional --direct switch uses Lean.collectAxioms afresh for each declaration
and is much slower on large imports. Both use the private view, trust level
zero and no imported extension state. Imported axiom summaries are not used.
-/

open Lean

namespace ProjectAudit

private def allowed (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def listNames (ns : Array Name) : String :=
  "[" ++ String.intercalate ", " (ns.toList.map toString) ++ "]"

/-- Lean 4.36.0's own collector, with one memo table. Passing no precomputed
summaries forces it to inspect dependencies from the kernel environment. -/
private def batch (env : Environment) (names : Array Name) : Array (Array Name) :=
  CollectAxioms.runM env do
    names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))

private def direct (env : Environment) (names : Array Name) : IO (Array (Array Name)) :=
  (names.mapM (fun n => (Lean.collectAxioms n : CoreM (Array Name)))).toIO'
    { fileName := "Audit.lean", fileMap := default } { env }

private def run (mods : Array Name) (useDirect : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let imports : Array Import := mods.map fun m => { module := m, importAll := true }
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false) (level := .private)
  let mut work : Array (Name × ConstantInfo) := #[]
  let mut shared := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throw <| IO.userError s!"module not imported: {m}"
    let some md := env.header.moduleData[idx]? | throw <| IO.userError s!"missing kernel data: {m}"
    if md.constNames.size != md.constants.size then
      throw <| IO.userError s!"mismatched declarations in {m}"
    for n in md.constNames, ci in md.constants do
      let some resolved := env.find? n | throw <| IO.userError s!"unresolved declaration in {m}: {n}"
      if n != ci.name then throw <| IO.userError s!"misnamed declaration in {m}: {n}"
      -- Sibling modules may generate the same equation lemma. Only accept a
      -- shared kernel name if both its type and full proof match exactly.
      if resolved.type != ci.type || resolved.value? true != ci.value? true ||
          resolved.isTheorem != ci.isTheorem then
        throw <| IO.userError s!"conflicting declarations for {n} in {m}"
      if env.getModuleIdxFor? n != some idx then
        if !ci.isTheorem then throw <| IO.userError s!"shared non-theorem: {n} in {m}"
        shared := shared + 1
    for ci in md.constants.qsort (fun a b => Name.lt a.name b.name) do
      work := work.push (m, ci)
  let names := work.map fun item => item.2.name
  let deps ← if useDirect then direct env names else pure (batch env names)
  if deps.size != work.size then throw <| IO.userError "incomplete axiom traversal"
  let mut thms := 0
  let mut privateThms := 0
  let mut failures := 0
  for (m, ci) in work, axs in deps do
    let n := ci.name
    if ci.isTheorem then
      thms := thms + 1
      if isPrivateName n then privateThms := privateThms + 1
      IO.println s!"THEOREM {m} {n} {listNames axs}"
    let forbidden := axs.filter (fun ax => !allowed ax)
    let hasHole := ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry)
    if ci.isAxiom || ci.isUnsafe || hasHole || !forbidden.isEmpty then
      failures := failures + 1
      IO.eprintln s!"REJECT {m} {n} declaredAxiom={ci.isAxiom} unsafe={ci.isUnsafe} sorry={hasHole} forbidden={listNames forbidden}"
  let summary := s!"modules={mods.size} declarations={work.size} theorems={thms} privateTheorems={privateThms} sharedCopies={shared} rejected={failures}"
  if failures != 0 then
    IO.eprintln s!"FAIL {summary}"
    return 1
  IO.println s!"PASS {summary}"
  return 0

end ProjectAudit

public def main (args : List String) : IO UInt32 := do
  let useDirect := args.head? == some "--direct"
  let rest := if useDirect then args.drop 1 else args
  if rest.isEmpty then
    IO.eprintln "Usage: lean --run Audit.lean [--direct] MODULE [MODULE ...]"
    return 2
  let mods := rest.toArray.map String.toName
  if mods.toList.eraseDups.length != mods.size then
    IO.eprintln "Duplicate module argument"
    return 2
  ProjectAudit.run mods useDirect

