import Lean
import SFTDimension

/-!
Run `lake env lean -DwarningAsError=true Audit.lean` from the project directory
after rebuilding the library.
This file is deliberately outside the library. Declarations are selected by their
defining module, so aliases, generated names and private declarations are included.
The audit checks transitive axiom dependencies, not mathematical interpretations
or the explicit hypotheses in theorem statements.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  -- A successful audit of an old or incomplete umbrella could omit new work.
  let mut missing : Array Name := #[]
  for path in (← ("SFTDimension" : System.FilePath).walkDir) do
    if path.extension == some "lean" then
      let expected := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains expected do
        missing := missing.push expected
  unless missing.isEmpty do
    throwError "Source modules missing from the imported library: {missing}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut definitions := 0
  -- Use the kernel traversal behind Lean.collectAxioms with one shared visited set.
  let mut state : CollectAxioms.State := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SFTDimension).isPrefixOf mod do continue
    modules := modules + 1
    for info in env.header.moduleData[i]!.constants do
      let name := info.name
      unless (env.checked.get.find? name).isSome do
        throwError "Declaration {name} in {mod} is missing from the kernel environment"
      declarations := declarations + 1
      match info with
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ | .opaqueInfo _ => definitions := definitions + 1
      | _ => pure ()
      let (_, next) := ((CollectAxioms.collect name).run env).run state
      state := next
      for ax in state.axioms do
        unless allowed.contains ax do
          let deps ← collectAxioms name
          throwError "Forbidden axiom {ax} in {name} from {mod}. Axioms: {deps}"
  if theorems == 0 || definitions == 0 then
    throwError "Empty audit: check the project imports"
  logInfo m!"Audited {modules} modules, {declarations} declarations ({theorems} theorems, {definitions} definitions including opaques). Axioms: {state.axioms}"
