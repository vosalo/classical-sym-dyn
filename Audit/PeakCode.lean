import Lean
import SFTDimension
/-! An inspection of compiled code, separate from the kernel audit.
Traverse named calls and closure references, without invoking any decision procedure. -/
open Lean

namespace CodeAudit

def calls (b : IR.FnBody) : Array Name := Id.run do
  let mut todo := [b]
  let mut out := #[]
  for _ in [:1000000] do
    match todo with
    | [] => return out
    | x :: xs =>
      todo := xs
      match x with
      | .vdecl _ _ e k =>
        match e with
        | .fap n _ | .pap n _ => out := out.push n
        | _ => pure ()
        todo := k :: todo
      | .jdecl _ _ v k => todo := v :: k :: todo
      | .case _ _ _ a =>
        for alt in a do todo := alt.body :: todo
      | _ => unless x.isTerminal do todo := x.body :: todo
  return #[`auditTraversalOverflow]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := [`SFTDimension.Shear.Full.run, `SFTDimension.Peak.decideWithProof,
    `SFTDimension.Peak.profile, `SFTDimension.Peak.widthTest, `SFTDimension.Peak.exactTest,
    `SFTDimension.Peak.bisectWidth, `SFTDimension.Peak.compile, `SFTCertificate.verify]
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut count := 0
  let mut external := #[]
  for _ in [:1000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if n == `Classical.choice || n == `sorryAx then throwError "Forbidden runtime call {n}"
      match IR.findEnvDecl env n with
      | none => throwError "No compiled declaration {n}"
      | some (.extern ..) => external := external.push n
      | some (.fdecl _ _ _ body _) =>
        count := count + 1
        for g in calls body do todo := g :: todo
  unless todo.isEmpty do throwError "Compiled reference traversal incomplete"
  logInfo m!"Roots {roots}\nVisited {count} compiled bodies and {external.size} external runtime primitives.\n{external}"
end CodeAudit
