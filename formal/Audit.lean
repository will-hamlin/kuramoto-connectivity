import Kuramoto
import Lean.Util.CollectAxioms

/-! Audit every theorem imported in the project's namespace, including the
complete synchronization result. This inspection command proves no new
mathematical assertion; it checks dependencies of kernel-checked theorems. -/

#check Kuramoto.synchronized_of_connectivity
#check Kuramoto.explicitSynchronizationBound
#check Kuramoto.torusSynchronizationBound
#check Kuramoto.criticalConnectivity_le_explicit
#print axioms Kuramoto.explicitSynchronizationBound
#print axioms Kuramoto.torusSynchronizationBound
#print axioms Kuramoto.criticalConnectivity_le_explicit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (Name.str .anonymous "Kuramoto").isPrefixOf name then
      match info with
      | .thmInfo _ =>
        names := names.push name
      | _ => pure ()
  if names.isEmpty then
    throwError "No Kuramoto theorems were audited"
  -- Share the collector's visited set across roots; inspect the union of
  -- every theorem's transitive dependencies without retraversing shared terms.
  let (_, collected) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in collected.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax} in Kuramoto theorem dependency union"
  for name in names do
    logInfo m!"AUDITED THEOREM {name}"
  logInfo m!"AXIOM UNION: {collected.axioms}"
  logInfo m!"AXIOM AUDIT PASSED for {names.size} imported Kuramoto theorems."
  logInfo "Scope: complete library, including the real-phase, torus, and critical-connectivity theorems."

#print Kuramoto.ExplicitSynchronizationBound
#print Kuramoto.TorusSynchronizationBound
