import EFX
import Lean.Elab.Command
import Lean.Replay
import Lean.Util.CollectAxioms

open scoped Classical

/-- The public result uses unique ownership of every good, and quantifies over
all observers, all bundles and every physical deletion, even at zero value. -/
example {I G : Type*} [Fintype I] [Nonempty I] [Fintype G]
    (v : I → G → ℝ) (hv : ∀ i g, 0 ≤ v i g) :
    ∃ α : ℝ, (2*α^3 - 2*α^2 + 2*α - 1 = 0) ∧ (20/31 : ℝ) < α ∧
      ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧
        ∀ i j, ∀ h ∈ B j, α * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g :=
  ⟨EFX.cubicFactor, EFX.cubicFactor_zero, EFX.twentyThirtyOne_lt_cubicFactor,
    EFX.exists_cubicEFX_finite v hv⟩

#check EFX.exists_cubicEFX_with_run
#check EFX.CoreRun.total_operation_bound
#check EFX.CoreRun.operation_bound
#check EFX.exists_parametricEFX_from_support_matching
#print axioms EFX.CoreRun.total_operation_bound
#check EFX.exists_parametricEFX_finite
#check EFX.exists_cubicRootEFX_finite
#check EFX.exists_twentyThirtyFirstsEFX_finite
#print axioms EFX.exists_cubicEFX_finite
#print axioms EFX.exists_cubicRootEFX_finite
#print axioms EFX.exists_twentyThirtyFirstsEFX_finite
#print axioms EFX.cubicFactor_zero
#print axioms EFX.cubicFactor_unique
#print axioms EFX.tribonacci_factor

open Lean Elab Command

private abbrev ProjectDeclarations := Std.HashMap Name ConstantInfo

/-- Follow references from declaration bodies only, stopping at external dependencies.
This checks that the theorem's proof terms use the mathematical lemmas listed below. -/
private def proofUses (project : ProjectDeclarations) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  if !project.contains root then return seen
  seen := seen.insert root
  let mut frontier := [root]
  -- A shortest path in the project dependency graph visits each declaration at most once.
  for _ in [:project.size] do
    if frontier.isEmpty then break
    let mut next := []
    for name in frontier do
      if let some info := project[name]? then
        if let some body := info.value? (allowOpaque := true) then
          for dependency in body.getUsedConstants do
            if project.contains dependency && !seen.contains dependency then
              seen := seen.insert dependency
              next := dependency :: next
    frontier := next
  return seen

private def requireProofUses (project : ProjectDeclarations) (root : Name) (required : List Name) :
    CommandElabM Unit := do
  let used := (proofUses project root).toList.map privateToUserName
  for name in required do
    unless used.contains name do
      throwError "The proof of {root} has no dependency path to {name}."

run_cmd
  let env ← getEnv
  let isProject := env.header.moduleNames.map fun name => (`EFX).isPrefixOf name
  let mut dependencies : NameSet := {}
  let mut project : ProjectDeclarations := {}
  let mut theoremCount := 0
  let mut skipped : Array Name := #[]
  for (ours, data) in isProject.zip env.header.moduleData do
    if ours then
      for imp in data.imports do
        unless (`EFX).isPrefixOf imp.module do
          unless [`Mathlib, `Init, `Std, `Lean].any (·.isPrefixOf imp.module) do
            throwError "Unexpected direct external dependency {imp.module}."
          dependencies := dependencies.insert imp.module
      for info in data.constants do
        project := project.insert info.name info
        if let .thmInfo _ := info then theoremCount := theoremCount + 1
        if info.isUnsafe || info.isPartial then skipped := skipped.push info.name
  unless skipped.isEmpty do
    throwError "Lean.Replay would skip these project declarations: {skipped.qsort Name.lt |>.toList}."

  requireProofUses project `EFX.exists_cubicRootEFX_finite
    [`EFX.exists_cubicEFX_finite, `EFX.cubicFactor_unique]
  requireProofUses project `EFX.exists_cubicEFX_finite
    [`EFX.exists_parametricEFX_finite, `EFX.cubicParameters, `EFX.cubicSeedHypotheses]
  requireProofUses project `EFX.exists_twentyThirtyFirstsEFX_finite
    [`EFX.exists_cubicEFX_finite, `EFX.twentyThirtyOne_lt_cubicFactor]
  requireProofUses project `EFX.exists_parametricEFX_finite
    [`EFX.exists_rateEFX_of_positive_core, `EFX.Support.glue_core, `EFX.Support.glue_empty_core,
     `EFX.exists_matching_of_positive_injection, `EFX.exists_repairedAllocation,
     `EFX.complete_initial_bounded, `EFX.exists_rateEFX_of_goods_le_agents]
  requireProofUses project `EFX.exists_parametricEFX_from_support_matching
    [`EFX.Support.alternating_core, `EFX.Support.glue_core, `EFX.Support.glue_empty_core,
     `EFX.exists_parametricEFX_with_run]
  requireProofUses project `EFX.exists_cubicEFX_with_run
    [`EFX.exists_parametricEFX_with_run, `EFX.compressedScales_spec,
     `EFX.MatchingPaths.potentialRound_exact, `EFX.MatchingPaths.priceTable_get,
     `EFX.Completion.bounded_completion, `EFX.Completion.Run.length_lt]
  requireProofUses project `EFX.CoreRun.total_operation_bound
    [`EFX.CoreRun.operation_bound, `EFX.preprocessingVisits_le,
     `EFX.AugmentingPaths.stages_length_le, `EFX.AugmentingPaths.augmentationScans_of_progress,
     `EFX.AugmentingPaths.sweep_scans]
  requireProofUses project `EFX.AugmentingPaths.residual_maximum
    [`EFX.AugmentingPaths.labels_exact, `EFX.AugmentingPaths.residualEdges_positive]
  requireProofUses project `EFX.CoreRun.operation_bound
    [`EFX.Completion.CountedRun.operation_bound, `EFX.Completion.Valid.tableAdditions_le,
     `EFX.Completion.Move.scanWork_le, `EFX.Completion.Move.decreases]
  requireProofUses project `EFX.exists_repairedAllocation
    [`EFX.Initial.Repair.origin_exists, `EFX.Initial.Repair.Stage.advance,
     `EFX.Initial.Repair.Stage.move, `EFX.Initial.Repair.Stage.offender,
     `EFX.Initial.Repair.Stage.native_pair, `EFX.Initial.install_native_pair,
     `EFX.Initial.Repair.Stage.funded_triple, `EFX.Initial.install_blocker_triple,
     `EFX.Initial.Repair.Stage.install_history, `EFX.Initial.install_historical_swap,
     `EFX.Initial.Repair.Stage.to_repaired]
  requireProofUses project `EFX.Completion.source_observer
    [`EFX.Parameters.outside_active, `EFX.Completion.matched_value_le_utility]
  requireProofUses project `EFX.Completion.valid_initial [`EFX.RepairedAllocation.repaired]
  requireProofUses project `EFX.complete_initial
    [`EFX.complete_initial_bounded, `EFX.Completion.Move.decreases, `EFX.Completion.exists_move,
     `EFX.Completion.linear_replacement, `EFX.Completion.rotation_decreases_rank,
     `EFX.Completion.transfer_valid, `EFX.Completion.replacement_deletion_inside,
     `EFX.Completion.old_deletions_after_loss]

  let names := project.toList.map Prod.fst
  let (_, used) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in used.axioms do
    unless allowed.contains ax do
      throwError "A project declaration depends on the unapproved axiom {ax}."

  let imports := dependencies.toList.toArray.map fun name => { module := name }
  let clean ← importModules imports {}
  if clean.header.moduleNames.any ((`EFX).isPrefixOf ·) then
    throwError "The fresh environment already contains a project module."
  let replayed ← clean.replay project
  for name in names do
    unless replayed.contains name do throwError "Kernel replay did not reconstruct {name}."
  logInfo "The cubic theorem, bounded completion, support reduction, price computation and scan counts passed the dependency audit."
  logInfo m!"Inspected {names.length} project declarations, including {theoremCount} theorems. Transitive axioms: {used.axioms.qsort Name.lt |>.toList}."
  logInfo m!"The kernel replayed all {names.length} project declarations."
