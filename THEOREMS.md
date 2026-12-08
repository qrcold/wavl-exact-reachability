# Manuscript and Lean statements

All declarations below are in `WAVLTree`, including its indicated subnamespaces. The label column is the manuscript's LaTeX label, stable when theorem numbers move. `lake env lean tools/CheckStatements.lean` in `code/` prints the types. The [bridges](code/tools/CheckBridges.lean) link the peak statements to actual update lists.

| Manuscript label or formula | Lean declaration | Source |
|---|---|---|
| `sec:construct`, strict ordered rank states | `WAVL`, `RankWAVL`, `Ordered` | [Basic](code/WAVLTree/Basic.lean) |
| `sec:construct`, update relations | `ValidNoRotationRun`, `Full.Step.exists`, `Full.embed_run` | [Update](code/WAVLTree/Update.lean), [FullRun](code/WAVLTree/FullRun.lean), [FullEmbedding](code/WAVLTree/FullEmbedding.lean) |
| `lem:avl`, AVL insertion starting case | `avl_reachable`, `avl_reachable_exact_counts` | [AVLDepthOrder](code/WAVLTree/AVLDepthOrder.lean), [OperationAccounting](code/WAVLTree/OperationAccounting.lean) |
| `lem:shift`, one root boundary | `rank_shift_specs`, `DownBoundary`, `UpBoundary` | [RankShift](code/WAVLTree/RankShift.lean), [RankShiftSpec](code/WAVLTree/RankShiftSpec.lean) |
| `lem:pred` and `thm:reach` | `deepest22_predecessor`, `wavl_reachable_count22`, `wavl_reachable` | [Deepest22Predecessor](code/WAVLTree/Deepest22Predecessor.lean), [Reachability](code/WAVLTree/Reachability.lean) |
| `lem:extension` and `lem:lineardown` | `Extension.avl_extension_run`, `Pruning.linear_down_program` | [InsertionExtension](code/WAVLTree/InsertionExtension.lean), [LinearDown](code/WAVLTree/LinearDown.lean) |
| `eq:raise-cost` and Fibonacci construction | `Raising.raiseGrowth_golden`, `Raising.raise_restore_program`, `Fibonacci.fibonacci_construction_power` | [RaisingAVL](code/WAVLTree/RaisingAVL.lean), [FibonacciConstruction](code/WAVLTree/FibonacciConstruction.lean) |
| Fibonacci length and peak bounds | `weightedRankVolume_power_bound`, `Audit.fibonacci_peak_exists` | [WeightedRankBudget](code/WAVLTree/WeightedRankBudget.lean), [CheckBridges](code/tools/CheckBridges.lean) |
| `eq:capacity` and `lem:capacity` | `avlCompletionPotential`, `Full.Insert.capacity_growth`, `Full.Delete.capacity_le` | [AVLCompletionLower](code/WAVLTree/AVLCompletionLower.lean), [FullCapacityUpdates](code/WAVLTree/FullCapacityUpdates.lean) |
| `eq:capacity-run` | `Full.Run.length_add_size_lower` | [FullRun](code/WAVLTree/FullRun.lean) |
| `lem:slots` and exact-size shortest-distance lower bound | `rankedSlots_interpolate`, `Full.exact_size_fibonacci_lower` | [RankedSizeInterpolation](code/WAVLTree/RankedSizeInterpolation.lean), [FullDistanceLower](code/WAVLTree/FullDistanceLower.lean) |
| `thm:optimal`, restricted and full optimal worst distance | `worstShortestDistance_golden_theta`, `Full.full_worst_distance_theta`, `Full.full_exact_size_optimal_complexity` | [GoldenDistanceComplexity](code/WAVLTree/GoldenDistanceComplexity.lean), [FullComplexity](code/WAVLTree/FullComplexity.lean) |
| `thm:peak`, exact formula and quadratic bound | `OriginalSpaceWitness.weight`, `baseWeight_nil_sum`, `wavl_reachable_peak_quadratic_via_nil_accounting` | [OptimalSpaceResults](code/WAVLTree/OptimalSpaceResults.lean), [BasePredecessorSize](code/WAVLTree/BasePredecessorSize.lean), [PeakNilGlobal](code/WAVLTree/PeakNilGlobal.lean) |
| `lem:peak-envelope` and `thm:peak`, tight order | `baseWeight_tradeoff`, `maxSpace_matching`, `worstOriginalPeak_theta` | [OptimalSpaceUpper](code/WAVLTree/OptimalSpaceUpper.lean), [OptimalSpaceResults](code/WAVLTree/OptimalSpaceResults.lean), [ReleasePeakTheta](code/WAVLTree/ReleasePeakTheta.lean) |
| `eq:Q` and exact list length | `deletionPathCount`, `LeftLiftConstruction.deletion_labels`, `wavl_exact_recipe_length` | [DeletionPathCounting](code/WAVLTree/DeletionPathCounting.lean), [LengthRecipe](code/WAVLTree/LengthRecipe.lean) |
| `eq:fork`, original and NIL label partition | `nilRestoreLabels_quadratic`, `recipeLength_original_remainder` | [NILWeightedBound](code/WAVLTree/NILWeightedBound.lean) |
| `eq:edge` and `eq:exact-kernel`, exact weight transform | `ReplayEdgeKind.probability_credit_cost`, `originalEligibleKernelFold_exact`, `replaySourceLedger_kernel` | [GlobalReplayBranches](code/WAVLTree/GlobalReplayBranches.lean), [OriginalLargeLabels](code/WAVLTree/OriginalLargeLabels.lean), [ReplaySourceLedger](code/WAVLTree/ReplaySourceLedger.lean) |
| `lem:midpoint`, `eq:high`, `eq:low` | `strictReplayEndpointMass_joint_local`, `originalHighBarrierFold_budget`, `replayBandKernel_sum` | [StrictReplayJointLocal](code/WAVLTree/StrictReplayJointLocal.lean), [ReplayBarrierSplit](code/WAVLTree/ReplayBarrierSplit.lean), [ReplayBandKernel](code/WAVLTree/ReplayBandKernel.lean) |
| `eq:cutoff` | `recipeLength_sharp_cutoff` | [SharpReplayLength](code/WAVLTree/SharpReplayLength.lean) |
| `app:window`, lower bounds on real targets of every size | `lateWindowFamily_size_upper`, `lateWindowEndpointMass_window_lower`, `lateWindow_exact_size_actual_log_lower` | [LateWindowFamilySize](code/WAVLTree/LateWindowFamilySize.lean), [LateWindowBridgeGeometry](code/WAVLTree/LateWindowBridgeGeometry.lean), [LateWindowExactPadding](code/WAVLTree/LateWindowExactPadding.lean) |
| `thm:length`, tight order and authentic witnesses | `worstRecipeLength_sharp_theta`, `wavl_exact_size_sharp_complexity` | [SharpReplayComplexity](code/WAVLTree/SharpReplayComplexity.lean) |
