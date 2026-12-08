import WAVLTree
import Lean

open Lean Elab Command

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#check WAVLTree.avl_reachable
#check WAVLTree.deepest22_predecessor
#check WAVLTree.wavl_reachable
#check WAVLTree.wavl_reachable_peak_quadratic_via_nil_accounting
#check WAVLTree.wavl_exact_recipe_length
#check WAVLTree.maxSpace_matching
#check WAVLTree.worstOriginalPeak_theta
#check WAVLTree.worstRecipeLength_sharp_theta
#check WAVLTree.wavl_exact_size_sharp_complexity
#check WAVLTree.worstShortestDistance_golden_theta
#check WAVLTree.Full.embed_run
#check WAVLTree.Full.Step.exists
#check WAVLTree.Full.full_exact_size_optimal_complexity
#check WAVLTree.Full.full_worst_distance_theta

run_cmd do
  let env ← getEnv
  let entries := env.constants.toList.toArray.qsort (fun a b => Name.lt a.1 b.1)
  for (name, info) in entries do
    if name.toString.startsWith "WAVLTree." || name.toString.startsWith "_private.WAVLTree." then
      let kind := match info with
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .thmInfo _ => "theorem"
        | .defnInfo val => if val.safety == .unsafe then "unsafe" else "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      let deps := info.getUsedConstantsAsSet.toList.filter (fun n =>
        n.toString.startsWith "WAVLTree." || n.toString.startsWith "_private.WAVLTree.")
      let axs ← Lean.collectAxioms name
      logInfo m!"AUDITDECL {name} | {kind} | AXIOMS {axs.toList} | DEPS {deps}"
      if kind == "axiom" || kind == "opaque" || kind == "unsafe" then
        throwError "Unexpected project declaration: {name} ({kind})"
      for ax in axs do
        if ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
          throwError "Unexpected axiom dependency: {name} -> {ax}"
