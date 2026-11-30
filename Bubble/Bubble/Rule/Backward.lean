-- SPDX-License-Identifier: Apache-2.0
module

public meta import Bubble.Rule.Tactic.Basic

public meta section

namespace Bubble.Backward

open Lean Elab Lean.Elab.Tactic Meta

initialize registerTraceClass `ibubble.backward

private def openGoals (goals : List MVarId) : MetaM (Array MVarId) := do
  goals.foldlM (init := #[]) fun result goal => do
    if ← goal.isAssignedOrDelayedAssigned then return result
    return result.push goal

def run (input : RuleInput) : TacticM RuleOutput := do
  input.state.restore
  let before ← Lean.Elab.Tactic.saveState
  let some parentIrisGoal ← Bubble.Tactic.irisGoal? input.goal
    | return RuleOutput.ofSpecs #[]
  let { name, builder, .. } := input.matchResult.rule.id
  let form := match builder with
    | .backward form => form
    | _ => .direct
  let decl ← form.applyTerm name
  let tactic ← `(tactic| iapply $decl:term)
  try
    let generated ← withSuppressedMessages <| evalTacticAt tactic input.goal
    unless ← input.goal.isAssignedOrDelayedAssigned do
      before.restore
      return RuleOutput.ofSpecs #[]
    let mut childGoals : Array MVarId := #[]
    for goal in generated do
      unless ← goal.isAssignedOrDelayedAssigned do
        match ← Bubble.Tactic.irisGoal? goal with
        | some childIrisGoal =>
          /- Each generated Iris goal should be equipped with the full parent context. -/
          let template := { parentIrisGoal with goal := childIrisGoal.goal }
          let child ← goal.withContext do
            mkFreshExprSyntheticOpaqueMVar template.toExpr (← goal.getTag)
          childGoals := childGoals.push child.mvarId!
        | none =>
          let isPure ← goal.withContext do
            isProp (← instantiateMVars (← goal.getType))
          if !isPure || input.config.pureStop? then
            continue
          else
            let produced ← withSuppressedMessages <|
              evalTacticAt input.config.pureSolver goal
            let remaining ← openGoals produced
            unless remaining.isEmpty do
              before.restore
              return RuleOutput.ofSpecs #[]
    let goals ← childGoals.mapM fun goal =>
      liftM (m := MetaM) <| SubGoal.ofMVar goal
    return .ofSpec {
      goals
      postState := ← Meta.saveState
      effect := {
        multiGoalAction? := if goals.size > 1 then some .partitionContext else none
      }
    }
  catch exception =>
    trace[ibubble.rule] "backward {input.matchResult.rule.id.name} failed: {exception.toMessageData}"
    before.restore
    return RuleOutput.ofSpecs #[]

end Bubble.Backward
