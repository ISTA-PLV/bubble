-- SPDX-License-Identifier: Apache-2.0
module

public meta import Bubble.Rule.Tactic.HaveHyps

public meta section

namespace Bubble.Forward

open Lean Elab Tactic Meta Qq Iris.ProofMode

initialize registerTraceClass `ibubble.forward

/--
  Orient a bi-entailment `P ⊣⊢ Q` into `P ⊢ Q` (`mp`) or `Q ⊢ P` (`mpr`).
  Bridging the bi-entailment directly would let typeclass search pick either side.
-/
private def orient (form : TheoremApplyForm) (type : Expr) : Expr :=
  match form, type.consumeMData with
  | .direct, _ => type
  | form, .app (.app (.app (.app (.const ``Iris.BI.BIBase.BiEntails us) prop) inst) lhs) rhs =>
      let entails := mkApp2 (.const ``Iris.BI.BIBase.Entails us) prop inst
      if form == .mp then mkApp2 entails lhs rhs else mkApp2 entails rhs lhs
  | _, _ => type

/- Instantiate a forward theorem and bridge its statement into an Iris proposition. -/
private def instantiateTheorem? (irisGoal : IrisGoal) (decl : Name)
    (form : TheoremApplyForm) : MetaM (Option Q($irisGoal.prop)) := do
  let { prop, bi, .. } := irisGoal
  let theoremType ← inferType (← mkConstWithFreshMVarLevels decl)
  let (args, binderInfos, type) ← forallMetaTelescope theoremType
  unless ← Meta.isProp type do return none
  let type := orient form (← instantiateMVars type)
  have type : Q(Prop) := type
  let hyp ← mkFreshExprMVarQ prop
  let .some _ ← Bubble.Tactic.trySynthInstanceProbeQ
      q(AsEmpValid .into $type .in $prop $bi $hyp)
    | return none
  for arg in args, binderInfo in binderInfos do
    if binderInfo.isInstImplicit && !(← arg.mvarId!.isAssigned) then
      let some inst ← (try synthInstance? (← inferType arg) catch _ => pure none)
        | return none
      unless ← isDefEq arg inst do return none
  return some (← instantiateMVars hyp)

def run (input : RuleInput) : TacticM RuleOutput := do
  input.state.restore
  input.goal.withContext do
    let some irisGoal ← Bubble.Tactic.irisGoal? input.goal | return RuleOutput.ofSpecs #[]
    let { name := decl, builder, .. } := input.matchResult.rule.id
    let form := match builder with
      | .forward form => form
      | _ => .direct
    let some hyp ← instantiateTheorem? irisGoal decl form
      | trace[ibubble.forward] "forward {decl}: statement is not an Iris entailment"
        input.state.restore
        return RuleOutput.ofSpecs #[]
    /- Like `haveHyps`, but the theorem is persistent and is not removed from the context. -/
    let (premises, conclusion) :=
      (← Bubble.Tactic.HaveHyps.parseHypothesis? (bi := irisGoal.bi) q(true) hyp).getD
        (#[], hyp)
    let (goals, generatedHyp?) ←
      Bubble.Tactic.HaveHyps.mkChildren irisGoal (← input.goal.getTag) input.depth
        irisGoal.hyps premises conclusion
    return .ofSpec {
      goals
      postState := ← Meta.saveState
      effect := {
        generatedSpatialHyps := generatedHyp?.toArray
        multiGoalAction? := if goals.size > 1 then some .partitionContext else none
      }
    }

end Bubble.Forward
