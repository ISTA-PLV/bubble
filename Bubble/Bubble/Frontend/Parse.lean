-- SPDX-License-Identifier: Apache-2.0
module

public meta import Iris.ProofMode.Tactics.Basic
public meta import Bubble.Frontend.Basic
public meta import Bubble.Search.Configure

public meta section

namespace Bubble

open Lean Elab Tactic

private meta def parseStrategy (stx : Syntax) : TermElabM Strategy := do
  match stx with
  | `(ibubbleStrategy| bestFirst) => pure .bestFirst
  | `(ibubbleStrategy| depthFirst) => pure .depthFirst
  | `(ibubbleStrategy| breadthFirst) => pure .breadthFirst
  | _ => throwUnsupportedSyntax

private meta def parsePureSolver (stx : Syntax) : TermElabM (Bool × Syntax) := do
  match stx with
  | `(ibubblePureSolver| pureBy $solver:tactic) => pure (false, solver.raw)
  | `(ibubblePureSolver| pureStop) => pure (true, defaultPureSolver)
  | _ => throwUnsupportedSyntax

private meta def parseTheoremLimit (stx : Syntax) : TermElabM Nat := do
  match stx with
  | `(ibubbleTheoremLimit| maxTheoremUses $limit:num) =>
      let some limit := limit.raw.isNatLit?
        | throwError "ibubble: expected a numeral theorem-use limit"
      if limit == 0 then
        throwError "ibubble: maxTheoremUses must be positive"
      return limit
  | _ => throwUnsupportedSyntax

private meta def parseDepthLimit (stx : Syntax) : TermElabM Nat := do
  match stx with
  | `(ibubbleDepthLimit| maxDepth $limit:num) =>
      let some limit := limit.raw.isNatLit?
        | throwError "ibubble: expected a numeral search-depth limit"
      if limit == 0 then
        throwError "ibubble: maxDepth must be positive"
      return limit
  | _ => throwUnsupportedSyntax

private meta def parseSuccessProbability (p : Syntax) : TermElabM Percent := do
  let some p := p.isNatLit?
    | throwError "ibubble: expected a numeral success probability for local rule"
  match Percent.ofNat p with
  | some p => return p
  | none => throwError
      "ibubble: local rule success probability '{p}%' is not between 0 and 100"

private meta def parseRuleDecl (declStx : Syntax) : TermElabM Name := do
  Lean.Elab.realizeGlobalConstNoOverloadWithInfo declStx

private meta def parseRuleDirection (stx : Syntax) :
    TermElabM (RuleDirection × TheoremApplyForm) := do
  let (direction, form?) ← match stx with
    | `(ibubbleRuleDirection| backward $[$form:ibubbleTheoremForm]?) => pure (.backward, form)
    | `(ibubbleRuleDirection| forward $[$form:ibubbleTheoremForm]?) => pure (.forward, form)
    | _ => throwUnsupportedSyntax
  let some form := TheoremApplyForm.ofSyntax? (form?.map (·.raw)) | throwUnsupportedSyntax
  return (direction, form)

private meta def mkLocalRule (direction : RuleDirection) (form : TheoremApplyForm)
    (declStx : Syntax) (action : LocalRuleAction) : TermElabM LocalTheoremRule := do
  let decl ← parseRuleDecl declStx
  if action matches .insert _ then
    withRef declStx <| checkTheoremForm decl form
  return { direction, decl, action, form }

private meta def parseLocalRule (stx : Syntax) : TermElabM LocalTheoremRule := do
  match stx with
  | `(ibubbleLocalRule| $declStx:ident) =>
      mkLocalRule .backward .direct declStx (.insert .hundred)
  | `(ibubbleLocalRule| $declStx:ident $p:num %) =>
      mkLocalRule .backward .direct declStx (.insert (← parseSuccessProbability p))
  | `(ibubbleLocalRule| $dir:ibubbleRuleDirection $declStx:ident) =>
      let (direction, form) ← parseRuleDirection dir
      mkLocalRule direction form declStx (.insert .hundred)
  | `(ibubbleLocalRule| $dir:ibubbleRuleDirection $declStx:ident $p:num %) =>
      let (direction, form) ← parseRuleDirection dir
      mkLocalRule direction form declStx (.insert (← parseSuccessProbability p))
  | _ => throwUnsupportedSyntax

private meta def parseErasedRule (stx : Syntax) : TermElabM LocalTheoremRule := do
  match stx with
  | `(ibubbleErasedRule| $declStx:ident) =>
      mkLocalRule .backward .direct declStx .erase
  | `(ibubbleErasedRule| $dir:ibubbleRuleDirection $declStx:ident) =>
      let (direction, form) ← parseRuleDirection dir
      mkLocalRule direction form declStx .erase
  | _ => throwUnsupportedSyntax

private meta def parseWithRules (stx : TSyntax `ibubbleWithRules) :
    TermElabM (Array LocalTheoremRule) := do
  match stx with
  | `(ibubbleWithRules| with [$[$rules:ibubbleLocalRule],*]) =>
      rules.mapM parseLocalRule
  | _ => throwUnsupportedSyntax

private meta def parseWithoutRules (stx : TSyntax `ibubbleWithoutRules) :
    TermElabM (Array LocalTheoremRule) := do
  match stx with
  | `(ibubbleWithoutRules| without [$[$rules:ibubbleErasedRule],*]) =>
      rules.mapM parseErasedRule
  | _ => throwUnsupportedSyntax

private meta def mkConfig (generateScript? : Bool)
    (strategyStx? : Option (TSyntax `ibubbleStrategy))
    (normModeStx? : Option (TSyntax `ibubbleNormMode))
    (forwardModeStx? : Option (TSyntax `ibubbleForwardMode))
    (pureSolverStx? : Option (TSyntax `ibubblePureSolver))
    (theoremLimitStx? : Option (TSyntax `ibubbleTheoremLimit))
    (depthLimitStx? : Option (TSyntax `ibubbleDepthLimit))
    (withRulesStx? : Option (TSyntax `ibubbleWithRules))
    (withoutRulesStx? : Option (TSyntax `ibubbleWithoutRules)) : TermElabM SearchConfig := do
  let strategy ← match strategyStx? with
    | none => pure .bestFirst
    | some strategyStx => parseStrategy strategyStx
  let enableSimp? := normModeStx?.isNone
  let enableForward? := forwardModeStx?.isSome
  let (pureStop?, pureSolver) ← match pureSolverStx? with
    | none => pure (false, defaultPureSolver)
    | some pureSolverStx => parsePureSolver pureSolverStx
  let theoremUseLimit ← match theoremLimitStx? with
    | none => pure defaultMaxTheoremUses
    | some theoremLimitStx => parseTheoremLimit theoremLimitStx
  let depthLimit ← match depthLimitStx? with
    | none => pure ({} : SearchConfig).maxDepth
    | some depthLimitStx => parseDepthLimit depthLimitStx
  let withRules ← match withRulesStx? with
    | none => pure #[]
    | some withRulesStx => parseWithRules withRulesStx
  let withoutRules ← match withoutRulesStx? with
    | none => pure #[]
    | some withoutRulesStx => parseWithoutRules withoutRulesStx
  unless enableForward? do
    if let some rule := withRules.find? (·.direction == .forward) then
      throwError
        "ibubble: `with [forward {rule.decl}]` needs forward reasoning; add `forward`"
  let localTheoremRules := withRules ++ withoutRules
  return {
    generateScript?
    strategy
    enableSimp?
    enableForward?
    pureSolver
    pureStop?
    «maxTheoremUses» := theoremUseLimit
    «maxDepth» := depthLimit
    localTheoremRules
  }

/- Parse given syntax into search configuration -/
meta def parse (stx : Syntax) : TermElabM SearchConfig := do
  withRef stx do
    match stx with
    | `(tactic| ibubble $[$strategy:ibubbleStrategy]? $[$normMode:ibubbleNormMode]?
        $[$forwardMode:ibubbleForwardMode]?
        $[$pureSolver:ibubblePureSolver]?
        $[$theoremLimit:ibubbleTheoremLimit]?
        $[$depthLimit:ibubbleDepthLimit]?
        $[$withRules:ibubbleWithRules]? $[$withoutRules:ibubbleWithoutRules]?) =>
        mkConfig false strategy normMode forwardMode pureSolver theoremLimit depthLimit
          withRules withoutRules
    | `(tactic| ibubble? $[$strategy:ibubbleStrategy]? $[$normMode:ibubbleNormMode]?
        $[$forwardMode:ibubbleForwardMode]?
        $[$pureSolver:ibubblePureSolver]?
        $[$theoremLimit:ibubbleTheoremLimit]?
        $[$depthLimit:ibubbleDepthLimit]?
        $[$withRules:ibubbleWithRules]? $[$withoutRules:ibubbleWithoutRules]?) =>
        mkConfig true strategy normMode forwardMode pureSolver theoremLimit depthLimit
          withRules withoutRules
    | _ =>
        throwUnsupportedSyntax

end Bubble
