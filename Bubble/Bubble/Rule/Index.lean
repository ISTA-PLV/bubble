-- SPDX-License-Identifier: Apache-2.0
module

public meta import Bubble.Frontend.Attribute
public meta import Bubble.Index.Basic
public meta import Bubble.Search.Configure

public meta section

namespace Bubble

open Lean Meta Iris.BI

/-- Built-in tactic rules. -/
private def builtinRule (name : Name) (descr : TacticDescr) (probability : Percent) : Rule where
  id := { name, builder := .tactic descr, scope := .global }
  indexingMode := .unindexed
  successProb := probability

def identityRule : Rule :=
  builtinRule `identity .identity .medium

def applyHypsRule : Rule :=
  builtinRule `applyHyps .applyHyps .high

def haveHypsRule : Rule :=
  builtinRule `haveHyps .haveHyps .medium

def icasesRule : Rule :=
  builtinRule `icases .icases .low

def icasesFalseRule : Rule :=
  builtinRule `icasesFalse .icasesFalse .almost

def ipureIntroRule : Rule :=
  builtinRule `ipureIntro .ipureIntro .high

def ileftRule : Rule :=
  builtinRule `ileft .ileft .high

def irightRule : Rule :=
  builtinRule `iright .iright .high

def iexistRule : Rule :=
  builtinRule `iexist .iexist .almost

def imodIntroRule : Rule :=
  builtinRule `imodIntro .imodIntro .medium

def imodRule : Rule :=
  builtinRule `imod .imod .low

def isplitRule : Rule :=
  builtinRule `isplit .isplit .almost

def tacticsIndex : Index :=
  ({} : Index)
    |>.add identityRule identityRule.indexingMode
    |>.add applyHypsRule applyHypsRule.indexingMode
    |>.add icasesRule icasesRule.indexingMode
    |>.add icasesFalseRule icasesFalseRule.indexingMode
    |>.add ipureIntroRule ipureIntroRule.indexingMode
    |>.add ileftRule ileftRule.indexingMode
    |>.add irightRule irightRule.indexingMode
    |>.add iexistRule iexistRule.indexingMode
    |>.add imodIntroRule imodIntroRule.indexingMode
    |>.add imodRule imodRule.indexingMode
    |>.add isplitRule isplitRule.indexingMode

/--
  The rule for a registered theorem. Forward rules act on hypotheses, so they stay
  unindexed. A backward bi-entailment is indexed by the side it produces: the
  right-hand side for `mp`, the left-hand side for `mpr`.
-/
private def theoremRule (scope : RuleScope) (direction : RuleDirection)
    (decl : Name) (probability : Percent) (form : TheoremApplyForm) : MetaM Rule := do
  let indexingMode ← match direction, form with
    | .forward, _ | .backward, .direct => pure .unindexed
    | .backward, form => do
      let (_, _, body) ← forallMetaTelescopeReducing (← getConstInfo decl).type
      let some args := (← whnf body).appM? ``BIBase.BiEntails | pure .unindexed
      let some lhs := args[args.size - 2]? | pure .unindexed
      let some rhs := args[args.size - 1]? | pure .unindexed
      IndexingMode.targetMatching (if form == .mp then rhs else lhs)
  return {
    id := {
      name := decl
      builder := match direction with
        | .backward => .backward form
        | .forward => .forward form
      scope
    }
    indexingMode
    successProb := probability
  }

/--
  Rules registered with `@[ibubble]`. A theorem mentioned by a local rule edit in
  the same direction (`with` or `without`) is left out, so the local edit wins.
-/
private def globalIndex (localRules : Array LocalTheoremRule) (enableForward? : Bool) :
    MetaM Index := do
  let forwardLemmas ← if enableForward? then getIbubbleForwardLemmas else pure #[]
  let registered := [
    (RuleDirection.backward, ← getIbubbleBackwardLemmas),
    (RuleDirection.forward, forwardLemmas)
  ]
  let mut index : Index := {}
  for (direction, entries) in registered do
    for entry in entries do
      if localRules.any λ rule => rule.direction == direction && rule.decl == entry.decl then
        continue
      let rule ← theoremRule .global direction entry.decl entry.successProbability entry.form
      index := index.add rule rule.indexingMode
  return index

/--
  Rules added for a single `ibubble` invocation with `with [...]`. `without [...]`
  takes priority: a theorem erased in the same direction is not added.
-/
private def localIndex (localRules : Array LocalTheoremRule) : MetaM Index := do
  let mut index : Index := {}
  for localRule in localRules do
    let .insert probability := localRule.action | continue
    let erased := localRules.any λ rule =>
      rule.action matches .erase &&
        rule.direction == localRule.direction && rule.decl == localRule.decl
    if erased then continue
    let rule ← theoremRule .local localRule.direction localRule.decl probability localRule.form
    index := index.add rule rule.indexingMode
  return index

/-- Return back all potential rules' set in `Bubble`. -/
def buildIndex (config : SearchConfig) : MetaM Index := do
  /- Forward reasoning (forward theorem rules and `haveHyps`) is opt-in. Local
     `with [forward ...]` rules are rejected by the parser when it is disabled. -/
  let tactics := if config.enableForward? then
      tacticsIndex.add haveHypsRule haveHypsRule.indexingMode
    else tacticsIndex
  return tactics.merge (← globalIndex config.localTheoremRules config.enableForward?)
    |>.merge (← localIndex config.localTheoremRules)

end Bubble
