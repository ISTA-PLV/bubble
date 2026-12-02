-- SPDX-License-Identifier: Apache-2.0
module

public section

namespace Bubble

/- Specify strategy. -/
declare_syntax_cat ibubbleStrategy
syntax "bestFirst" : ibubbleStrategy
syntax "depthFirst" : ibubbleStrategy
syntax "breadthFirst" : ibubbleStrategy

/- Disable simplification during normalization. It is enabled unless `noSimp` is given. -/
declare_syntax_cat ibubbleNormMode
syntax "noSimp" : ibubbleNormMode

/- Enable forward reasoning during search: forward theorem rules and the built-in
`haveHyps` rule. It is disabled unless `forward` is given. -/
declare_syntax_cat ibubbleForwardMode
syntax "forward" : ibubbleForwardMode

/- Pure-goal behavior: either run a solver or stop after `ipureintro`. -/
declare_syntax_cat ibubblePureSolver
syntax "pureBy" tactic : ibubblePureSolver
syntax "pureStop" : ibubblePureSolver

/- Bound repeated uses of one theorem along a search branch. -/
declare_syntax_cat ibubbleTheoremLimit
syntax "maxTheoremUses" ppSpace num : ibubbleTheoremLimit

/- Bound search depth and, consequently, the normalization steps available to a goal. -/
declare_syntax_cat ibubbleDepthLimit
syntax "maxDepth" ppSpace num : ibubbleDepthLimit

/- Local rule edits for one `ibubble` invocation. -/
/- Which side of a bi-entailment a rule uses. -/
declare_syntax_cat ibubbleTheoremForm (behavior := symbol)
syntax &"mp" : ibubbleTheoremForm
syntax &"mpr" : ibubbleTheoremForm

declare_syntax_cat ibubbleRuleDirection
syntax "backward" (ppSpace ibubbleTheoremForm)? : ibubbleRuleDirection
syntax "forward" (ppSpace ibubbleTheoremForm)? : ibubbleRuleDirection

declare_syntax_cat ibubbleLocalRule
syntax ibubbleRuleDirection ppSpace ident (ppSpace num "%")? : ibubbleLocalRule
syntax ident (ppSpace num "%")? : ibubbleLocalRule

declare_syntax_cat ibubbleErasedRule
syntax ibubbleRuleDirection ppSpace ident : ibubbleErasedRule
syntax ident : ibubbleErasedRule

declare_syntax_cat ibubbleWithRules
syntax "with" "[" ibubbleLocalRule,* "]" : ibubbleWithRules

declare_syntax_cat ibubbleWithoutRules
syntax "without" "[" ibubbleErasedRule,* "]" : ibubbleWithoutRules

syntax (name := ibubbleTactic)  "ibubble"
  (ppSpace ibubbleStrategy)? (ppSpace ibubbleNormMode)? (ppSpace ibubbleForwardMode)?
  (ppSpace ibubblePureSolver)? (ppSpace ibubbleTheoremLimit)?
  (ppSpace ibubbleDepthLimit)?
  (ppSpace ibubbleWithRules)? (ppSpace ibubbleWithoutRules)? : tactic
syntax (name := ibubbleTactic?) "ibubble?"
  (ppSpace ibubbleStrategy)? (ppSpace ibubbleNormMode)? (ppSpace ibubbleForwardMode)?
  (ppSpace ibubblePureSolver)? (ppSpace ibubbleTheoremLimit)?
  (ppSpace ibubbleDepthLimit)?
  (ppSpace ibubbleWithRules)? (ppSpace ibubbleWithoutRules)? : tactic

end Bubble
