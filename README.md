# Bubble

Bubble provides `ibubble`, a general-purpose finishing tactic (inspired by Aesop) for [Iris Lean](https://github.com/leanprover-community/iris-lean). For its design and search algorithm, see our [paper](https://yunsongyang.com/files/bubble.pdf).

## Installation

Add Bubble to your project's `lakefile.toml`:

```toml
[[require]]
name = "bubble"
git = "https://github.com/ISTA-PLV/bubble.git"
rev = "main"
subDir = "Bubble"
```

Then run `lake update bubble`. Bubble already depends on Iris Lean, so you do not need to require Iris separately. Your project should use the same Lean toolchain as `Bubble/lean-toolchain`.

## Build

The core package `Bubble` is separate from its test package `BubbleTest`, so downstream users do not need the test dependencies.

```sh
cd Bubble
lake build
```

To run the tests:

```sh
cd BubbleTest
lake test
```

`Bubble/` depends only on Iris; `BubbleTest/` also depends on Coinductive.

## Usage

```lean
import Bubble
open Iris BI

variable {PROP : Type} [BI PROP] (P Q : PROP)

example : P -∗ □ (P -∗ Q) -∗ Q := by
  ibubble
```

Use `ibubble?` to print the proof script that `ibubble` finds, and then you can replace the invocation with the script to reuse the proof (once for all).

## Pure goals

When the search reaches a pure Lean goal `⌜φ⌝`, it runs a solver on `φ`.

- `ibubble`: uses `assumption` (the default).
- `ibubble pureBy <tac>`: uses `<tac>`, e.g. `ibubble pureBy simp [*]`. One internal search fails if `<tac>` does not close the goal.
- `ibubble pureStop`: does not solve pure goals. They are returned as remaining goals after `ibubble`:
  ```lean
  ibubble pureStop
  · simp
  · assumption
  ```

**Warning:** `pureStop` stops at the first pure goal it encounters, and that goal may not be provable.

## Options

Options are written in this order, and each one is optional:

```lean
ibubble [strategy] [noSimp] [forward] [pureBy <tac> | pureStop]
        [maxTheoremUses n] [maxDepth n] [with [...]] [without [...]]
```

- `bestFirst` (the default), `depthFirst`, `breadthFirst`: the search strategy.
- `noSimp`: disables `simp` during normalization. `simp` is enabled by default.
- `forward`: enables forward reasoning (see [Forward reasoning](#forward-reasoning)). It is disabled by default.
- `maxTheoremUses n`: how many times one theorem can be used along a search branch (default: 2).
- `maxDepth n`: the maximum depth of the search tree (default: 100).

## Rules

Register a theorem with a success probability. Rules with a higher probability are tried first. Rules are *backward* by default.

```lean
@[ibubble 75%] theorem foo ...                -- backward rule
@[ibubble backward 75%] theorem foo ...       -- the same
@[ibubble forward 50%] theorem bar ...        -- forward rule
@[ibubble forward 50% backward 25%] theorem bar ...  -- both
```

To register a theorem that is already defined, use `attribute`. Add `local` to limit the rule to the current section or file:

```lean
section
attribute [local ibubble 50%] baz   -- only inside this section

theorem qux ... := by
  ibubble                          -- may use baz
end
```

Add (`with`) or remove (`without`) rules for one call. `with` comes first, and `without` wins if a theorem is in both:

```lean
ibubble with [baz, qux 10%, backward foo]
ibubble without [foo, forward bar]
ibubble with [baz] without [foo]
```

A rule given in `with` or `without` replaces the registered rule of the same theorem and direction for this call. Without a direction, a rule is backward, so `without [bar]` does not remove the forward rule `bar`; write `without [forward bar]`.

### Bi-entailments

A bi-entailment `P ⊣⊢ Q` must say which side it uses: `mp` reads it as `P ⊢ Q`, and `mpr` reads it as `Q ⊢ P`. This holds for both backward and forward rules, in attributes and in `with`:

```lean
@[ibubble backward mpr 50%] theorem wp_unfold : WP e {{ Φ }} ⊣⊢ wpF e Φ := ...
attribute [local ibubble forward mp 10%] fupd_wpi_empty
ibubble with [backward mp foo]
```

Without `mp` or `mpr`, registering a bi-entailment is an error, and so is `mp`/`mpr` on a theorem that is not a bi-entailment. A backward `mp` rule is tried on goals that match `Q`, and a backward `mpr` rule on goals that match `P`. If you need both sides, register one and add the other with `with` where you need it.

## Forward reasoning

With `ibubble forward`, the search also reasons forward from the hypotheses:

- it specializes wand hypotheses, like `ihave H := H1 $$ H2`;
- it applies forward rules: a theorem `P₁ ∗ P₂ ⊢ Q` turns hypotheses `P₁` and `P₂` into a new hypothesis `Q`.

```lean
@[ibubble forward 50%]
theorem ab_cd : A ∗ B ⊢ C ∗ D := ...

example : A ∗ B ⊢ D ∗ C := by
  ibubble forward
```

Forward rules are tried on every goal, so they can make the search much slower. This is why forward reasoning is disabled by default, and a forward rule should have a low probability. Using `with [forward bar]` without `forward` is an error.

Copyright (c) 2026 Institute of Science and Technology Austria (ISTA).

Licensed under the Apache License, Version 2.0.
