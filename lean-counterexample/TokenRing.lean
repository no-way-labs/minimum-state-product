/-
  TokenRing

  The model of a self-stabilizing token ring (`TokenRing.Model`), two
  kernel-checked systems that refute the lower bound claimed in paper2
  (`TokenRing.N9Counterexample`, `TokenRing.N10Counterexample`), and the valid
  systems behind the upper bounds, one module each.  `TokenRing.UpperBounds`
  collects the bounds, and `TokenRing.UpperBoundsClb` restates the strip
  bounds from the CLB rule.

  `TokenRing.Challenge` is not imported here.  It states the main theorems
  with `sorry` for their proofs, and `lake comparator` judges this module
  against it (`comparator.json`).
-/
import TokenRing.Model
import TokenRing.N9Counterexample
import TokenRing.N10Counterexample
import TokenRing.UpperBounds
import TokenRing.UpperBoundsClb
