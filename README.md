# Price-ordered exchanges for complete approximate EFX

For every finite nonempty set of agents and every finite set of goods with nonnegative additive values, the development proves that a complete α-EFX allocation exists for the unique real root of 2α³ − 2α² + 2α − 1 = 0. The factor is approximately 0.647798871261. Every comparison includes the removal of goods worth zero to the observer. The same allocation satisfies the rational guarantee 20/31. [Public theorems](EFX/Finite.lean) · [Paper](../reassigned_triples_efx/main.pdf)

## What the runtime theorems check

- The support reduction can use the alternating-search certificate of a maximum-cardinality positive matching. It freezes singleton bundles and glues the remaining allocation to them. The empty-core case puts all remaining goods in one previously empty bundle. [Support reduction](EFX/Support.lean)
- On the surviving core, a positive saturating matching suffices to normalize a profile with arbitrary zero entries. The price computation stores one dummy vertex and tabulates exactly one relaxation round per real agent. The sparse maximum-product augmentation tables attain the largest bounded-walk score, and their scan counters count every inspected residual edge. [Matching](EFX/Matching.lean) · [Compressed prices](EFX/CompressedPrices.lean) · [Augmentation tables](EFX/AugmentingPaths.lean)
- The replacement procedure tests each optional good once. Cached row totals supply the value of a putative deletion. Every remaining optional good is necessary for acceptance by some member of the source. [Greedy deletion](EFX/GreedyDeletion.lean)
- Every completion move preserves admissibility and decreases an integer potential. Every run on an n-agent, m-good core has fewer than (n+1)(m+1)(n²+1) moves. The cubic theorem with a run witness ties the starting bundles and exceptional goods to the repaired seed and the terminal bundles to the returned owner map. [Move bound](EFX/Runtime.lean) · [Completion](EFX/Completion.lean) · [Public run theorem](EFX/Finite.lean)
- For m>n, `CoreRun.total_operation_bound` combines the completion run with the edge inspections for cardinality-increasing augmentations, the compressed price schedule and the three nonrepeating agent passes. It gives an O(n⁴m²) bound in the original input dimensions, with explicit constants for an indexed scan operation, the support-matching primitive and the number of full graph traversals per iteration. The paper supplies the matching optimality argument, the standard graph runtimes and the polynomial bit-length analysis for rational input. [Operation count](EFX/AlgorithmCost.lean) · [Completion scan model](EFX/OperationCount.lean) · [Runtime proof](../reassigned_triples_efx/sections/runtime.tex)

## Build and audit

The project pins Lean 4.24.0 and the mathlib revision in the Lake manifest. From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

The audit checks the public statements and their dependencies, verifies the allowed axioms and replays every project declaration in a fresh kernel environment. It prints declaration and theorem counts for the current checkout. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. [Audit source](Audit.lean)
