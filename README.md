# A Lean formalisation of complete $\alpha$-EFX allocations

This repository contains a formalisation in Lean 4 of an improved approximation guarantee for envy-freeness up to any good (EFX) in the allocation of indivisible goods. The development establishes the existence of complete approximately EFX allocations for arbitrary non-negative additive valuations and formalises the correctness and operation counts of several components of the allocation algorithm.

## Main theorem

**Theorem.** For any number of agents with non-negative additive valuations over a finite set of indivisible goods, there exists a complete $\alpha$-EFX allocation, where $\alpha$ is the unique real root of

$$
2\alpha^3-2\alpha^2+2\alpha-1=0.
$$

Numerically,

$$
\alpha = 0.647798871261\ldots > \frac{\sqrt{5}-1}{2}.
$$

The theorem improves upon the golden-ratio approximation guarantee for complete EFX allocations with additive valuations and no restriction on the number of agents.

An allocation $X=(X_i)_{i\in N}$ is complete if every good is assigned to exactly one agent. It is $\alpha$-EFX if, for every pair of agents $i,j\in N$ and every good $g\in X_j$,

$$
v_i(X_i)\geq \alpha\,v_i(X_j\setminus\{g\}).
$$

The formalisation includes all such comparisons, including the removal of goods that the comparing agent values at zero. It also establishes the rational guarantee of $20/31$-EFX as a consequence of the main theorem. The set of agents is assumed to be finite and nonempty.

The public theorem statements are in [`EFX/Finite.lean`](EFX/Finite.lean).

## What is formalised?

The development follows the mathematical construction in the paper. It reduces the problem to an instance admitting a matching on positively valued goods, uses a maximum-product matching to rescale the valuations, constructs a partial allocation by forming pairs and triples and reassigning matched goods, and then completes the allocation while preserving approximate EFX.

In addition to the existence theorem, the development verifies the invariants of the completion procedure, its termination, and quantitative bounds on the number of allocation operations. In particular, the public theorem with a run witness relates the initial allocation produced by the construction to the final complete allocation.

The principal components are as follows.

| File | Content |
| --- | --- |
| [`EFX/Finite.lean`](EFX/Finite.lean) | Public existence theorems for the algebraic factor and the rational factor $20/31$, together with the public run theorem. |
| [`EFX/Support.lean`](EFX/Support.lean) | Reduction using an alternating-search certificate for a maximum-cardinality matching on the positive-support graph; extension of a residual allocation to the original instance. |
| [`EFX/Matching.lean`](EFX/Matching.lean) | Matching-based rescaling of valuations, including instances with zero-valued goods. |
| [`EFX/CompressedPrices.lean`](EFX/CompressedPrices.lean) | Computation of matching prices using a compressed dummy vertex and a bounded number of relaxation rounds. |
| [`EFX/AugmentingPaths.lean`](EFX/AugmentingPaths.lean) | Correctness of bounded-walk augmentation tables and their edge-inspection counts. |
| [`EFX/GreedyDeletion.lean`](EFX/GreedyDeletion.lean) | Inclusion-minimal replacement bundles obtained by testing each optional good once. |
| [`EFX/Completion.lean`](EFX/Completion.lean) | Preservation of the admissibility invariants under completion moves. |
| [`EFX/Runtime.lean`](EFX/Runtime.lean) | Termination and bounds on the number of completion moves. |
| [`EFX/AlgorithmCost.lean`](EFX/AlgorithmCost.lean), [`EFX/OperationCount.lean`](EFX/OperationCount.lean) | Operation counts for the allocation procedure in the formalised cost model. |
| [`Audit.lean`](Audit.lean) | Audit of public theorem statements, declarations, and axiom dependencies. |

### Scope of the runtime formalisation

For a core with $n$ agents and $m$ goods, the formalisation establishes that every completion run has fewer than

$$
(n+1)(m+1)(n^2+1)
$$

moves, using an integer-valued potential that decreases at every iteration.

For $m>n$, the theorem `CoreRun.total_operation_bound` establishes an $O(n^4m^2)$ operation bound in the original input dimensions under the formalised cost model. This accounts for the completion run, augmentation edge inspections, the compressed price computation, and the initial allocation passes.

The formal operation-count results should be distinguished from the full complexity analysis in the paper. The paper separately supplies the matching optimality argument, the standard graph-algorithm runtimes, and the polynomial encoding-length analysis for rational valuations. The formalisation is not a claim of end-to-end verification of an executable implementation and its bit complexity.

## Building the project

The project uses **Lean 4.24.0** and a pinned revision of mathlib. Install [Elan](https://github.com/leanprover/elan) if it is not already installed, and run the following commands from the root of the Lean project:

```sh
lake exe cache get
lake build
```

The first command retrieves the available precompiled mathlib cache. The second builds the formalisation using the project's pinned dependencies.

## Auditing the proofs

After building, run

```sh
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

The audit checks the public theorem statements and their transitive axiom dependencies. It also replays the project declarations in a fresh kernel environment and reports the declaration and theorem counts for the current checkout.

The allowed transitive axioms are precisely the standard Lean axioms

- `propext`
- `Classical.choice`
- `Quot.sound`

See [`Audit.lean`](Audit.lean) for the audit itself.
