# Price-ordered exchanges for complete approximate EFX

For every finite nonempty set of agents, every finite set of goods, and every nonnegative additive real valuation profile, this project proves the existence of a complete $\alpha$-EFX allocation at the unique real root of $2\alpha^3-2\alpha^2+2\alpha-1=0$. The coefficient is approximately $0.647798871261$. The theorem covers the removal of every good, including a good worth zero to the observer. [Public theorem statements](EFX/Finite.lean) · [Mathematical proof](../agent_specific_efx_work/toward_two_thirds/prover-b-followup.md) · [Mathematical audit](../agent_specific_efx_work/toward_two_thirds/audits.md)

The project pins Lean 4.24.0 and records the mathlib revision in the Lake manifest. From this directory, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

The audit checks the universally quantified statement against finite sums in the original utilities, verifies the proof dependencies of the three exchanges and the completion argument, and replays all 711 project declarations (434 theorems) in a fresh kernel environment. The only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`. The rational $20/31$ theorem follows from the cubic theorem by monotonicity. [Audit source](Audit.lean) · [Exact coefficient](EFX/Estimates.lean) · [Three-way exchange](EFX/ExchangeSeedHistorical.lean)
