import EFX.Matching
import EFX.ExchangeSeed
import EFX.Completion
import EFX.OperationCount
import EFX.Support
import EFX.Boundary

/-! The parametric algorithm combines positive-support decomposition,
matching, initialization, and bounded completion on the surviving core. -/

namespace EFX

/-- An owner map together with the complete sequence of completion moves that
produced it on the normalized core. The endpoints are tied to the repaired
seed and to the actual output bundles. -/
structure CoreRun [Parameters] {n m : ℕ} (V : Profile n m) (X : Allocation n m) where
  scale : Fin n → ℝ
  scale_pos : ∀ i, 0 < scale i
  data : Completion.Data (fun i g => scale i * V i g)
  seed : RepairedAllocation data.matching
  first : Completion.State n m
  last : Completion.State n m
  starts : first.bundle = seed.B
  pool : ∀ g, g ∈ data.residual ↔ Completion.unassigned first g
  roles : ∀ i, data.initialException i = (match first.role i with | .tracked e => some e | _ => none)
  exceptions : ∀ i e, data.initialException i = some e ↔
    Completion.unassigned first e ∧ ¬CanAdd (Completion.utility (fun j g => scale j * V j g) first i)
      (scale i * V i e)
  valid : Completion.Valid data first
  steps : ℕ
  run : Completion.Run data first steps last
  bound : steps < Completion.completionBound n m
  output : ∀ i, bundle X i = last.bundle i

/-- The completed owner map's witnessed run also has the stated polynomial
row and graph scan count, for any fixed number of graph traversals per iteration. -/
theorem CoreRun.operation_bound [p : Parameters] {n m : ℕ} {V : Profile n m}
    {X : Allocation n m} (c : CoreRun V X) (hn : 0 < n) (hm : n ≤ m) (graphPasses : ℕ) :
    ∃ cost, Completion.CountedRun c.data graphPasses c.first c.steps c.last cost ∧
      cost ≤ 8*(8+2*graphPasses)*n^4*m^2 := by
  obtain ⟨cost, measured⟩ := c.run.counted graphPasses
  exact ⟨cost, measured, measured.operation_bound c.valid hn hm⟩

/-- On a core with positive matched entries, the original real input admits
an EFX owner map at rate p.r, with its polynomial-length completion run. -/
theorem exists_parametricEFX_with_run (p : Parameters) (repair : ExchangeSeedHypotheses p)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hV : ∀ i g, 0 ≤ V i g)
    (b : Fin n ↪ Fin m) (support : ∀ i, 0 < V i (b i)) :
    ∃ X : Allocation n m, RateEFX p.r V X ∧ Nonempty (@CoreRun p n m V X) := by
  letI : Parameters := p
  obtain ⟨scale, pos, ⟨M⟩⟩ := exists_matching_of_positive_injection V hm hV b support
  have nonneg (i : Fin n) (g : Fin m) : 0 ≤ scale i * V i g := mul_nonneg (pos i).le (hV i g)
  obtain ⟨seed⟩ := exists_repairedAllocation repair M nonneg
  obtain ⟨D, s, t, k, X, matched, start, pool, roles, names, valid, run, bound, output, fair⟩ :=
    complete_initial_bounded nonneg hn M seed
  subst M
  exact ⟨X, (rateEFX_scale_iff p.r V scale pos X).mp fair,
    ⟨⟨scale, pos, D, seed, s, t, start, pool, roles, names, valid, k, run, bound, output⟩⟩⟩

theorem exists_parametricEFX_of_positive_injection (p : Parameters) (repair : ExchangeSeedHypotheses p)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hV : ∀ i g, 0 ≤ V i g)
    (b : Fin n ↪ Fin m) (support : ∀ i, 0 < V i (b i)) :
    ∃ X : Allocation n m, RateEFX p.r V X := by
  obtain ⟨X, fair, _⟩ := exists_parametricEFX_with_run p repair V hn hm hV b support
  exact ⟨X, fair⟩

/-- Correctness when the support matcher supplies its matched edges and its
usual no-augmenting-path certificate. The core solver is the bounded construction. -/
theorem exists_parametricEFX_from_support_matching (p : Parameters) (repair : ExchangeSeedHypotheses p)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hV : ∀ i g, 0 ≤ V i g)
    (matched : Finset (Fin n)) (F : matched ↪ Fin m) (positive : ∀ j, 0 < V j.1 (F j))
    (noAugment : ∀ i, Support.Reached V matched F i → ∀ g, 0 < V i g → ∃ j, F j = g) :
    ∃ X : Allocation n m, RateEFX p.r V X := by
  apply exists_rateEFX_from_support_matching p.r p.r_pos _ V hn hm hV matched F positive noAugment
  intro k h core coreAgents coreGoods nonneg b pos
  exact exists_parametricEFX_of_positive_injection p repair core coreAgents coreGoods nonneg b pos

/-- Every feasible set of parameters gives a complete allocation whose trims
cost an observer at most `p.r` times its own utility. -/
theorem exists_parametricEFX (p : Parameters) (repair : ExchangeSeedHypotheses p) {n m : ℕ} (V : Profile n m) (hn : 0 < n)
    (hV : ∀ i g, 0 ≤ V i g) : ∃ X : Allocation n m, RateEFX p.r V X := by
  letI : Parameters := p
  by_cases few : m ≤ n
  · exact exists_rateEFX_of_goods_le_agents p.r_nonneg V hV few
  apply exists_rateEFX_of_positive_core p.r p.r_pos _ V hn (lt_of_not_ge few) hV
  intro k h core coreAgents coreGoods nonneg b positive
  exact exists_parametricEFX_of_positive_injection p repair core coreAgents coreGoods nonneg b positive

end EFX
