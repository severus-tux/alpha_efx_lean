import EFX.Matching
import EFX.ExchangeSeed
import EFX.Completion
import EFX.Boundary

/-! The parametric allocation theorem combines matching, initialization,
completion, and the limit from positive to nonnegative valuations. -/

namespace EFX

/-- Every feasible set of parameters gives a complete allocation whose trims
cost an observer at most `p.r` times its own utility. -/
theorem exists_parametricEFX (p : Parameters) (repair : ExchangeSeedHypotheses p) {n m : ℕ} (V : Profile n m) (hn : 0 < n)
    (hV : ∀ i g, 0 ≤ V i g) : ∃ X : Allocation n m, RateEFX p.r V X := by
  letI : Parameters := p
  by_cases few : m ≤ n
  · exact exists_rateEFX_of_goods_le_agents p.r_nonneg V hV few
  apply exists_rateEFX_of_positive p.r _ V hV
  intro positiveValues positive
  obtain ⟨scale, scale_pos, ⟨D⟩⟩ := exists_matching positiveValues (lt_of_not_ge few) positive
  have nonneg (i : Fin n) (g : Fin m) : 0 ≤ scale i * positiveValues i g :=
    (mul_pos (scale_pos i) (positive i g)).le
  obtain ⟨initial⟩ := exists_repairedAllocation repair D nonneg
  obtain ⟨X, efx⟩ := complete_initial nonneg hn D initial
  exact ⟨X, (rateEFX_scale_iff p.r positiveValues scale scale_pos X).1 efx⟩

end EFX
