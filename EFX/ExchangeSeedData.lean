import EFX.InitialData

namespace EFX

/-- Numerical requirements of the repair pass in descending native price. -/
structure ExchangeSeedHypotheses (p : Parameters) : Prop where
  budget_mono : Monotone p.initialBudget
  floor_min : ∀ x, p.r < x → x < p.q → p.b ≤ p.pairFloor x
  two_le_budget : ∀ x, p.r < x → x < p.q → 2 ≤ p.initialBudget x
  blocker_budget : ∀ x, p.r < x → x < p.q → 1 + x / p.r ≤ p.initialBudget x
  budget_at_floor : ∀ x, p.r < x → x < p.q → p.initialBudget x ≤ p.r * p.pairFloor x
  new_trims : max (p.b + (p.d₀ - (p.r - 1) * p.r))
    (2 * (p.d₀ - (p.r - 1) * p.r)) ≤ 2
  offender_funded : p.d₀ ≤ 1 + (p.r - 1) * p.r

end EFX
