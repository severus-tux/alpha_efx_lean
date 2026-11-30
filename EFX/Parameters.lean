import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Numerical hypotheses for the agent-specific existence theorem. A watcher
with exceptional value `z` gives every other initially residual good value
strictly below `s z` and controls trims of bundles lacking its exception by `K z`. -/

namespace EFX

/-- Numerical data shared by all rows. -/
structure Thresholds where
  r : ℝ
  b : ℝ
  d₀ : ℝ
  q : ℝ

namespace Thresholds

noncomputable abbrev s (t : Thresholds) (z : ℝ) := t.d₀ - z
noncomputable abbrev K (t : Thresholds) (z : ℝ) := max (t.b + 1) (t.q + t.s z)
noncomputable abbrev d (t : Thresholds) (z : ℝ) := t.K z / t.r

/-- The numerical obligations for an actual observer's price, residual bound,
conditional deletion allowance, and value of the good it tracks. -/
structure WatchBounds (t : Thresholds) (price z small budget : ℝ) : Prop where
  small_nonneg : 0 ≤ small
  small_le_cr : small ≤ (t.r - 1) * t.r
  protected_at_receipt : t.b ≤ budget / t.r
  receipt_le_rate : budget / t.r ≤ t.r
  insertion_at_receipt : small ≤ (t.r - 1) * (budget / t.r)
  outside_active : budget / t.r + z ≤ t.r * price

end Thresholds

/-- Sufficient conditions for the initial and completion stages. -/
class Parameters extends Thresholds where
  r_lower : 3 / 2 ≤ r
  r_upper : r ≤ 2
  one_le_b : 1 ≤ b
  b_le_d₀ : b ≤ d₀
  d₀_le_r : d₀ ≤ r
  r_lt_q : r < q
  q_le_initial : q ≤ b + 1
  initial_triple : b + 1 ≤ r * d₀
  twice_b : 2 * b ≤ 1 + r
  unmatched_at_q : 1 ≤ (r - 1) * q
  pair_at_b : q ≤ r * b
  initial_small : d₀ - (r - 1) * r ≤ (r - 1) * r
  pairFloor : ℝ → ℝ
  initialBudget : ℝ → ℝ
  pairFloor_le_initial : ∀ {price}, r < price → price < q → pairFloor price ≤ d₀
  budget_ge_q : ∀ price, q ≤ initialBudget price
  watch_bounds : ∀ {price z}, r < price → price < q →
    z ∈ Set.Icc ((r - 1) * price) 1 →
    toThresholds.WatchBounds price z (pairFloor price - z)
      (max (initialBudget price) (q + (pairFloor price - z)))

namespace Parameters

variable (p : Parameters)

noncomputable abbrev s (z : ℝ) := p.toThresholds.s z
noncomputable abbrev K (z : ℝ) := p.toThresholds.K z
noncomputable abbrev d (z : ℝ) := p.toThresholds.d z

theorem r_pos : 0 < p.r := by linarith [p.r_lower]
theorem r_nonneg : 0 ≤ p.r := p.r_pos.le
theorem one_le_r : 1 ≤ p.r := by linarith [p.r_lower]
theorem c_pos : 0 < p.r - 1 := by linarith [p.r_lower]
theorem c_nonneg : 0 ≤ p.r - 1 := p.c_pos.le
theorem b_le_r : p.b ≤ p.r := p.b_le_d₀.trans p.d₀_le_r
theorem b_le_q : p.b ≤ p.q := p.b_le_r.trans p.r_lt_q.le
theorem one_le_d₀ : 1 ≤ p.d₀ := p.one_le_b.trans p.b_le_d₀
theorem r_le_initial : p.r ≤ p.b + 1 := p.r_lt_q.le.trans p.q_le_initial
theorem initial_pair_low : p.r ≤ p.r * p.d₀ := p.r_le_initial.trans p.initial_triple
theorem initial_pair_high : p.q ≤ p.r * p.d₀ := p.q_le_initial.trans p.initial_triple

/-- Before the repair the second-favorite test uses the original floor. -/
theorem initial_s_le_cr {z : ℝ} (hz : (p.r - 1) * p.r ≤ z) :
    p.s z ≤ (p.r - 1) * p.r := (sub_le_sub_left hz _).trans p.initial_small

noncomputable abbrev remainingCap (price z : ℝ) := p.pairFloor price - z
noncomputable abbrev deletionBudget (price z : ℝ) :=
  max (p.initialBudget price) (p.q + p.remainingCap price z)
noncomputable abbrev receiving (price z : ℝ) := p.deletionBudget price z / p.r

def Watches (price z : ℝ) : Prop :=
  p.r < price ∧ price < p.q ∧ z ∈ Set.Icc ((p.r - 1) * price) 1

theorem q_le_K (price z : ℝ) : p.q ≤ p.deletionBudget price z :=
  (p.budget_ge_q price).trans (le_max_left _ _)
theorem replacement (price z : ℝ) : p.q + p.remainingCap price z ≤ p.deletionBudget price z :=
  le_max_right _ _
theorem K_eq (price z : ℝ) : p.deletionBudget price z = p.r * p.receiving price z := by
  change _ = p.r * (_ / p.r)
  field_simp [p.r_pos.ne']

variable {price z : ℝ} (hz : p.Watches price z)
include hz

theorem b_le_d : p.b ≤ p.receiving price z :=
  (p.watch_bounds hz.1 hz.2.1 hz.2.2).protected_at_receipt
theorem d_le_r : p.receiving price z ≤ p.r :=
  (p.watch_bounds hz.1 hz.2.1 hz.2.2).receipt_le_rate
theorem s_le_cr : p.remainingCap price z ≤ (p.r - 1) * p.r :=
  (p.watch_bounds hz.1 hz.2.1 hz.2.2).small_le_cr
theorem s_le_cd : p.remainingCap price z ≤ (p.r - 1) * p.receiving price z :=
  (p.watch_bounds hz.1 hz.2.1 hz.2.2).insertion_at_receipt
theorem outside_active : p.receiving price z + z ≤ p.r * price :=
  (p.watch_bounds hz.1 hz.2.1 hz.2.2).outside_active
theorem one_le_d : 1 ≤ p.receiving price z := p.one_le_b.trans (p.b_le_d hz)
theorem d_le_q : p.receiving price z ≤ p.q := (p.d_le_r hz).trans p.r_lt_q.le
theorem K_le_sq : p.deletionBudget price z ≤ p.r ^ 2 := by
  rw [p.K_eq, pow_two]
  exact mul_le_mul_of_nonneg_left (p.d_le_r hz) p.r_nonneg

end Parameters
end EFX
