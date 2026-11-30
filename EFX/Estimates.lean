import EFX.ExchangeEstimates

namespace EFX

/-- The same coefficient expressed using the tribonacci constant. -/
theorem tribonacci_factor {T : ℝ} (positive : 1 < T) (root : T ^ 3 = T ^ 2 + T + 1) :
    T / (T + 1) = cubicFactor := by
  apply cubicFactor_unique
  field_simp [show T + 1 ≠ 0 by linarith]
  nlinarith only [root]

end EFX
