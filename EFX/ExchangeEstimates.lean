import EFX.ExchangeSeedData
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The attained approximation factor is the reciprocal of the unique real
root of the cubic below. The price-dependent bounds use the same matched
price in the upper bound for the receiving floor and the lower bound on the
value of the exceptional good. -/

noncomputable section
namespace EFX

/-- The polynomial whose root determines the reciprocal approximation rate. -/
def cubicPolynomial (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2 + 2 * x - 2

private theorem cubicPolynomial_strictMono : StrictMono cubicPolynomial := by
  intro x y hxy
  have pos : 0 < x ^ 2 + x*y + y ^ 2 - 2*x - 2*y + 2 := by
    nlinarith only [sq_nonneg (x + y - 4 / 3), sq_nonneg (x - y)]
  unfold cubicPolynomial
  nlinarith only [mul_pos (sub_pos.mpr hxy) pos]

private theorem exists_cubic_zero :
    ∃ x ∈ Set.Ioo (77/50 : ℝ) (31/20), cubicPolynomial x = 0 := by
  have cont : Continuous cubicPolynomial := by unfold cubicPolynomial; fun_prop
  have lo : cubicPolynomial (77/50) < 0 := by norm_num [cubicPolynomial]
  have hi : 0 < cubicPolynomial (31/20) := by norm_num [cubicPolynomial]
  obtain ⟨x, h, hx⟩ := intermediate_value_Icc (by norm_num : (77/50 : ℝ) ≤ 31/20)
    cont.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨lo.le, hi.le⟩)
  exact ⟨x, ⟨cubicPolynomial_strictMono.lt_iff_lt.mp (lo.trans_eq hx.symm),
    cubicPolynomial_strictMono.lt_iff_lt.mp (hx.trans_lt hi)⟩, hx⟩

/-- The unique real reciprocal rate of the matched-good repair. -/
def cubicRate : ℝ := exists_cubic_zero.choose

theorem cubicRate_mem : cubicRate ∈ Set.Ioo (77/50 : ℝ) (31/20) :=
  exists_cubic_zero.choose_spec.1

theorem cubicRate_zero : cubicRate ^ 3 - 2 * cubicRate ^ 2 + 2 * cubicRate - 2 = 0 :=
  exists_cubic_zero.choose_spec.2

theorem cubicRate_unique {x : ℝ} (h : x ^ 3 - 2*x ^ 2 + 2*x - 2 = 0) : x = cubicRate :=
  cubicPolynomial_strictMono.injective
    (show cubicPolynomial x = cubicPolynomial cubicRate from h.trans cubicRate_zero.symm)

theorem cubicRate_pos : 0 < cubicRate := lt_trans (by norm_num) cubicRate_mem.1

/-- The approximation factor for complete allocations. -/
def cubicFactor : ℝ := 1 / cubicRate

theorem cubicFactor_zero : 2*cubicFactor^3 - 2*cubicFactor^2 + 2*cubicFactor - 1 = 0 := by
  unfold cubicFactor
  field_simp [cubicRate_pos.ne']
  nlinarith only [cubicRate_zero]

theorem cubicFactor_unique {x : ℝ} (hx : 2*x^3 - 2*x^2 + 2*x - 1 = 0) :
    x = cubicFactor := by
  have hn : x ≠ 0 := by rintro rfl; norm_num at hx
  have hz : (1/x)^3 - 2*(1/x)^2 + 2*(1/x) - 2 = 0 := by
    field_simp [hn]
    nlinarith only [hx]
  simp [cubicFactor, ← cubicRate_unique hz]

theorem twentyThirtyOne_lt_cubicFactor : 20/31 < cubicFactor := by
  apply (lt_div_iff₀ cubicRate_pos).2
  linarith only [cubicRate_mem.2]

/-- A rational isolating interval tight enough to certify the stated decimal. -/
theorem cubicFactor_mem :
    cubicFactor ∈ Set.Ioo (6477988712610423854/10^19 : ℝ) (6477988712610423856/10^19) := by
  have lo : cubicPolynomial (15436890126920763615/10^19) < 0 := by norm_num [cubicPolynomial]
  have hi : 0 < cubicPolynomial (15436890126920763616/10^19) := by norm_num [cubicPolynomial]
  have h₁ := cubicPolynomial_strictMono.lt_iff_lt.mp
    (lo.trans_eq (show cubicPolynomial cubicRate = 0 from cubicRate_zero).symm)
  have h₂ := cubicPolynomial_strictMono.lt_iff_lt.mp
    ((show cubicPolynomial cubicRate = 0 from cubicRate_zero).trans_lt hi)
  constructor
  · apply (lt_div_iff₀ cubicRate_pos).2
    linarith only [h₂]
  · apply (div_lt_iff₀ cubicRate_pos).2
    linarith only [h₁]

private abbrev cqVal : ℝ := 1 / (cubicRate - 1)
private abbrev cbVal : ℝ := cqVal / cubicRate
private abbrev cd₀Val : ℝ := (1 + cbVal) / cubicRate
private def cubicData : Thresholds := ⟨cubicRate, cbVal, cd₀Val, cqVal⟩
private abbrev exchangeFloor (price : ℝ) := (1 + price / cubicRate) / cubicRate
private abbrev exchangeBudget (price : ℝ) := max cqVal (1 + price / cubicRate)

private structure CubicRanges : Prop where
  qlo : 9/5 < cqVal
  qhi : cqVal < 93/50
  blo : 7/6 < cbVal
  bhi : cbVal < 121/100
  d₀lo : 139/100 < cd₀Val
  d₀hi : cd₀Val < 36/25
  alo : 83/100 < (cubicRate - 1) * cubicRate
  ahi : (cubicRate - 1) * cubicRate < 86/100

private theorem cubicRanges : CubicRanges := by
  have rl := cubicRate_mem.1
  have rh := cubicRate_mem.2
  have rp := cubicRate_pos
  have cp : 0 < cubicRate - 1 := by linarith only [rl]
  have alo : 83/100 < (cubicRate - 1) * cubicRate := by
    nlinarith only [mul_lt_mul_of_pos_right (show (54/100 : ℝ) < cubicRate-1 by linarith) rp, rl]
  have ahi : (cubicRate - 1) * cubicRate < 86/100 := by
    nlinarith only [mul_lt_mul_of_pos_right (show cubicRate-1 < (55/100 : ℝ) by linarith) rp, rh]
  have qlo : 9/5 < cqVal := (lt_div_iff₀ cp).2 (by linarith only [rh])
  have qhi : cqVal < 93/50 := (div_lt_iff₀ cp).2 (by linarith only [rl])
  have bform : cbVal = 1 / ((cubicRate - 1) * cubicRate) := by
    dsimp [cbVal, cqVal]
    rw [div_div]
  have blo : 7/6 < cbVal := by
    rw [bform, lt_div_iff₀ (mul_pos cp rp)]
    nlinarith only [mul_lt_mul_of_pos_right (show cubicRate-1 < (55/100 : ℝ) by linarith) rp, rh]
  have bhi : cbVal < 121/100 := by
    rw [bform, div_lt_iff₀ (mul_pos cp rp)]
    nlinarith only [alo]
  exact ⟨qlo, qhi, blo, bhi, (lt_div_iff₀ rp).2 (by linarith only [blo,rh]),
    (div_lt_iff₀ rp).2 (by linarith only [bhi,rl]), alo, ahi⟩

private theorem floor_upper {price : ℝ} (hp : price < cqVal) :
    exchangeFloor price ≤ cd₀Val :=
  div_le_div_of_nonneg_right (add_le_add_left
    (div_le_div_of_nonneg_right hp.le cubicRate_pos.le) 1) cubicRate_pos.le

private theorem floor_lower {price : ℝ} (hp : cubicRate < price) :
    2 / cubicRate ≤ exchangeFloor price := by
  have h : 1 ≤ price / cubicRate := (le_div_iff₀ cubicRate_pos).2 (by linarith only [hp])
  apply div_le_div_of_nonneg_right _ cubicRate_pos.le
  linarith only [h]

private theorem budget_actual {price : ℝ} (hp : cubicRate < price) :
    exchangeBudget price = 1 + price / cubicRate := by
  have h : 1 ≤ price/cubicRate := (le_div_iff₀ cubicRate_pos).2 (by linarith only [hp])
  exact max_eq_right (by linarith only [h, cubicRanges.qhi])

private theorem endpoint_binding : cqVal + 2 / cubicRate - 1 =
    cubicRate * (cubicRate ^ 2 - 1) := by
  have cp : 0 < cubicRate - 1 := by linarith only [cubicRate_mem.1]
  have hq : cqVal = 1 + cubicRate * (cubicRate - 1) :=
    (div_eq_iff cp.ne').2 (by nlinarith only [cubicRate_zero])
  have hd : 2 / cubicRate = cubicRate ^ 2 - 2*cubicRate + 2 :=
    (div_eq_iff cubicRate_pos.ne').2 (by nlinarith only [cubicRate_zero])
  nlinarith only [hq, hd, cubicRate_zero]

private theorem cubicWatch {price z : ℝ} (hp : cubicRate < price) (hpq : price < cqVal)
    (hz : z ∈ Set.Icc ((cubicRate - 1) * price) 1) :
    cubicData.WatchBounds price z (exchangeFloor price - z)
      (max (exchangeBudget price) (cqVal + (exchangeFloor price - z))) := by
  let r := cubicRate
  let F := exchangeFloor price
  let s := F-z
  let K := max (1+price/r) (cqVal+s)
  have rp : 0 < r := cubicRate_pos
  have rl : 77/50 < r := cubicRate_mem.1
  have rh : r < 31/20 := cubicRate_mem.2
  have cp : 0 ≤ r-1 := by linarith only [rl]
  have r1 : 1 ≤ r := by linarith only [rl]
  have rsq : (77/50:ℝ)^2 ≤ r^2 := by
    nlinarith only [mul_le_mul rl.le rl.le (by norm_num : (0:ℝ) ≤ 77/50) rp.le]
  have rsq1 : 1 ≤ r^2 := by nlinarith only [rsq]
  have esq : 1 ≤ (r-1)*r^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 54/100 ≤ r-1 by linarith only [rl])
      (sq_nonneg r), rsq]
  have hdelta : 0 ≤ price-r := sub_nonneg.mpr hp.le
  have hdeltat : price/r-1 = (price-r)/r := by field_simp [rp.ne']
  have hdeltaF : F-2/r = (price-r)/r^2 := by
    change (1+price/r)/r-2/r = (price-r)/r^2
    field_simp [rp.ne']
    ring
  have fslope : F-2/r ≤ (r-1)*(price-r) := by
    rw [hdeltaF, div_le_iff₀ (sq_pos_of_pos rp)]
    nlinarith only [mul_le_mul_of_nonneg_right esq hdelta]
  have slo : 0 ≤ s := by
    have low : 1 ≤ 2/r := (le_div_iff₀ rp).2 (by linarith only [rh])
    dsimp only [s,F]
    linarith only [hz.2, floor_lower hp, low]
  have shi : s < 47/100 := by
    have h : 2/r < 13/10 := (div_lt_iff₀ rp).2 (by linarith only [rl])
    have hzlo : (r-1)*price ≤ z := hz.1
    have hal : 83/100 < (r-1)*r := cubicRanges.alo
    change F-z < _
    nlinarith only [fslope, hzlo, hal, h]
  have qK : cqVal ≤ K :=
    (show cqVal ≤ cqVal + s by linarith only [slo]).trans (le_max_right _ _)
  have kcap : K ≤ r^2 := by
    apply max_le
    · have h : price/r ≤ cbVal := div_le_div_of_nonneg_right hpq.le rp.le
      nlinarith only [h, cubicRanges.bhi, rsq]
    · nlinarith only [shi, cubicRanges.qhi, rsq]
  have dlow : cbVal ≤ K/r := div_le_div_of_nonneg_right qK rp.le
  have dcap : K/r ≤ r := (div_le_iff₀ rp).2 (by nlinarith only [kcap])
  have cbl : (63/100 : ℝ) ≤ (r-1)*cbVal := by
    nlinarith only [mul_le_mul (show (54/100:ℝ) ≤ r-1 by linarith only [rl])
      cubicRanges.blo.le (by norm_num : (0:ℝ) ≤ 7/6) cp]
  have tSlope : price/r - 1 ≤ price-r := by
    rw [hdeltat, div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_left r1 hdelta]
  have dSlope : F-2/r ≤ price-r := by
    rw [hdeltaF, div_le_iff₀ (sq_pos_of_pos rp)]
    nlinarith only [mul_le_mul_of_nonneg_left rsq1 hdelta]
  have bigSlope : price-r ≤ r^2*(price-r) := by
    nlinarith only [mul_le_mul_of_nonneg_right rsq1 hdelta]
  have firstEndpoint : 2 ≤ r*(r^2-1) := by
    have hroot : r^3-2*r^2+2*r-2 = 0 := cubicRate_zero
    nlinarith only [hroot, mul_nonneg rp.le (show 0 ≤ 2*r-3 by linarith only [rl])]
  have cap₁ : 1+price/r ≤ r*(r*price-1) := by
    nlinarith only [firstEndpoint, tSlope, bigSlope]
  have cap₂ : cqVal+F-1 ≤ r*(r*price-1) := by
    have bind : cqVal+2/r-1 = r*(r^2-1) := endpoint_binding
    nlinarith only [bind, dSlope, bigSlope]
  have outside : K/r + z ≤ r*price := by
    have bound : K/r ≤ r*price-z := (div_le_iff₀ rp).2 (max_le
      (by nlinarith only [cap₁,mul_nonneg (sub_nonneg.mpr hz.2) rp.le])
      (by change cqVal+(F-z) ≤ (r*price-z)*r
          nlinarith only [cap₂,mul_nonneg (sub_nonneg.mpr hz.2) cp]))
    linarith only [bound]
  rw [budget_actual hp]
  refine ⟨slo, ?_, dlow, dcap, ?_, outside⟩
  · change s ≤ (r-1)*r
    have ha : 83/100 < (r-1)*r := cubicRanges.alo
    linarith only [shi, ha]
  · change s ≤ (r-1)*(K/r)
    linarith only [shi, cbl, mul_le_mul_of_nonneg_left dlow cp]

/-- Concrete thresholds for the complete cubic guarantee. On an exceptional
row of matched price `price`, its initial trim allowance equals `1 + price/r`. -/
def cubicParameters : Parameters := by
  have rp := cubicRate_pos
  have cp : 0 < cubicRate-1 := by linarith only [cubicRate_mem.1]
  refine {
    toThresholds := cubicData
    r_lower := ?_, r_upper := ?_, one_le_b := ?_, b_le_d₀ := ?_, d₀_le_r := ?_
    r_lt_q := ?_, q_le_initial := ?_, initial_triple := ?_, twice_b := ?_
    unmatched_at_q := ?_, pair_at_b := ?_, initial_small := ?_
    pairFloor := exchangeFloor, initialBudget := exchangeBudget
    pairFloor_le_initial := fun _ hpq => floor_upper hpq
    budget_ge_q := fun _ => le_max_left _ _
    watch_bounds := cubicWatch }
  · change 3/2 ≤ cubicRate; linarith only [cubicRate_mem.1]
  · change cubicRate ≤ 2; linarith only [cubicRate_mem.2]
  · change 1 ≤ cbVal; linarith only [cubicRanges.blo]
  · change cbVal ≤ cd₀Val; linarith only [cubicRanges.bhi,cubicRanges.d₀lo]
  · change cd₀Val ≤ cubicRate; linarith only [cubicRanges.d₀hi,cubicRate_mem.1]
  · change cubicRate < cqVal; linarith only [cubicRate_mem.2,cubicRanges.qlo]
  · change cqVal ≤ cbVal+1; linarith only [cubicRanges.qhi,cubicRanges.blo]
  · change cbVal+1 ≤ cubicRate*((1+cbVal)/cubicRate)
    rw [mul_div_cancel₀ _ rp.ne']; linarith
  · change 2*cbVal ≤ 1+cubicRate; linarith only [cubicRanges.bhi,cubicRate_mem.1]
  · change 1 ≤ (cubicRate-1)*(1/(cubicRate-1))
    exact le_of_eq (by field_simp [cp.ne'])
  · change cqVal ≤ cubicRate*(cqVal/cubicRate)
    rw [mul_div_cancel₀ _ rp.ne']
  · change cd₀Val - (cubicRate-1)*cubicRate ≤ (cubicRate-1)*cubicRate
    linarith only [cubicRanges.d₀hi,cubicRanges.alo]

@[simp] theorem cubicParameters_rate : cubicParameters.r = cubicRate := rfl

/-- The exact cubic thresholds also satisfy every estimate required to
replace matched goods in the original exchange triples. -/
theorem cubicSeedHypotheses : ExchangeSeedHypotheses cubicParameters := by
  have rp := cubicRate_pos
  constructor
  · intro x y h
    change exchangeBudget x ≤ exchangeBudget y
    exact max_le_max le_rfl (add_le_add_left (div_le_div_of_nonneg_right h rp.le) 1)
  · intro x hp _
    have low : 121/100 ≤ 2/cubicRate :=
      (le_div_iff₀ rp).mpr (by linarith only [cubicRate_mem.2])
    exact cubicRanges.bhi.le.trans (low.trans (floor_lower hp))
  · intro x hp _
    change 2 ≤ exchangeBudget x
    rw [budget_actual hp]
    have h : 1 ≤ x/cubicRate := (le_div_iff₀ rp).mpr (by
      change cubicRate < x at hp
      linarith only [hp])
    linarith only [h]
  · intro x _ _
    exact le_max_right _ _
  · intro x hp _
    change exchangeBudget x ≤ cubicRate * ((1+x/cubicRate)/cubicRate)
    rw [budget_actual hp, mul_div_cancel₀ _ rp.ne']
  · change max (cbVal+(cd₀Val-(cubicRate-1)*cubicRate))
      (2*(cd₀Val-(cubicRate-1)*cubicRate)) ≤ 2
    apply max_le <;> linarith only [cubicRanges.bhi,cubicRanges.d₀hi,cubicRanges.alo]
  · change cd₀Val ≤ 1+(cubicRate-1)*cubicRate
    linarith only [cubicRanges.d₀hi,cubicRanges.alo]

end EFX
