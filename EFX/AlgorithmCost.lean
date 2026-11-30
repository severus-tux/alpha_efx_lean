import EFX.Theorem
import EFX.AugmentingPaths

/-! Count the paper's preprocessing scans and combine them with the measured
completion run. Calls to standard graph primitives have explicit cost parameters.
A scan counts a visit to one entry; a fixed constant charges the elementary
arithmetic, comparisons and indexed accesses used at that visit. -/

namespace EFX

private def passVisits {n : ℕ} (m : ℕ) (order : List (Fin n)) : ℕ :=
  (order.map fun _ => m+4*n).sum

/-- Count every ordered pair in each of the n price relaxation rounds. -/
def priceCandidates (n : ℕ) : ℕ := n * ∑ _j : Fin (n+1), ∑ _i : Fin (n+1), (1 : ℕ)

theorem priceCandidates_eq (n : ℕ) : priceCandidates n = n*(n+1)^2 := by
  simp [priceCandidates, pow_two]

/-- An upper scan schedule for the core. The terms cover input and seed
tables, sorting, residual construction and vertex-table copies, edge relaxations,
the compressed prices, and the three visits to agents. A visit may inspect
the pool and up to four entries per agent for blockers and seed trims. -/
def preprocessingVisits {n : ℕ} (m stages relaxations : ℕ)
    (low high exceptions : List (Fin n)) : ℕ :=
  3*(n*m) + 2*n^2 + stages*((n+m)^2 + 3*(n*m)) + relaxations +
    priceCandidates n + passVisits m low + passVisits m high + passVisits m exceptions

private theorem passVisits_le {n m : ℕ} (hm : n ≤ m)
    (order : List (Fin n)) (once : order.Nodup) : passVisits m order ≤ 5*(n*m) := by
  have len : order.length ≤ n := by
    simpa only [List.toFinset_card_of_nodup once, Fintype.card_fin] using order.toFinset.card_le_univ
  have count (l : List (Fin n)) : passVisits m l = l.length*(m+4*n) := by
    induction l with
    | nil => simp [passVisits]
    | cons i xs ih =>
      change (m+4*n)+passVisits m xs = (xs.length+1)*(m+4*n)
      rw [ih, Nat.add_mul, one_mul, Nat.add_comm]
  rw [count]
  calc _ ≤ n*(5*m) := Nat.mul_le_mul len (by omega)
       _ = _ := by ring

theorem preprocessingVisits_le {n m stages relaxations : ℕ} (hn : 0 < n) (hm : n ≤ m)
    (rounds : stages ≤ n) (edgeScans : relaxations ≤ 2*n^2*m^2)
    (low high exceptions : List (Fin n)) (first : low.Nodup)
    (second : high.Nodup) (third : exceptions.Nodup) :
    preprocessingVisits m stages relaxations low high exceptions ≤ 33*n^2*m^2 := by
  have nSquare : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have mSquare : m ≤ m^2 := by simpa [pow_two] using Nat.mul_le_mul_left m (hn.trans_le hm)
  have major : n*m ≤ n^2*m^2 := Nat.mul_le_mul nSquare mSquare
  have n2Major : n^2 ≤ n^2*m^2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^2) (show 1 ≤ m^2 by omega)
  have residualSize : (n+m)^2 + 3*(n*m) ≤ 7*m^2 := by
    calc _ ≤ (2*m)^2 + 3*(m*m) := by
           gcongr
           omega
         _ = _ := by ring
  have residual : stages*((n+m)^2 + 3*(n*m)) ≤ 7*(n^2*m^2) :=
    (Nat.mul_le_mul (rounds.trans nSquare) residualSize).trans_eq (by ring)
  have n3 : n^2*n ≤ n^2*m^2 := Nat.mul_le_mul_left _ (hm.trans mSquare)
  have prices : priceCandidates n ≤ 4*(n^2*m^2) := by
    rw [priceCandidates_eq]
    calc
      _ ≤ n*(2*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 4*(n^2*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ n3
  have visits (order : List (Fin n)) (once : order.Nodup) : passVisits m order ≤ 5*(n^2*m^2) :=
    (passVisits_le hm order once).trans (Nat.mul_le_mul_left _ major)
  have one := visits low first
  have two := visits high second
  have three := visits exceptions third
  rw [Nat.mul_assoc] at edgeScans ⊢
  unfold preprocessingVisits
  omega

/-- For a nonempty core of an original N-agent, M-good input, combine all
completion scans with the sparse augmentation table and the three single-pass
agent schedules. The support matcher and its reachability search cost at most
supportFactor·N·M². Each counted visit costs at most unitCost elementary
operations; the SCC and path routines take at most graphPasses graph scans.
All three constants are independent of the dimensions and valuation entries. -/
theorem CoreRun.total_operation_bound [p : Parameters] {n m N M : ℕ} {V : Profile n m}
    {X : Allocation n m} (c : CoreRun V X) (hn : 0 < n) (hm : n ≤ m)
    (agentBound : n ≤ N) (goodBound : m ≤ M)
    (stages : List (Fin n → Option (Fin m)))
    (incomplete : ∀ F ∈ stages, AugmentingPaths.matchedCount F < n)
    (advance : stages.Pairwise fun F H => AugmentingPaths.matchedCount F < AugmentingPaths.matchedCount H)
    (low high exceptions : List (Fin n)) (first : low.Nodup) (second : high.Nodup)
    (third : exceptions.Nodup) (supportCost supportFactor unitCost graphPasses : ℕ)
    (support : supportCost ≤ supportFactor*N*M^2) :
    ∃ cost, Completion.CountedRun c.data graphPasses c.first c.steps c.last cost ∧
      supportCost + unitCost*(preprocessingVisits m stages.length (AugmentingPaths.augmentationScans V stages)
        low high exceptions + cost) ≤
        (supportFactor + unitCost*(33+8*(8+2*graphPasses)))*N^4*M^2 := by
  obtain ⟨cost, measured, runCost⟩ := c.operation_bound hn hm graphPasses
  refine ⟨cost, measured, ?_⟩
  have visits := preprocessingVisits_le hn hm (AugmentingPaths.stages_length_le stages incomplete advance)
    (AugmentingPaths.augmentationScans_of_progress V stages incomplete advance hm)
    low high exceptions first second third
  have nSquare : N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_left N (hn.trans_le agentBound)
  have nFourth : N^2 ≤ N^4 := by
    calc
      _ ≤ N^2 * N^2 := by simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (N^2) (show 1 ≤ N^2 by omega)
      _ = _ := by ring
  have costs (e : ℕ) : n^e*m^2 ≤ N^e*M^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left agentBound e) (Nat.pow_le_pow_left goodBound 2)
  have small : n^2*m^2 ≤ N^4*M^2 := (costs 2).trans (Nat.mul_le_mul_right _ nFourth)
  have sp : supportCost ≤ supportFactor*(N^4*M^2) := by
    rw [Nat.mul_assoc] at support
    exact support.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (nSquare.trans nFourth)))
  rw [Nat.mul_assoc] at visits runCost
  have allPrep := visits.trans (Nat.mul_le_mul_left 33 small)
  have allRun := runCost.trans (Nat.mul_le_mul_left (8*(8+2*graphPasses)) (costs 4))
  exact (Nat.add_le_add sp (Nat.mul_le_mul_left unitCost (Nat.add_le_add allPrep allRun))).trans_eq (by ring)

end EFX
