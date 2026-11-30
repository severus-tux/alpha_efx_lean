import EFX.InitialData
import EFX.MatchingPaths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! One dummy vertex represents all unmatched goods. The three price
inequalities for an optimal matching certify that each directed cycle has
product at most one. The actual output scales use exactly n relaxation rounds. -/

namespace EFX

open Finset

variable {n m : ℕ}

private noncomputable def freeRatio (V : Profile n m) (a : Fin n → Fin m)
    (free : Finset (Fin m)) (i : Fin n) : ℝ :=
  if h : free.Nonempty then free.sup' h (fun g => V i g / V i (a i)) else 0

/-- In the compressed graph, vertex zero is the dummy and vertex i.succ
is agent i. Store the best unmatched-good ratio once for each agent. -/
noncomputable def priceGraph (V : Profile n m) (a : Fin n → Fin m) :
    Fin (n+1) → Fin (n+1) → ℝ :=
  let free := univ \ univ.image a
  let caps := Vector.ofFn (freeRatio V a free)
  Fin.cases (fun _ => 1) (fun i => Fin.cases (caps.get i) (fun j => V i (a j) / V i (a i)))

/-- All scale factors produced from the same tabulated prices. -/
noncomputable def compressedScales (V : Profile n m) (a : Fin n → Fin m) : Fin n → ℝ :=
  let table := MatchingPaths.priceTable (priceGraph V a) n
  fun i => (table.get i.succ / table.get 0) / V i (a i)

/-- Correctness of the compressed price computation for a matched set admitting
the three price inequalities. The output scales depend only on V and the matching. -/
theorem compressedScales_spec (V : Profile n m) (nonneg : ∀ i g, 0 ≤ V i g)
    (old : Fin n → ℝ) (pos : ∀ i, 0 < old i) (M : Matching (fun i g => old i * V i g)) :
    let scale := compressedScales V M.matched
    (∀ i, 0 < scale i) ∧
      ∃ D : Matching (fun i g => scale i * V i g), D.matched = M.matched := by
  classical
  let a := M.matched
  let free : Finset (Fin m) := univ \ univ.image a
  let W := priceGraph V a
  let P : Fin (n+1) → ℝ := Fin.cases 1 (fun i => old i * V i (a i))
  have own (i : Fin n) : 0 < V i (a i) := by
    by_contra! h
    have bad := mul_nonpos_of_nonneg_of_nonpos (pos i).le h
    exact (not_lt_of_ge bad) (zero_lt_one.trans_le (M.floor i))
  have positive (i : Fin (n+1)) : 0 < P i := by
    refine Fin.cases (by simp [P]) (fun t => ?_) i
    exact mul_pos (pos t) (own t)
  have ratio (i : Fin n) (g : Fin m) : V i g / V i (a i) = old i * V i g / P i.succ := by
    change _ = old i * V i g / (old i * V i (a i))
    rw [mul_div_mul_left _ _ (pos i).ne']
  have unmatched (g : Fin m) (hg : g ∈ free) : ∀ i, a i ≠ g := by
    intro i he
    exact (mem_sdiff.mp hg).2 (mem_image.mpr ⟨i, mem_univ _, he⟩)
  have toDummy (i : Fin n) : W i.succ 0 = freeRatio V a free i := by
    simp [W, priceGraph, free, Vector.get]
  have fromDummy (i : Fin (n+1)) : W 0 i = 1 := by simp [W, priceGraph]
  have realEdge (i j : Fin n) : W i.succ j.succ = V i (a j) / V i (a i) := by
    simp [W, priceGraph]
  have bounded (i j : Fin (n+1)) : W i j ≤ P j / P i := by
    refine Fin.cases ?_ (fun s => ?_) i
    · rw [fromDummy]
      refine Fin.cases (by simp [P]) (fun t => ?_) j
      simpa [P] using M.floor t
    · refine Fin.cases ?_ (fun t => ?_) j
      · rw [toDummy]
        change freeRatio V a free s ≤ 1 / P s.succ
        unfold freeRatio
        split_ifs with existsFree
        · apply sup'_le
          intro g hg
          rw [ratio]
          exact div_le_div_of_nonneg_right (M.unmatched_bound s g (unmatched g hg)) (positive _).le
        · exact div_nonneg zero_le_one (positive _).le
      · rw [realEdge, ratio]
        exact div_le_div_of_nonneg_right (M.price_bound s t) (positive _).le
  have nonnegative (i j : Fin (n+1)) : 0 ≤ W i j := by
    refine Fin.cases (by simp [fromDummy]) (fun s => ?_) i
    refine Fin.cases ?_ (fun t => ?_) j
    · rw [toDummy, freeRatio]
      split_ifs with existsFree
      · obtain ⟨g, hg⟩ := existsFree
        exact (div_nonneg (nonneg s g) (own s).le).trans (le_sup' (fun h => V s h / V s (a s)) hg)
      · exact le_rfl
    · rw [realEdge]
      exact div_nonneg (nonneg _ _) (own s).le
  have diagonal (i : Fin (n+1)) : W i i = 1 := by
    refine Fin.cases (fromDummy _) (fun j => ?_) i
    rw [realEdge, div_self (own j).ne']
  have cycles (σ : Equiv.Perm (Fin (n+1))) : (∏ i, W i (σ i)) ≤ 1 := by
    calc
      _ ≤ ∏ i, P (σ i) / P i := prod_le_prod (fun i _ => nonnegative i _) (fun i _ => bounded i _)
      _ = 1 := by rw [prod_div_distrib, Equiv.prod_comp σ P, div_self (prod_pos fun i _ => positive i).ne']
  let table := MatchingPaths.priceTable W n
  let q (i : Fin (n+1)) := table.get i
  have boundedWalks : (∀ j l, MatchingPaths.weight W j l ≤ q j) ∧
      ∀ i j, q i * W i j ≤ q j := by
    simpa [q, table, MatchingPaths.priceTable_get] using
      MatchingPaths.potentialRound_exact W nonnegative diagonal cycles
  obtain ⟨walks, edges⟩ := boundedWalks
  have qpos (i : Fin (n+1)) : 0 < q i := zero_lt_one.trans_le (walks i [])
  have base (j : Fin (n+1)) : q 0 ≤ q j := by simpa only [fromDummy, mul_one] using edges 0 j
  let scale := compressedScales V a
  have ownprice (i : Fin n) : scale i * V i (a i) = q i.succ / q 0 :=
    div_mul_cancel₀ _ (own i).ne'
  have cost (i : Fin n) (g : Fin m) :
      scale i * V i g = (q i.succ * (V i g / V i (a i))) / q 0 := by
    change ((q i.succ / q 0) / V i (a i)) * V i g = _
    ring
  refine ⟨fun i => div_pos (div_pos (qpos _) (qpos _)) (own _), ⟨{
    matched := a, injective := M.injective, floor := ?_, price_bound := ?_, unmatched_bound := ?_ }, rfl⟩⟩
  · intro i
    change 1 ≤ scale i * V i (a i)
    rw [ownprice, one_le_div (qpos _)]
    exact base _
  · intro i j
    change scale i * V i (a j) ≤ scale j * V j (a j)
    rw [cost, ownprice, ← realEdge]
    exact div_le_div_of_nonneg_right (edges i.succ j.succ) (qpos _).le
  · intro i g outside
    have hg : g ∈ free := mem_sdiff.mpr ⟨mem_univ _, fun h => by
      obtain ⟨j, _, eq⟩ := mem_image.mp h
      exact outside j eq⟩
    have inArc : V i g / V i (a i) ≤ W i.succ 0 := by
      rw [toDummy, freeRatio, dif_pos ⟨g,hg⟩]
      exact le_sup' (fun h => V i h / V i (a i)) hg
    change scale i * V i g ≤ 1
    rw [cost, div_le_one (qpos _)]
    exact (mul_le_mul_of_nonneg_left inArc (qpos _).le).trans (edges _ _)

end EFX
