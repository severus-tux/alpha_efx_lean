import EFX.InitialData
import EFX.MatchingPaths
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Lemma 3.2 of the paper. The `m - n` dummy rows have constant valuation one.
We maximize the product of a bijection's matched entries, use its ratios as
edge weights, and normalize relative to the common minimum dummy potential. -/

namespace EFX

open Finset

/-- Optimality of the product assignment bounds the product of ratios for
*every* permutation of the rows' matched goods, in particular for each cycle. -/
private theorem max_product_matching {I : Type*} [Fintype I] (u : I → I → ℝ)
    (positive : ∀ i g, 0 < u i g) :
    ∃ a : Equiv.Perm I, ∀ σ : Equiv.Perm I,
      (∏ i, u i (a (σ i)) / u i (a i)) ≤ 1 := by
  classical
  let score (a : Equiv.Perm I) := ∏ i, u i (a i)
  obtain ⟨a, _, best⟩ := univ.exists_max_image score univ_nonempty
  refine ⟨a, fun σ => ?_⟩
  rw [prod_div_distrib, div_le_one (Finset.prod_pos (fun i _ => positive i (a i)))]
  exact best (σ.trans a) (mem_univ _)

/-- The paper's padded maximum-product matching and row rescaling. -/
theorem exists_matching {n m : ℕ} (V : Profile n m) (hm : n < m)
    (hV : ∀ i g, 0 < V i g) :
    ∃ scale : Fin n → ℝ, (∀ i, 0 < scale i) ∧
      Nonempty (Matching (fun i g => scale i * V i g)) := by
  classical
  let realRow (i : Fin n) : Fin m := ⟨i.val, i.isLt.trans hm⟩
  let dummy : Fin m := ⟨n, hm⟩
  let u (i g : Fin m) : ℝ := if h : i.val < n then V ⟨i.val, h⟩ g else 1
  have real_value (i : Fin n) (g : Fin m) : u (realRow i) g = V i g := by
    simp [u, realRow, i.isLt]
  have positive (i g : Fin m) : 0 < u i g := by
    unfold u
    split_ifs with hi
    · exact hV _ _
    · exact zero_lt_one
  obtain ⟨a, best⟩ := max_product_matching u positive
  let W (i j : Fin m) := u i (a j) / u i (a i)
  have pos (i j : Fin m) : 0 < W i j := div_pos (positive _ _) (positive _ _)
  have diagonal (i : Fin m) : W i i = 1 := div_self (positive i (a i)).ne'
  obtain ⟨q, _, all_paths, edges⟩ := MatchingPaths.exists_walk_potential W pos diagonal best
  have qpos (i : Fin m) : 0 < q i := zero_lt_one.trans_le (all_paths i [])
  have dummy_min (i : Fin m) (hi : ¬ i.val < n) (j : Fin m) : q i ≤ q j := by
    simpa [W, u, hi] using edges i j
  have dmin (j : Fin m) : q dummy ≤ q j := dummy_min dummy (Nat.lt_irrefl n) j
  let scale (i : Fin n) := (1 / q dummy) * (q (realRow i) / V i (a (realRow i)))
  have positive_scale (i : Fin n) : 0 < scale i :=
    mul_pos (div_pos (by norm_num) (qpos _)) (div_pos (qpos _) (hV _ _))
  have normalization : (1 / q dummy) * q dummy = 1 := div_mul_cancel₀ _ (qpos dummy).ne'
  have matched_value (i : Fin n) :
      scale i * V i (a (realRow i)) = (1 / q dummy) * q (realRow i) := by
    rw [show scale i = _ from rfl, mul_assoc, div_mul_cancel₀ _ (hV i _).ne']
  have price_bound (i : Fin n) (j : Fin m) :
      scale i * V i (a j) ≤ (1 / q dummy) * q j := by
    have he := edges (realRow i) j
    change q (realRow i) * (u (realRow i) (a j) / u (realRow i) (a (realRow i))) ≤ q j at he
    rw [real_value, real_value] at he
    calc
      scale i * V i (a j) = (1 / q dummy) *
          (q (realRow i) * (V i (a j) / V i (a (realRow i)))) := by dsimp [scale]; ring
      _ ≤ (1 / q dummy) * q j := mul_le_mul_of_nonneg_left he (div_nonneg (by norm_num) (qpos _).le)
  refine ⟨scale, positive_scale, ⟨{
    matched := fun i => a (realRow i)
    injective := fun i j h => Fin.ext (congrArg (@Fin.val m) (a.injective h))
    floor := ?_
    price_bound := ?_
    unmatched_bound := ?_ }⟩⟩
  · intro i
    calc
      1 = (1 / q dummy) * q dummy := normalization.symm
      _ ≤ (1 / q dummy) * q (realRow i) :=
        mul_le_mul_of_nonneg_left (dmin _) (div_nonneg (by norm_num) (qpos _).le)
      _ = scale i * V i (a (realRow i)) := (matched_value i).symm
  · intro i j
    exact (price_bound i (realRow j)).trans_eq (matched_value j).symm
  · intro i g unmatched
    let k := a.symm g
    have hk : ¬k.val < n := by
      intro h
      apply unmatched ⟨k.val, h⟩
      exact a.apply_symm_apply g
    have same : q k = q dummy := le_antisymm (dummy_min k hk dummy) (dmin k)
    have h := price_bound i k
    rw [same, normalization, show a k = g from a.apply_symm_apply g] at h
    exact h

end EFX
