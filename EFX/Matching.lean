import EFX.InitialData
import EFX.CompressedPrices
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-! Lemma 3.2 of the paper. The `m - n` dummy rows have constant valuation one.
We maximize the product of a bijection's matched entries, use its ratios as
edge weights, and normalize relative to the common minimum dummy potential. -/

namespace EFX

open Finset

/-- Extend the prescribed images of the real rows to a permutation by matching
the remaining dummy rows and goods arbitrarily. -/
private theorem extend_matching {I G : Type*} [Fintype I] [Fintype G] (a b : I ↪ G) :
    ∃ σ : Equiv.Perm G, ∀ i, σ (a i) = b i := by
  classical
  let equiv := a.toEquivRange.symm.trans b.toEquivRange
  refine ⟨equiv.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem equiv (a i) ⟨i, rfl⟩]
  change ((b.toEquivRange (a.toEquivRange.symm (a.toEquivRange i))) : G) = b i
  simp

/-- An optimal product is positive when a positive perfect matching exists.
Zero off-matching entries are allowed, including on alternating cycles. -/
private theorem max_product_matching {I : Type*} [Fintype I] (u : I → I → ℝ)
    (nonnegative : ∀ i g, 0 ≤ u i g) (support : Equiv.Perm I) (positive : ∀ i, 0 < u i (support i)) :
    ∃ a : Equiv.Perm I, (∀ i, 0 < u i (a i)) ∧ ∀ σ : Equiv.Perm I,
      (∏ i, u i (a (σ i)) / u i (a i)) ≤ 1 := by
  classical
  let score (a : Equiv.Perm I) := ∏ i, u i (a i)
  obtain ⟨a, _, best⟩ := univ.exists_max_image score univ_nonempty
  have good : 0 < score a :=
    (Finset.prod_pos (s := univ) (fun i _ => positive i)).trans_le (best support (mem_univ _))
  refine ⟨a, fun i => ?_, fun σ => ?_⟩
  · apply lt_of_le_of_ne (nonnegative _ _)
    intro zero
    exact good.ne' (Finset.prod_eq_zero (mem_univ i) zero.symm)
  · rw [prod_div_distrib, div_le_one good]
    exact best (σ.trans a) (mem_univ _)

/-- Padded-graph prices certify that the matching permits a normalization. -/
private theorem matching_price_witness {n m : ℕ} (V : Profile n m) (hm : n < m)
    (hV : ∀ i g, 0 ≤ V i g) (b : Fin n ↪ Fin m) (support : ∀ i, 0 < V i (b i)) :
    ∃ scale : Fin n → ℝ, (∀ i, 0 < scale i) ∧
      Nonempty (Matching (fun i g => scale i * V i g)) := by
  classical
  let realRow : Fin n ↪ Fin m :=
    ⟨fun i => ⟨i.val, i.isLt.trans hm⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)⟩
  let dummy : Fin m := ⟨n, hm⟩
  let u (i g : Fin m) : ℝ := if h : i.val < n then V ⟨i.val, h⟩ g else 1
  have real_value (i : Fin n) (g : Fin m) : u (realRow i) g = V i g := by
    simp [u, realRow, i.isLt]
  have nonnegative (i g : Fin m) : 0 ≤ u i g := by
    unfold u
    split_ifs
    · exact hV _ _
    · exact zero_le_one
  obtain ⟨initial, prescribed⟩ := extend_matching realRow b
  have initial_pos (i : Fin m) : 0 < u i (initial i) := by
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have row : realRow j = i := Fin.ext rfl
      rw [← row, real_value, prescribed]
      exact support _
    · simp [u, hi]
  obtain ⟨a, positive, best⟩ := max_product_matching u nonnegative initial initial_pos
  let W (i j : Fin m) := u i (a j) / u i (a i)
  have nonneg (i j : Fin m) : 0 ≤ W i j := div_nonneg (nonnegative _ _) (positive i).le
  have diagonal (i : Fin m) : W i i = 1 := div_self (positive i).ne'
  letI : Nonempty (Fin m) := ⟨dummy⟩
  let q (i : Fin m) := (MatchingPaths.priceTable W (m - 1)).get i
  have bounded : (∀ j l, MatchingPaths.weight W j l ≤ q j) ∧
      ∀ i j, q i * W i j ≤ q j := by
    simpa only [q, MatchingPaths.priceTable_get, Fintype.card_fin] using
      MatchingPaths.potentialRound_exact W nonneg diagonal best
  obtain ⟨all_paths, edges⟩ := bounded
  have positiveReal (i : Fin n) : 0 < V i (a (realRow i)) := by
    simpa only [real_value] using positive (realRow i)
  have qpos (i : Fin m) : 0 < q i := zero_lt_one.trans_le (all_paths i [])
  have dummy_min (i : Fin m) (hi : ¬ i.val < n) (j : Fin m) : q i ≤ q j := by
    have one : W i j = 1 := by simp [W, u, hi]
    have edge : q i * W i j ≤ q j := edges i j
    simpa only [one, mul_one] using edge
  have dmin (j : Fin m) : q dummy ≤ q j := dummy_min dummy (Nat.lt_irrefl n) j
  let scale (i : Fin n) := (1 / q dummy) * (q (realRow i) / V i (a (realRow i)))
  have positive_scale (i : Fin n) : 0 < scale i :=
    mul_pos (div_pos (by norm_num) (qpos _)) (div_pos (qpos _) (positiveReal i))
  have normalization : (1 / q dummy) * q dummy = 1 := div_mul_cancel₀ _ (qpos dummy).ne'
  have matched_value (i : Fin n) :
      scale i * V i (a (realRow i)) = (1 / q dummy) * q (realRow i) := by
    rw [show scale i = _ from rfl, mul_assoc, div_mul_cancel₀ _ (positiveReal i).ne']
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

/-- Price the same maximum-product matching using the compressed n+1-vertex
graph on the nonnegative profile. -/
theorem exists_matching_of_positive_injection {n m : ℕ} (V : Profile n m) (hm : n < m)
    (hV : ∀ i g, 0 ≤ V i g) (b : Fin n ↪ Fin m) (support : ∀ i, 0 < V i (b i)) :
    ∃ scale : Fin n → ℝ, (∀ i, 0 < scale i) ∧
      Nonempty (Matching (fun i g => scale i * V i g)) := by
  obtain ⟨old, pos, ⟨M⟩⟩ := matching_price_witness V hm hV b support
  obtain ⟨positive, D, _⟩ := compressedScales_spec V hV old pos M
  exact ⟨compressedScales V M.matched, positive, ⟨D⟩⟩

/-- Strict positivity supplies a positive injection by assigning distinct goods. -/
theorem exists_matching {n m : ℕ} (V : Profile n m) (hm : n < m)
    (hV : ∀ i g, 0 < V i g) :
    ∃ scale : Fin n → ℝ, (∀ i, 0 < scale i) ∧
      Nonempty (Matching (fun i g => scale i * V i g)) :=
  exists_matching_of_positive_injection V hm (fun i g => (hV i g).le)
    ⟨fun i => ⟨i.val, i.isLt.trans hm⟩, fun _ _ h => Fin.ext (congrArg (@Fin.val m) h)⟩
    (fun i => hV i _)

end EFX
