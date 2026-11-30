import EFX.Core
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-! The boundary and small-ground cases from Section 7. The positive
perturbations add one over successive positive integers to every entry. -/

namespace EFX

open Filter Topology

variable {n m : ℕ}

/-- Shifting every singleton value by ε adds one copy of ε per good. -/
private theorem shifted_value (V : Profile n m) (i : Fin n) (S : Finset (Fin m)) (ε : ℝ) :
    value (fun j g => V j g + ε) i S = value V i S + (S.card : ℝ) * ε := by
  simp [value, Finset.sum_add_distrib]

/-- Finitely many complete allocations give an increasing subsequence on which
all the owners of all the goods agree. -/
private theorem constant_allocation_subsequence (X : ℕ → Allocation n m) :
    ∃ (Y : Allocation n m) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, X (φ k) = Y := by
  classical
  obtain ⟨Y, fiber⟩ := Finite.exists_infinite_fiber X
  have infinite_hits : {k : ℕ | X k = Y}.Infinite := Set.infinite_coe_iff.mp fiber
  exact ⟨Y, Nat.nth (fun k => X k = Y), Nat.nth_strictMono infinite_hits,
    Nat.nth_mem_of_infinite infinite_hits⟩

/-- Extend the positive-profile theorem to zero entries by fixing one complete
allocation along an unbounded subsequence and taking limits of its inequalities. -/
theorem exists_rateEFX_of_positive (r : ℝ)
    (positiveCase : ∀ W : Profile n m, (∀ i g, 0 < W i g) →
      ∃ X : Allocation n m, RateEFX r W X)
    (V : Profile n m) (hV : ∀ i g, 0 ≤ V i g) :
    ∃ X : Allocation n m, RateEFX r V X := by
  classical
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let W (k : ℕ) : Profile n m := fun i g => V i g + ε k
  have positive (k : ℕ) (i : Fin n) (g : Fin m) : 0 < W k i g := by
    apply add_pos_of_nonneg_of_pos (hV i g)
    dsimp [ε]
    positivity
  choose X valid using fun k => positiveCase (W k) (positive k)
  obtain ⟨Y, φ, inc, constant⟩ := constant_allocation_subsequence X
  have vanishes : Tendsto (fun k => ε (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have bundle_limit (i : Fin n) (S : Finset (Fin m)) :
      Tendsto (fun k => value (W (φ k)) i S) atTop (𝓝 (value V i S)) := by
    have h := (tendsto_const_nhds (x := value V i S)).add
      ((tendsto_const_nhds (x := (S.card : ℝ))).mul vanishes)
    simpa [W, shifted_value] using h
  refine ⟨Y, fun i j g hg => ?_⟩
  apply le_of_tendsto_of_tendsto'
    (bundle_limit i ((bundle Y j).erase g))
    ((tendsto_const_nhds (x := r)).mul (bundle_limit i (bundle Y i)))
  intro k
  have fixed := valid (φ k)
  rw [constant k] at fixed
  exact fixed i j g hg

/-- When every good has a different owner, deleting its only good leaves an empty bundle. -/
theorem rateEFX_of_injective {r : ℝ} (hr : 0 ≤ r) (V : Profile n m) (hV : ∀ i g, 0 ≤ V i g)
    (X : Allocation n m) (hX : Function.Injective X) : RateEFX r V X := by
  classical
  intro i j g hg
  have howner : X g = j := mem_bundle.mp hg
  have hempty : (bundle X j).erase g = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
    exact hne (hX ((mem_bundle.mp hmem).trans howner.symm))
  have hu := value_nonneg hV i (bundle X i)
  rw [hempty]
  simpa using mul_nonneg hr hu

/-- The construction by distinct singleton bundles covers every case with at most
as many goods as agents, including an empty ground set. -/
theorem exists_rateEFX_of_goods_le_agents {r : ℝ} (hr : 0 ≤ r) (V : Profile n m)
    (hV : ∀ i g, 0 ≤ V i g) (hmn : m ≤ n) :
    ∃ X : Allocation n m, RateEFX r V X := by
  let X : Allocation n m := fun g => ⟨g.val, lt_of_lt_of_le g.isLt hmn⟩
  refine ⟨X, rateEFX_of_injective hr V hV X ?_⟩
  intro g t h
  exact Fin.ext (congrArg (@Fin.val n) h)

end EFX
