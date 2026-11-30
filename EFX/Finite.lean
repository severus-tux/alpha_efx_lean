import EFX.Theorem
import EFX.Estimates

/-! Every good belongs to exactly one bundle. Each theorem quantifies over
physical deletions and uses the finite sums of the original real valuations. -/

namespace EFX

open scoped Classical

/-- The parametric existence theorem for arbitrary finite agents and goods. -/
theorem exists_parametricEFX_finite (p : Parameters) (repair : ExchangeSeedHypotheses p) {I G : Type*}
    [Fintype I] [Nonempty I] [Fintype G]
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i j, ∀ h ∈ B j, (1 / p.r) * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g := by
  classical
  let agents := Fintype.equivFin I
  let goods := Fintype.equivFin G
  let V : Profile (Fintype.card I) (Fintype.card G) := fun i g => v (agents.symm i) (goods.symm g)
  obtain ⟨X, valid⟩ := exists_parametricEFX p repair V Fintype.card_pos
    (fun i g => nonneg (agents.symm i) (goods.symm g))
  let B (i : I) := (bundle X (agents i)).map goods.symm.toEmbedding
  have member (i : I) (g : G) : g ∈ B i ↔ X (goods g) = agents i := by
    change g ∈ (bundle X (agents i)).map goods.symm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, mem_bundle]
    rfl
  have total (i : I) (T : Finset (Fin (Fintype.card G))) :
      ∑ g ∈ T.map goods.symm.toEmbedding, v i g = value V (agents i) T := by
    simp [value, V]
  refine ⟨B, ?_, ?_⟩
  · intro g
    refine ⟨agents.symm (X (goods g)), (member _ g).2 (by simp), fun i hi => ?_⟩
    exact agents.injective (by simpa using ((member i g).1 hi).symm)
  · intro i j h hh
    have comp := (rateEFX_iff_approxEFX p.r_pos V X).1 valid (agents i) (agents j) (goods h)
      (mem_bundle.mpr ((member j h).1 hh))
    have deleted : (B j).erase h =
        ((bundle X (agents j)).erase (goods h)).map goods.symm.toEmbedding := by
      rw [Finset.map_erase]
      simp [B]
    rw [deleted, total]
    exact comp.trans_eq (total i _).symm

/-- The price-ordered reassignment gives the exact real cubic factor. -/
theorem exists_cubicEFX_finite {I G : Type*} [Fintype I] [Nonempty I] [Fintype G]
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i j, ∀ h ∈ B j, cubicFactor * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g := by
  simpa only [cubicParameters_rate, cubicFactor] using
    exists_parametricEFX_finite cubicParameters cubicSeedHypotheses v nonneg

/-- For a nonempty positive-saturable core, expose the actual output and
the certified completion run at the paper's exact cubic factor. -/
theorem exists_cubicEFX_with_run {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m)
    (nonneg : ∀ i g, 0 ≤ V i g) (b : Fin n ↪ Fin m) (support : ∀ i, 0 < V i (b i)) :
    ∃ X : Allocation n m, ApproxEFX cubicFactor V (bundle X) ∧
      Nonempty (@CoreRun cubicParameters n m V X) := by
  obtain ⟨X, fair, run⟩ := exists_parametricEFX_with_run cubicParameters cubicSeedHypotheses
    V hn hm nonneg b support
  exact ⟨X, (rateEFX_iff_approxEFX cubicParameters.r_pos V X).mp fair, run⟩

/-- A formulation independent of the project's definition of the cubic coefficient. -/
theorem exists_cubicRootEFX_finite {I G : Type*} [Fintype I] [Nonempty I] [Fintype G]
    (α : ℝ) (root : 2*α^3 - 2*α^2 + 2*α - 1 = 0)
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i j, ∀ h ∈ B j, α * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g := by
  rw [cubicFactor_unique root]
  exact exists_cubicEFX_finite v nonneg

/-- The same allocation gives the rational milestone `20/31`. -/
theorem exists_twentyThirtyFirstsEFX_finite {I G : Type*} [Fintype I] [Nonempty I] [Fintype G]
    (v : I → G → ℝ) (nonneg : ∀ i g, 0 ≤ v i g) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧
      ∀ i j, ∀ h ∈ B j, (20 / 31 : ℝ) * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g := by
  obtain ⟨B, complete, efx⟩ := exists_cubicEFX_finite v nonneg
  refine ⟨B, complete, fun i j h member => ?_⟩
  exact (mul_le_mul_of_nonneg_right twentyThirtyOne_lt_cubicFactor.le
    (Finset.sum_nonneg (fun g _ => nonneg i g))).trans (efx i j h member)

end EFX
