import EFX.ExchangeSeedMoves
import EFX.ExchangeSeedHistorical

/-! Repair after the original two passes, visiting the remaining rows in descending
native price. Each physical good keeps an owner once it leaves the pool. -/

noncomputable section

namespace EFX.Initial.Repair

open Finset

variable {n m : ℕ} {w : Profile n m} [p : Parameters]
variable {D : Matching w} {o s : Draft n m} {P : Finset (Fin n)}

private theorem visit (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o) (E : ExchangeSeedHypotheses p)
    (H : Stage D o s P) {i} (hi : i ∈ P) (imax : ∀ k ∈ P, price D k ≤ price D i) :
    ∃ t, Stage D o t (P.erase i) := by
  classical
  by_cases add : Adds (w := w) s i
  · exact ⟨s,H.advance imax (fun g hg bad => (bad (add g hg)).elim)⟩
  unfold Adds at add
  push_neg at add
  obtain ⟨g,fg,bad⟩ := add
  obtain ⟨si,W⟩ := H.watching fg bad
  let paid := ∀ j, Trims (w := w) (slot s j) i (p.initialBudget (price D i))
  let pair := ∃ h ∈ (pool s).erase g, p.pairFloor (price D i) ≤ w i g + w i h
  by_cases act : ¬paid ∨ pair
  · by_cases safe : ∀ k, w k (D.matched i) ≤ p.r * utility w s k
    · exact H.native_pair hw O E hi imax W fg si safe
    push_neg at safe
    obtain ⟨k,obj⟩ := safe
    have below : utility w s k < p.b :=
      lt_of_mul_lt_mul_left (obj.trans_le ((D.price_bound k i).trans (W.low.le.trans p.pair_at_b))) p.r_nonneg
    have sk := H.small k below
    have uk : utility w s k = price D k := by simp [utility,sk]
    have ik : i ≠ k := by
      rintro rfl; rw [uk] at below; exact W.high.not_ge (below.le.trans p.b_le_r)
    by_cases yes : paid
    · obtain ⟨h,fh,d⟩ := act.resolve_left (not_not.mpr yes)
      obtain ⟨y,fy,best⟩ := ((pool s).erase g).exists_max_image (w i) ⟨h,fh⟩
      exact H.funded_triple hw O E hi imax W fg si ik sk obj (uk ▸ below) fy best
        (d.trans (add_le_add_left (best h fh) _)) yes
    · change ¬∀ j, Trims (w := w) (slot s j) i (p.initialBudget (price D i)) at yes
      push_neg at yes
      obtain ⟨j,off⟩ := yes
      obtain ⟨a,e,f,sj,ch,F,valuable⟩ := H.offender O E W fg off
      have lim : price D k ≤ price D i / p.r := by
        apply (le_div_iff₀ p.r_pos).mpr
        simpa [mul_comm,uk] using (obj.trans_le (D.price_bound k i)).le
      exact H.install_history hw O E hi imax W fg si ik sk obj (uk ▸ below) lim sj ch F valuable
  · have yes : paid := Classical.byContradiction fun h => act (Or.inl h)
    have no : ¬pair := fun h => act (Or.inr h)
    refine ⟨s,H.advance imax ?_⟩
    intro x hx expensive
    have same : x = g := by
      by_contra ne
      exact expensive (by simpa [utility,si] using W.add_other (H.sub hx) ne)
    subst x
    refine ⟨?_,yes⟩
    intro h hh hg
    change w i h < p.pairFloor (price D i) - w i g
    by_contra! le
    exact no ⟨h,mem_erase.mpr ⟨hg,hh⟩,by linarith⟩

private theorem all_visits (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o) (E : ExchangeSeedHypotheses p)
    {s : Draft n m} {P : Finset (Fin n)} (H : Stage D o s P) : ∃ t, Stage D o t ∅ := by
  classical
  by_cases hP : P.Nonempty
  · obtain ⟨i,hi,imax⟩ := P.exists_max_image (price D) hP
    obtain ⟨t,H'⟩ := visit hw O E H hi imax
    exact all_visits hw O E H'
  · exact ⟨s,not_nonempty_iff_eq_empty.mp hP ▸ H⟩
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hi

theorem Stage.to_repaired (O : Origin D o) (H : Stage D o s ∅) :
    Nonempty (RepairedAllocation D) := by
  classical
  refine ⟨⟨⟨slot s, fun _ _ _ => slot_separate, ?_, H.deletion, fun i k => H.bound k i,
    H.lower, H.small, ?_⟩, ?_⟩⟩
  · intro i
    by_contra! h
    exact O.unmatched _ (H.sub ((mem_pool_iff_unassigned s _).2 h)) i rfl
  · intro i
    rcases H.row i with add | ⟨si,g,fg,W⟩
    · left
      exact fun h hh => add h ((mem_pool_iff_unassigned s _).2 hh)
    · right
      refine ⟨si,W.high,W.low,g,(mem_pool_iff_unassigned s _).1 fg,?_,?_⟩
      · simpa [si] using W.costly
      · exact fun h hh => W.sparse h (H.sub ((mem_pool_iff_unassigned s _).2 hh))
  · intro i g fg bad
    have ⟨sp,bound⟩ := H.settled i (notMem_empty _) g ((mem_pool_iff_unassigned s _).2 fg) bad
    exact ⟨fun h hh => sp h ((mem_pool_iff_unassigned s _).2 hh),bound⟩

end EFX.Initial.Repair

namespace EFX

/-- The initial allocation with the price-dependent residual and deletion bounds. -/
theorem exists_repairedAllocation [p : Parameters] (E : ExchangeSeedHypotheses p)
    {n m : ℕ} {w : Profile n m} (D : Matching w) (hw : ∀ i g, 0 ≤ w i g) :
    Nonempty (RepairedAllocation D) := by
  obtain ⟨o,O,H⟩ := Initial.Repair.origin_exists D hw
  obtain ⟨s,T⟩ := Initial.Repair.all_visits hw O E H
  exact T.to_repaired O

end EFX
