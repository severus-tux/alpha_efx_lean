import EFX.SecondPass

/-! Lemma 5.1. Run the second pass and describe every good left in the pool. -/

noncomputable section

namespace EFX

namespace Initial

open Finset

variable {n m : ℕ} {w : Profile n m} {D : Matching w} [p : Parameters]

/-- Choose any qualifying high-price agent for the next visit. Each change
removes that agent from `P`. Once no visit qualifies, every remaining agent
can take their turn without changing the allocation. -/
theorem finish_visits (hw : ∀ i g, 0 ≤ w i g) {s : Draft n m} {P : Finset (Fin n)}
    (H : SecondPass D s P) :
    ∃ t Q, SecondPass D t Q ∧ ∀ j ∈ Q, ∀ g h, ¬TopTwo D t j g h := by
  classical
  by_cases step : ∃ j ∈ P, ∃ g h, TopTwo D s j g h
  · obtain ⟨j, hj, g, h, top⟩ := step
    have next : ∃ s', SecondPass D s' (P.erase j) := by
      by_cases exchange : ∃ i, utility w s i < p.b ∧ p.b ≤ w i (D.matched j)
      · obtain ⟨i, hi, accept⟩ := exchange
        exact give_triple hw H hj hi accept top
      · apply give_pair hw H hj top
        intro i hi
        exact lt_of_not_ge (fun h => exchange ⟨i, hi, h⟩)
    obtain ⟨s', H'⟩ := next
    exact finish_visits hw H'
  · exact ⟨s, P, H, fun j hj g h top => step ⟨j, hj, g, h, top⟩⟩
termination_by P.card
decreasing_by exact card_erase_lt_of_mem hj

/-- A skipped singleton with a violation has just one exceptional good.
Every other remaining good was available for the second-favorite test. -/
theorem remaining_goods {s : Draft n m} {P : Finset (Fin n)} (H : SecondPass D s P)
    (noVisit : ∀ j ∈ P, ∀ g h, ¬TopTwo D s j g h) (i : Fin n) :
    (∀ g ∈ pool s, CanAdd (utility w s i) (w i g)) ∨
    (slot s i = {D.matched i} ∧ p.r < w i (D.matched i) ∧ w i (D.matched i) < p.q ∧
      ∃ g ∈ pool s, (p.r - 1) * utility w s i < w i g ∧
        ∀ h ∈ pool s, h ≠ g → w i h < p.s (w i g)) := by
  classical
  by_cases ok : ∀ g ∈ pool s, CanAdd (utility w s i) (w i g)
  · exact Or.inl ok
  right
  have hi : i ∈ P := by by_contra hi; exact ok (H.addition i hi)
  obtain ⟨hp, single⟩ := H.pending i hi
  have ui : utility w s i = w i (D.matched i) := by simp [utility, single]
  push_neg at ok
  obtain ⟨x, hx, bad⟩ := ok
  obtain ⟨g, hg, first⟩ := (pool s).exists_max_image (w i) ⟨x, hx⟩
  have expensive : (p.r - 1) * utility w s i < w i g := by
    unfold CanAdd at bad
    rw [max_eq_right (ui.symm ▸ p.b_le_r.trans hp.le)] at bad
    linarith [first x hx]
  have hprice := price_lt_q_of_costly (D.unmatched_bound i g (H.unmatched g hg)) (ui ▸ expensive)
  refine ⟨single, hp, hprice, g, hg, expensive, ?_⟩
  intro y hy yg
  by_contra! high
  have hy' := mem_erase.mpr ⟨yg, hy⟩
  obtain ⟨h, hh, second⟩ := ((pool s).erase g).exists_max_image (w i) ⟨y, hy'⟩
  apply noVisit i hi g h
  refine ⟨hg, hh, first, second, ui ▸ expensive, ?_⟩
  change p.d₀ - w i g ≤ w i y at high
  linarith [second y hy']

/-- Translate the two passes' ownership function into the paper's disjoint bundles. -/
theorem to_initialAllocation (D : Matching w) {s : Draft n m} {P : Finset (Fin n)}
    (H : SecondPass D s P) (noVisit : ∀ j ∈ P, ∀ g h, ¬TopTwo D s j g h) :
    Nonempty (InitialAllocation D) := by
  classical
  refine ⟨⟨slot s, ?_, ?_, H.deletion, H.trimBound, H.lower, H.small, ?_⟩⟩
  · intro i j g hi hj
    exact Option.some.inj ((mem_slot.mp hi).symm.trans (mem_slot.mp hj))
  · intro i
    by_contra! h
    exact H.unmatched _ ((mem_pool_iff_unassigned s _).2 h) i rfl
  · intro i
    simpa only [← mem_pool_iff_unassigned, utility] using remaining_goods H noVisit i

end Initial

/-- Lemma 5.1. The initial partial allocation assigns every matched good,
satisfies both deletion bounds, and has at most one exceptional pool good per agent. -/
theorem exists_initialAllocation [p : Parameters] {n m : ℕ} {w : Profile n m} (D : Matching w)
    (hw : ∀ i g, 0 ≤ w i g) : Nonempty (InitialAllocation D) := by
  obtain ⟨s, P, H⟩ := Initial.start_second_pass D hw
  obtain ⟨t, Q, H', visits⟩ := Initial.finish_visits hw H
  exact Initial.to_initialAllocation D H' visits

end EFX
