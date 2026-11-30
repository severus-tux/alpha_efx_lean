import EFX.CompletionTransfer
import EFX.CompletionInit

/-! The completion lemma proves that a lexicographically maximal admissible partial
allocation is complete. A missing good and a source component would yield
an increase in one of the three quantities being maximized. -/

namespace EFX.Completion

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

private theorem rows_persist (s : State n m) (B : Fin n → Finset (Fin m))
    (placedGood : Option (Fin m)) :
    agentsInA s ⊆ agentsInA (nextState w s B placedGood) := by
  intro i hi
  exact (mem_agentsInA _ _).2 (nextRole_inA ((mem_agentsInA _ _).1 hi) _ _)

private theorem excludes_placement {D : Data w} {s : State n m} (best : Extremal D s)
    {g : Fin m} {j : Fin n} (tracked : s.role j = .tracked g)
    {B : Fin n → Finset (Fin m)} (after : Valid D (nextState w s B (some g))) : False := by
  have hsub := rows_persist (w := w) s B (some g)
  have newmem : j ∈ agentsInA (nextState w s B (some g)) :=
    (mem_agentsInA _ _).2 (by simp [nextState, nextRole, tracked])
  have oldmiss : j ∉ agentsInA s := by simp [tracked]
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨j, newmem, oldmiss⟩)
  exact (not_lt_of_ge (best.rows _ after)) hlt

private theorem excludes_rotation {D : Data w} {s : State n m} (v : Valid D s)
    (best : Extremal D s) (g : Fin m) (σ : Equiv.Perm (Fin n)) (changed : ∃ t, σ t ≠ t)
    (steps : ∀ t, σ t ≠ t → s.role t ≠ .tracked g ∧ Arc D s g t (σ t)) : False := by
  let B := fun i => s.bundle (σ i)
  let s' := nextState w s B none
  have valid' : Valid D s' := rotation_valid v g σ steps
  have hgoods : assignedGoods s ⊆ assignedGoods s' := by
    intro g hg
    obtain ⟨j, hj⟩ := (mem_assignedGoods _ _).1 hg
    apply (mem_assignedGoods _ _).2
    exact ⟨σ.symm j, by simpa [s', nextState, B] using hj⟩
  have hbest := best.welfare s' valid' (Finset.card_le_card (rows_persist s B none))
    (Finset.card_le_card hgoods)
  apply not_lt_of_ge hbest
  apply Finset.sum_lt_sum
  · intro i _
    by_cases he : σ i = i
    · simp [utility, s', nextState, B, he]
    · exact (threshold_gains v (steps i he).1).trans (steps i he).2.2.le
  · obtain ⟨t, ht⟩ := changed
    exact ⟨t, Finset.mem_univ t, (threshold_gains v (steps t ht).1).trans_lt (steps t ht).2.2⟩

private theorem excludes_attachment {D : Data w} {s : State n m} (v : Valid D s)
    (best : Extremal D s) {g : Fin m} (hg : g ∈ D.residual) (hm : unassigned s g)
    (k : Fin n) (src : ∀ i, i ≠ k → ¬Arc D s g i k) : False := by
  let B := installed s (Equiv.refl _) k (insert g (s.bundle k))
  let s' := nextState w s B none
  have valid' : Valid D s' := attachment_valid v hg hm k src
  have hsub : assignedGoods s ⊆ assignedGoods s' := by
    intro h hh
    obtain ⟨i, hi⟩ := (mem_assignedGoods _ _).1 hh
    refine (mem_assignedGoods _ _).2 ⟨i, ?_⟩
    by_cases he : i = k
    · subst i
      simp [s', nextState, B, installed, hi]
    · simpa [s', nextState, B, installed, he] using hi
  have hnew : g ∈ assignedGoods s' :=
    (mem_assignedGoods _ _).2 ⟨k, by simp [s', nextState, B, installed]⟩
  have hold : g ∉ assignedGoods s := fun h => by
    obtain ⟨i, hi⟩ := (mem_assignedGoods _ _).1 h
    exact hm i hi
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨g, hnew, hold⟩)
  exact (not_lt_of_ge (best.goods _ valid' (Finset.card_le_card (rows_persist s B none)))) hlt


/-- In a nonsingleton source containing an agent who tracks the missing
good, choose the starting bundle and the pool goods to retain in its replacement. -/
private theorem source_transfer {D : Data w} {s : State n m} (v : Valid D s)
    {g : Fin m} (hg : g ∈ D.residual) (missing : unassigned s g)
    {C : Finset (Fin n)} (src : Source (Arc D s g) C)
    (many : ∃ a ∈ C, ∃ start ∈ C, a ≠ start) {j : Fin n} (hj : j ∈ C)
    (tracked : s.role j = .tracked g) :
    ∃ B : Fin n → Finset (Fin m), Valid D (nextState w s B (some g)) := by
  classical
  have pick : ∃ start ∈ C, s.role start ≠ .inA ∧
      (utility w s start < p.b ∨ (s.role start = .tracked g ∧ ∀ i ∈ C, p.b ≤ utility w s i)) := by
    by_cases low : ∃ i ∈ C, utility w s i < p.b
    · obtain ⟨i, hi, hu⟩ := low
      exact ⟨i, hi, fun ho => (not_lt_of_ge (v.inA i ho)) hu, Or.inl hu⟩
    · push_neg at low
      exact ⟨j, hj, by simp [tracked], Or.inr ⟨tracked, low⟩⟩
  obtain ⟨start, hb, eligible, selection⟩ := pick
  let a := D.matching.matched start
  let E := (s.bundle start).erase a
  have ready : ∃ H ⊆ E, ∃ k ∈ C,
      (utility w s start < p.b ∨ (s.role start = .tracked g ∧ (∀ i ∈ C, p.b ≤ utility w s i) ∧ H = ∅)) ∧
      threshold D s g k < value w k (replacement a g H) ∧
      ∀ h ∈ H, ∀ t ∈ C, value w t ((replacement a g H).erase h) ≤ threshold D s g t := by
    rcases selection with low | ⟨active, high⟩
    · obtain ⟨t, ht, pred⟩ := src.pred many hb
      have hsub : s.bundle start ⊆ replacement a g E := by
        intro h hh
        by_cases ha : h = a <;> simp [replacement, E, ha, hh]
      have qualify := pred.2.trans_le (value_mono D hsub t)
      have ha : a ∉ E := by simp [E]
      have hge : g ∉ E := fun h => missing start (Finset.mem_erase.mp h).2
      obtain ⟨H, keep, ⟨k, hk, hit⟩, minimal⟩ := exists_minimal_replacement w
        a g E C (threshold D s g) ha hge ⟨t, ht, qualify⟩
      exact ⟨H, keep, k, hk, .inl low, hit, minimal⟩
    · have matchedValue : w start a ≤ value w start (replacement a g ∅) :=
        value_single_le D (by simp [replacement]) start
      have highPrice := (v.tracked start g active).2.1
      have advance : threshold D s g start < value w start (replacement a g ∅) := by
        simp only [threshold, active, ↓reduceIte]
        change p.r < w start a at highPrice
        exact (p.d_le_r (v.trackedRange start g active)).trans_lt (highPrice.trans_le matchedValue)
      exact ⟨∅, Finset.empty_subset _, start, hb, .inr ⟨active, high, rfl⟩, advance, by simp⟩
  obtain ⟨H, keep, k, hk, choice, hit, minimal⟩ := ready
  obtain ⟨σ, ends, route⟩ := src.route hb hk
  exact ⟨_, transfer_valid v hg missing src hb hk eligible keep choice hit minimal σ ends route⟩

/-- Every good has an owner in the extremal admissible state. -/
theorem extremal_covers {D : Data w} {s : State n m} (v : Valid D s)
    (best : Extremal D s) [Nonempty (Fin n)] : ∀ g, ∃ i, g ∈ s.bundle i := by
  classical
  intro g
  by_contra! missing
  have hg : g ∈ D.residual := by
    by_contra hn
    obtain ⟨i, hi⟩ := v.coversFixedGoods g hn
    exact missing i hi
  obtain ⟨C, src⟩ := exists_source (Arc D s g)
  obtain ⟨k, hk⟩ := src.nonempty
  by_cases many : ∃ a ∈ C, ∃ start ∈ C, a ≠ start
  · by_cases active : ∃ j ∈ C, s.role j = .tracked g
    · obtain ⟨j, hj, tracked⟩ := active
      obtain ⟨B, good⟩ := source_transfer v hg missing src many hj tracked
      exact excludes_placement best tracked good
    · obtain ⟨start, hb, edge⟩ := src.pred many hk
      obtain ⟨σ, ends, route⟩ := src.route hk hb
      apply excludes_rotation v best g σ ⟨start, fun he => edge.1 (he.symm.trans ends)⟩
      intro t changed
      by_cases ht : t = start
      · subst t; rw [ends]; exact ⟨fun he => active ⟨start, hb, he⟩, edge⟩
      · obtain ⟨htC, followed⟩ := (route t ht).resolve_left changed
        exact ⟨fun he => active ⟨t, htC, he⟩, followed⟩
  · apply excludes_attachment v best hg missing k
    intro i hne edge
    exact many ⟨i, src.incoming hk edge, k, hk, hne⟩

/-- The completion lemma in its state form. The final allocation is admissible for the
same matching, initially unassigned goods, and initially named exceptions. -/
theorem exists_complete_state {D : Data w} {seed : State n m} (hn : 0 < n)
    (v : Valid D seed) : ∃ t : State n m, Valid D t ∧ ∀ g, ∃ i, g ∈ t.bundle i := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨t, valid, best⟩ := exists_extremal v
  exact ⟨t, valid, extremal_covers valid best⟩

end EFX.Completion

namespace EFX

/-- Completing the initial allocation of Lemma 5.1 gives every good an owner
while preserving every deletion inequality at the specified rate. -/
theorem complete_initial [p : Parameters] {n m : ℕ} {w : Profile n m} (hw : ∀ i g, 0 ≤ w i g)
    (hn : 0 < n) (D : Matching w) (s : RepairedAllocation D) :
    ∃ X : Allocation n m, RateEFX p.r w X := by
  obtain ⟨_, _, _, _, _, _, _, _, initial⟩ := Completion.valid_initial hw D s
  obtain ⟨t, valid, covers⟩ := Completion.exists_complete_state hn initial
  obtain ⟨X, bundles⟩ := exists_allocation_of_partition t.bundle valid.unique covers
  refine ⟨X, ?_⟩
  intro i j g hg
  rw [bundles j] at hg ⊢
  rw [bundles i]
  exact valid.paid i j g hg

end EFX
