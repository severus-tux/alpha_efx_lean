import EFX.Runtime
import EFX.GreedyDeletion
import EFX.CompletionInit

/-! A missing good determines a source-component move. Iterating these moves
from the repaired seed produces a complete allocation within the polynomial
move bound. The original extremal characterization also follows. -/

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
    ∃ t, Nonempty (Move D s t) := by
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
      obtain ⟨_, keep, ⟨k, hk, hit⟩, minimal⟩ := linear_replacement w D.nonneg
        a g E C (threshold D s g) ha hge ⟨t, ht, qualify⟩
      exact ⟨_, keep, k, hk, .inl low, hit, minimal⟩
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
  exact ⟨_, ⟨.transfer hg missing src ⟨j, hj, tracked⟩ hb hk eligible keep choice hit minimal σ ends route⟩⟩

/-- Every missing good admits a legal move in a source of its threshold graph. -/
theorem exists_move {D : Data w} {s : State n m} (v : Valid D s)
    [Nonempty (Fin n)] {g : Fin m} (missing : unassigned s g) : ∃ t, Nonempty (Move D s t) := by
  classical
  have hg : g ∈ D.residual := by
    by_contra hn
    obtain ⟨i, hi⟩ := v.coversFixedGoods g hn
    exact missing i hi
  obtain ⟨C, src⟩ := exists_source (Arc D s g)
  obtain ⟨k, hk⟩ := src.nonempty
  by_cases many : ∃ a ∈ C, ∃ start ∈ C, a ≠ start
  · by_cases active : ∃ j ∈ C, s.role j = .tracked g
    · obtain ⟨j, hj, tracked⟩ := active
      exact source_transfer v hg missing src many hj tracked
    · obtain ⟨start, hb, edge⟩ := src.pred many hk
      obtain ⟨σ, ends, route⟩ := src.route hk hb
      refine ⟨_, ⟨.rotate missing src (fun i hi h => active ⟨i, hi, h⟩) σ
        ⟨start, fun he => edge.1 (he.symm.trans ends)⟩ ?_⟩⟩
      intro t changed
      by_cases ht : t = start
      · subst t; rw [ends]; exact ⟨hb, edge⟩
      · obtain ⟨htC, followed⟩ := (route t ht).resolve_left changed
        exact ⟨htC, followed⟩
  · refine ⟨_, ⟨.attach hg missing k ?_⟩⟩
    intro i hne edge
    exact many ⟨i, src.incoming hk edge, k, hk, hne⟩

/-- Every good has an owner in a welfare-extremal admissible state. -/
theorem extremal_covers {D : Data w} {s : State n m} (v : Valid D s)
    (best : Extremal D s) [Nonempty (Fin n)] : ∀ g, ∃ i, g ∈ s.bundle i := by
  classical
  intro g
  by_contra! missing
  obtain ⟨t, ⟨step⟩⟩ := exists_move v missing
  have after := step.valid v
  cases step with
  | attach hg hm k src => exact excludes_attachment v best hg hm k src
  | rotate _ _ inactive σ changed edges =>
    exact excludes_rotation v best _ σ changed (fun i h => ⟨inactive i (edges i h).1, (edges i h).2⟩)
  | transfer _ _ _ active _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨i, _, tracked⟩ := active
    exact excludes_placement best tracked after

/-- Start at the given state and follow legal moves to a complete admissible
state, with a polynomial bound on the number of moves. -/
theorem bounded_completion {D : Data w} {s : State n m} [Nonempty (Fin n)] (v : Valid D s) :
    ∃ (k : ℕ) (t : State n m), Run D s k t ∧ k < completionBound n m ∧
      Valid D t ∧ ∀ g, ∃ i, g ∈ t.bundle i := by
  classical
  by_cases done : ∀ g, ∃ i, g ∈ s.bundle i
  · exact ⟨0, s, .stop s, (Run.stop s).length_lt v, v, done⟩
  push_neg at done
  obtain ⟨g, missing⟩ := done
  obtain ⟨t, ⟨step⟩⟩ := exists_move v missing
  obtain ⟨k, u, tail, _, valid, covered⟩ := bounded_completion (step.valid v)
  have run := Run.step step tail
  exact ⟨k+1, u, run, run.length_lt v, valid, covered⟩
termination_by remaining w s
decreasing_by exact step.decreases v

/-- The completion lemma in its state form. The final allocation is admissible for the
same matching, initially unassigned goods, and initially named exceptions. -/
theorem exists_complete_state {D : Data w} {seed : State n m} (hn : 0 < n)
    (v : Valid D seed) : ∃ t : State n m, Valid D t ∧ ∀ g, ∃ i, g ∈ t.bundle i := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨_, t, _, _, valid, covered⟩ := bounded_completion v
  exact ⟨t, valid, covered⟩

end EFX.Completion

namespace EFX

/-- The complete allocation is the actual endpoint of a polynomial-length run
from the repaired seed, and it satisfies the deletion inequalities. -/
theorem complete_initial_bounded [p : Parameters] {n m : ℕ} {w : Profile n m}
    (hw : ∀ i g, 0 ≤ w i g) (hn : 0 < n) (M : Matching w) (seed : RepairedAllocation M) :
    ∃ (D : Completion.Data w) (s t : Completion.State n m) (k : ℕ) (X : Allocation n m),
      D.matching = M ∧ s.bundle = seed.B ∧
      (∀ g, g ∈ D.residual ↔ Completion.unassigned s g) ∧
      (∀ i, D.initialException i = (match s.role i with | .tracked e => some e | _ => none)) ∧
      (∀ i e, D.initialException i = some e ↔
        Completion.unassigned s e ∧ ¬CanAdd (Completion.utility w s i) (w i e)) ∧
      Completion.Valid D s ∧
      Completion.Run D s k t ∧ k < Completion.completionBound n m ∧
      (∀ i, bundle X i = t.bundle i) ∧ RateEFX p.r w X := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨D, s, matched, start, pool, roles, names, _, valid⟩ := Completion.valid_initial hw M seed
  obtain ⟨k, t, run, bound, after, covers⟩ := Completion.bounded_completion valid
  obtain ⟨X, bundles⟩ := exists_allocation_of_partition t.bundle after.unique covers
  refine ⟨D, s, t, k, X, matched, start, ?_, roles, ?_, valid, run, bound, bundles, ?_⟩
  · simpa only [Completion.unassigned, start] using pool
  · simpa only [Completion.unassigned, Completion.utility, start] using names
  · intro i j g hg
    rw [bundles j] at hg ⊢
    rw [bundles i]
    exact after.paid i j g hg

/-- Completing the repaired seed yields a complete allocation at the specified rate. -/
theorem complete_initial [p : Parameters] {n m : ℕ} {w : Profile n m} (hw : ∀ i g, 0 ≤ w i g)
    (hn : 0 < n) (D : Matching w) (s : RepairedAllocation D) :
    ∃ X : Allocation n m, RateEFX p.r w X := by
  obtain ⟨_, _, _, _, X, _, _, _, _, _, _, _, _, _, fair⟩ := complete_initial_bounded hw hn D s
  exact ⟨X, fair⟩

end EFX
