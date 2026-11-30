import EFX.CompletionMoves

/-! Inclusion-minimal replacements by a single scan over the optional goods. -/

namespace EFX.Completion

/-- Delete a good whenever the remaining set still passes the acceptance test.
The second output counts calls to that test. -/
def pruneGoods {G : Type*} [DecidableEq G] (accept : Finset G → Prop) [DecidablePred accept]
    (todo : List G) : Finset G → Finset G × ℕ :=
  todo.foldr (fun g next kept =>
    let trial := kept.erase g
    let (result, tests) := next (if accept trial then trial else kept)
    (result, tests+1)) (fun kept => (kept, 0))

private theorem pruneGoods_cons {G : Type*} [DecidableEq G] (accept : Finset G → Prop)
    [DecidablePred accept] (g : G) (todo : List G) (kept : Finset G) :
    pruneGoods accept (g :: todo) kept =
      let result := pruneGoods accept todo (if accept (kept.erase g) then kept.erase g else kept)
      (result.1, result.2+1) := rfl

theorem pruneGoods_spec {G : Type*} [DecidableEq G] (accept : Finset G → Prop)
    [DecidablePred accept] (mono : Monotone accept) (todo : List G) (kept : Finset G)
    (ok : accept kept) :
    let result := pruneGoods accept todo kept
    result.2 = todo.length ∧ result.1 ⊆ kept ∧ accept result.1 ∧
      ∀ h ∈ result.1, h ∈ todo → ¬accept (result.1.erase h) := by
  induction todo generalizing kept with
  | nil => simp [pruneGoods, ok]
  | cons g todo ih =>
    by_cases remove : accept (kept.erase g)
    · simp only [pruneGoods_cons, if_pos remove, List.length_cons]
      obtain ⟨count, subset, hit, minimal⟩ := ih _ remove
      refine ⟨by rw [count], subset.trans (Finset.erase_subset _ _), hit, ?_⟩
      intro h hh tested
      exact minimal h hh ((List.mem_cons.mp tested).resolve_left (Finset.mem_erase.mp (subset hh)).1)
    · simp only [pruneGoods_cons, if_neg remove, List.length_cons]
      obtain ⟨count, subset, hit, minimal⟩ := ih _ ok
      refine ⟨by rw [count], subset, hit, ?_⟩
      intro h hh tested
      rcases List.mem_cons.mp tested with rfl | rest
      · exact fun feasible => remove (mono (Finset.erase_subset_erase _ subset) feasible)
      · exact minimal h hh rest

/-- The paper's test is upward closed because all singleton values are nonnegative.
Every candidate good is tested once against acceptance by *some* member of the source. -/
theorem greedy_replacement {n m : ℕ} (w : Profile n m) (nonneg : ∀ i h, 0 ≤ w i h)
    (a g : Fin m) (E : Finset (Fin m)) (C : Finset (Fin n)) (threshold : Fin n → ℝ)
    (ha : a ∉ E) (hg : g ∉ E)
    (available : ∃ k ∈ C, threshold k < value w k (replacement a g E)) :
    let accept := fun H => ∃ k ∈ C, threshold k < value w k (replacement a g H)
    let result := pruneGoods accept E.toList E
    result.2 = E.card ∧ result.1 ⊆ E ∧ accept result.1 ∧
      ∀ h ∈ result.1, ∀ k ∈ C, value w k ((replacement a g result.1).erase h) ≤ threshold k := by
  let accept (H : Finset (Fin m)) := ∃ k ∈ C, threshold k < value w k (replacement a g H)
  have mono : Monotone accept := by
    intro H S subset hit
    obtain ⟨k, hk, accepts⟩ := hit
    exact ⟨k, hk, accepts.trans_le (EFX.value_mono nonneg k
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ subset)))⟩
  obtain ⟨count, subset, hit, minimal⟩ := pruneGoods_spec accept mono E.toList E available
  refine ⟨count.trans E.length_toList, subset, hit, ?_⟩
  intro h hh k hk
  have he := subset hh
  have hna : h ≠ a := by rintro rfl; exact ha he
  have hng : h ≠ g := by rintro rfl; exact hg he
  rw [replacement_erase a g h _ hna hng]
  exact le_of_not_gt (fun better => minimal h hh (Finset.mem_toList.mpr he) ⟨k, hk, better⟩)

/-- Test deletion by subtracting the candidate's singleton value from each
stored row total. Each round builds one vector of n entries and scans the
source for an accepting entry. The vector is retained after a successful deletion. -/
def pruneByScores {G K : Type*} [DecidableEq G] [Sub K] [LT K] [DecidableLT K] {n : ℕ}
    (v : Fin n → G → K) (C : Finset (Fin n)) (threshold : Fin n → K) (todo : List G) :
    Finset G → Vector K n → Finset G × ℕ :=
  todo.foldr (fun h next kept sums =>
    let trial := Vector.ofFn (fun i => sums.get i - v i h)
    let (result, tests) :=
      if ∃ i ∈ C, threshold i < trial.get i then next (kept.erase h) trial
      else next kept sums
    (result, tests+1)) (fun kept _ => (kept, 0))

private theorem pruneByScores_correct {n m : ℕ} (w : Profile n m) (a g : Fin m)
    (C : Finset (Fin n)) (threshold : Fin n → ℝ) (todo : List (Fin m)) (kept : Finset (Fin m))
    (ha : a ∉ kept) (hg : g ∉ kept) (distinct : todo.Nodup)
    (available : ∀ h ∈ todo, h ∈ kept) (sums : Vector ℝ n)
    (correct : ∀ i, sums.get i = value w i (replacement a g kept)) :
    pruneByScores w C threshold todo kept sums =
      pruneGoods (fun H => ∃ i ∈ C, threshold i < value w i (replacement a g H)) todo kept := by
  induction todo generalizing kept sums with
  | nil => rfl
  | cons h todo ih =>
    have hh := available h (List.mem_cons_self ..)
    have ha' : h ≠ a := by rintro rfl; exact ha hh
    have hg' : h ≠ g := by rintro rfl; exact hg hh
    have after (i : Fin n) : sums.get i - w i h = value w i (replacement a g (kept.erase h)) := by
      rw [correct, ← replacement_erase _ _ _ _ ha' hg']
      have inRep : h ∈ replacement a g kept := by simp [replacement, hh]
      linarith [value_erase_add (w := w) inRep i]
    let trial := Vector.ofFn (fun i => sums.get i - w i h)
    have newScores (i : Fin n) : trial.get i = value w i (replacement a g (kept.erase h)) := by
      change (Vector.ofFn (fun j => sums.get j - w j h))[i.val] = _
      simpa only [Vector.getElem_ofFn] using after i
    have equiv : (∃ i ∈ C, threshold i < trial.get i) ↔
        ∃ i ∈ C, threshold i < value w i (replacement a g (kept.erase h)) := by simp only [newScores]
    have all (x : Fin m) (hx : x ∈ todo) := available x (List.mem_cons_of_mem _ hx)
    have distinctHead (x : Fin m) (hx : x ∈ todo) : x ≠ h := by
      rintro rfl; exact (List.nodup_cons.mp distinct).1 hx
    change (let r := if ∃ i ∈ C, threshold i < trial.get i then
                pruneByScores w C threshold todo (kept.erase h) trial
              else pruneByScores w C threshold todo kept sums
            (r.1, r.2+1)) = _
    by_cases hit : ∃ i ∈ C, threshold i < trial.get i
    · simp only [if_pos hit, pruneGoods_cons, if_pos (equiv.mp hit)]
      rw [ih _ (fun h => ha (Finset.mem_of_mem_erase h)) (fun h => hg (Finset.mem_of_mem_erase h))
        distinct.tail (fun x hx => Finset.mem_erase.mpr
          ⟨distinctHead x hx, all x hx⟩) trial newScores]
    · simp only [if_neg hit, pruneGoods_cons, if_neg (fun h => hit (equiv.mpr h))]
      rw [ih _ ha hg distinct.tail all sums correct]

/-- The implemented single scan uses the cached row totals and makes exactly
one acceptance test per optional good. Its output satisfies every deletion bound. -/
theorem linear_replacement {n m : ℕ} (w : Profile n m) (nonneg : ∀ i h, 0 ≤ w i h)
    (a g : Fin m) (E : Finset (Fin m)) (C : Finset (Fin n)) (threshold : Fin n → ℝ)
    (ha : a ∉ E) (hg : g ∉ E)
    (available : ∃ k ∈ C, threshold k < value w k (replacement a g E)) :
    let sums := Vector.ofFn (fun i => value w i (replacement a g E))
    let result := pruneByScores w C threshold E.toList E sums
    result.2 = E.card ∧ result.1 ⊆ E ∧
      (∃ i ∈ C, threshold i < value w i (replacement a g result.1)) ∧
      ∀ h ∈ result.1, ∀ k ∈ C, value w k ((replacement a g result.1).erase h) ≤ threshold k := by
  dsimp only
  rw [pruneByScores_correct w a g C threshold E.toList E ha hg E.nodup_toList
    (fun _ h => Finset.mem_toList.mp h) _ (by intro i; simp [Vector.get])]
  exact greedy_replacement w nonneg a g E C threshold ha hg available

end EFX.Completion
