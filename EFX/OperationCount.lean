import EFX.Runtime

/-! Arithmetic and comparison counts for the completion loop. The graph
routines are costed in full adjacency-list scans. The implementation of a
standard SCC or path-search primitive is external to this model. -/

namespace EFX.Completion

open Finset

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

/-- Sum singleton values, counting one addition for each good visited. -/
def countedValue (w : Profile n m) (i : Fin n) (B : Finset (Fin m)) : ℝ × ℕ :=
  ∑ g ∈ B, (w i g, 1)

omit p in
theorem countedValue_spec (i : Fin n) (B : Finset (Fin m)) :
    countedValue w i B = (value w i B, B.card) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [countedValue]; rfl
  | insert g B hg ih =>
    rw [countedValue, Finset.sum_insert hg, ← countedValue, ih, value_insert w i hg,
      Finset.card_insert_of_notMem hg]
    simp [Prod.add_def, Nat.add_comm]

/-- Count the additions needed to build all observer/bundle values. -/
noncomputable def tableAdditions (w : Profile n m) (s : State n m) : ℕ :=
  ∑ i, ∑ j, (countedValue w i (s.bundle j)).2

theorem Valid.tableAdditions_le {D : Data w} {s : State n m} (v : Valid D s) :
    tableAdditions w s ≤ n*m := by
  have disjoint : (univ : Finset (Fin n)).toSet.PairwiseDisjoint s.bundle := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun g hi hj => ne (v.unique i j g hi hj)
  have occupied : (∑ j, (s.bundle j).card) ≤ m := by
    rw [← Finset.card_biUnion disjoint]
    simpa using (univ.biUnion s.bundle).card_le_univ
  simpa [tableAdditions, countedValue_spec] using Nat.mul_le_mul_left n occupied

/-- Row operations for the replacement. First build the initial sums. Each
optional good entails n cached subtractions and at most |C| comparisons.
A final scan of C finds a recipient. -/
def trimWork (s : State n m) (start : Fin n) (a g : Fin m) (C : Finset (Fin n)) : ℕ :=
  let optional := (s.bundle start).erase a
  n * (replacement a g optional).card + (n + C.card) * optional.card + C.card

/-- One graph entry test per ordered pair, one allocation/role scan, and
graphPasses full vertex-and-arc scans in addition to the row operations. -/
noncomputable def Move.scanWork {D : Data w} {s t : State n m} (graphPasses : ℕ)
    (move : Move D s t) : ℕ :=
  tableAdditions w s + n*n + graphPasses*(n+n*n) + (n+m) +
    match move with
    | .attach .. | .rotate .. => 0
    | .transfer (g := g) (start := i) (C := C) .. => trimWork s i (D.matching.matched i) g C

omit p in
private theorem trimWork_le (hn : 0 < n) (hm : n ≤ m) (s : State n m) (start : Fin n)
    (a g : Fin m) (C : Finset (Fin n)) : trimWork s start a g C ≤ 4*(n*m) := by
  let H := (s.bundle start).erase a
  have size (T : Finset (Fin m)) : T.card ≤ m := by simpa using T.card_le_univ
  have members : C.card ≤ n := by simpa using C.card_le_univ
  have init := Nat.mul_le_mul_left n (size (replacement a g H))
  have probes : (n + C.card) * H.card ≤ 2*(n*m) := calc
    _ ≤ (n+n)*m := Nat.mul_le_mul (Nat.add_le_add_left members n) (size H)
    _ = _ := by ring
  have upper : n ≤ n*m := by simpa using (Nat.mul_le_mul_left n (hn.trans_le hm))
  change n * (replacement a g H).card + (n+C.card)*H.card + C.card ≤ _
  omega

theorem Move.scanWork_le {D : Data w} {s t : State n m} (move : Move D s t)
    (v : Valid D s) (hn : 0 < n) (hm : n ≤ m) (graphPasses : ℕ) :
    move.scanWork graphPasses ≤ (8+2*graphPasses)*(n*m) := by
  have nle : n ≤ n*m := by simpa using (Nat.mul_le_mul_left n (hn.trans_le hm))
  have mle : m ≤ n*m := by simpa using (Nat.mul_le_mul_right m hn)
  have tests := Nat.mul_le_mul_left n hm
  have graph := Nat.mul_le_mul_left graphPasses (show n+n*n ≤ 2*(n*m) by omega)
  have table := v.tableAdditions_le
  have overhead : tableAdditions w s + n*n + graphPasses*(n+n*n) + (n+m) ≤
      4*(n*m)+graphPasses*(2*(n*m)) := by omega
  have total : (4*(n*m)+graphPasses*(2*(n*m))) + 4*(n*m) = (8+2*graphPasses)*(n*m) := by ring
  rw [← total]
  unfold Move.scanWork
  apply Nat.add_le_add overhead
  cases move with
  | attach => exact Nat.zero_le _
  | rotate => exact Nat.zero_le _
  | transfer => exact trimWork_le hn hm _ _ _ _ _

/-- The graph and row-scan charges for the sequence of concrete moves. -/
inductive CountedRun (D : Data w) (graphPasses : ℕ) : State n m → ℕ → State n m → ℕ → Prop
  | stop (s : State n m) : CountedRun D graphPasses s 0 s 0
  | step {s t u : State n m} {k rest : ℕ} (move : Move D s t) :
      CountedRun D graphPasses t k u rest →
      CountedRun D graphPasses s (k+1) u (move.scanWork graphPasses + rest)

theorem Run.counted {D : Data w} {s t : State n m} {k : ℕ} (run : Run D s k t)
    (graphPasses : ℕ) : ∃ cost, CountedRun D graphPasses s k t cost := by
  induction run with
  | stop => exact ⟨_, .stop _⟩
  | step move _ ih =>
    obtain ⟨cost, tail⟩ := ih
    exact ⟨_, .step move tail⟩

private theorem CountedRun.bound_per_move {D : Data w} {s t : State n m} {k cost graphPasses : ℕ}
    (run : CountedRun D graphPasses s k t cost) (v : Valid D s) (hn : 0 < n) (hm : n ≤ m) :
    Run D s k t ∧ cost ≤ k*((8+2*graphPasses)*(n*m)) := by
  induction run with
  | stop => exact ⟨.stop _, by simp⟩
  | step move _ ih =>
    obtain ⟨tail, tail_cost⟩ := ih (move.valid v)
    refine ⟨.step move tail, ?_⟩
    exact (Nat.add_le_add (move.scanWork_le v hn hm _) tail_cost).trans_eq (by ring)

/-- The paper's O(n⁴m²) bound on the combined completion scans. The constant
number of full graph traversals per move is supplied by the graph primitives. -/
theorem CountedRun.operation_bound {D : Data w} {s t : State n m} {k cost graphPasses : ℕ}
    (run : CountedRun D graphPasses s k t cost) (v : Valid D s) (hn : 0 < n) (hm : n ≤ m) :
    cost ≤ 8*(8+2*graphPasses)*n^4*m^2 := by
  obtain ⟨moves, pipeline⟩ := run.bound_per_move v hn hm
  have positiveSquare : 0 < n*n := Nat.mul_pos hn hn
  have count : completionBound n m ≤ 8*n^3*m := by
    unfold completionBound
    calc
      _ ≤ (2*n)*(2*m)*(2*(n*n)) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = _ := by ring
  calc
    _ ≤ k*((8+2*graphPasses)*(n*m)) := pipeline
    _ ≤ (8*n^3*m)*((8+2*graphPasses)*(n*m)) :=
      Nat.mul_le_mul_right _ ((moves.length_lt v).le.trans count)
    _ = _ := by ring

end EFX.Completion
