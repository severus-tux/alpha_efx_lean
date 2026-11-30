import EFX.CompletionTransfer

/-! Legal completion moves and their discrete potential. The third coordinate is
the number of ordered pairs for which the observer strictly prefers the other
bundle. A rotation reduces this count even when valuations are tied. -/

namespace EFX.Completion

open Finset

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

/-- The three completion moves, with their graph and replacement witnesses.
A rotation may permute several disjoint improving cycles at once. -/
inductive Move (D : Data w) (s : State n m) : State n m → Type
  | attach {g : Fin m} (pool : g ∈ D.residual) (missing : unassigned s g) (k : Fin n)
      (source : ∀ i, i ≠ k → ¬Arc D s g i k) :
      Move D s (nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none)
  | rotate {g : Fin m} (missing : unassigned s g)
      {C : Finset (Fin n)} (source : Source (Arc D s g) C)
      (inactive : ∀ i ∈ C, s.role i ≠ .tracked g)
      (σ : Equiv.Perm (Fin n)) (changed : ∃ t, σ t ≠ t)
      (edges : ∀ i, σ i ≠ i → i ∈ C ∧ Arc D s g i (σ i)) :
      Move D s (nextState w s (fun t => s.bundle (σ t)) none)
  | transfer {g : Fin m} (pool : g ∈ D.residual) (missing : unassigned s g)
      {C : Finset (Fin n)} (source : Source (Arc D s g) C)
      (active : ∃ i ∈ C, s.role i = .tracked g)
      {start k : Fin n} (first : start ∈ C) (last : k ∈ C) (eligible : s.role start ≠ .inA)
      {H : Finset (Fin m)} (retained : H ⊆ (s.bundle start).erase (D.matching.matched start))
      (choice : utility w s start < p.b ∨
        (s.role start = .tracked g ∧ (∀ i ∈ C, p.b ≤ utility w s i) ∧ H = ∅))
      (accepts : threshold D s g k < value w k (replacement (D.matching.matched start) g H))
      (minimal : ∀ h ∈ H, ∀ i ∈ C,
        value w i ((replacement (D.matching.matched start) g H).erase h) ≤ threshold D s g i)
      (σ : Equiv.Perm (Fin n)) (ends : σ k = start)
      (route : ∀ i, i ≠ k → σ i = i ∨ (i ∈ C ∧ Arc D s g i (σ i))) :
      Move D s (nextState w s (installed s σ k (replacement (D.matching.matched start) g H))
        (some g))

theorem Move.valid {D : Data w} {s t : State n m} (move : Move D s t)
    (v : Valid D s) : Valid D t := by
  cases move with
  | attach pool missing k source => exact attachment_valid v pool missing k source
  | rotate _ _ inactive σ _ edges =>
    exact rotation_valid v _ σ (fun i h => ⟨inactive i (edges i h).1, (edges i h).2⟩)
  | transfer pool missing src _ first last eligible retained choice accepts minimal σ ends route =>
    exact transfer_valid v pool missing src first last eligible retained choice accepts minimal σ ends route

/-- Indices of bundles the observer values strictly above x, counted with multiplicity. -/
noncomputable def preferred (w : Profile n m) (s : State n m) (i : Fin n) (x : ℝ) :
    Finset (Fin n) := univ.filter fun j => x < value w i (s.bundle j)

noncomputable def rankDeficit (w : Profile n m) (s : State n m) : ℕ :=
  ∑ i, (preferred w s i (utility w s i)).card

omit p in
private theorem rankDeficit_le (s : State n m) : rankDeficit w s ≤ n*n := by
  unfold rankDeficit
  calc
    _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ => by
      simpa using (preferred w s i (utility w s i)).card_le_univ
    _ = _ := by simp

private theorem preferred_rotation (s : State n m) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (x : ℝ) :
    (preferred w (nextState w s (fun j => s.bundle (σ j)) none) i x).card =
       (preferred w s i x).card := by
  classical
  let rotated := nextState w s (fun j => s.bundle (σ j)) none
  have eq : (preferred w rotated i x).map σ.toEmbedding = preferred w s i x := by
    ext j
    simp [preferred, rotated, nextState, Finset.mem_map_equiv]
  simpa using congrArg Finset.card eq

private theorem rotation_decreases_rank {D : Data w} {s : State n m}
    (v : Valid D s) {g : Fin m} (σ : Equiv.Perm (Fin n)) (changed : ∃ t, σ t ≠ t)
    (edges : ∀ i, σ i ≠ i → s.role i ≠ .tracked g ∧ Arc D s g i (σ i)) :
    rankDeficit w (nextState w s (fun i => s.bundle (σ i)) none) < rankDeficit w s := by
  let t := nextState w s (fun i => s.bundle (σ i)) none
  have improves (i : Fin n) (moved : σ i ≠ i) : utility w s i < utility w t i :=
    (threshold_gains v (edges i moved).1).trans_lt (edges i moved).2.2
  have subset (i : Fin n) :
      preferred w s i (utility w t i) ⊆ preferred w s i (utility w s i) := by
    by_cases moved : σ i = i
    · simp [t, utility, nextState, moved]
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (improves i moved).trans (mem_filter.mp hj).2⟩
  unfold rankDeficit
  simp only [preferred_rotation]
  apply Finset.sum_lt_sum
  · exact fun i _ => card_le_card (subset i)
  · obtain ⟨i, moved⟩ := changed
    refine ⟨i, mem_univ _, card_lt_card ((ssubset_iff_of_subset (subset i)).2 ?_)⟩
    refine ⟨σ i, mem_filter.mpr ⟨mem_univ _, improves i moved⟩, ?_⟩
    simp [preferred, utility, t, nextState]

/-- The mixed-radix potential counts unprotected agents, unassigned goods,
and strict bundle preferences in that order. -/
noncomputable def remaining (w : Profile n m) (s : State n m) : ℕ :=
  ((n - (agentsInA s).card) * (m+1) + (m - (assignedGoods s).card)) * (n*n+1) +
    rankDeficit w s

def completionBound (n m : ℕ) : ℕ := (n+1)*(m+1)*(n*n+1)

omit p in
private theorem digit_lt {x y a b width : ℕ} (h : x < y) (cap : a < width) :
    x*width+a < y*width+b := calc
  _ < x*width+width := Nat.add_lt_add_left cap _
  _ = (x+1)*width := by ring
  _ ≤ y*width := Nat.mul_le_mul_right width h
  _ ≤ _ := Nat.le_add_right _ _

omit p in
theorem remaining_lt_bound (s : State n m) : remaining w s < completionBound n m := by
  unfold remaining completionBound
  have blocks : (n - (agentsInA s).card) * (m+1) + (m - (assignedGoods s).card) <
      (n+1)*(m+1) := by
    simpa only [Nat.add_zero] using digit_lt (b := 0) (Nat.lt_succ_of_le (Nat.sub_le n _))
      (Nat.lt_succ_of_le (Nat.sub_le m _))
  simpa only [Nat.add_zero] using digit_lt (b := 0) blocks (Nat.lt_succ_of_le (rankDeficit_le s))

private theorem agents_persist (s : State n m) (B : Fin n → Finset (Fin m))
    (placed : Option (Fin m)) : agentsInA s ⊆ agentsInA (nextState w s B placed) := by
  intro i hi
  exact (mem_agentsInA _ _).2 (nextRole_inA ((mem_agentsInA _ _).1 hi) _ _)

private theorem attachment_gains_good {s : State n m} {g : Fin m} (missing : unassigned s g)
    (k : Fin n) :
    (assignedGoods s).card <
      (assignedGoods (nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none)).card := by
  let t := nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none
  have all : assignedGoods s ⊆ assignedGoods t := by
    intro h hh
    obtain ⟨j, hj⟩ := (mem_assignedGoods _ _).1 hh
    refine (mem_assignedGoods _ _).2 ⟨j, ?_⟩
    by_cases hjk : j = k <;> simp_all [t, nextState, installed]
  apply card_lt_card ((ssubset_iff_of_subset all).2 ?_)
  exact ⟨g, (mem_assignedGoods _ _).2 ⟨k, by simp [t, nextState, installed]⟩,
    fun hg => (mem_assignedGoods _ _).1 hg |>.elim (fun i hi => missing i hi)⟩

private theorem agents_gain {s : State n m} {g : Fin m} (B : Fin n → Finset (Fin m))
    {i : Fin n} (tracked : s.role i = .tracked g) :
    (agentsInA s).card < (agentsInA (nextState w s B (some g))).card := by
  apply card_lt_card ((ssubset_iff_of_subset (agents_persist s B _)).2 ?_)
  exact ⟨i, (mem_agentsInA _ _).2 (by simp [nextState, nextRole, tracked]), by simp [tracked]⟩

private theorem rotation_goods (s : State n m) (σ : Equiv.Perm (Fin n)) :
    assignedGoods (nextState w s (fun j => s.bundle (σ j)) none) = assignedGoods s := by
  ext g
  simp only [mem_assignedGoods, nextState]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by simpa using hi⟩

/-- Each concrete move lowers the same polynomially bounded natural number.
This includes every admissible choice of replacement, route and improving cycle. -/
theorem Move.decreases {D : Data w} {s t : State n m} (move : Move D s t)
    (v : Valid D s) : remaining w t < remaining w s := by
  let block (s : State n m) := (n - (agentsInA s).card) * (m+1) + (m - (assignedGoods s).card)
  have rankSmall (s : State n m) : rankDeficit w s < n*n+1 := Nat.lt_succ_of_le (rankDeficit_le _)
  have rowCap (s : State n m) : (agentsInA s).card ≤ n := by simpa using (agentsInA s).card_le_univ
  have goodsCap (s : State n m) : (assignedGoods s).card ≤ m := by simpa using (assignedGoods s).card_le_univ
  have rows {a b : State n m} (grow : (agentsInA a).card < (agentsInA b).card) :
      block b < block a := by
    dsimp only [block]
    apply digit_lt _ (Nat.lt_succ_of_le (Nat.sub_le m _))
    have := rowCap b
    omega
  have byBlock {a b : State n m} (less : block b < block a) : remaining w b < remaining w a :=
    digit_lt less (rankSmall _)
  cases move with
  | @attach g pool missing k source =>
    let newState := nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none
    apply byBlock
    have weak := card_le_card (agents_persist (w := w) s (installed s (Equiv.refl _) k
      (insert g (s.bundle k))) none)
    have strict := attachment_gains_good (w := w) missing k
    by_cases grow : (agentsInA s).card < (agentsInA newState).card
    · exact rows grow
    · have eq := le_antisymm weak (Nat.le_of_not_gt grow)
      dsimp [block]
      rw [← eq]
      apply Nat.add_lt_add_left
      have := goodsCap (nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none)
      omega
  | rotate _ _ inactive σ changed edges =>
    let newState := nextState w s (fun j => s.bundle (σ j)) none
    have weak := card_le_card (agents_persist (w := w) s (fun j => s.bundle (σ j)) none)
    by_cases grow : (agentsInA s).card < (agentsInA newState).card
    · exact byBlock (rows grow)
    · have eq := le_antisymm weak (Nat.le_of_not_gt grow)
      unfold remaining
      rw [← eq, rotation_goods]
      exact Nat.add_lt_add_left (rotation_decreases_rank v σ changed
        (fun i h => ⟨inactive i (edges i h).1, (edges i h).2⟩)) _
  | transfer _ _ _ active _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨i, _, tracked⟩ := active
    exact byBlock (rows (agents_gain _ tracked))

/-- A finite sequence of completion moves and its exact length. -/
inductive Run (D : Data w) : State n m → ℕ → State n m → Prop
  | stop (s : State n m) : Run D s 0 s
  | step {s t u : State n m} {k : ℕ} : Move D s t → Run D t k u → Run D s (k+1) u

theorem Run.account {D : Data w} {s t : State n m} {k : ℕ} (run : Run D s k t)
    (v : Valid D s) : k + remaining w t ≤ remaining w s := by
  induction run with
  | stop => simp
  | step move _ ih =>
    have := ih (move.valid v)
    have := move.decreases v
    omega

/-- Every run, including every prefix of a nonterminal one, has polynomial length. -/
theorem Run.length_lt {D : Data w} {s t : State n m} {k : ℕ} (run : Run D s k t)
    (v : Valid D s) : k < completionBound n m :=
  (Nat.le_add_right k _).trans_lt ((run.account v).trans_lt (remaining_lt_bound s))

end EFX.Completion
