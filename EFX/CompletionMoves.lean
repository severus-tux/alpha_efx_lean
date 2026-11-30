import EFX.CompletionState
import EFX.Deletion
import EFX.Source

/-! Bundle changes for the single threshold graph of the completion section. -/

noncomputable section

namespace EFX.Completion

open Finset

variable {n m : ℕ} {w : Profile n m}

theorem value_mono (D : Data w) {A B : Finset (Fin m)} (h : A ⊆ B) (i : Fin n) :
    value w i A ≤ value w i B :=
  EFX.value_mono D.nonneg i h

theorem value_single_le (D : Data w) {B : Finset (Fin m)} {g : Fin m} (hg : g ∈ B)
    (i : Fin n) : w i g ≤ value w i B := by
  simpa [value] using value_mono D (Finset.singleton_subset_iff.mpr hg) i

theorem value_insert_le (D : Data w) (B : Finset (Fin m)) (i : Fin n) (g : Fin m) :
    value w i (insert g B) ≤ value w i B + w i g := by
  by_cases hg : g ∈ B
  · rw [Finset.insert_eq_of_mem hg]
    linarith [D.nonneg i g]
  · simp [value, hg, add_comm]

theorem value_erase_add {B : Finset (Fin m)} {g : Fin m} (hg : g ∈ B) (i : Fin n) :
    value w i (B.erase g) + w i g = value w i B :=
  Finset.sum_erase_add _ _ hg

variable [p : Parameters]

theorem matched_value_le_utility {D : Data w} {s : State n m} (v : Valid D s) (i : Fin n)
    (h : s.role i ≠ .inA) : w i (D.matching.matched i) ≤ utility w s i :=
  value_single_le D (v.holdsMatched i h).1 i

theorem tracked_floor {D : Data w} {s : State n m} (v : Valid D s) {i : Fin n}
    {e : Fin m} (tracked : s.role i = .tracked e) : p.r < utility w s i :=
  (v.tracked i e tracked).2.1.trans_le (matched_value_le_utility v i (by simp [tracked]))

omit p in
theorem unmatched_le_one {D : Data w} {g : Fin m} (hg : g ∈ D.residual) (i : Fin n) : w i g ≤ 1 :=
  D.matching.unmatched_bound i g (D.unmatched g hg)

/-- The active threshold `d (w i e)` uses the value of the missing good to its watcher. Use `q` for any
other tracked agent, and the maximum of `b` and current utility otherwise. -/
def threshold (D : Data w) (s : State n m) (g : Fin m) (i : Fin n) : ℝ :=
  match s.role i with
  | .tracked e => if e = g then p.receiving (D.price i) (w i e) else p.q
  | _ => max p.b (utility w s i)

def Arc (D : Data w) (s : State n m) (g : Fin m) (i j : Fin n) : Prop :=
  i ≠ j ∧ threshold D s g i < value w i (s.bundle j)

theorem untracked_threshold {D : Data w} {s : State n m} {g : Fin m} {i : Fin n} (h : untracked s i) :
    threshold D s g i = max p.b (utility w s i) := by
  cases hr : s.role i with
  | inA | belowThreshold => simp [threshold, hr]
  | tracked e => exact (h e hr).elim

/-- An agent outside the source component can afford the whole augmented
bundle. An agent tracking another good of value `z` values it at most `q + s z`. -/
theorem source_observer {D : Data w} {s : State n m} (v : Valid D s)
    {g : Fin m} (hg : g ∈ D.residual) (hm : unassigned s g) {i j : Fin n}
    (hne : i ≠ j) (ha : ¬Arc D s g i j) :
    value w i (insert g (s.bundle j)) ≤ p.r * utility w s i ∧
    (∀ e, s.role i = .tracked e → e ≠ g → value w i (insert g (s.bundle j)) ≤ p.q + p.remainingCap (D.price i) (w i e)) := by
  have inc := value_insert_le D (s.bundle j) i g
  have edge : value w i (s.bundle j) ≤ threshold D s g i := by
    simpa [Arc, hne] using ha
  by_cases no : untracked s i
  · rw [untracked_threshold no] at edge
    have addBound := v.addition i no g hg (fun k hk => (hm k hk).elim)
    exact ⟨inc.trans ((add_le_add_right edge _).trans addBound), fun e hr => (no e hr).elim⟩
  · simp only [untracked, not_forall, not_not] at no
    obtain ⟨e, hr⟩ := no
    have high := tracked_floor v hr
    have budget : p.r ^ 2 ≤ p.r * utility w s i := by
      simpa [pow_two] using (mul_le_mul_of_nonneg_left high.le p.r_nonneg)
    by_cases he : e = g
    · subst e
      have bound := p.outside_active (v.trackedRange i g hr)
      simp [threshold, hr] at edge
      refine ⟨?_, by simp [hr]⟩
      exact inc.trans ((add_le_add_right edge (w i g)).trans (bound.trans (mul_le_mul_of_nonneg_left
        (matched_value_le_utility v i (by simp [hr])) p.r_nonneg)))
    · have small := (v.tracked i e hr).2.2.2.2.1 g hg (Ne.symm he)
      simp [threshold, hr, he] at edge
      have bound := inc.trans (add_le_add edge small.le)
      constructor
      · exact bound.trans ((p.replacement (D.price i) (w i e)).trans ((p.K_le_sq (v.trackedRange i e hr)).trans budget))
      · intro f hf _
        have eq : e = f := Role.tracked.inj (hr.symm.trans hf)
        simpa only [← eq] using bound

/-- The replacement contains the starting agent's matched good, the
missing good, and the chosen set of retained goods. -/
def replacement (a g : Fin m) (H : Finset (Fin m)) : Finset (Fin m) :=
  insert a (insert g H)

omit p in
theorem replacement_erase (a g h : Fin m) (H : Finset (Fin m)) (ha : h ≠ a)
    (hg : h ≠ g) : (replacement a g H).erase h = replacement a g (H.erase h) := by
  ext z
  simp only [replacement, Finset.mem_erase, Finset.mem_insert]
  aesop

omit p in
/-- Choose a qualifying set of least cardinality. Once any retained good
is removed, every agent values the remaining bundle at most at their threshold. -/
theorem exists_minimal_replacement (w : Profile n m) (a g : Fin m) (E : Finset (Fin m))
    (C : Finset (Fin n)) (threshold : Fin n → ℝ)
    (ha : a ∉ E) (hg : g ∉ E)
    (available : ∃ k ∈ C, threshold k < value w k (replacement a g E)) :
    ∃ H ⊆ E, (∃ k ∈ C, threshold k < value w k (replacement a g H)) ∧
      ∀ h ∈ H, ∀ t ∈ C, value w t ((replacement a g H).erase h) ≤ threshold t := by
  classical
  let opts := E.powerset.filter fun H => ∃ k ∈ C, threshold k < value w k (replacement a g H)
  have mem_opts (H : Finset (Fin m)) :
      H ∈ opts ↔ H ⊆ E ∧ ∃ k ∈ C, threshold k < value w k (replacement a g H) := by
    simp [opts]
  have nonempty : opts.Nonempty := ⟨E, (mem_opts E).2 ⟨Subset.rfl, available⟩⟩
  obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image opts Finset.card nonempty
  obtain ⟨hsub, hit⟩ := (mem_opts H).1 hH
  refine ⟨H, hsub, hit, ?_⟩
  intro h hh t ht
  have hna : h ≠ a := by rintro rfl; exact ha (hsub hh)
  have hng : h ≠ g := by rintro rfl; exact hg (hsub hh)
  rw [replacement_erase a g h H hna hng]
  by_contra! hv
  have h' : H.erase h ∈ opts := (mem_opts _).2
    ⟨(Finset.erase_subset h H).trans hsub, ⟨t, ht, hv⟩⟩
  exact (not_lt_of_ge (hmin (H.erase h) h')) (Finset.card_erase_lt_of_mem hh)

/-- Every deletion from the replacement is affordable, including deletion
of its matched good or of the good just taken from the pool. -/
theorem replacement_deletion_inside {D : Data w} {s : State n m} (v : Valid D s)
    {start t : Fin n} {g : Fin m} {H : Finset (Fin m)} {C : Finset (Fin n)}
    (eligible : s.role start ≠ .inA)
    (choice : utility w s start < p.b ∨
      (s.role start = .tracked g ∧ (∀ i ∈ C, p.b ≤ utility w s i) ∧ H = ∅))
    (hg : g ∈ D.residual) (hH : H ⊆ D.residual)
    (gold : g ∉ H) (outsideSubset : ∀ h ∈ H, outsideA s h) (ht : t ∈ C)
    (minimal : ∀ h ∈ H, ∀ k ∈ C,
      value w k ((replacement (D.matching.matched start) g H).erase h) ≤ threshold D s g k)
    (h : Fin m) (hh : h ∈ replacement (D.matching.matched start) g H) :
    value w t ((replacement (D.matching.matched start) g H).erase h) ≤
      (match s.role t with
       | .tracked e => if e ≠ g ∧ e ∈ H then max (p.deletionBudget (D.price t) (w t e)) (p.b + 1)
           else p.deletionBudget (D.price t) (w t e)
       | _ => p.r * utility w s t) := by
  classical
  let S := replacement (D.matching.matched start) g H
  have deletion : value w t (S.erase h) ≤ value w t S := value_mono D (Finset.erase_subset _ _) t
  have whole (x : Fin m) (hx : x ∈ H) : value w t S ≤ threshold D s g t + w t x := by
    have hin : x ∈ S := by simp [S, replacement, hx]
    linarith [minimal x hx t ht, value_erase_add (w := w) hin t]
  have pair (empty : H = ∅) :
      value w t (S.erase h) ≤ max (w t (D.matching.matched start)) (w t g) := by
    have apart := D.unmatched g hg start
    have mem : h = D.matching.matched start ∨ h = g := by simpa [replacement, empty] using hh
    rcases mem with eq | eq
    · subst h; simp [S, replacement, empty, apart]
    · subst h; simp [S, replacement, empty, Finset.erase_insert_of_ne apart]
  have ordinary (no : untracked s t) : value w t (S.erase h) ≤ p.r * utility w s t := by
    rcases H.eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · have minBudget : p.r ≤ p.r * utility w s t := by
        simpa using mul_le_mul_of_nonneg_left (v.lower t) p.r_nonneg
      apply (pair empty).trans
      apply max_le
      · rcases choice with low | ⟨tracked, floors, _⟩
        · exact (D.matching.price_bound t start).trans ((matched_value_le_utility v start eligible).trans
            (low.le.trans (p.b_le_r.trans minBudget)))
        · exact (D.matching.price_bound t start).trans ((v.tracked start g tracked).2.2.1.le.trans
            (p.pair_at_b.trans (mul_le_mul_of_nonneg_left (floors t ht) p.r_nonneg)))
      · exact (unmatched_le_one hg t).trans (p.one_le_r.trans minBudget)
    · have bound := whole x hx
      rw [untracked_threshold no] at bound
      exact deletion.trans (bound.trans (v.addition t no x (hH hx) (outsideSubset x hx)))
  cases hr : s.role t with
  | inA | belowThreshold => exact ordinary (by simp [untracked, hr])
  | tracked e =>
      change value w t (S.erase h) ≤ if e ≠ g ∧ e ∈ H then _ else _
      have within (paid : value w t (S.erase h) ≤ p.deletionBudget (D.price t) (w t e)) :
          value w t (S.erase h) ≤ if e ≠ g ∧ e ∈ H then
            max (p.deletionBudget (D.price t) (w t e)) (p.b + 1) else p.deletionBudget (D.price t) (w t e) := by
        split_ifs
        · exact paid.trans (le_max_left _ _)
        · exact paid
      by_cases different : ∃ x ∈ H, x ≠ e
      · obtain ⟨x, hx, hne⟩ := different
        have cheap := (v.tracked t e hr).2.2.2.2.1 x (hH hx) hne
        have upto : threshold D s g t ≤ p.q := by
          by_cases eq : e = g
          · subst e; simpa [threshold, hr] using p.d_le_q (v.trackedRange t g hr)
          · simp [threshold, hr, eq]
        exact within (deletion.trans ((whole x hx).trans
          ((add_le_add upto cheap.le).trans (p.replacement (D.price t) (w t e)))))
      · push_neg at different
        rcases H.eq_empty_or_nonempty with empty | ⟨x, hx⟩
        · have cap : w t (D.matching.matched start) ≤ p.q := by
            rcases choice with low | ⟨tracked, _, _⟩
            · exact (D.matching.price_bound t start).trans ((matched_value_le_utility v start eligible).trans
                (low.le.trans p.b_le_q))
            · exact (D.matching.price_bound t start).trans (v.tracked start g tracked).2.2.1.le
          exact within ((pair empty).trans ((max_le cap ((unmatched_le_one hg t).trans
            (p.one_le_b.trans p.b_le_q))).trans (p.q_le_K (D.price t) (w t e))))
        · have ex : e ∈ H := different x hx ▸ hx
          have only : e ≠ g ∧ e ∈ H := ⟨fun eq => gold (eq ▸ ex), ex⟩
          rw [if_pos only]
          have smallH : H ⊆ {e} := fun y hy => by simpa using different y hy
          have hc : (insert g H).card ≤ 2 := by
            rw [Finset.card_insert_of_notMem gold]
            have hb := Finset.card_le_card smallH
            simp only [Finset.card_singleton] at hb
            omega
          rcases choice with low | ⟨_, _, empty⟩
          · have price := (matched_value_le_utility v start eligible).trans_lt low
            have hs : insert g H ⊆ D.residual := Finset.insert_subset hg hH
            exact (cheap_deletions D.matching start price (insert g H) hc
              (fun z hz => D.unmatched z (hs hz)) t h hh).1.trans (le_max_right _ _)
          · simp [empty] at ex

/-- An agent stops tracking their good on reaching `q` or when the transfer
puts that good in a bundle of A. An untracked agent joins A on reaching `b`. -/
def nextRole (w : Profile n m) (s : State n m)
    (B : Fin n → Finset (Fin m)) (placedGood : Option (Fin m)) (i : Fin n) : Role (Fin m) :=
  match s.role i with
  | .inA => .inA
  | .belowThreshold => if p.b ≤ value w i (B i) then .inA else .belowThreshold
  | .tracked e => if p.q ≤ value w i (B i) ∨ placedGood = some e then .inA else .tracked e

def nextState (w : Profile n m) (s : State n m)
    (B : Fin n → Finset (Fin m)) (placedGood : Option (Fin m)) : State n m :=
  ⟨B, nextRole w s B placedGood⟩

theorem next_tracked_iff {s : State n m} {i : Fin n} {e : Fin m}
    {B : Fin n → Finset (Fin m)} {placedGood : Option (Fin m)} :
    nextRole w s B placedGood i = .tracked e ↔
      s.role i = .tracked e ∧ value w i (B i) < p.q ∧ placedGood ≠ some e := by
  cases hi : s.role i with
  | inA => simp [nextRole, hi]
  | belowThreshold => by_cases h : p.b ≤ value w i (B i) <;> simp [nextRole, hi, h]
  | tracked f =>
    by_cases h : f = e
    · subst f
      by_cases hf : p.q ≤ value w i (B i) <;> by_cases hs : placedGood = some e <;>
        simp [nextRole, hi, hf, hs, lt_iff_not_ge]
    · by_cases ht : p.q ≤ value w i (B i) ∨ placedGood = some f <;> simp [nextRole, hi, ht, h]

/-- The row conditions for an admissible state persist after a physical
change when the pool goods outside the bundles of A form a subset of the old
such goods, even if some goods have returned to the pool. -/
theorem update_valid {D : Data w} {s : State n m} (v : Valid D s)
    (B : Fin n → Finset (Fin m)) (placedGood : Option (Fin m))
    (unique : ∀ i j g, g ∈ B i → g ∈ B j → i = j)
    (covers : ∀ g, g ∉ D.residual → ∃ i, g ∈ B i)
    (lower : ∀ i, 1 ≤ value w i (B i))
    (paid : ∀ t j h, h ∈ B j → value w t ((B j).erase h) ≤ p.r * value w t (B t))
    (holdsMatched : ∀ i, nextRole w s B placedGood i ≠ .inA →
      D.matching.matched i ∈ B i ∧ ∀ h ∈ B i, h ≠ D.matching.matched i → h ∈ D.residual)
    (gain : ∀ i, untracked s i → utility w s i ≤ value w i (B i))
    (trackedFloors : ∀ i e, s.role i = .tracked e → p.receiving (D.price i) (w i e) ≤ value w i (B i))
    (outsideSubset : ∀ h, outsideA (nextState w s B placedGood) h → outsideA s h)
    (fixed : ∀ e, placedGood = some e → ¬outsideA (nextState w s B placedGood) e)
    (refined : ∀ i e, nextRole w s B placedGood i = .tracked e →
      ∀ j, e ∉ B j → ∀ h ∈ B j, value w i ((B j).erase h) ≤ p.deletionBudget (D.price i) (w i e)) :
    Valid D (nextState w s B placedGood) := by
  refine ⟨unique, covers, lower, paid, holdsMatched, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hr
    change nextRole w s B placedGood i = .inA at hr
    change p.b ≤ value w i (B i)
    cases hi : s.role i with
    | inA => exact (v.inA i hi).trans (gain i (by simp [untracked, hi]))
    | belowThreshold => by_contra hn; simp [nextRole, hi, hn] at hr
    | tracked e => exact (p.b_le_d (v.trackedRange i e hi)).trans (trackedFloors i e hi)
  · intro i hr
    change nextRole w s B placedGood i = .belowThreshold at hr
    cases hi : s.role i with
    | inA => simp [nextRole, hi] at hr
    | belowThreshold =>
      by_cases hp : p.b ≤ value w i (B i)
      · simp [nextRole, hi, hp] at hr
      · exact lt_of_not_ge hp
    | tracked e => simp only [nextRole, hi] at hr; split at hr <;> contradiction
  · intro i no h hres hm
    change CanAdd (value w i (B i)) (w i h)
    by_cases old : untracked s i
    · exact canAdd_mono (gain i old) (v.addition i old h hres (outsideSubset h hm))
    · simp only [untracked, not_forall, not_not] at old
      obtain ⟨e, he⟩ := old
      have hfloor := trackedFloors i e he
      by_cases atQ : p.q ≤ value w i (B i)
      · have hu := unmatched_le_one hres i
        exact canAdd_at_q atQ hu
      · have hp : placedGood = some e := by
          by_contra hn
          exact no e (next_tracked_iff.mpr ⟨he, lt_of_not_ge atQ, hn⟩)
        have hne : h ≠ e := by rintro rfl; exact fixed _ hp hm
        have hu := (v.tracked i e he).2.2.2.2.1 h hres hne
        exact canAdd_at_d (v.trackedRange i e he) hfloor hu.le
  · intro i e hr
    obtain ⟨he, hu, _⟩ := next_tracked_iff.mp hr
    obtain ⟨hres, hlow, hhigh, _, hcheap, _⟩ := v.tracked i e he
    exact ⟨hres, hlow, hhigh, hu, hcheap, refined i e hr⟩
  · exact fun i e hr => v.named i e (next_tracked_iff.mp hr).1
  · exact fun i e hr => v.trackedRange i e (next_tracked_iff.mp hr).1

/-- Give the replacement bundle to the path endpoint and give each other
agent the old bundle specified by the ownership permutation. -/
def installed (s : State n m) (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (P : Finset (Fin m)) (t : Fin n) : Finset (Fin m) :=
  if t = k then P else s.bundle (σ t)

theorem installed_unique {D : Data w} {s : State n m} (v : Valid D s)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) {g : Fin m} (missing : unassigned s g)
    {P : Finset (Fin m)} (sub : P ⊆ insert g (s.bundle (σ k))) :
    ∀ i j h, h ∈ installed s σ k P i → h ∈ installed s σ k P j → i = j := by
  intro i j h hi hj
  have separated (t : Fin n) (ht : t ≠ k) (hp : h ∈ P) (hb : h ∈ s.bundle (σ t)) :
      False := by
    rcases Finset.mem_insert.mp (sub hp) with rfl | ho
    · exact missing (σ t) hb
    · exact ht (σ.injective (v.unique _ _ _ hb ho))
  by_cases hik : i = k <;> by_cases hjk : j = k
  · exact hik.trans hjk.symm
  · exact (separated j hjk (by simpa [installed, hik] using hi)
      (by simpa [installed, hjk] using hj)).elim
  · exact (separated i hik (by simpa [installed, hjk] using hj)
      (by simpa [installed, hik] using hi)).elim
  · exact σ.injective (v.unique _ _ h (by simpa [installed, hik] using hi)
      (by simpa [installed, hjk] using hj))

theorem installed_coversFixedGoods {D : Data w} {s : State n m} (v : Valid D s)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (P : Finset (Fin m))
    (keep : ∀ g ∈ s.bundle (σ k), g ∉ D.residual → g ∈ P) :
    ∀ g, g ∉ D.residual → ∃ i, g ∈ installed s σ k P i := by
  intro g hgres
  obtain ⟨i, hi⟩ := v.coversFixedGoods g hgres
  by_cases he : σ.symm i = k
  · have he' : i = σ k := by rw [← he, σ.apply_symm_apply]
    refine ⟨k, ?_⟩
    simpa [installed] using keep g (by simpa [← he'] using hi) hgres
  · exact ⟨σ.symm i, by simpa [installed, he] using hi⟩

theorem nextRole_inA {s : State n m} {i : Fin n} (hi : s.role i = .inA)
    (B : Fin n → Finset (Fin m)) (placedGood : Option (Fin m)) :
    nextRole w s B placedGood i = .inA := by simp [nextRole, hi]

/-- Every good previously held by an agent in A remains in a bundle of A
after the reassignment. -/
theorem installed_outsideA {s : State n m} (σ : Equiv.Perm (Fin n))
    (k : Fin n) (P : Finset (Fin m)) (placedGood : Option (Fin m))
    (keep : s.role (σ k) = .inA → s.bundle (σ k) ⊆ P)
    (moved : ∀ t, σ t ≠ t → nextRole w s (installed s σ k P) placedGood t = .inA) :
    ∀ h, outsideA (nextState w s (installed s σ k P) placedGood) h → outsideA s h := by
  intro h hm i hi ho
  let t := σ.symm i
  have ht : σ t = i := σ.apply_symm_apply i
  have hnew : h ∈ installed s σ k P t := by
    by_cases htk : t = k
    · have hs : σ k = i := htk ▸ ht
      have hP := keep (by simpa [hs] using ho) (by simpa [hs] using hi)
      simpa [installed, htk] using hP
    · simpa [installed, htk, ht] using hi
  apply hm t hnew
  by_cases he : σ t = t
  · exact nextRole_inA ((ht.symm.trans he) ▸ ho) _ _
  · exact moved t he

/-- Agents remaining outside A still hold their own matched goods and
only goods of R alongside them. -/
theorem installed_holdsMatched {D : Data w} {s : State n m} (v : Valid D s)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) (P : Finset (Fin m)) (placedGood : Option (Fin m))
    (moved : ∀ t, σ t ≠ t → nextRole w s (installed s σ k P) placedGood t = .inA)
    (recipient : nextRole w s (installed s σ k P) placedGood k ≠ .inA →
      D.matching.matched k ∈ P ∧ ∀ h ∈ P, h ≠ D.matching.matched k → h ∈ D.residual) :
    ∀ i, nextRole w s (installed s σ k P) placedGood i ≠ .inA →
      D.matching.matched i ∈ installed s σ k P i ∧
        ∀ h ∈ installed s σ k P i, h ≠ D.matching.matched i → h ∈ D.residual := by
  intro i hs
  by_cases hik : i = k
  · subst i
    simpa [installed] using recipient hs
  · have hfix : σ i = i := by
      by_contra hm
      exact hs (moved i hm)
    have hold : s.role i ≠ .inA := fun ho => hs (nextRole_inA ho _ _)
    simpa [installed, hik, hfix] using v.holdsMatched i hold



theorem threshold_gains {D : Data w} {s : State n m} (v : Valid D s)
    {g : Fin m} {i : Fin n} (inactive : s.role i ≠ .tracked g) :
    utility w s i ≤ threshold D s g i := by
  cases hr : s.role i with
  | inA | belowThreshold => simp [threshold, hr]
  | tracked e =>
    have he : e ≠ g := fun h => inactive (h ▸ hr)
    simpa [threshold, hr, he] using (v.tracked i e hr).2.2.2.1.le

theorem receiving_threshold_enters_A {D : Data w} {s : State n m} {B : Fin n → Finset (Fin m)} {g : Fin m}
    {placedGood : Option (Fin m)} {i : Fin n} (funded : threshold D s g i ≤ value w i (B i))
    (active : s.role i = .tracked g → placedGood = some g) : nextRole w s B placedGood i = .inA := by
  cases hr : s.role i with
  | inA => simp [nextRole, hr]
  | belowThreshold =>
    have hf : max p.b (utility w s i) ≤ value w i (B i) := by simpa [threshold, hr] using funded
    simp [nextRole, hr, (le_max_left _ _).trans hf]
  | tracked e =>
    by_cases he : e = g
    · subst e; simp [nextRole, hr, active hr]
    · have hf : p.q ≤ value w i (B i) := by simpa [threshold, hr, he] using funded
      simp [nextRole, hr, hf]

/-- When the source contains no agent tracking the missing good, every
agent on a directed cycle strictly gains. Each tracked participant reaches `q`. -/
theorem rotation_valid {D : Data w} {s : State n m} (v : Valid D s) (g : Fin m)
    (σ : Equiv.Perm (Fin n))
    (moves : ∀ i, σ i ≠ i → s.role i ≠ .tracked g ∧ Arc D s g i (σ i)) :
    Valid D (nextState w s (fun t => s.bundle (σ t)) none) := by
  let B := fun t => s.bundle (σ t)
  have gain (i : Fin n) : utility w s i ≤ value w i (B i) := by
    by_cases he : σ i = i
    · simp [B, he, utility]
    · obtain ⟨inactive, _, advance⟩ := moves i he
      exact (threshold_gains v inactive).trans advance.le
  have moved (i : Fin n) (he : σ i ≠ i) : nextRole w s B none i = .inA :=
    receiving_threshold_enters_A (moves i he).2.2.le (fun ha => ((moves i he).1 ha).elim)
  apply update_valid v B none
  · intro i j h hi hj; exact σ.injective (v.unique _ _ h hi hj)
  · intro h hh
    obtain ⟨j, hj⟩ := v.coversFixedGoods h hh
    exact ⟨σ.symm j, by simpa [B] using hj⟩
  · exact fun i => (v.lower i).trans (gain i)
  · exact fun t j h hh => (v.paid t (σ j) h hh).trans
      (mul_le_mul_of_nonneg_left (gain t) p.r_nonneg)
  · intro i hs
    have he : σ i = i := by by_contra hn; exact hs (moved i hn)
    have ho : s.role i ≠ .inA := fun h => hs (nextRole_inA h _ _)
    simpa [B, he] using v.holdsMatched i ho
  · exact fun i _ => gain i
  · intro i e hi
    have high := tracked_floor v hi
    exact ((p.d_le_r (v.trackedRange i e hi)).trans high.le).trans (gain i)
  · intro h hm i hi ho
    have hold : h ∈ B (σ.symm i) := by simpa [B] using hi
    apply hm (σ.symm i) hold
    by_cases he : σ (σ.symm i) = σ.symm i
    · have hit : i = σ.symm i := by simpa using he
      exact nextRole_inA (hit ▸ ho) _ _
    · exact moved _ he
  · simp
  · intro i e he j hj h hh
    exact (v.tracked i e (next_tracked_iff.mp he).1).2.2.2.2.2 (σ j) hj h hh

/-- In a singleton source, append the missing good to the recipient's bundle. -/
theorem attachment_valid {D : Data w} {s : State n m} (v : Valid D s)
    {g : Fin m} (hg : g ∈ D.residual) (hm : unassigned s g) (k : Fin n)
    (source : ∀ i, i ≠ k → ¬Arc D s g i k) :
    Valid D (nextState w s (installed s (Equiv.refl _) k (insert g (s.bundle k))) none) := by
  let P := insert g (s.bundle k)
  let B := installed s (Equiv.refl _) k P
  have expand (i : Fin n) : s.bundle i ⊆ B i := by
    by_cases h : i = k <;> simp [B, installed, P, h]
  have gain (i : Fin n) : utility w s i ≤ value w i (B i) := value_mono D (expand i) i
  apply update_valid v B none
  · exact installed_unique v (Equiv.refl _) k hm Subset.rfl
  · exact fun h hres => (v.coversFixedGoods h hres).imp (fun i hi => expand i hi)
  · exact fun i => (v.lower i).trans (gain i)
  · intro i j h hh
    by_cases hj : j = k
    · subst j
      have deletion := value_mono D (Finset.erase_subset h (B k)) i
      by_cases hi : i = k
      · subst i
        apply deletion.trans
        have hp := EFX.value_nonneg D.nonneg k (B k)
        exact le_mul_of_one_le_left hp p.one_le_r
      · have ho := (source_observer v hg hm hi (source i hi)).1
        have hb : value w i (B k) ≤ p.r * utility w s i := by simpa [B, installed, P] using ho
        exact deletion.trans (hb.trans (mul_le_mul_of_nonneg_left (gain i) p.r_nonneg))
    · have he : B j = s.bundle j := by simp [B, installed, hj]
      rw [he] at hh ⊢
      exact (v.paid i j h hh).trans (mul_le_mul_of_nonneg_left (gain i) p.r_nonneg)
  · apply installed_holdsMatched v (Equiv.refl _) k P none (by simp)
    intro hn
    have hold : s.role k ≠ .inA := fun ho => hn (nextRole_inA ho _ _)
    obtain ⟨ha, hb⟩ := v.holdsMatched k hold
    refine ⟨Finset.mem_insert_of_mem ha, ?_⟩
    intro h hh hne
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact hg
    · exact hb h hh hne
  · exact fun i _ => gain i
  · intro i e hi
    have high := tracked_floor v hi
    exact ((p.d_le_r (v.trackedRange i e hi)).trans high.le).trans (gain i)
  · exact installed_outsideA (Equiv.refl _) k P none (fun _ => Finset.subset_insert _ _) (by simp)
  · simp
  · intro i e hr j he h hh
    obtain ⟨hi, hu, _⟩ := next_tracked_iff.mp hr
    by_cases hj : j = k
    · subst j
      have hDeletion := value_mono D (Finset.erase_subset h (B k)) i
      by_cases hik : i = k
      · subst i; exact hDeletion.trans (hu.le.trans (p.q_le_K (D.price k) (w k e)))
      · have hne : e ≠ g := by
          rintro rfl; apply he; simp [B, installed, P]
        have ho := (source_observer v hg hm hik (source i hik)).2 e hi hne
        have hp : value w i (B k) ≤ p.q + p.remainingCap (D.price i) (w i e) := by simpa [B, installed, P] using ho
        exact hDeletion.trans (hp.trans (p.replacement (D.price i) (w i e)))
    · have heq : B j = s.bundle j := by simp [B, installed, hj]
      rw [heq] at he hh ⊢
      exact (v.tracked i e hi).2.2.2.2.2 j he h hh

end EFX.Completion
