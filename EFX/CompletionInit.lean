import EFX.CompletionState

/-! The set R of goods initially unassigned and the designated exceptional
goods remain fixed throughout the completion section. -/

namespace EFX.Completion

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

private structure InitialRole {M : Matching w} (s : InitialAllocation M) (i : Fin n)
    (kind : Role (Fin m)) : Prop where
  holdsMatched : kind ≠ .inA → s.B i = {M.matched i}
  inA : kind = .inA → p.b ≤ value w i (s.B i)
  belowThreshold : kind = .belowThreshold → value w i (s.B i) < p.b
  untracked : (∀ e, kind ≠ .tracked e) →
    ∀ h, (∀ j, h ∉ s.B j) → CanAdd (value w i (s.B i)) (w i h)
  tracked : ∀ e, kind = .tracked e →
    (∀ j, e ∉ s.B j) ∧ p.r < w i (M.matched i) ∧ w i (M.matched i) < p.q ∧
    value w i (s.B i) < p.q ∧ (p.r - 1) * value w i (s.B i) < w i e ∧
    ∀ h, (∀ j, h ∉ s.B j) → h ≠ e → w i h < p.s (w i e)

private theorem choose_initial_role {M : Matching w} (s : InitialAllocation M) (i : Fin n) :
    ∃ kind, InitialRole s i kind := by
  classical
  rcases s.remaining i with addBound | ⟨single, low, high, e, he, violation, cheap⟩
  · by_cases enough : p.b ≤ value w i (s.B i)
    · exact ⟨.inA, fun hn => (hn rfl).elim, fun _ => enough,
        fun no => by contradiction, fun _ => addBound, fun _ no => by contradiction⟩
    · have belowThreshold := lt_of_not_ge enough
      exact ⟨.belowThreshold, fun _ => s.small i belowThreshold, fun no => by contradiction,
        fun _ => belowThreshold, fun _ => addBound, fun _ no => by contradiction⟩
  · refine ⟨.tracked e, fun _ => single, fun no => by contradiction,
      fun no => by contradiction, fun hc => (hc e rfl).elim, ?_⟩
    intro f h
    obtain rfl : e = f := Role.tracked.inj h
    exact ⟨he, low, high, by simpa [single] using high, violation, cheap⟩

private theorem InitialRole.tracked_range {M : Matching w} {s : InitialAllocation M} {i : Fin n}
    {kind : Role (Fin m)} (legal : InitialRole s i kind) (e : Fin m) (he : kind = .tracked e) :
    p.Watches (w i (M.matched i)) (w i e) := by
  obtain ⟨pool, high, belowQ, _, violation, _⟩ := legal.tracked e he
  have single := legal.holdsMatched (by simp [he])
  rw [single, value_singleton] at violation
  refine ⟨high, belowQ, violation.le, M.unmatched_bound i e ?_⟩
  intro j matched
  obtain ⟨k, hk⟩ := s.assigned j
  exact pool k (matched ▸ hk)

/-- The designated good is precisely the initially unassigned good that
violates the addition bound. The value of this good determines the cutoff
for all other pool goods in its observer's row. -/
private theorem InitialRole.tracks_iff {M : Matching w} {s : InitialAllocation M} {i : Fin n}
    {kind : Role (Fin m)} (legal : InitialRole s i kind) (g : Fin m) :
    kind = .tracked g ↔ (∀ j, g ∉ s.B j) ∧ ¬ CanAdd (value w i (s.B i)) (w i g) := by
  constructor
  · intro tracked
    obtain ⟨pool, _, _, _, violation, _⟩ := legal.tracked g tracked
    exact ⟨pool, fun allowed => (not_lt_of_ge ((canAdd_iff _ _).mp allowed).2) violation⟩
  · rintro ⟨pool, fails⟩
    cases hk : kind with
    | inA | belowThreshold =>
      exact (fails (legal.untracked (by simp [hk]) g pool)).elim
    | tracked e =>
      by_cases he : e = g
      · rw [he]
      · obtain ⟨_, _, _, _, _, others⟩ := legal.tracked e hk
        have cheap := others g pool (Ne.symm he)
        have single := legal.holdsMatched (by simp [hk])
        have high := (legal.tracked e hk).2.1
        rw [single, value_singleton] at fails
        exact (fails (canAdd_of_large (p.b_le_r.trans high.le)
          (cheap.le.trans ((p.initial_s_le_cr ((mul_le_mul_of_nonneg_left high.le p.c_nonneg).trans (legal.tracked_range e hk).2.2.1)).trans
            (mul_le_mul_of_nonneg_left high.le p.c_nonneg))))).elim

/-- The initial bundles form an admissible state. Its fixed data remember
the matching, the complement of these bundles, and the exceptional good named
by each initially tracked agent. The names identify all and only initial pool
goods that fail the addition bound. -/
theorem valid_initial (hw : ∀ i g, 0 ≤ w i g) (M : Matching w) (s : RepairedAllocation M) :
    ∃ (D : Data w) (seed : State n m),
      D.matching = M ∧ seed.bundle = s.B ∧
      (∀ g, g ∈ D.residual ↔ ∀ i, g ∉ s.B i) ∧
      (∀ i, D.initialException i = (match seed.role i with | .tracked e => some e | _ => none)) ∧
      (∀ i e, D.initialException i = some e ↔
        (∀ j, e ∉ s.B j) ∧ ¬ CanAdd (value w i (s.B i)) (w i e)) ∧
      (∀ i e, D.initialException i = some e → (p.r - 1) * value w i (s.B i) < w i e) ∧
      Valid D seed := by
  classical
  let R := Finset.univ.filter (fun h => ∀ i, h ∉ s.B i)
  have memR (g : Fin m) : g ∈ R ↔ ∀ i, g ∉ s.B i := by simp [R]
  choose kind legal using choose_initial_role s.toInitialAllocation
  let exception (i : Fin n) : Option (Fin m) :=
    match kind i with | .tracked e => some e | _ => none
  let D : Data w := { matching := M, residual := R, initialException := exception, nonneg := hw
                      unmatched := by
                        intro g hg i he
                        obtain ⟨j, hj⟩ := s.assigned i
                        exact (memR g).mp hg j (he ▸ hj) }
  let seed : State n m := ⟨s.B, kind⟩
  have named (i : Fin n) (e : Fin m) : D.initialException i = some e ↔ kind i = .tracked e := by
    cases hk : kind i <;> simp [D, exception, hk]
  refine ⟨D, seed, rfl, rfl, memR, fun _ => rfl, fun i e => (named i e).trans ((legal i).tracks_iff e),
    ?_, s.disjoint, ?_, s.lower, s.deletion, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    exact ((legal i).tracked e ((named i e).mp he)).2.2.2.2.1
  · intro g hn
    by_contra! h
    exact hn ((memR g).mpr h)
  · intro i hi
    obtain hs := (legal i).holdsMatched hi
    change M.matched i ∈ s.B i ∧ ∀ h ∈ s.B i, h ≠ M.matched i → _
    rw [hs]
    simp
  · exact fun i hi => (legal i).inA hi
  · exact fun i hi => (legal i).belowThreshold hi
  · exact fun i hi h hr _ => (legal i).untracked hi h ((memR h).mp hr)
  · intro i e hi
    obtain ⟨hr, hlow, htop, hu, _, hs⟩ := (legal i).tracked e hi
    have fails := ((legal i).tracks_iff e).mp hi
    obtain ⟨cap, budget⟩ := s.repaired i e hr fails.2
    exact ⟨(memR e).mpr hr, hlow, htop, hu, fun h hh => cap h ((memR h).mp hh),
      fun j _ h hh => (budget j h hh).trans (le_max_left _ _)⟩
  · intro i e he
    change kind i = .tracked e at he
    simp [D, exception, he]
  · exact fun i e he => (legal i).tracked_range e he

end EFX.Completion
