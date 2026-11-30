import EFX.CompletionMoves

/-! A nonsingleton source contains an agent tracking the missing good.
Start the transfer at an agent with utility below `b` if one exists in the
component. Otherwise start at an agent who tracks the missing good. -/

namespace EFX.Completion

open Finset

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

/-- A tracked agent who receives utility at least its own receiving threshold can still afford every
old deletion. Their exceptional good was missing from every old bundle. -/
theorem old_deletions_after_loss {D : Data w} {s : State n m} (v : Valid D s)
    {i : Fin n} {g : Fin m} (tracked : s.role i = .tracked g) (missing : unassigned s g)
    {newU : ℝ} (high : p.receiving (D.price i) (w i g) ≤ newU) (j : Fin n) (h : Fin m) (hh : h ∈ s.bundle j) :
    value w i ((s.bundle j).erase h) ≤ p.r * newU := by
  have bound := (v.tracked i g tracked).2.2.2.2.2 j (missing j) h hh
  apply bound.trans
  calc p.deletionBudget (D.price i) (w i g) = p.r * p.receiving (D.price i) (w i g) := p.K_eq (D.price i) (w i g)
       _ ≤ p.r * newU := mul_le_mul_of_nonneg_left high p.r_nonneg

/-- Replacing the starting bundle and reassigning the other bundles along
the path preserves all admissibility conditions. Every agent who was tracking
the newly placed good now belongs to A. -/
theorem transfer_valid {D : Data w} {s : State n m} (v : Valid D s)
    {g : Fin m} (hg : g ∈ D.residual) (missing : unassigned s g)
    {C : Finset (Fin n)} (src : Source (Arc D s g) C)
    {start k : Fin n} (hb : start ∈ C) (hk : k ∈ C) (eligible : s.role start ≠ .inA)
    {H : Finset (Fin m)} (hsub : H ⊆ (s.bundle start).erase (D.matching.matched start))
    (choice : utility w s start < p.b ∨
      (s.role start = .tracked g ∧ (∀ i ∈ C, p.b ≤ utility w s i) ∧ H = ∅))
    (hit : threshold D s g k < value w k (replacement (D.matching.matched start) g H))
    (minimal : ∀ h ∈ H, ∀ t ∈ C,
      value w t ((replacement (D.matching.matched start) g H).erase h) ≤ threshold D s g t)
    (σ : Equiv.Perm (Fin n)) (ends : σ k = start)
    (route : ∀ t, t ≠ k → σ t = t ∨ (t ∈ C ∧ Arc D s g t (σ t))) :
    Valid D (nextState w s (installed s σ k (replacement (D.matching.matched start) g H)) (some g)) := by
  classical
  let P := replacement (D.matching.matched start) g H
  let B := installed s σ k P
  obtain ⟨ha, hResidual⟩ := v.holdsMatched start eligible
  have retained (h : Fin m) (hh : h ∈ H) : h ∈ s.bundle start := (Finset.mem_erase.mp (hsub hh)).2
  have hres : H ⊆ D.residual := fun h hh =>
    hResidual h (retained h hh) (Finset.mem_erase.mp (hsub hh)).1
  have retainedOutsideA (h : Fin m) (hh : h ∈ H) : outsideA s h := by
    intro t ht
    have he := v.unique t start h ht (retained h hh)
    exact he ▸ eligible
  have hnew : g ∉ H := fun hh => missing start (retained g hh)
  have contain : P ⊆ insert g (s.bundle start) := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Finset.mem_insert_of_mem ha
    · rcases Finset.mem_insert.mp hh with rfl | hh
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (retained h hh)
  have old (t : Fin n) (ht : t ≠ k) (he : σ t = t) : value w t (B t) = utility w s t :=
    by simp [B, installed, ht, he, utility]
  have funded (t : Fin n) (ht : t = k ∨ σ t ≠ t) :
      threshold D s g t < value w t (B t) := by
    by_cases htk : t = k
    · subst t; simpa [B, installed, P] using hit
    · have hne := ht.resolve_left htk
      have hed := ((route t htk).resolve_left hne).2
      simpa [B, installed, htk] using hed.2
  have belong (t : Fin n) (ht : t = k ∨ σ t ≠ t) : t ∈ C := by
    rcases ht with rfl | hm
    · exact hk
    · by_cases htk : t = k
      · simpa [htk] using hk
      · exact ((route t htk).resolve_left hm).1
  have entersA (t : Fin n) (ht : t = k ∨ σ t ≠ t) :
      nextRole w s B (some g) t = .inA :=
    receiving_threshold_enters_A (funded t ht).le (fun _ => rfl)
  have gain (t : Fin n) (hnot : ¬(t ∈ C ∧ s.role t = .tracked g)) :
      utility w s t ≤ value w t (B t) := by
    by_cases ht : t = k ∨ σ t ≠ t
    · have inactive : s.role t ≠ .tracked g := fun hw => hnot ⟨belong t ht, hw⟩
      exact (threshold_gains v inactive).trans (funded t ht).le
    · push_neg at ht; exact (old t ht.1 ht.2).ge
  have trackedFloor (t : Fin n) (e : Fin m) (hr : s.role t = .tracked e) :
      p.receiving (D.price t) (w t e) ≤ value w t (B t) := by
    by_cases ht : t = k ∨ σ t ≠ t
    · have hf := (funded t ht).le
      by_cases he : e = g
      · subst e; simpa [threshold, hr] using hf
      · have atQ : p.q ≤ value w t (B t) := by simpa [threshold, hr, he] using hf
        exact (p.d_le_q (v.trackedRange t e hr)).trans atQ
    · push_neg at ht
      rw [old t ht.1 ht.2]
      exact (p.d_le_r (v.trackedRange t e hr)).trans (tracked_floor v hr).le
  have outside (t : Fin n) (hout : t ∉ C) :
      value w t P ≤ p.r * utility w s t ∧
      (∀ e, s.role t = .tracked e → e ≠ g → value w t P ≤ p.q + p.remainingCap (D.price t) (w t e)) := by
    have htb : t ≠ start := fun he => hout (he ▸ hb)
    have hno : ¬Arc D s g t start := fun hr => hout (src.incoming hb hr)
    have ho := source_observer v hg missing htb hno
    exact ⟨(value_mono D contain t).trans ho.1,
      fun e hr he => (value_mono D contain t).trans (ho.2 e hr he)⟩
  have inside (t : Fin n) (ht : t ∈ C) (h : Fin m) (hh : h ∈ P) :=
    replacement_deletion_inside v eligible choice hg hres hnew retainedOutsideA ht minimal h hh
  apply update_valid v B (some g)
  · apply installed_unique v σ k missing
    simpa [ends] using contain
  · apply installed_coversFixedGoods v σ k P
    intro h hh hnot
    rw [ends] at hh
    by_cases he : h = D.matching.matched start
    · simp [P, replacement, he]
    · exact (hnot (hResidual h hh he)).elim
  · intro t
    by_cases ht : t ∈ C ∧ s.role t = .tracked g
    · exact (p.one_le_d (v.trackedRange t g ht.2)).trans (trackedFloor t g ht.2)
    · exact (v.lower t).trans (gain t ht)
  · intro t j h hh
    by_cases hj : j = k
    · subst j
      have heq : B k = P := by simp [B, installed]
      rw [heq] at hh ⊢
      by_cases ht : t ∈ C
      · have hs := inside t ht h hh
        cases hr : s.role t with
        | inA | belowThreshold =>
          simp only [hr] at hs
          exact hs.trans (mul_le_mul_of_nonneg_left (gain t (by simp [hr])) p.r_nonneg)
        | tracked e =>
          simp only [hr] at hs
          have fundedBudget : p.deletionBudget (D.price t) (w t e) ≤ p.r * value w t (B t) :=
            (p.K_eq (D.price t) (w t e)).le.trans
              (mul_le_mul_of_nonneg_left (trackedFloor t e hr) p.r_nonneg)
          by_cases special : e ≠ g ∧ e ∈ H
          · rw [if_pos special] at hs
            have same : s.role t ≠ .tracked g := by simpa [hr] using special.1
            have oldPrice := tracked_floor v hr
            have cost : p.b + 1 ≤ p.r * value w t (B t) :=
              p.initial_triple.trans (mul_le_mul_of_nonneg_left
                ((p.d₀_le_r.trans oldPrice.le).trans (gain t (fun bad => same bad.2))) p.r_nonneg)
            exact hs.trans (max_le fundedBudget cost)
          · rw [if_neg special] at hs
            exact hs.trans fundedBudget
      · exact (value_mono D (Finset.erase_subset h P) t).trans
          ((outside t ht).1.trans (mul_le_mul_of_nonneg_left (gain t (by simp [ht])) p.r_nonneg))
    · have heq : B j = s.bundle (σ j) := by simp [B, installed, hj]
      rw [heq] at hh ⊢
      by_cases ht : t ∈ C ∧ s.role t = .tracked g
      · exact old_deletions_after_loss v ht.2 missing (trackedFloor t g ht.2) (σ j) h hh
      · exact (v.paid t (σ j) h hh).trans (mul_le_mul_of_nonneg_left (gain t ht) p.r_nonneg)
  · exact installed_holdsMatched v σ k P (some g) (fun t ht => entersA t (.inr ht))
      (fun hn => (hn (entersA k (.inl rfl))).elim)
  · exact fun t ht => gain t (fun hh => ht g hh.2)
  · exact trackedFloor
  · exact installed_outsideA σ k P (some g) (by simp [ends, eligible]) (fun t ht => entersA t (.inr ht))
  · intro e he hmob
    obtain rfl := Option.some.inj he
    apply hmob k _ (entersA k (.inl rfl))
    change g ∈ B k
    simp [B, installed, P, replacement]
  · intro t e hr j hem h hh
    obtain ⟨ht, _, hPlacement⟩ := next_tracked_iff.mp hr
    have hne : e ≠ g := by rintro rfl; exact hPlacement rfl
    by_cases hj : j = k
    · subst j
      have heq : B k = P := by simp [B, installed]
      rw [heq] at hh ⊢
      by_cases htc : t ∈ C
      · have absent : e ∉ H := by
          intro included
          apply hem
          rw [heq]
          simp [P, replacement, included]
        simpa [ht, absent] using inside t htc h hh
      · exact (value_mono D (Finset.erase_subset h P) t).trans
          (((outside t htc).2 e ht hne).trans (p.replacement (D.price t) (w t e)))
    · have heq : B j = s.bundle (σ j) := by simp [B, installed, hj]
      rw [heq] at hh hem ⊢
      exact (v.tracked t e ht).2.2.2.2.2 (σ j) hem h hh

end EFX.Completion
