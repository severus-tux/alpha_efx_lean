import EFX.ExchangeSeedStep
import EFX.ExchangeOwnership

/-! A matched good can leave an earlier triple because its two unmatched
supplements already fund their owner. The lower-priced replacement protects
all agents whose descending-price visit has already occurred. -/

noncomputable section

namespace EFX.Initial.Repair

open Finset

variable {n m : ℕ} {w : Profile n m} [p : Parameters]
variable {D : Matching w} {o s : Draft n m} {P : Finset (Fin n)}

theorem Stage.install_history (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o)
    (E : ExchangeSeedHypotheses p) (H : Stage D o s P) {i k j a : Fin n} {g e f : Fin m}
    (hi : i ∈ P) (imax : ∀ v ∈ P, price D v ≤ price D i) (W : Watch D o i g)
    (fg : g ∈ pool s) (si : slot s i = {D.matched i}) (ik : i ≠ k)
    (sk : slot s k = {D.matched k}) (obj : p.r * utility w s k < w k (D.matched i))
    (cheap : price D k < p.b) (limit : price D k ≤ price D i / p.r)
    (sj : slot s j = {D.matched a,e,f}) (ach : price D a < p.b)
    (F : Funding D (pool o) (utility w o) j e f) (valuable : 1 < w i (D.matched a)) :
    ∃ t, Stage D o t (P.erase i) := by
  classical
  have historical : e ∈ slot s j := by simp [sj]
  have separate (v : Fin n) (single : slot s v = {D.matched v}) : v ≠ j := by
    rintro rfl
    rw [single, mem_singleton] at historical
    exact F.unmatched₁ v historical.symm
  obtain ⟨t, pool_new, receiver, blocker, donor, other⟩ :=
    install_historical_swap s i k j ik (separate i si) (separate k sk) si sk sj
      (F.unmatched₁ a) (F.unmatched₂ a) fg
  have sub : pool t ⊆ pool s := pool_new ▸ erase_subset _ _
  have original := sub.trans H.sub
  have unmatched := O.unmatched g W.member
  have receiver_value : utility w t i = w i (D.matched a) + w i g := by
    simp [utility, receiver, value, unmatched a]
  have two_large : (p.r - 1)*p.r ≤ w i g :=
    (mul_le_mul_of_nonneg_left W.high.le p.c_nonneg).trans W.costly.le
  have receiver_floor : p.d₀ ≤ utility w t i := by
    rw [receiver_value]
    exact E.offender_funded.trans (add_le_add valuable.le two_large)
  have receiver_ok : Recipient D o s t i i := by
    refine ⟨?_, p.b_le_d₀.trans receiver_floor, Or.inl receiver_floor⟩
    intro x hx
    apply canAdd_of_twice_le (p.b_le_d₀.trans receiver_floor)
    rw [receiver_value]
    linarith [W.favorite (original hx), D.unmatched_bound i g unmatched]
  have donor_value : utility w t j = w j (D.matched k) + w j e + w j f := by
    simp [utility, donor, value, F.unmatched₁ k, F.unmatched₂ k, F.distinct, add_assoc]
  have donor_floor : p.d₀ ≤ utility w t j := by
    rw [donor_value]
    linarith [F.floor, hw j (D.matched k)]
  have donor_ok : Recipient D o s t i j := by
    refine ⟨?_, p.b_le_d₀.trans donor_floor, Or.inl donor_floor⟩
    intro x hx
    apply canAdd_of_twice_le (p.b_le_d₀.trans donor_floor)
    rw [donor_value]
    obtain ⟨he, hf⟩ := F.later x (original hx)
    linarith [hw j (D.matched k)]
  have new_pair (v : Fin n) : Trims (w := w) {D.matched a, g} v p.b :=
    pair_deletion_le v _ _ _ ((D.price_bound v a).trans ach.le)
      ((D.unmatched_bound v g unmatched).trans p.one_le_b) (zero_le_one.trans p.one_le_b)
  refine ⟨t, Stage.move hw O E H hi W imax sub ?_ ?_⟩
  · intro v
    by_cases first : v = i
    · subst v; exact Or.inr receiver_ok
    by_cases second : v = k
    · subst v; exact Or.inr (blocker_receives H sub sk cheap obj blocker)
    by_cases third : v = j
    · subst v; exact Or.inr donor_ok
    exact Or.inl ⟨first, other v first second third⟩
  · intro v
    by_cases first : v = i
    · subst v
      rw [receiver]
      right; left
      refine ⟨fun row => trims_mono (new_pair row) p.b_le_q, ?_⟩
      intro row _
      apply trims_mono (new_pair row)
      exact p.b_le_r.trans (by simpa using mul_le_mul_of_nonneg_left (H.lower row) p.r_nonneg)
    by_cases second : v = k
    · subst v; rw [blocker]
      exact Or.inr (singleton_issued H i k (D.matched i))
    by_cases third : v = j
    · subst v; rw [donor]
      exact Or.inr (Or.inr (Or.inr ⟨k,e,f,rfl,cheap,limit,F⟩))
    exact Or.inl (other v first second third)

end EFX.Initial.Repair
