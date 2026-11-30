import EFX.ExchangeSeedStep
import EFX.ExchangeOwnership

noncomputable section

namespace EFX.Initial.Repair

open Finset

variable {n m : ℕ} {w : Profile n m} [p : Parameters]
variable {D : Matching w} {o s : Draft n m} {P : Finset (Fin n)}

/-- A native pair is permitted exactly when its exposed anchor is affordable. -/
theorem Stage.native_pair (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o)
    (E : ExchangeSeedHypotheses p) (H : Stage D o s P) {i g} (hi : i ∈ P)
    (imax : ∀ k ∈ P, price D k ≤ price D i) (W : Watch D o i g) (fg : g ∈ pool s)
    (si : slot s i = {D.matched i})
    (safe : ∀ v, w v (D.matched i) ≤ p.r * utility w s v) :
    ∃ t, Stage D o t (P.erase i) := by
  obtain ⟨t,rem,pair,others⟩ := install_native_pair s i si fg
  have sub : pool t ⊆ pool s := rem ▸ erase_subset _ _
  have ag := O.unmatched _ W.member i
  have own : utility w t i = price D i + w i g := by simp [utility,pair,value,ag]
  have enough : p.d₀ ≤ utility w t i := by rw [own]; linarith [W.high,p.d₀_le_r,hw i g]
  have cost (v) := D.unmatched_bound v g (O.unmatched _ W.member)
  refine ⟨t,H.move hw O E hi W imax sub ?_ ?_⟩
  · intro v
    by_cases h : v = i
    · subst v
      right
      refine ⟨?_,p.b_le_d₀.trans enough,Or.inl enough⟩
      intro x hx
      apply canAdd_of_twice_le (p.b_le_d₀.trans enough)
      rw [own]
      linarith [W.favorite (H.sub (sub hx)),cost i,D.floor i]
    · exact Or.inl ⟨h,others v h⟩
  · intro k
    by_cases h : k = i
    · subst k
      right
      rw [pair]
      left
      constructor
      · exact fun v => pair_deletion_le v _ _ _ ((D.price_bound v i).trans W.low.le)
          ((cost v).trans (p.one_le_r.trans p.r_lt_q.le)) (p.r_nonneg.trans p.r_lt_q.le)
      · intro v hv
        have lb : p.r ≤ p.r * utility w s v := by
          simpa using mul_le_mul_of_nonneg_left (H.lower v) p.r_nonneg
        exact pair_deletion_le v _ _ _ (safe v) ((cost v).trans (p.one_le_r.trans lb)) (p.r_nonneg.trans lb)
    · exact Or.inl (others k h)

/-- An affordable triple consumes the best two free goods and gives its native
anchor to a genuine blocker. Old trims are tested at the visitor's own budget. -/
theorem Stage.funded_triple (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o)
    (E : ExchangeSeedHypotheses p) (H : Stage D o s P) {i k g h} (hi : i ∈ P)
    (imax : ∀ v ∈ P, price D v ≤ price D i) (W : Watch D o i g) (fg : g ∈ pool s)
    (si : slot s i = {D.matched i}) (ik : i ≠ k) (sk : slot s k = {D.matched k})
    (obj : p.r * utility w s k < w k (D.matched i)) (cheap : price D k < p.b)
    (fh : h ∈ (pool s).erase g) (best : ∀ x ∈ (pool s).erase g, w i x ≤ w i h)
    (funds : p.pairFloor (price D i) ≤ w i g + w i h)
    (paid : ∀ j, Trims (w := w) (slot s j) i (p.initialBudget (price D i))) :
    ∃ t, Stage D o t (P.erase i) := by
  have gh := Ne.symm (mem_erase.mp fh).1
  have fh' := mem_of_mem_erase fh
  obtain ⟨t,rem,bi,bk,others⟩ := install_blocker_triple s i k ik si sk fg fh' gh
  have sub : pool t ⊆ pool s := rem ▸ (erase_subset _ _).trans (erase_subset _ _)
  have own : utility w t i = w i (D.matched k) + w i g + w i h := by
    simp [utility,bi,value,O.unmatched _ (H.sub fg) k,O.unmatched _ (H.sub fh') k,gh,add_assoc]
  have floor : p.pairFloor (price D i) ≤ utility w t i := by rw [own]; linarith [hw i (D.matched k)]
  have enough := (E.floor_min _ W.high W.low).trans floor
  refine ⟨t,H.move hw O E hi W imax sub ?_ ?_⟩
  · intro v
    by_cases vi : v = i
    · subst v
      right
      refine ⟨?_,enough,Or.inr ⟨rfl,⟨g,W,by simp [bi],floor⟩,?_⟩⟩
      · intro x hx
        apply canAdd_of_twice_le enough
        have best₁ := best x (mem_of_mem_erase (rem ▸ hx))
        have best₂ := W.favorite (H.sub fh')
        rw [own]
        linarith [hw i (D.matched k)]
      · exact fun j => trims_mono (paid j) ((E.budget_at_floor _ W.high W.low).trans
          (mul_le_mul_of_nonneg_left floor p.r_nonneg))
    · by_cases vk : v = k
      · subst v; exact Or.inr (blocker_receives H sub sk cheap obj bk)
      · exact Or.inl ⟨vi,others v vi vk⟩
  · intro v
    by_cases vi : v = i
    · subst v
      exact Or.inr (Or.inr (Or.inl ⟨k,g,h,bi,cheap,H.sub fg,H.sub fh'⟩))
    · by_cases vk : v = k
      · subst v; exact Or.inr (bk ▸ singleton_issued H i k (D.matched i))
      · exact Or.inl (others v vi vk)

/-- Above its personal budget, every offending bundle must be a funded historical
triple whose current matched good alone has value strictly above one. -/
theorem Stage.offender (O : Origin D o) (E : ExchangeSeedHypotheses p) (H : Stage D o s P)
    {i g j} (W : Watch D o i g) (fg : g ∈ pool s)
    (bad : ¬Trims (w := w) (slot s j) i (p.initialBudget (price D i))) :
    ∃ a e f, slot s j = {D.matched a,e,f} ∧ price D a < p.b ∧
      Funding D (pool o) (utility w o) j e f ∧ 1 < w i (D.matched a) := by
  rcases H.shape j with sh | ⟨a,e,f,eq,ch,F⟩ | fr
  · exact (bad (trims_mono (sh i) (p.budget_ge_q _))).elim
  · refine ⟨a,e,f,eq,ch,F,?_⟩
    by_contra! le
    apply bad
    rw [eq]
    apply trims_mono (b := p.initialBudget (price D i)) (a := 2) _ (E.two_le_budget _ W.high W.low)
    have he := D.unmatched_bound i e F.unmatched₁
    have hf := D.unmatched_bound i f F.unmatched₂
    exact pair_values i (F.unmatched₁ a) (F.unmatched₂ a) F.distinct (by linarith) (by linarith) (by linarith)
  · exact (bad (trims_mono (fresh_tiny O E W fr (disjoint_pool fg)) (E.two_le_budget _ W.high W.low))).elim

end EFX.Initial.Repair
