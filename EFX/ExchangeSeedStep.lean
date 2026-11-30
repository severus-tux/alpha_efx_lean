import EFX.ExchangeSeedState

noncomputable section

namespace EFX.Initial.Repair

open Finset

variable {n m : ℕ} {w : Profile n m} [p : Parameters]
variable {D : Matching w} {o s t : Draft n m} {P : Finset (Fin n)}

/-- The bundles a visit can put into circulation. For a historical triple the
new anchor price is bounded by the visiting row's price divided by the rate. -/
def Issued (D : Matching w) (o s : Draft n m) (i k : Fin n) (B : Finset (Fin m)) : Prop :=
  (Short B w ∧ ∀ v, utility w s v < p.b → Trims (w := w) B v (p.r * utility w s v)) ∨
  Fresh D o B ∨ ∃ a e f, B = {D.matched a,e,f} ∧ price D a < p.b ∧
    price D a ≤ price D i / p.r ∧ Funding D (pool o) (utility w o) k e f

def Recipient (D : Matching w) (o s t : Draft n m) (i v : Fin n) : Prop :=
  Adds (w := w) t v ∧ p.b ≤ utility w t v ∧ (p.d₀ ≤ utility w t v ∨
    v = i ∧ Retired D o t v ∧ ∀ k, Trims (w := w) (slot s k) v (p.r * utility w t v))

theorem Watch.favorite {i g} (W : Watch D o i g) {x} (hx : x ∈ pool o) : w i x ≤ w i g := by
  by_cases same : x = g
  · exact same ▸ le_rfl
  · exact ((W.tiny hx same).trans p.initial_small).trans
      ((mul_le_mul_of_nonneg_left W.high.le p.c_nonneg).trans W.costly.le)

theorem blocker_receives (H : Stage D o s P) {i k} (sub : pool t ⊆ pool s)
    (sk : slot s k = {D.matched k}) (cheap : price D k < p.b)
    (obj : p.r * utility w s k < w k (D.matched i)) (tk : slot t k = {D.matched i}) :
    Recipient D o s t i k := by
  have uk : utility w t k = w k (D.matched i) := by simp [utility,tk]
  have bound : p.r ≤ p.r * utility w s k := by
    simpa using mul_le_mul_of_nonneg_left (H.lower k) p.r_nonneg
  have gain : utility w s k ≤ p.r * utility w s k := by
    simpa using mul_le_mul_of_nonneg_right p.one_le_r (zero_le_one.trans (H.lower k))
  have enough : p.d₀ ≤ utility w t k := uk ▸ p.d₀_le_r.trans (bound.trans obj.le)
  refine ⟨?_,p.b_le_d₀.trans enough,Or.inl enough⟩
  rcases H.row k with old | ⟨native,x,_,X⟩
  · exact fun y hy => canAdd_mono (uk ▸ gain.trans obj.le) (old y (sub hy))
  · have oldLow : utility w s k < p.b := by simpa [utility,sk] using cheap
    have high : p.r < utility w s k := by simpa [utility,native] using X.high
    exact (high.not_ge (oldLow.le.trans p.b_le_r)).elim

theorem singleton_issued (H : Stage D o s P) (i k : Fin n) (a : Fin m) :
    Issued D o s i k {a} := by
  left
  constructor
  · intro v h hh
    obtain rfl := mem_singleton.mp hh
    simpa using p.r_nonneg.trans p.r_lt_q.le
  · intro v _ h hh
    obtain rfl := mem_singleton.mp hh
    simpa using mul_nonneg p.r_nonneg (zero_le_one.trans (H.lower v))

theorem Issued.shape {i k B} (h : Issued D o s i k B) : Shape D o k B := by
  rcases h with ⟨sh,-⟩ | fr | ⟨a,e,f,eq,ch,-,F⟩
  · exact Or.inl sh
  · exact Or.inr (Or.inr fr)
  · exact Or.inr (Or.inl ⟨a,e,f,eq,ch,F⟩)

theorem Shape.bound (O : Origin D o) {k B} (h : Shape D o k B) (i : Fin n) :
    Trims (w := w) B i (p.b+1) := by
  rcases h with sh | ⟨a,e,f,rfl,ch,F⟩ | ⟨a,e,f,rfl,ch,he,hf⟩
  · exact trims_mono (sh i) p.q_le_initial
  · have free : ∀ y ∈ ({e,f} : Finset _), ∀ j, D.matched j ≠ y := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hh
      · exact F.unmatched₁
      · obtain rfl := mem_singleton.mp hh; exact F.unmatched₂
    exact fun x hx => (cheap_deletions D a ch {e,f} card_le_two free i x hx).1
  · have free : ∀ y ∈ ({e,f} : Finset _), ∀ j, D.matched j ≠ y := by
      intro y hy; rcases mem_insert.mp hy with rfl | hh
      · exact O.unmatched _ he
      · obtain rfl := mem_singleton.mp hh; exact O.unmatched _ hf
    exact fun x hx => (cheap_deletions D a ch {e,f} card_le_two free i x hx).1

theorem Issued.watched (O : Origin D o) (E : ExchangeSeedHypotheses p) {i k v g B}
    (h : Issued D o s i k B) (wi : p.r < price D i) (wq : price D i < p.q)
    (W : Watch D o v g) (before : price D i ≤ price D v) (absent : g ∉ B) :
    Trims (w := w) B v (p.initialBudget (price D v)) := by
  rcases h with ⟨sh,-⟩ | fresh | ⟨a,e,f,rfl,-,pa,F⟩
  · exact trims_mono (sh v) (p.budget_ge_q _)
  · exact trims_mono (fresh_tiny O E W fresh absent) (E.two_le_budget _ W.high W.low)
  · apply trims_mono (history_at v F)
    exact max_le (E.two_le_budget _ W.high W.low)
      ((add_le_add_left pa 1).trans ((E.blocker_budget _ wi wq).trans (E.budget_mono before)))

theorem Issued.original (O : Origin D o) {i k v B} (h : Issued D o s i k B)
    {u : ℝ} (hu : 1 ≤ u) (low : u < p.d₀) (base : utility w o v ≤ u)
    (small : u < p.b → utility w s v = u) : Trims (w := w) B v (p.r*u) := by
  rcases h with ⟨sh,pay⟩ | ⟨a,e,f,rfl,ch,he,hf⟩ | ⟨a,e,f,rfl,ch,-,F⟩
  · by_cases little : u < p.b
    · have eq := small little
      simpa only [eq] using pay v (eq ▸ little)
    · exact trims_mono (sh v) (p.pair_at_b.trans (mul_le_mul_of_nonneg_left (le_of_not_gt little) p.r_nonneg))
  · have add := O.low_adds v (base.trans_lt low)
    have extra : ({e,f} : Finset _) ⊆ pool o := insert_subset he (singleton_subset_iff.mpr hf)
    exact fun x hx => (cheap_deletions D a ch {e,f} card_le_two (fun _ hy => O.unmatched _ (extra hy)) v x hx).2
      u hu (fun y hy => canAdd_mono base (add y (extra hy)))
  · obtain ⟨ae,af⟩ := F.low v (base.trans_lt low)
    have free : ∀ y ∈ ({e,f} : Finset _), ∀ j, D.matched j ≠ y := by
      intro y hy; rcases mem_insert.mp hy with rfl | hh
      · exact F.unmatched₁
      · obtain rfl := mem_singleton.mp hh; exact F.unmatched₂
    refine fun x hx => (cheap_deletions D a ch {e,f} card_le_two free v x hx).2 u hu ?_
    intro y hy
    rcases mem_insert.mp hy with rfl | hh
    · exact canAdd_mono base ae
    · obtain rfl := mem_singleton.mp hh; exact canAdd_mono base af

theorem Stage.advance (H : Stage D o s P) {i} (imax : ∀ k ∈ P, price D k ≤ price D i)
    (settle : ∀ g ∈ pool s, ¬CanAdd (utility w s i) (w i g) → Settled D s i g) :
    Stage D o s (P.erase i) := by
  refine { H with ordered := ?_, low := ?_, settled := ?_ }
  · intro k hk j hj
    by_cases eq : k = i
    · subst k; exact imax j (mem_of_mem_erase hj)
    · exact H.ordered k (fun hm => hk (mem_erase.mpr ⟨eq,hm⟩)) j (mem_of_mem_erase hj)
  · intro k hk
    rcases H.low k hk with h | ⟨hr,R⟩
    · exact Or.inl h
    · exact Or.inr ⟨fun hm => hr (mem_of_mem_erase hm),R⟩
  · intro k hk
    by_cases eq : k = i
    · subst k; exact settle
    · exact H.settled k (fun hm => hk (mem_erase.mpr ⟨eq,hm⟩))

theorem Stage.move (hw : ∀ i g, 0 ≤ w i g) (O : Origin D o) (E : ExchangeSeedHypotheses p)
    (H : Stage D o s P) {i} (hi : i ∈ P) {g} (W : Watch D o i g)
    (imax : ∀ k ∈ P, price D k ≤ price D i) (sub : pool t ⊆ pool s)
    (rows : ∀ v, (v ≠ i ∧ slot t v = slot s v) ∨ Recipient D o s t i v)
    (packets : ∀ k, slot t k = slot s k ∨ Issued D o s i k (slot t k)) :
    Stage D o t (P.erase i) := by
  have sub0 := sub.trans H.sub
  have prev (v) (hv : v ∉ P.erase i) : price D i ≤ price D v := by
    by_cases eq : v = i
    · exact eq ▸ le_rfl
    · exact H.ordered v (fun hm => hv (mem_erase.mpr ⟨eq,hm⟩)) i hi
  have smallEq (v) (hv : utility w t v < p.b) : slot t v = slot s v := by
    rcases rows v with ⟨-,eq⟩ | R
    · exact eq
    · exact (hv.not_ge R.2.1).elim
  have lower (v) : 1 ≤ utility w t v := by
    rcases rows v with ⟨-,eq⟩ | R
    · simpa [utility,eq] using H.lower v
    · exact p.one_le_b.trans R.2.1
  have low (v) (hv : utility w t v < p.d₀) :
      utility w o v ≤ utility w t v ∨ v ∉ P.erase i ∧ Retired D o t v := by
    rcases rows v with ⟨-,eq⟩ | R
    · have a := H.low v (by simpa [utility,eq] using hv)
      rcases a with a | ⟨past,x,X,hx,fp⟩
      · exact Or.inl (by simpa [utility,eq] using a)
      · exact Or.inr ⟨fun hm => past (mem_of_mem_erase hm),x,X,eq ▸ hx,by simpa [utility,eq] using fp⟩
    · rcases R.2.2 with full | ⟨rfl,ret,-⟩
      · exact (hv.not_ge full).elim
      · exact Or.inr ⟨notMem_erase _ _,ret⟩
  refine ⟨sub0, ?_, lower, ?_, ?_, ?_, ?_, ?_, low, ?_⟩
  · intro k hk j hj
    by_cases eq : k = i
    · subst k; exact imax j (mem_of_mem_erase hj)
    · exact H.ordered k (fun hm => hk (mem_erase.mpr ⟨eq,hm⟩)) j (mem_of_mem_erase hj)
  · intro v hv
    have eq := smallEq v hv
    exact eq.trans (H.small v (by simpa [utility,eq] using hv))
  · intro v k
    rcases packets k with eq | issued
    · rw [eq]
      rcases rows v with ⟨-,same⟩ | R
      · simpa [utility,same] using H.deletion v k
      · rcases R.2.2 with full | ⟨-, -, pay⟩
        · exact trims_mono (H.bound k v) (p.initial_triple.trans (mul_le_mul_of_nonneg_left full p.r_nonneg))
        · exact pay k
    · by_cases full : p.d₀ ≤ utility w t v
      · exact trims_mono (issued.shape.bound O v) (p.initial_triple.trans (mul_le_mul_of_nonneg_left full p.r_nonneg))
      · have lo := lt_of_not_ge full
        rcases low v lo with base | ⟨past,x,X,hx,floor⟩
        · exact issued.original O (lower v) lo base (fun below => by simp [utility,smallEq v below])
        · by_cases eq : v = k
          · subst k
            intro h hh
            have own : utility w t v ≤ p.r * utility w t v := by
              simpa using mul_le_mul_of_nonneg_right p.one_le_r (zero_le_one.trans (lower v))
            exact (value_mono hw v (erase_subset _ _)).trans own
          · have absent : x ∉ slot t k := fun h => eq (slot_separate hx h)
            exact trims_mono (issued.watched O E W.high W.low X (prev v past) absent)
              ((E.budget_at_floor _ X.high X.low).trans (mul_le_mul_of_nonneg_left floor p.r_nonneg))
  · intro k v
    rcases packets k with eq | h
    · rw [eq]; exact H.bound k v
    · exact h.shape.bound O v
  · intro k
    rcases packets k with eq | h
    · rw [eq]; exact H.shape k
    · exact h.shape
  · intro v
    rcases rows v with ⟨-,eq⟩ | R
    · rcases H.row v with good | ⟨native,x,hx,X⟩
      · exact Or.inl (fun y hy => by simpa [utility,eq] using good y (sub hy))
      · by_cases remains : x ∈ pool t
        · exact Or.inr ⟨eq.trans native,x,remains,X⟩
        · left
          intro y hy
          have other := X.add_other (sub0 hy) (fun h => remains (h ▸ hy))
          simpa [utility,eq,native] using other
    · exact Or.inl R.1
  · intro v past x hx bad
    rcases rows v with ⟨vi,eq⟩ | R
    · have oldBad : ¬CanAdd (utility w s v) (w v x) := by simpa [utility,eq] using bad
      obtain ⟨_,X⟩ := H.watching (sub hx) oldBad
      have settled := H.settled v (fun hm => past (mem_erase.mpr ⟨vi,hm⟩)) x (sub hx) oldBad
      refine ⟨fun y hy => settled.1 y (sub hy), ?_⟩
      intro k
      rcases packets k with eq | h
      · rw [eq]; exact settled.2 k
      · exact h.watched O E W.high W.low X (prev v past) (disjoint_pool hx)
    · exact (bad (R.1 x hx)).elim

end EFX.Initial.Repair
