import EFX.FirstPass

/-! Section 5, second pass. A remaining agent still holds their high-price
singleton. We take the top two pool goods when both tests pass, giving a
pair to that agent or exchanging matched goods and giving them a triple. -/

noncomputable section

namespace EFX.Initial

open Finset

variable {n m : ℕ} {w : Profile n m} {D : Matching w} {s : Draft n m} {P : Finset (Fin n)}
variable [p : Parameters]

/-- The uniform deletion allowance of every original bundle except a triple. -/
def Short (B : Finset (Fin m)) (w : Profile n m) : Prop :=
  ∀ i h, h ∈ B → value w i (B.erase h) ≤ p.q

/-- The unmatched goods in an original three-good bundle. Its owner's funding and
supply comparisons survive any later change of its matched good. -/
structure Funding (D : Matching w) (R : Finset (Fin m)) (u : Fin n → ℝ)
    (k : Fin n) (e f : Fin m) : Prop where
  distinct : e ≠ f
  unmatched₁ : ∀ j, D.matched j ≠ e
  unmatched₂ : ∀ j, D.matched j ≠ f
  floor : p.d₀ ≤ w k e + w k f
  later : ∀ x ∈ R, w k x ≤ w k e ∧ w k x ≤ w k f
  low : ∀ i, u i < p.d₀ → CanAdd (u i) (w i e) ∧ CanAdd (u i) (w i f)

private theorem Funding.restrict {R R' : Finset (Fin m)} {u u' : Fin n → ℝ} {k e f}
    (H : Funding D R u k e f) (sub : R' ⊆ R) (gain : ∀ i, u' i < p.d₀ → u i ≤ u' i) :
    Funding D R' u' k e f := by
  refine { H with later := fun x hx => H.later x (sub hx), low := ?_ }
  intro i hi
  have inc := gain i hi
  have ⟨he, hf⟩ := H.low i (inc.trans_lt hi)
  exact ⟨canAdd_mono inc he, canAdd_mono inc hf⟩

def SeedShape (D : Matching w) (R : Finset (Fin m)) (u : Fin n → ℝ) (k : Fin n)
    (B : Finset (Fin m)) : Prop :=
  Short B w ∨ ∃ a e f, B = {D.matched a, e, f} ∧ w a (D.matched a) < p.b ∧ Funding D R u k e f

private theorem SeedShape.restrict {R R' : Finset (Fin m)} {u u' : Fin n → ℝ} {k B}
    (H : SeedShape D R u k B) (sub : R' ⊆ R) (gain : ∀ i, u' i < p.d₀ → u i ≤ u' i) :
    SeedShape D R' u' k B := by
  rcases H with h | ⟨a,e,f,eq,cheap,F⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,e,f,eq,cheap,F.restrict sub gain⟩

/-- Properties after the first pass and after each subsequent transfer.
`P` consists of the high-price agents still awaiting a visit. -/
structure SecondPass (D : Matching w) (s : Draft n m) (P : Finset (Fin n)) : Prop where
  unmatched : ∀ g ∈ pool s, ∀ j, D.matched j ≠ g
  lower : ∀ i, 1 ≤ utility w s i
  deletion : ∀ i j h, h ∈ slot s j → value w i ((slot s j).erase h) ≤ p.r * utility w s i
  trimBound : ∀ i j h, h ∈ slot s j → value w i ((slot s j).erase h) ≤ p.b + 1
  small : ∀ i, utility w s i < p.b → slot s i = {D.matched i}
  pending : ∀ i ∈ P, p.r < w i (D.matched i) ∧ slot s i = {D.matched i}
  addition : ∀ i, i ∉ P → ∀ g ∈ pool s, CanAdd (utility w s i) (w i g)
  shape : ∀ k, SeedShape D (pool s) (utility w s) k (slot s k)

theorem start_second_pass (D : Matching w) (hw : ∀ i g, 0 ≤ w i g) :
    ∃ s P, SecondPass D s P := by
  classical
  let F := univ.filter fun i => w i (D.matched i) ≤ p.r
  let P := univ.filter fun i => p.r < w i (D.matched i)
  obtain ⟨s, H⟩ := first_pass D F (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨s, P, fun _ hg => H.unmatched hg, H.lower hw, ?_, ?_, H.small, ?_, ?_, ?_⟩
  · intro i j h hh
    exact (H.trimBound i j h hh).trans (by simpa using mul_le_mul_of_nonneg_left (H.lower hw i) p.r_nonneg)
  · intro i j h hh
    exact (H.trimBound i j h hh).trans p.r_le_initial
  · intro i hi
    have hp := (mem_filter.mp hi).2
    exact ⟨hp, H.unvisited i (fun h => hp.not_ge (mem_filter.mp h).2)⟩
  · intro i hi
    apply H.addition i
    simpa [F, P] using hi
  · exact fun k => Or.inl fun i h hh => (H.trimBound i k h hh).trans p.r_lt_q.le

/-- A favorite must violate the insertion condition strictly. The favorite and
a second favorite must together attain the initial utility threshold. -/
structure TopTwo (D : Matching w) (s : Draft n m) (j : Fin n) (g h : Fin m) : Prop where
  first_mem : g ∈ pool s
  second_mem : h ∈ (pool s).erase g
  first_max : ∀ x ∈ pool s, w j x ≤ w j g
  second_max : ∀ x ∈ (pool s).erase g, w j x ≤ w j h
  first_value : (p.r - 1) * w j (D.matched j) < w j g
  second_value : p.d₀ ≤ w j g + w j h

/-- A low-utility row has already satisfied its insertion inequalities. -/
theorem SecondPass.add_if_below_initial_floor (H : SecondPass D s P) (i : Fin n)
    (hi : utility w s i < p.d₀) : ∀ g ∈ pool s, CanAdd (utility w s i) (w i g) := by
  apply H.addition i
  intro hip
  obtain ⟨hp, hs⟩ := H.pending i hip
  simp only [utility, hs, value_singleton] at hi
  exact hi.not_ge (p.d₀_le_r.trans hp.le)

/-- A costly unmatched good forces the price below the automatic-insertion threshold. -/
theorem price_lt_q_of_costly {price x : ℝ} (hx : x ≤ 1) (costly : (p.r - 1) * price < x) :
    price < p.q := by
  by_contra! high
  exact costly.not_ge (hx.trans (p.unmatched_at_q.trans (mul_le_mul_of_nonneg_left high p.c_nonneg)))

/-- The recipient of the pair or triple reaches `d₀`. The old uniform bound
therefore covers any loss in this recipient's utility. -/
private theorem transfer (H : SecondPass D s P) {s' : Draft n m} (j : Fin n)
    (sub : pool s' ⊆ pool s) (gain : ∀ i, i ≠ j → utility w s i ≤ utility w s' i)
    (uj : p.d₀ ≤ utility w s' j)
    (small : ∀ i, utility w s' i < p.b → slot s' i = slot s i)
    (pending : ∀ i ∈ P.erase j, slot s' i = slot s i)
    (addition : ∀ g ∈ pool s', CanAdd (utility w s' j) (w j g))
    (bundles : ∀ k, (∃ l, slot s' k = slot s l) ∨
      (∀ i h, h ∈ slot s' k → value w i ((slot s' k).erase h) ≤ p.r * utility w s' i) ∧
      (∀ i h, h ∈ slot s' k → value w i ((slot s' k).erase h) ≤ p.b + 1))
    (shapes : ∀ k, SeedShape D (pool s') (utility w s') k (slot s' k)) :
    SecondPass D s' (P.erase j) := by
  refine ⟨fun g hg => H.unmatched g (sub hg), ?_, ?_, ?_, ?_, ?_, ?_, shapes⟩
  · intro i
    by_cases he : i = j
    · subst i; exact p.one_le_d₀.trans uj
    · exact (H.lower i).trans (gain i he)
  · intro i k h hh
    rcases bundles k with ⟨l, he⟩ | hnew
    · rw [he] at hh ⊢
      by_cases eq : i = j
      · subst i
        exact (H.trimBound j l h hh).trans
          (p.initial_triple.trans (mul_le_mul_of_nonneg_left uj p.r_nonneg))
      · exact (H.deletion i l h hh).trans (mul_le_mul_of_nonneg_left (gain i eq) p.r_nonneg)
    · exact hnew.1 i h hh
  · intro i k h hh
    rcases bundles k with ⟨l, he⟩ | hnew
    · rw [he] at hh ⊢; exact H.trimBound i l h hh
    · exact hnew.2 i h hh
  · intro i hi
    have he := small i hi
    rw [he]
    exact H.small i (by simpa only [utility, he] using hi)
  · intro i hi
    obtain ⟨hp, he⟩ := H.pending i (mem_of_mem_erase hi)
    exact ⟨hp, (pending i hi).trans he⟩
  · intro i hi g hg
    by_cases eq : i = j
    · subst i; exact addition g hg
    · have hP : i ∉ P := fun hm => hi (mem_erase.mpr ⟨eq, hm⟩)
      exact canAdd_mono (gain i eq) (H.addition i hP g (sub hg))

/-- Without a low-utility singleton owner valuing the matched good at least
`b`, its owner keeps it and takes their first choice. -/
theorem give_pair (hw : ∀ i g, 0 ≤ w i g) (H : SecondPass D s P) {j : Fin n}
    (hj : j ∈ P) {g h : Fin m} (top : TopTwo D s j g h)
    (noExchange : ∀ i, utility w s i < p.b → w i (D.matched j) < p.b) :
    ∃ s', SecondPass D s' (P.erase j) := by
  obtain ⟨hp, single⟩ := H.pending j hj
  let s' := give s j (Equiv.refl _) {g}
  have hg := top.first_mem
  have hT : ({g} : Finset _) ⊆ pool s := singleton_subset_iff.mpr hg
  have sub : pool s' ⊆ pool s := by rw [give_pool]; exact sdiff_subset
  have pair : slot s' j = {D.matched j, g} := by
    simp [s', give_slot s j (Equiv.refl _) hT, single]
  have same (i) (hi : i ≠ j) : slot s' i = slot s i := by
    simp [s', give_slot s j (Equiv.refl _) hT, hi]
  have uj : utility w s' j = w j (D.matched j) + w j g := by
    simp [utility, pair, value, H.unmatched _ hg j]
  have cost (i) := D.unmatched_bound i g (H.unmatched _ hg)
  have hprice := price_lt_q_of_costly (cost j) top.first_value
  have reaches : p.d₀ ≤ utility w s' j := by
    rw [uj]
    linarith [hw j g, p.d₀_le_r]
  have gain (i) : utility w s i ≤ utility w s' i := by
    by_cases he : i = j
    · subst i; rw [uj]; simp [utility, single, hw]
    · simp only [utility, same i he, le_refl]
  refine ⟨s', transfer H j sub (fun i _ => gain i) reaches ?_ ?_ ?_ ?_ ?_⟩
  · intro i hi
    apply same
    rintro rfl
    exact hi.not_ge (p.b_le_d₀.trans reaches)
  · intro i hi
    exact same i (mem_erase.mp hi).1
  · intro x hx
    have other := top.first_max x (sub hx)
    apply canAdd_of_twice_le (p.b_le_d₀.trans reaches)
    rw [uj]
    linarith [cost j, D.floor j]
  · intro k
    by_cases he : k = j
    · subst k; right
      constructor
      · intro i x hx
        rw [pair] at hx ⊢
        have hf := (H.lower i).trans (gain i)
        have hr : p.r ≤ p.r * utility w s' i := by
          simpa using mul_le_mul_of_nonneg_left hf p.r_nonneg
        apply pair_deletion_le i _ _ _ _ _ _ x hx
        · by_cases hi : utility w s i < p.b
          · exact (noExchange i hi).le.trans (p.b_le_r.trans hr)
          · exact (D.price_bound i j).trans (hprice.le.trans (p.pair_at_b.trans
              (mul_le_mul_of_nonneg_left ((le_of_not_gt hi).trans (gain i)) p.r_nonneg)))
        · exact (cost i).trans (p.one_le_r.trans hr)
        · exact p.r_nonneg.trans hr
      · intro i x hx
        rw [pair] at hx ⊢
        exact pair_deletion_le i _ _ _ ((D.price_bound i j).trans (hprice.le.trans p.q_le_initial))
          ((cost i).trans (p.one_le_r.trans p.r_le_initial))
          (p.r_nonneg.trans p.r_le_initial) x hx
    · exact Or.inl ⟨k, same k he⟩
  · intro k
    by_cases he : k = j
    · subst k
      left
      rw [pair]
      exact fun i => pair_deletion_le i _ _ _ ((D.price_bound i j).trans hprice.le)
        ((cost i).trans (p.one_le_r.trans p.r_lt_q.le)) (p.r_nonneg.trans p.r_lt_q.le)
    · rw [same k he]
      exact (H.shape k).restrict sub (fun i _ => gain i)

/-- With an eligible singleton owner `i`, exchange their matched goods and
give both top pool goods to the high-price owner `j`. -/
theorem give_triple (hw : ∀ i g, 0 ≤ w i g) (H : SecondPass D s P) {j i : Fin n}
    (hj : j ∈ P) (low : utility w s i < p.b) (accept : p.b ≤ w i (D.matched j))
    {g h : Fin m} (top : TopTwo D s j g h) :
    ∃ s', SecondPass D s' (P.erase j) := by
  classical
  obtain ⟨hp, singleJ⟩ := H.pending j hj
  have singleI := H.small i low
  have ui : utility w s i = w i (D.matched i) := by simp [utility, singleI]
  have hij : i ≠ j := by
    rintro rfl
    rw [ui] at low
    linarith [p.b_le_r]
  let T : Finset (Fin m) := {g, h}
  let σ := Equiv.swap i j
  let s' := give s j σ T
  have hg := top.first_mem
  have hh := top.second_mem
  have hgh := Ne.symm (mem_erase.mp hh).1
  have hT : T ⊆ pool s := insert_subset hg (singleton_subset_iff.mpr (mem_of_mem_erase hh))
  have sub : pool s' ⊆ pool s := by rw [give_pool]; exact sdiff_subset
  have triple : slot s' j = insert (D.matched i) T := by
    rw [give_slot s j σ hT, if_pos rfl]
    simp [σ, singleI]
  have exchange : slot s' i = slot s j := by simp [s', give_slot s j σ hT, hij, σ]
  have same (k) (hki : k ≠ i) (hkj : k ≠ j) : slot s' k = slot s k := by
    simp [s', give_slot s j σ hT, hkj, σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have uj : utility w s' j = w j (D.matched i) + w j g + w j h := by
    simp [utility, triple, T, value, H.unmatched g hg i, H.unmatched h (mem_of_mem_erase hh) i,
      hgh, add_assoc]
  have ui' : utility w s' i = w i (D.matched j) := by simp [utility, exchange, singleJ]
  have reaches : p.d₀ ≤ utility w s' j := by
    rw [uj]
    linarith [hw j (D.matched i), top.second_value]
  have gain (t) (ht : t ≠ j) : utility w s t ≤ utility w s' t := by
    by_cases he : t = i
    · subst t; rw [ui']; linarith
    · simp only [utility, same t he ht, le_refl]
  refine ⟨s', transfer H j sub gain reaches ?_ ?_ ?_ ?_ ?_⟩
  · intro k hk
    apply same k
    · rintro rfl; linarith
    · rintro rfl; exact hk.not_ge (p.b_le_d₀.trans reaches)
  · intro k hk
    apply same k _ (mem_erase.mp hk).1
    rintro rfl
    have hp' := (H.pending k (mem_of_mem_erase hk)).1
    linarith [p.b_le_r]
  · intro x hx
    have rem := mem_sdiff.mp (give_pool s j σ T ▸ hx)
    have xg : x ≠ g := fun e => rem.2 (e ▸ mem_insert_self _ _)
    have xh := top.second_max x (mem_erase.mpr ⟨xg, rem.1⟩)
    have gh := top.first_max h (mem_of_mem_erase hh)
    apply canAdd_of_twice_le (p.b_le_d₀.trans reaches)
    rw [uj]
    linarith [hw j (D.matched i)]
  · intro k
    by_cases hkj : k = j
    · subst k; right
      have bound (t x) (hx : x ∈ slot s' j) :=
        cheap_deletions D i (ui ▸ low) T (Finset.card_le_two)
          (fun g hg => H.unmatched g (hT hg)) t x (triple ▸ hx)
      constructor
      · intro t x hx
        rw [triple]
        by_cases hu : p.d₀ ≤ utility w s' t
        · exact (bound t x hx).1.trans (p.initial_triple.trans (mul_le_mul_of_nonneg_left hu p.r_nonneg))
        · have htj : t ≠ j := fun e => hu (e ▸ reaches)
          have ht := gain t htj
          have oldlow : utility w s t < p.d₀ := lt_of_le_of_lt ht (lt_of_not_ge hu)
          exact (bound t x hx).2 _ ((H.lower t).trans ht)
            (fun g hg => canAdd_mono ht (H.add_if_below_initial_floor t oldlow g (hT hg)))
      · intro t x hx
        rw [triple]
        exact (bound t x hx).1
    · by_cases hki : k = i
      · subst k; exact Or.inl ⟨j, exchange⟩
      · exact Or.inl ⟨k, same k hki hkj⟩
  · intro k
    have below (v) (hv : utility w s' v < p.d₀) : utility w s v ≤ utility w s' v :=
      gain v (fun eq => hv.not_ge (eq ▸ reaches))
    by_cases hkj : k = j
    · subst k
      right
      refine ⟨i, g, h, triple, ui ▸ low, hgh, H.unmatched _ hg,
        H.unmatched _ (mem_of_mem_erase hh), top.second_value, ?_, ?_⟩
      · intro x hx
        have rem := mem_sdiff.mp (give_pool s j σ T ▸ hx)
        exact ⟨top.first_max x rem.1, top.second_max x (mem_erase.mpr
          ⟨fun e => rem.2 (e ▸ mem_insert_self _ _), rem.1⟩)⟩
      · intro v hv
        have inc := below v hv
        have ok := H.add_if_below_initial_floor v (inc.trans_lt hv)
        exact ⟨canAdd_mono inc (ok g hg), canAdd_mono inc (ok h (mem_of_mem_erase hh))⟩
    · by_cases hki : k = i
      · subst k
        left
        rw [exchange, singleJ]
        intro v x hx
        obtain rfl := mem_singleton.mp hx
        simpa using p.r_nonneg.trans p.r_lt_q.le
      · rw [same k hki hkj]
        exact (H.shape k).restrict sub below

end EFX.Initial
