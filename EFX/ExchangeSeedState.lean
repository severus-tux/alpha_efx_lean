import EFX.InitialAllocation
import EFX.ExchangeSeedData

noncomputable section

namespace EFX.Initial.Repair

open Finset

variable {n m : ℕ} {w : Profile n m} [p : Parameters]

abbrev price (D : Matching w) (i : Fin n) := w i (D.matched i)
abbrev Trims (B : Finset (Fin m)) (i : Fin n) (t : ℝ) :=
  ∀ h ∈ B, value w i (B.erase h) ≤ t
abbrev Adds (s : Draft n m) (i : Fin n) :=
  ∀ g ∈ pool s, CanAdd (utility w s i) (w i g)

/-- A fixed exceptional good and bounds on the entire original pool. -/
structure Watch (D : Matching w) (o : Draft n m) (i : Fin n) (g : Fin m) : Prop where
  high : p.r < price D i
  low : price D i < p.q
  member : g ∈ pool o
  costly : (p.r - 1) * price D i < w i g
  sparse : ∀ h ∈ pool o, h ≠ g → w i h < p.s (w i g)

variable {D : Matching w} {o s : Draft n m} {P : Finset (Fin n)}

theorem Watch.tiny {i g} (W : Watch D o i g) {h} (hh : h ∈ pool o) (hne : h ≠ g) :
    w i h ≤ p.d₀ - (p.r - 1) * p.r := by
  have hprice := mul_le_mul_of_nonneg_left W.high.le p.c_nonneg
  exact (W.sparse h hh hne).le.trans (sub_le_sub_left (hprice.trans W.costly.le) _)

theorem Watch.add_other {i g} (W : Watch D o i g) {h} (hh : h ∈ pool o) (hne : h ≠ g) :
    CanAdd (price D i) (w i h) :=
  canAdd_of_large (p.b_le_r.trans W.high.le) (((W.tiny hh hne).trans p.initial_small).trans
    (mul_le_mul_of_nonneg_left W.high.le p.c_nonneg))

structure Origin (D : Matching w) (o : Draft n m) : Prop where
  unmatched : ∀ x ∈ pool o, ∀ j, D.matched j ≠ x
  low_adds : ∀ i, utility w o i < p.d₀ → Adds (w := w) o i

abbrev Hist (D : Matching w) (o : Draft n m) (k : Fin n) (B : Finset (Fin m)) :=
  ∃ a e f, B = {D.matched a,e,f} ∧ price D a < p.b ∧
    Funding D (pool o) (utility w o) k e f

abbrev Fresh (D : Matching w) (o : Draft n m) (B : Finset (Fin m)) :=
  ∃ a e f, B = {D.matched a,e,f} ∧ price D a < p.b ∧ e ∈ pool o ∧ f ∈ pool o

abbrev Shape (D : Matching w) (o : Draft n m) (k : Fin n) (B : Finset (Fin m)) :=
  Short B w ∨ Hist D o k B ∨ Fresh D o B

abbrev Row (D : Matching w) (o s : Draft n m) (i : Fin n) :=
  Adds (w := w) s i ∨ slot s i = {D.matched i} ∧ ∃ g ∈ pool s, Watch D o i g

abbrev Settled (D : Matching w) (s : Draft n m) (i : Fin n) (g : Fin m) :=
  (∀ h ∈ pool s, h ≠ g → w i h < p.remainingCap (price D i) (w i g)) ∧
    ∀ k, Trims (w := w) (slot s k) i (p.initialBudget (price D i))

abbrev Retired (D : Matching w) (o s : Draft n m) (i : Fin n) :=
  ∃ g, Watch D o i g ∧ g ∈ slot s i ∧ p.pairFloor (price D i) ≤ utility w s i

/-- The fixed original pool, retiring observer's own good, and order of the
remaining visits control all future changes to earlier physical bundles. -/
structure Stage (D : Matching w) (o s : Draft n m) (P : Finset (Fin n)) : Prop where
  sub : pool s ⊆ pool o
  ordered : ∀ k, k ∉ P → ∀ i ∈ P, price D i ≤ price D k
  lower : ∀ i, 1 ≤ utility w s i
  small : ∀ i, utility w s i < p.b → slot s i = {D.matched i}
  deletion : ∀ i k, Trims (w := w) (slot s k) i (p.r * utility w s i)
  bound : ∀ k i, Trims (w := w) (slot s k) i (p.b + 1)
  shape : ∀ k, Shape D o k (slot s k)
  row : ∀ i, Row D o s i
  low : ∀ i, utility w s i < p.d₀ → utility w o i ≤ utility w s i ∨ i ∉ P ∧ Retired D o s i
  settled : ∀ i, i ∉ P → ∀ g ∈ pool s, ¬CanAdd (utility w s i) (w i g) → Settled D s i g

theorem origin_exists (D : Matching w) (hw : ∀ i g, 0 ≤ w i g) :
    ∃ o : Draft n m, Origin D o ∧ Stage D o o univ := by
  obtain ⟨s,P,H⟩ := start_second_pass D hw
  obtain ⟨o,Q,T,F⟩ := finish_visits hw H
  refine ⟨o, ⟨T.unmatched, T.add_if_below_initial_floor⟩,
    Subset.rfl, by simp, T.lower, T.small, T.deletion, fun k i => T.trimBound i k,
    ?_, ?_, fun _ _ => Or.inl le_rfl, by simp⟩
  · intro k
    rcases T.shape k with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro i
    rcases remaining_goods T F i with h | ⟨si,hp,hq,g,hg,cost,sp⟩
    · exact Or.inl h
    · exact Or.inr ⟨si,g,hg,hp,hq,hg,by simpa [utility,si] using cost,sp⟩

theorem Stage.watching (H : Stage D o s P) {i g} (hg : g ∈ pool s)
    (bad : ¬CanAdd (utility w s i) (w i g)) : slot s i = {D.matched i} ∧ Watch D o i g := by
  rcases H.row i with ok | ⟨si,x,hx,W⟩
  · exact (bad (ok g hg)).elim
  · by_cases he : g = x
    · exact ⟨si,he ▸ W⟩
    · exact (bad (by simpa [utility,si] using W.add_other (H.sub hg) he)).elim

omit p in
theorem slot_separate {s : Draft n m} {i j : Fin n} {x : Fin m} (hi : x ∈ slot s i)
    (hj : x ∈ slot s j) : i = j := Option.some.inj ((mem_slot.mp hi).symm.trans (mem_slot.mp hj))

omit p in
theorem disjoint_pool {s : Draft n m} {k : Fin n} {x : Fin m} (hx : x ∈ pool s) :
    x ∉ slot s k := (mem_pool_iff_unassigned s x).mp hx k

omit p in
theorem trims_mono {B : Finset (Fin m)} {i : Fin n} {a b : ℝ}
    (h : Trims (w := w) B i a) (le : a ≤ b) : Trims (w := w) B i b :=
  fun x hx => (h x hx).trans le

omit p in
theorem pair_values {a e f : Fin m} (i : Fin n) {L : ℝ}
    (hae : a ≠ e) (haf : a ≠ f) (hef : e ≠ f)
    (x : w i e + w i f ≤ L) (y : w i a + w i e ≤ L) (z : w i a + w i f ≤ L) :
    Trims (w := w) {a,e,f} i L := by
  intro h hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · simpa [value,hae,haf,hef] using x
  · simpa [value,hae,haf,hef,erase_insert_of_ne hae] using z
  · simpa [value,hae,haf,hef,erase_insert_of_ne haf,erase_insert_of_ne hef] using y

theorem fresh_tiny (O : Origin D o) (E : ExchangeSeedHypotheses p) {i g}
    (W : Watch D o i g) {B} (F : Fresh D o B) (absent : g ∉ B) :
    Trims (w := w) B i 2 := by
  obtain ⟨a,e,f,rfl,cheap,he,hf⟩ := F
  have te := W.tiny he (fun heq => absent (heq ▸ mem_insert_of_mem (mem_insert_self _ _)))
  have tf := W.tiny hf (fun heq => absent (heq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have ha := (D.price_bound i a).trans cheap.le
  have L := (le_max_left _ _).trans E.new_trims
  have LL := (le_max_right _ _).trans E.new_trims
  by_cases ef : e = f
  · subst f
    simp only [insert_eq_of_mem,mem_singleton_self]
    have ef1 := D.unmatched_bound i e (O.unmatched _ he)
    exact pair_deletion_le i _ _ _ (ha.trans (p.b_le_r.trans p.r_upper)) (by linarith) (by norm_num)
  · exact pair_values i (O.unmatched _ he a) (O.unmatched _ hf a) ef (by linarith) (by linarith) (by linarith)

theorem history_at {a e f} (i : Fin n) {u R k} (F : Funding D R u k e f) :
    Trims (w := w) {D.matched a,e,f} i (max 2 (1 + price D a)) := by
  have wa := D.price_bound i a
  have we := D.unmatched_bound i e F.unmatched₁
  have wf := D.unmatched_bound i f F.unmatched₂
  exact pair_values i (F.unmatched₁ a) (F.unmatched₂ a) F.distinct
    (by exact (by linarith : w i e+w i f ≤ 2).trans (le_max_left _ _))
    (by exact (by linarith : w i (D.matched a)+w i e ≤ 1+price D a).trans (le_max_right _ _))
    (by exact (by linarith : w i (D.matched a)+w i f ≤ 1+price D a).trans (le_max_right _ _))

end EFX.Initial.Repair
