import EFX.Deletion
import Mathlib.GroupTheory.Perm.Basic

/-! Section 5, first pass. Each agent with a matched good priced at most `r`
takes a favorite available good exactly when equation (1) fails. -/

noncomputable section

namespace EFX.Initial

open Finset

variable {n m : ℕ} {w : Profile n m}

/-- A partial allocation records either an owner for a good or its presence in the pool. -/
abbrev Draft (n m : ℕ) := Fin m → Option (Fin n)

def slot (s : Draft n m) (i : Fin n) := univ.filter fun g => s g = some i
def pool (s : Draft n m) := univ.filter fun g => s g = none
def utility (w : Profile n m) (s : Draft n m) (i : Fin n) := value w i (slot s i)

@[simp] theorem mem_slot {s : Draft n m} {i : Fin n} {g : Fin m} :
    g ∈ slot s i ↔ s g = some i := by simp [slot]

@[simp] theorem mem_pool {s : Draft n m} {g : Fin m} :
    g ∈ pool s ↔ s g = none := by simp [pool]

theorem mem_pool_iff_unassigned (s : Draft n m) (g : Fin m) :
    g ∈ pool s ↔ ∀ i, g ∉ slot s i := by
  cases h : s g <;> simp [h]

/-- Permute the old owners by `σ`, then give the pool goods in `T` to `j`. -/
def give (s : Draft n m) (j : Fin n) (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin m)) : Draft n m :=
  fun g => if g ∈ T then some j else (s g).map σ

theorem give_pool (s : Draft n m) (j : Fin n) (σ : Equiv.Perm (Fin n)) (T : Finset (Fin m)) :
    pool (give s j σ T) = pool s \ T := by
  ext g
  by_cases h : g ∈ T <;> simp [give, pool, h]

theorem give_slot (s : Draft n m) (j : Fin n) (σ : Equiv.Perm (Fin n))
    {T : Finset (Fin m)} (hT : T ⊆ pool s) (k : Fin n) :
    slot (give s j σ T) k = (if k = j then T else ∅) ∪ slot s (σ.symm k) := by
  ext g
  by_cases hg : g ∈ T
  · have hnone := mem_pool.mp (hT hg)
    by_cases hk : k = j
    · subst k; simp [slot, give, hg, hnone]
    · simp [slot, give, hg, hk, Ne.symm hk, hnone]
  · cases ho : s g with
    | none => by_cases hk : k = j <;> simp [slot, give, hg, hk, ho]
    | some i =>
      by_cases hk : k = j <;> simp [slot, give, hg, hk, ho, Equiv.apply_eq_iff_eq_symm_apply]

variable [p : Parameters]

/-- With utility at least `b`, a good worth at most half the utility can be added. -/
theorem canAdd_of_twice_le {u x : ℝ} (hu : p.b ≤ u) (hx : 2 * x ≤ u) : CanAdd u x := by
  have hu0 : 0 ≤ u := le_trans zero_le_one (p.one_le_b.trans hu)
  have half : (1 / 2 : ℝ) ≤ p.r - 1 := by linarith [p.r_lower]
  exact canAdd_of_large hu (by linarith [mul_le_mul_of_nonneg_right half hu0])

/-- In the first pass each deletion leaves value at most `r` for every observer. -/
structure FirstPass (D : Matching w) (s : Draft n m) (visited : Finset (Fin n)) : Prop where
  assigned : ∀ i, D.matched i ∈ slot s i
  unvisited : ∀ i, i ∉ visited → slot s i = {D.matched i}
  trimBound : ∀ i j h, h ∈ slot s j → value w i ((slot s j).erase h) ≤ p.r
  small : ∀ i, utility w s i < p.b → slot s i = {D.matched i}
  addition : ∀ i ∈ visited, ∀ g ∈ pool s, CanAdd (utility w s i) (w i g)

theorem FirstPass.unmatched {D : Matching w} {s : Draft n m} {F : Finset (Fin n)}
    (P : FirstPass D s F) {g : Fin m} (hg : g ∈ pool s) : ∀ j, D.matched j ≠ g := by
  rintro j rfl
  exact (mem_pool_iff_unassigned s _).mp hg j (P.assigned j)

theorem FirstPass.lower {D : Matching w} {s : Draft n m} {F : Finset (Fin n)}
    (P : FirstPass D s F) (hw : ∀ i g, 0 ≤ w i g) (i : Fin n) : 1 ≤ utility w s i := by
  have h := value_mono hw i (singleton_subset_iff.mpr (P.assigned i))
  rw [value_singleton] at h
  exact (D.floor i).trans h

private theorem singleton_start (D : Matching w) : ∃ s : Draft n m, FirstPass D s ∅ := by
  classical
  let s : Draft n m := fun g => if h : ∃ j, D.matched j = g then some h.choose else none
  have eq_slot (i : Fin n) : slot s i = {D.matched i} := by
    ext g
    rw [mem_slot, mem_singleton]
    by_cases h : ∃ j, D.matched j = g
    · simp only [s, dif_pos h, Option.some.injEq]
      exact ⟨fun he => he ▸ h.choose_spec.symm, fun he => D.injective (h.choose_spec.trans he)⟩
    · simp only [s, dif_neg h, reduceCtorEq, false_iff]
      exact fun e => h ⟨i, e.symm⟩
  refine ⟨s, fun i => by simp [eq_slot], fun i _ => eq_slot i, ?_,
    fun i _ => eq_slot i, by simp⟩
  intro i j h hh
  rw [eq_slot] at hh ⊢
  obtain rfl := mem_singleton.mp hh
  simpa using p.r_nonneg

/-- A single visit either leaves the matched singleton in place or adds one favorite. -/
private theorem visit_low (D : Matching w) {s : Draft n m} {F : Finset (Fin n)}
    (P : FirstPass D s F) (j : Fin n) (hj : j ∉ F) (hprice : w j (D.matched j) ≤ p.r) :
    ∃ s', FirstPass D s' (insert j F) := by
  classical
  have single := P.unvisited j hj
  have own : utility w s j = w j (D.matched j) := by simp [utility, single]
  by_cases all : ∀ g ∈ pool s, CanAdd (utility w s j) (w j g)
  · refine ⟨s, P.assigned, fun i hi => P.unvisited i (fun h => hi (mem_insert_of_mem h)),
      P.trimBound, P.small, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact all
    · exact P.addition i hi
  push_neg at all
  obtain ⟨x, hx, hxBad⟩ := all
  obtain ⟨g, hg, hmax⟩ := (pool s).exists_max_image (w j) ⟨x, hx⟩
  have hgt : p.r * w j (D.matched j) < max p.b (w j (D.matched j)) + w j g := by
    unfold CanAdd at hxBad
    rw [own] at hxBad
    exact (lt_of_not_ge hxBad).trans_le (add_le_add_left (hmax x hx) _)
  have reaches : p.b ≤ w j (D.matched j) + w j g := by
    rcases le_total p.b (w j (D.matched j)) with he | he
    · rw [max_eq_right he] at hgt
      have hπ := mul_le_mul_of_nonneg_right p.one_le_r (zero_le_one.trans (D.floor j))
      linarith
    · rw [max_eq_left he] at hgt
      have hr := mul_le_mul_of_nonneg_left (D.floor j) p.r_nonneg
      linarith [p.twice_b, D.floor j]
  let s' := give s j (Equiv.refl _) {g}
  have hT : ({g} : Finset _) ⊆ pool s := singleton_subset_iff.mpr hg
  have sub : pool s' ⊆ pool s := by rw [show pool s' = _ from give_pool s j _ {g}]; exact sdiff_subset
  have pair : slot s' j = {D.matched j, g} := by
    simp [s', give_slot s j (Equiv.refl _) hT, single]
  have same (i) (hi : i ≠ j) : slot s' i = slot s i := by
    simp [s', give_slot s j (Equiv.refl _) hT, hi]
  have a_ne : D.matched j ≠ g := P.unmatched hg j
  have uj : utility w s' j = w j (D.matched j) + w j g := by
    simp [utility, pair, value, a_ne]
  have cost := D.unmatched_bound j g (P.unmatched hg)
  refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases he : i = j
    · subst i; simp [pair]
    · rw [same i he]; exact P.assigned i
  · intro i hi
    have ⟨he, hF⟩ := not_or.mp (fun h => hi (mem_insert.mpr h))
    rw [same i he]
    exact P.unvisited i hF
  · intro i k h hh
    by_cases he : k = j
    · subst k; rw [pair] at hh ⊢
      exact pair_deletion_le i _ _ p.r ((D.price_bound i j).trans hprice)
        ((D.unmatched_bound i g (P.unmatched hg)).trans p.one_le_r) p.r_nonneg h hh
    · rw [same k he] at hh ⊢
      exact P.trimBound i k h hh
  · intro i hi
    by_cases he : i = j
    · subst i; exact (hi.not_ge (uj.symm ▸ reaches)).elim
    · rw [same i he]
      exact P.small i (by simpa [utility, same i he] using hi)
  · intro i hi x hx
    rcases mem_insert.mp hi with rfl | hi
    · rw [uj]
      exact canAdd_of_twice_le reaches (by linarith [hmax x (sub hx), D.floor i])
    · have he : i ≠ j := fun h => hj (h ▸ hi)
      simpa [utility, same i he] using P.addition i hi x (sub hx)

/-- Visit the specified low-price agents in any order, once each. -/
theorem first_pass (D : Matching w) (F : Finset (Fin n))
    (prices : ∀ i ∈ F, w i (D.matched i) ≤ p.r) : ∃ s : Draft n m, FirstPass D s F := by
  classical
  induction F using Finset.induction_on with
  | empty => exact singleton_start D
  | @insert j F hj ih =>
    obtain ⟨s, P⟩ := ih (fun i hi => prices i (mem_insert_of_mem hi))
    exact visit_low D P j hj (prices j (mem_insert_self _ _))

end EFX.Initial
