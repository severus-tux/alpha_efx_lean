import EFX.InitialData
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Deleting a good from a bundle with one low-price matched good and
at most two unmatched goods (Lemma 3.3). -/

namespace EFX

open Finset

variable {n m : ℕ} {w : Profile n m}

private theorem value_le_count (i : Fin n) (T : Finset (Fin m)) (k : ℕ)
    (hk : T.card ≤ k) {x : ℝ} (hx : 0 ≤ x) (hb : ∀ g ∈ T, w i g ≤ x) :
    value w i T ≤ (k : ℝ) * x := by
  calc
    value w i T ≤ ∑ _g ∈ T, x := Finset.sum_le_sum hb
    _ = (T.card : ℝ) * x := by simp
    _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hx

/-- When we delete the matched good, two unmatched goods can remain.
When we delete an unmatched good, at most one remains alongside the matched good. -/
theorem cheap_deletions [p : Parameters] (D : Matching w) (j : Fin n) (hprice : w j (D.matched j) < p.b)
    (T : Finset (Fin m)) (hcard : T.card ≤ 2)
    (hfree : ∀ g ∈ T, ∀ k, D.matched k ≠ g) (i : Fin n) (h : Fin m)
    (hh : h ∈ insert (D.matched j) T) :
    value w i ((insert (D.matched j) T).erase h) ≤ p.b + 1 ∧
    ∀ u : ℝ, 1 ≤ u → (∀ g ∈ T, CanAdd u (w i g)) →
      value w i ((insert (D.matched j) T).erase h) ≤ p.r * u := by
  have ha : D.matched j ∉ T := fun ht => hfree _ ht j rfl
  have hmatched := (D.price_bound i j).trans_lt hprice
  have hgoods (g) (hg : g ∈ T) := D.unmatched_bound i g (hfree g hg)
  rcases mem_insert.mp hh with rfl | hT
  · rw [erase_insert ha]
    constructor
    · have H := value_le_count i T 2 hcard (by norm_num : (0:ℝ) ≤ 1) hgoods
      norm_num at H
      linarith [p.one_le_b]
    · intro u hu hbound
      have hu0 : 0 ≤ u := by linarith
      have H := value_le_count i T 2 hcard (x := (p.r - 1) * u) (mul_nonneg p.c_nonneg hu0)
        (fun g hg => ((canAdd_iff _ _).mp (hbound g hg)).2)
      push_cast at H
      nlinarith [mul_le_mul_of_nonneg_right p.r_upper hu0]
  · have hne : D.matched j ≠ h := hfree h hT j
    have hc : (T.erase h).card ≤ 1 := by rw [card_erase_of_mem hT]; omega
    rw [erase_insert_of_ne hne, value_insert w i (fun hg => ha (mem_of_mem_erase hg))]
    constructor
    · have := value_le_count i (T.erase h) 1 hc (by norm_num : (0:ℝ) ≤ 1)
        (fun g hg => hgoods g (mem_of_mem_erase hg))
      norm_num at this
      linarith
    · intro u hu hbound
      have hru : p.r ≤ p.r * u := by simpa using mul_le_mul_of_nonneg_left hu p.r_nonneg
      have H := value_le_count i (T.erase h) 1 hc (x := p.r * u - p.b)
        (sub_nonneg.mpr (p.b_le_r.trans hru))
        (fun g hg => by linarith [((canAdd_iff _ _).mp (hbound g (mem_of_mem_erase hg))).1])
      push_cast at H
      linarith

/-- Each deletion from a pair leaves one good (or the empty set). -/
theorem pair_deletion_le (i : Fin n) (a g : Fin m) (L : ℝ)
    (ha : w i a ≤ L) (hg : w i g ≤ L) (hL : 0 ≤ L) :
    ∀ h ∈ ({a, g} : Finset _), value w i (({a, g} : Finset _).erase h) ≤ L := by
  intro h hh
  by_cases he : a = g
  · subst g
    have eq : h = a := by simpa using hh
    subst h
    simpa using hL
  · rcases mem_insert.mp hh with rfl | hm
    · simpa [he] using hg
    · obtain rfl := mem_singleton.mp hm
      simpa [erase_insert_of_ne he] using ha

end EFX
