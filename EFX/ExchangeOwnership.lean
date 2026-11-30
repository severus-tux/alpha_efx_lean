import EFX.FirstPass

/-! The owner maps for the three exchanges. Each statement lists all changed
bundles and gives the exact new pool. The historical owner keeps both of its
unmatched goods when its matched good is reassigned. -/

namespace EFX.Initial

open Finset

variable {n m : ℕ}

theorem install_native_pair (s : Draft n m) (i : Fin n) {a g : Fin m}
    (single : slot s i = {a}) (free : g ∈ pool s) :
    ∃ s', pool s' = (pool s).erase g ∧ slot s' i = {a,g} ∧
      ∀ k, k ≠ i → slot s' k = slot s k := by
  classical
  let s' := give s i (Equiv.refl _) {g}
  have subset : {g} ⊆ pool s := singleton_subset_iff.mpr free
  refine ⟨s', ?_, ?_, ?_⟩
  · ext x; simp [s', give_pool, and_comm]
  · simp [s', give_slot s i (Equiv.refl _) subset, single, pair_comm]
  · intro k different
    simp [s', give_slot s i (Equiv.refl _) subset, different]

theorem install_blocker_triple (s : Draft n m) (i k : Fin n) {a b g h : Fin m}
    (ik : i ≠ k) (si : slot s i = {a}) (sk : slot s k = {b})
    (fg : g ∈ pool s) (fh : h ∈ pool s) (gh : g ≠ h) :
    ∃ s', pool s' = ((pool s).erase g).erase h ∧ slot s' i = {b,g,h} ∧
      slot s' k = {a} ∧ ∀ t, t ≠ i → t ≠ k → slot s' t = slot s t := by
  classical
  let T : Finset (Fin m) := {g,h}
  let σ := Equiv.swap i k
  let s' := give s i σ T
  have second : h ∈ (pool s).erase g := mem_erase.mpr ⟨Ne.symm gh, fh⟩
  have subset : T ⊆ pool s := insert_subset fg (singleton_subset_iff.mpr (mem_of_mem_erase second))
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · ext x; simp [s', give_pool, T]; grind
  · ext x; simp [s', give_slot s i σ subset, σ, sk, T]
  · simp [s', give_slot s i σ subset, Ne.symm ik, σ, si]
  · intro t ti tk
    simp [s', give_slot s i σ subset, ti, σ, Equiv.swap_apply_of_ne_of_ne ti tk]

private def assign (s : Draft n m) (g : Fin m) (i : Fin n) : Draft n m :=
  fun x => if x = g then some i else s x

private theorem assign_pool (s : Draft n m) (g : Fin m) (i : Fin n) :
    pool (assign s g i) = (pool s).erase g := by
  ext x
  by_cases same : x = g <;> simp [mem_pool, assign, same]

private theorem assign_slot (s : Draft n m) (g : Fin m) (i j : Fin n) :
    slot (assign s g i) j = if j = i then insert g (slot s j) else (slot s j).erase g := by
  ext x
  by_cases same : x = g <;> by_cases eq : j = i <;>
    simp [mem_slot, assign, same, eq, Ne.symm, eq_comm]

theorem install_historical_swap (s : Draft n m) (i k j : Fin n) {a b l e f g : Fin m}
    (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j) (si : slot s i = {a}) (sk : slot s k = {b})
    (sj : slot s j = {l,e,f}) (le' : l ≠ e) (lf : l ≠ f) (fg : g ∈ pool s) :
    ∃ s', pool s' = (pool s).erase g ∧ slot s' i = {l,g} ∧ slot s' k = {a} ∧
      slot s' j = {b,e,f} ∧ ∀ t, t ≠ i → t ≠ k → t ≠ j → slot s' t = slot s t := by
  classical
  have oa : s a = some i := mem_slot.mp (si ▸ mem_singleton_self a)
  have ob : s b = some k := mem_slot.mp (sk ▸ mem_singleton_self b)
  have ol : s l = some j := mem_slot.mp (sj ▸ mem_insert_self _ _)
  have oe : s e = some j := mem_slot.mp (show e ∈ slot s j by simp [sj])
  have of' : s f = some j := mem_slot.mp (show f ∈ slot s j by simp [sj])
  have og := mem_pool.mp fg
  let s' := assign (assign (assign (assign s a k) b j) l i) g i
  refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [s', assign_pool, mem_erase, mem_pool]; grind
  · ext x; simp [s', assign_slot, si, ik, ij]; grind
  · ext x; simp [s', assign_slot, sk, Ne.symm ik, kj]; grind
  · ext x; simp [s', assign_slot, sj, Ne.symm ij, Ne.symm kj]; grind
  · intro t ti tk tj
    ext x; simp only [s', assign_slot, if_neg ti, if_neg tk, if_neg tj, mem_erase, mem_slot]; grind

end EFX.Initial
