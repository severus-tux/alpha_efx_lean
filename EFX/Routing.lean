import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Set.Insert

namespace EFX

/-! An ownership permutation along a directed path. Its endpoint receives the starting
slot. Every other moved owner receives the slot at the head of an outgoing arc. -/

private def RoutesIn {α : Type*} (R : α → α → Prop) (start : α) (S : Set α) : Prop :=
  ∀ k ∈ S, ∃ σ : Equiv.Perm α,
    σ k = start ∧ (∀ t, t ≠ k → σ t = t ∨ R t (σ t)) ∧ ∀ t ∉ S, σ t = t

private theorem routesIn_insert {α : Type*} {R : α → α → Prop} {start j k : α}
    {S : Set α} (routes : RoutesIn R start S) (hj : j ∈ S) (hk : k ∉ S)
    (edge : R j k) : RoutesIn R start (insert k S) := by
  classical
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · obtain ⟨σ, hend, hstep, hfix⟩ := routes j hj
    let τ := (Equiv.swap j q).trans σ
    have hother (t : α) (htj : t ≠ j) (htq : t ≠ q) : τ t = σ t := by
      simp [τ, Equiv.swap_apply_of_ne_of_ne htj htq]
    refine ⟨τ, ?_, ?_, ?_⟩
    · simpa [τ] using hend
    · intro t htq
      by_cases htj : t = j
      · subst t
        exact Or.inr (by simpa [τ, hfix q hk] using edge)
      · rw [hother t htj htq]
        exact hstep t htj
    · intro t ht
      have hts : t ∉ S := fun h => ht (Set.mem_insert_of_mem _ h)
      have htj : t ≠ j := fun h => hts (h ▸ hj)
      have htq : t ≠ q := fun h => ht (h ▸ Set.mem_insert q S)
      exact (hother t htj htq).trans (hfix t hts)
  · obtain ⟨σ, hend, hstep, hfix⟩ := routes q hq
    exact ⟨σ, hend, hstep, fun t ht => hfix t (fun h => ht (Set.mem_insert_of_mem _ h))⟩

/-- A directed walk admits a rerouting permutation, even if the walk repeats owners.
The proof keeps routes to all visited vertices and extends them only at a new vertex. -/
theorem exists_route_perm {α : Type*} {R : α → α → Prop} {i k : α}
    (h : Relation.ReflTransGen R i k) :
    ∃ σ : Equiv.Perm α, σ k = i ∧ ∀ t, t ≠ k → σ t = t ∨ R t (σ t) := by
  classical
  have inv : ∃ S : Set α, k ∈ S ∧ RoutesIn R i S := by
    induction h with
    | refl =>
      refine ⟨{i}, by simp, ?_⟩
      intro q hq
      have hqi : q = i := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨Equiv.refl _, rfl, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩
    | @tail j k _ edge ih =>
      obtain ⟨S, hj, routes⟩ := ih
      by_cases hk : k ∈ S
      · exact ⟨S, hk, routes⟩
      · exact ⟨insert k S, Set.mem_insert _ _, routesIn_insert routes hj hk edge⟩
  obtain ⟨S, hk, routes⟩ := inv
  obtain ⟨σ, hend, hstep, _⟩ := routes k hk
  exact ⟨σ, hend, hstep⟩

end EFX
