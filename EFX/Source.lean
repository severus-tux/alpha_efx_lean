import EFX.Routing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! Source components and transfers along simple paths (Section 3). -/

namespace EFX

structure Source {I : Type*} (R : I → I → Prop) (C : Finset I) : Prop where
  nonempty : C.Nonempty
  incoming : ∀ {i j}, j ∈ C → R i j → i ∈ C
  reaches : ∀ {i j}, i ∈ C → j ∈ C → Relation.ReflTransGen R i j

/-- Select a vertex with a smallest predecessor set. Every vertex in that set
has exactly the same predecessor set. -/
theorem exists_source {I : Type*} [Fintype I] [Nonempty I] (R : I → I → Prop) :
    ∃ C : Finset I, Source R C := by
  classical
  let pred (i : I) := Finset.univ.filter (fun j => Relation.ReflTransGen R j i)
  have mem_pred (i j : I) : j ∈ pred i ↔ Relation.ReflTransGen R j i := by
    simp [pred]
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
    (fun i : I => (pred i).card) Finset.univ_nonempty
  have equalPred (j : I) (hj : j ∈ pred a) : pred j = pred a := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      exact (mem_pred _ _).2 (((mem_pred _ _).1 hk).trans ((mem_pred _ _).1 hj))
    · exact ha j (Finset.mem_univ j)
  refine ⟨pred a, ⟨⟨a, (mem_pred a a).2 .refl⟩, ?_, ?_⟩⟩
  · intro i j hj hij
    exact (mem_pred _ _).2 ((Relation.ReflTransGen.single hij).trans ((mem_pred _ _).1 hj))
  · intro i j hi hj
    exact (mem_pred j i).1 (by rwa [equalPred j hj])

namespace Source

variable {I : Type*} {R : I → I → Prop} {C : Finset I}

/-- A path to the source component has no vertex outside the component. -/
private theorem restrict_path (src : Source R C) {i k : I} (p : Relation.ReflTransGen R i k) :
    k ∈ C → Relation.ReflTransGen (fun x y => x ∈ C ∧ R x y) i k := by
  induction p with
  | refl => exact fun _ => .refl
  | tail _ edge ih =>
    intro hk
    have hj := src.incoming hk edge
    exact (ih hj).tail ⟨hj, edge⟩

/-- Close a path from `i` to `k` by returning the old slot of `i` to `k`.
Every nonterminal owner that moves follows an arc inside the component. -/
theorem route (src : Source R C) {i k : I} (hi : i ∈ C) (hk : k ∈ C) :
    ∃ σ : Equiv.Perm I, σ k = i ∧ ∀ t, t ≠ k → σ t = t ∨ (t ∈ C ∧ R t (σ t)) :=
  EFX.exists_route_perm (src.restrict_path (src.reaches hi hk) hk)

/-- Every vertex in a nonsingleton strongly connected component has an incoming
arc from a vertex of the same component. -/
theorem pred (src : Source R C) (hmany : ∃ a ∈ C, ∃ b ∈ C, a ≠ b) {b : I}
    (hb : b ∈ C) : ∃ t ∈ C, R t b := by
  obtain ⟨k, hk, hkb⟩ := Finset.exists_mem_ne (Finset.one_lt_card.mpr hmany) b
  rcases (src.reaches hk hb).cases_tail with h | ⟨t, _, he⟩
  · exact (hkb h.symm).elim
  · exact ⟨t, src.incoming hb he, he⟩

end Source

end EFX
