import EFX.Core
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The sparse multiplicative Bellman--Ford inner loop for positive-product
matching. Each round reads an immutable previous vector. The counter records
one inspection per directed residual edge; comparisons use exact real values. -/

namespace EFX.AugmentingPaths

structure Arc (d : ℕ) where
  tail : Fin d
  head : Fin d
  gain : ℝ

variable {d : ℕ}

private noncomputable def update (old current : Vector ℝ d) (e : Arc d) : Vector ℝ d :=
  current.set e.head.val (max (current.get e.head) (old.get e.tail * e.gain))

private theorem read_update (old current : Vector ℝ d) (e : Arc d) (j : Fin d) :
    (update old current e).get j =
      if j = e.head then max (current.get j) (old.get e.tail * e.gain) else current.get j := by
  by_cases hj : j = e.head
  · subst j
    simp [update,Vector.get]
  · have diff : e.head.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [update,Vector.get,hj,diff]

/-- A single pass through the edge list, preserving all earlier improvements
made in this round while using only old scores as path prefixes. -/
noncomputable def sweep (old : Vector ℝ d) (current : Vector ℝ d) :
    List (Arc d) → Vector ℝ d × ℕ
  | [] => (current,0)
  | e :: rest =>
    let next := sweep old (update old current e) rest
    (next.1, next.2 + 1)

theorem sweep_scans (old current : Vector ℝ d) (edges : List (Arc d)) :
    (sweep old current edges).2 = edges.length := by
  induction edges generalizing current with
  | nil => rfl
  | cons e rest ih => simp [sweep,ih]

private theorem sweep_le (old current : Vector ℝ d) (edges : List (Arc d)) (j : Fin d) (z : ℝ) :
    (sweep old current edges).1.get j ≤ z ↔ current.get j ≤ z ∧
      ∀ e ∈ edges, e.head = j → old.get e.tail * e.gain ≤ z := by
  induction edges generalizing current with
  | nil => simp [sweep]
  | cons e rest ih =>
    change (sweep old (update old current e) rest).1.get j ≤ z ↔ _
    rw [ih, read_update]
    simp only [List.forall_mem_cons]
    by_cases h : j = e.head
    · subst j
      simp [and_assoc]
    · simp [h,Ne.symm h]

private theorem sweep_attains (old current : Vector ℝ d) (edges : List (Arc d)) (j : Fin d) :
    let v := (sweep old current edges).1.get j
    v = current.get j ∨ ∃ e ∈ edges, e.head = j ∧ v = old.get e.tail * e.gain := by
  induction edges generalizing current with
  | nil => exact Or.inl rfl
  | cons e rest ih =>
    change (sweep old (update old current e) rest).1.get j = current.get j ∨ _
    rcases ih (update old current e) with stayed | ⟨f, hf, leaf, value⟩
    · rw [read_update] at stayed
      by_cases hj : j = e.head
      · rw [if_pos hj] at stayed
        rcases le_total (old.get e.tail * e.gain) (current.get j) with le | ge
        · exact Or.inl (stayed.trans (max_eq_left le))
        · exact Or.inr ⟨e,List.mem_cons_self,hj.symm,stayed.trans (max_eq_right ge)⟩
      · exact Or.inl (stayed.trans (if_neg hj))
    · exact Or.inr ⟨f,List.mem_cons_of_mem e hf,leaf,value⟩

/-- Tabulate successive rounds, recording the total number of edge inspections. -/
noncomputable def labels (seed : Vector ℝ d) (edges : List (Arc d)) : ℕ → Vector ℝ d × ℕ
  | 0 => (seed,0)
  | t+1 =>
    let prev := labels seed edges t
    let next := sweep prev.1 prev.1 edges
    (next.1, prev.2 + next.2)

theorem labels_scans (seed : Vector ℝ d) (edges : List (Arc d)) (t : ℕ) :
    (labels seed edges t).2 = t * edges.length := by
  induction t with
  | zero => simp [labels]
  | succ t ih => simp [labels,ih,sweep_scans,Nat.succ_mul]

/-- A labelled walk of at most t edges, multiplying each directed edge gain
into the seed value at its starting vertex. -/
inductive WalkScore (seed : Vector ℝ d) (edges : List (Arc d)) : ℕ → Fin d → ℝ → Prop
  | initial (j : Fin d) : WalkScore seed edges 0 j (seed.get j)
  | keep {t j x} : WalkScore seed edges t j x → WalkScore seed edges (t+1) j x
  | extend {t x} (e : Arc d) (member : e ∈ edges) :
      WalkScore seed edges t e.tail x → WalkScore seed edges (t+1) e.head (x*e.gain)

/-- The tabulated score is attained and dominates every walk in the length
budget, including in the presence of tied and unreachable vertices. -/
theorem labels_exact (seed : Vector ℝ d) (edges : List (Arc d)) (hn : ∀ e ∈ edges, 0 ≤ e.gain)
    (t : ℕ) (j : Fin d) :
    WalkScore seed edges t j ((labels seed edges t).1.get j) ∧
      ∀ x, WalkScore seed edges t j x → x ≤ (labels seed edges t).1.get j := by
  induction t generalizing j with
  | zero =>
    refine ⟨.initial j, ?_⟩
    intro x p
    cases p
    exact le_rfl
  | succ t ih =>
    let old := (labels seed edges t).1
    let result := (sweep old old edges).1
    change WalkScore seed edges (t+1) j (result.get j) ∧ _
    have upper (j) := (sweep_le old old edges j (result.get j)).mp le_rfl
    constructor
    · rcases sweep_attains old old edges j with stay | ⟨e,he,endpt,attain⟩
      · exact stay ▸ WalkScore.keep (ih j).1
      · subst j
        exact attain ▸ WalkScore.extend e he (ih e.tail).1
    · intro x path
      cases path with
      | keep p => exact ((ih _).2 _ p).trans (upper _).1
      | extend e he p =>
        exact (mul_le_mul_of_nonneg_right ((ih _).2 _ p) (hn e he)).trans ((upper _).2 e he rfl)

variable {n m : ℕ}

private noncomputable def residualArc (V : Profile n m) (F : Fin n → Option (Fin m))
    (pair : Fin n × Fin m) : Arc (n+m) :=
  let i := pair.1
  let g := pair.2
  if F i = some g then ⟨Fin.natAdd n g,Fin.castAdd m i,(V i g)⁻¹⟩
  else ⟨Fin.castAdd m i,Fin.natAdd n g,V i g⟩

/-- A positive agent--good pair contributes just one arc, reversed and
reciprocally weighted if the current matching uses it. -/
noncomputable def residualEdges (V : Profile n m) (F : Fin n → Option (Fin m)) :
    List (Arc (n+m)) := by
  classical
  exact ((Finset.univ.filter fun p : Fin n × Fin m => 0 < V p.1 p.2).toList).map (residualArc V F)

/-- Free agents start at one and all other vertices start at zero. -/
def freeSeeds (F : Fin n → Option (Fin m)) : Vector ℝ (n+m) :=
  Vector.ofFn (Fin.addCases (fun i => if F i = none then 1 else 0) (fun _ => 0))

theorem residualEdges_length (V : Profile n m) (F : Fin n → Option (Fin m)) :
    (residualEdges V F).length ≤ n*m := by
  classical
  simpa [residualEdges] using
    (Finset.univ.filter fun p : Fin n × Fin m => 0 < V p.1 p.2).card_le_univ

theorem residualEdges_positive (V : Profile n m) (F : Fin n → Option (Fin m))
    (e : Arc (n+m)) (he : e ∈ residualEdges V F) : 0 < e.gain := by
  classical
  obtain ⟨p,member,rfl⟩ := List.mem_map.mp he
  have pos : 0 < V p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_toList.mp member)).2
  by_cases h : F p.1 = some p.2 <;> simp [residualArc,h,pos]

/-- At any terminal vertex, including a free good, these are exactly the
maximum scores of the residual walks up to the simple-path length cutoff. -/
theorem residual_maximum (V : Profile n m) (F : Fin n → Option (Fin m)) (j : Fin (n+m)) :
    let seed := freeSeeds F
    let es := residualEdges V F
    let t := n+m-1
    let best := (labels seed es t).1.get j
    WalkScore seed es t j best ∧ ∀ x, WalkScore seed es t j x → x ≤ best :=
  labels_exact _ _ (fun e he => (residualEdges_positive V F e he).le) _ _

/-- Scan counts for the matching snapshots just before each augmentation. -/
noncomputable def augmentationScans (V : Profile n m) (stages : List (Fin n → Option (Fin m))) : ℕ :=
  (stages.map fun F => (labels (freeSeeds F) (residualEdges V F) (n+m-1)).2).sum

theorem augmentationScans_le (V : Profile n m) (stages : List (Fin n → Option (Fin m)))
    (len : stages.length ≤ n) (hm : n ≤ m) : augmentationScans V stages ≤ 2*n^2*m^2 := by
  have each (F : Fin n → Option (Fin m)) :
      (labels (freeSeeds F) (residualEdges V F) (n+m-1)).2 ≤ (n+m)*(n*m) := by
    rw [labels_scans]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (residualEdges_length V F)
  have bound (xs : List (Fin n → Option (Fin m))) :
      augmentationScans V xs ≤ xs.length * ((n+m)*(n*m)) := by
    induction xs with
    | nil => simp [augmentationScans]
    | cons F xs ih =>
      change _ + augmentationScans V xs ≤ (xs.length+1)*_
      exact (Nat.add_le_add (each F) ih).trans_eq (by ring)
  calc
    _ ≤ stages.length * ((n+m)*(n*m)) := bound _
    _ ≤ n*((2*m)*(n*m)) := Nat.mul_le_mul len (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

def matchedCount (F : Fin n → Option (Fin m)) : ℕ :=
  (Finset.univ.filter fun i => (F i).isSome).card

/-- Successive augmentations start from an incomplete matching and strictly
increase its cardinality. These two facts alone bound the number of calls. -/
theorem stages_length_le (stages : List (Fin n → Option (Fin m)))
    (incomplete : ∀ F ∈ stages, matchedCount F < n)
    (advance : stages.Pairwise fun F H => matchedCount F < matchedCount H) :
    stages.length ≤ n := by
  classical
  have sorted : (stages.map matchedCount).Pairwise (· < ·) := List.pairwise_map.mpr advance
  have nodup : (stages.map matchedCount).Nodup := sorted.imp (fun h => Nat.ne_of_lt h)
  have sub : (stages.map matchedCount).toFinset ⊆ Finset.range n := by
    intro k hk
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_range.mpr (incomplete F hF)
  simpa only [List.toFinset_card_of_nodup nodup,List.length_map,Finset.card_range] using
    Finset.card_le_card sub

theorem augmentationScans_of_progress (V : Profile n m) (stages : List (Fin n → Option (Fin m)))
    (incomplete : ∀ F ∈ stages, matchedCount F < n)
    (advance : stages.Pairwise fun F H => matchedCount F < matchedCount H) (hm : n ≤ m) :
    augmentationScans V stages ≤ 2*n^2*m^2 :=
  augmentationScans_le V stages (stages_length_le _ incomplete advance) hm

end EFX.AugmentingPaths
