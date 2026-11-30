import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Basic

/-! The directed multiplicative walks used in the matching-and-rescaling lemma.
A walk is stored from its terminal vertex backwards, so adding its last edge is
list cons. A rotation on a simple cycle assigns each owner the successor's good. -/

namespace EFX.MatchingPaths

open Finset

variable {I : Type*}

/-- The initial vertex of a walk ending at `x` with the listed predecessors. -/
noncomputable def start : I → List I → I
  | x, [] => x
  | _, y :: l => start y l

/-- Product of the edge weights of the walk, or one for the trivial walk. -/
noncomputable def weight (W : I → I → ℝ) : I → List I → ℝ
  | _, [] => 1
  | x, y :: l => W y x * weight W y l

private lemma start_append (x : I) (a b : List I) :
    start x (a ++ b) = start (start x a) b := by
  induction a generalizing x with
  | nil => rfl
  | cons y a ih => exact ih y

private lemma weight_append (W : I → I → ℝ) (x : I) (a b : List I) :
    weight W x (a ++ b) = weight W x a * weight W (start x a) b := by
  induction a generalizing x with
  | nil => simp [start, weight]
  | cons y a ih => simp [start, weight, ih, mul_assoc]

private lemma weight_nonneg (W : I → I → ℝ) (hn : ∀ x y, 0 ≤ W x y) (x : I) (l : List I) :
    0 ≤ weight W x l := by
  induction l generalizing x with
  | nil => exact zero_le_one
  | cons y l ih => exact mul_nonneg (hn y x) (ih y)

variable [Fintype I] [DecidableEq I]

/-- Closing a simple path gives an ownership permutation. Its contribution
away from the path's endpoint is exactly the product on the open path. -/
private theorem path_permutation (W : I → I → ℝ) (diagonal : ∀ x, W x x = 1)
    (x : I) (l : List I) (simple : (x :: l).Nodup) :
    ∃ σ : Equiv.Perm I, (∀ t ∉ x :: l, σ t = t) ∧ σ x = start x l ∧
      (∏ t ∈ univ.erase x, W t (σ t)) = weight W x l := by
  classical
  induction l generalizing x with
  | nil => exact ⟨Equiv.refl _, by simp, rfl, by simp [weight, diagonal]⟩
  | cons y l ih =>
    obtain ⟨hx, simple'⟩ := List.nodup_cons.mp simple
    have hxy : x ≠ y := fun heq => hx (by simp [heq])
    obtain ⟨σ, outside, endpoint, prod⟩ := ih y simple'
    let σ' := (Equiv.swap x y).trans σ
    have fixed : σ x = x := outside x hx
    have yedge : σ' y = x := by simp [σ', fixed]
    have elsewhere (t : I) (htx : t ≠ x) (hty : t ≠ y) : σ' t = σ t := by
      simp [σ', Equiv.swap_apply_of_ne_of_ne htx hty]
    refine ⟨σ', ?_, ?_, ?_⟩
    · intro t ht
      have htx : t ≠ x := fun h => ht (List.mem_cons.mpr (.inl h))
      have hrest : t ∉ y :: l := fun h => ht (List.mem_cons.mpr (.inr h))
      have hty : t ≠ y := fun h => hrest (List.mem_cons.mpr (.inl h))
      exact (elsewhere t htx hty).trans (outside t hrest)
    · simpa [σ', start] using endpoint
    · have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.symm, mem_univ _⟩
      have hx' : x ∈ univ.erase y := mem_erase.mpr ⟨hxy, mem_univ _⟩
      have same_tail : (∏ t ∈ (univ.erase x).erase y, W t (σ' t)) =
          ∏ t ∈ (univ.erase y).erase x, W t (σ t) := by
        rw [erase_right_comm]
        apply prod_congr rfl
        intro t ht
        obtain ⟨htx, hty⟩ := mem_erase.mp ht
        rw [elsewhere t htx (mem_erase.mp hty).1]
      have erase_x : (∏ t ∈ (univ.erase y).erase x, W t (σ t)) =
          ∏ t ∈ univ.erase y, W t (σ t) := by
        simpa [fixed, diagonal] using (mul_prod_erase (univ.erase y) (fun t => W t (σ t)) hx')
      calc
        (∏ t ∈ univ.erase x, W t (σ' t)) =
            W y (σ' y) * ∏ t ∈ (univ.erase x).erase y, W t (σ' t) :=
              (mul_prod_erase _ _ hy).symm
        _ = W y x * weight W y l := by rw [yedge, same_tail, erase_x, prod]
        _ = weight W x (y :: l) := rfl

/-- Reassigning the goods around a simple cycle rules out cycle weight above one. -/
theorem cycle_le_one (W : I → I → ℝ) (diagonal : ∀ x, W x x = 1)
    (optimal : ∀ σ : Equiv.Perm I, (∏ t, W t (σ t)) ≤ 1)
    (x : I) (l : List I) (simple : (x :: l).Nodup) : weight W x (l ++ [x]) ≤ 1 := by
  obtain ⟨σ, _, endpoint, prod⟩ := path_permutation W diagonal x l simple
  calc
    weight W x (l ++ [x]) = weight W x l * W x (start x l) := by rw [weight_append]; simp [weight]
    _ = (∏ t ∈ univ.erase x, W t (σ t)) * W x (σ x) := by rw [prod, endpoint]
    _ = ∏ t, W t (σ t) := prod_erase_mul _ _ (mem_univ x)
    _ ≤ 1 := optimal σ

/-- `q j` is attained on a simple path to `j`, dominates all walks to `j`, and
satisfies the edge inequality obtained by extending a maximizing walk. -/
theorem exists_walk_potential_nonneg (W : I → I → ℝ) (hn : ∀ i j, 0 ≤ W i j)
    (diagonal : ∀ x, W x x = 1) (optimal : ∀ σ : Equiv.Perm I, (∏ t, W t (σ t)) ≤ 1) :
    ∃ q : I → ℝ, (∀ j, ∃ l, (j :: l).Nodup ∧ weight W j l = q j) ∧
      (∀ j l, weight W j l ≤ q j) ∧ ∀ i j, q i * W i j ≤ q j := by
  classical
  let paths (j : I) := univ.filter (fun l : {l : List I // l.Nodup} => j ∉ l.val)
  let empty : {l : List I // l.Nodup} := ⟨[], by simp⟩
  have nonempty (j : I) : (paths j).Nonempty := ⟨empty, by simp [paths, empty]⟩
  choose best member largest using fun j =>
    exists_max_image (paths j) (fun l => weight W j l.val) (nonempty j)
  let q (j : I) := weight W j (best j).val
  have best_simple (j : I) : (j :: (best j).val).Nodup :=
    List.nodup_cons.mpr ⟨(mem_filter.mp (member j)).2, (best j).property⟩
  have bounded_simple (j : I) (l : List I) (h : (j :: l).Nodup) : weight W j l ≤ q j :=
    largest j ⟨l, h.tail⟩ (mem_filter.mpr ⟨mem_univ _, (List.nodup_cons.mp h).1⟩)
  have edge (i j : I) : q i * W i j ≤ q j := by
    let l := i :: (best i).val
    have hd : l.Nodup := best_simple i
    have extended : q i * W i j = weight W j l := by simp [weight, l, q, mul_comm]
    rw [extended]
    by_cases hj : j ∈ l
    · obtain ⟨front, back, split⟩ := List.append_of_mem hj
      have hdistinct : (front ++ j :: back).Nodup := split ▸ hd
      have hf : (j :: front).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.Nodup.of_append_left hdistinct⟩
        exact fun h => (List.disjoint_of_nodup_append hdistinct) h (by simp)
      have hcycle := cycle_le_one W diagonal optimal j front hf
      calc
        weight W j l = weight W j (front ++ [j]) * weight W j back := by
          rw [split, show front ++ j :: back = (front ++ [j]) ++ back by simp, weight_append]
          simp [start_append, start]
        _ ≤ 1 * weight W j back := mul_le_mul_of_nonneg_right hcycle (weight_nonneg W hn j back)
        _ ≤ q j := by simpa using bounded_simple j back (List.Nodup.of_append_right hdistinct)
    · exact bounded_simple j l (List.nodup_cons.mpr ⟨hj, hd⟩)
  have bounded (j : I) (l : List I) : weight W j l ≤ q j := by
    induction l generalizing j with
    | nil => exact bounded_simple j [] (by simp)
    | cons i l ih =>
      calc
        weight W j (i :: l) = weight W i l * W i j := by rw [weight, mul_comm]
        _ ≤ q i * W i j := mul_le_mul_of_nonneg_right (ih i) (hn i j)
        _ ≤ q j := edge i j
  exact ⟨q, fun j => ⟨_, best_simple j, rfl⟩, bounded, edge⟩

/-- The strictly positive version of the walk-potential lemma. -/
theorem exists_walk_potential (W : I → I → ℝ) (pos : ∀ i j, 0 < W i j)
    (diagonal : ∀ x, W x x = 1) (optimal : ∀ σ : Equiv.Perm I, (∏ t, W t (σ t)) ≤ 1) :
    ∃ q : I → ℝ, (∀ j, ∃ l, (j :: l).Nodup ∧ weight W j l = q j) ∧
      (∀ j l, weight W j l ≤ q j) ∧ ∀ i j, q i * W i j ≤ q j :=
  exists_walk_potential_nonneg W (fun i j => (pos i j).le) diagonal optimal

/-- One row of the synchronous maximum-product path dynamic program. -/
noncomputable def potentialRound [Nonempty I] (W : I → I → ℝ) : ℕ → I → ℝ
  | 0, _ => 1
  | t+1, j => max (potentialRound W t j)
      (univ.sup' univ_nonempty (fun i => potentialRound W t i * W i j))

/-- After |I|−1 rounds the table contains all optimal path weights, including
at vertices reached by paths with zero-weight edges. -/
theorem potentialRound_exact [Nonempty I] (W : I → I → ℝ) (hn : ∀ i j, 0 ≤ W i j)
    (diag : ∀ i, W i i = 1) (best : ∀ σ : Equiv.Perm I, (∏ i, W i (σ i)) ≤ 1) :
    let prices := potentialRound W (Fintype.card I - 1)
    (∀ j l, weight W j l ≤ prices j) ∧ (∀ i j, prices i * W i j ≤ prices j) := by
  obtain ⟨q, attained, upper, edge⟩ := exists_walk_potential_nonneg W hn diag best
  have below (t : ℕ) (j : I) : potentialRound W t j ≤ q j := by
    induction t generalizing j with
    | zero => exact upper j []
    | succ t ih =>
      apply max_le (ih _)
      exact sup'_le _ _ fun i _ => (mul_le_mul_of_nonneg_right (ih i) (hn i j)).trans (edge i j)
  have step (t : ℕ) (j : I) : potentialRound W t j ≤ potentialRound W (t+1) j :=
    le_max_left _ _
  have walks (j : I) (l : List I) : weight W j l ≤ potentialRound W l.length j := by
    induction l generalizing j with
    | nil => exact le_rfl
    | cons i l ih =>
      calc
        _ = weight W i l * W i j := by rw [weight, mul_comm]
        _ ≤ potentialRound W l.length i * W i j := mul_le_mul_of_nonneg_right (ih i) (hn i j)
        _ ≤ potentialRound W (l.length+1) j :=
          (le_sup' (fun z => potentialRound W l.length z * W z j) (mem_univ i)).trans (le_max_right _ _)
  have exactPrice (j : I) : potentialRound W (Fintype.card I - 1) j = q j := by
    apply le_antisymm (below _ _)
    obtain ⟨l, simple, eq⟩ := attained j
    have card : (j :: l).length ≤ Fintype.card I := by
      simpa only [List.toFinset_card_of_nodup simple] using (j :: l).toFinset.card_le_univ
    have length : l.length ≤ Fintype.card I - 1 := by simp only [List.length_cons] at card; omega
    rw [← eq]
    exact (walks j l).trans ((monotone_nat_of_le_succ (fun t => step t j)) length)
  simp only [exactPrice]
  exact ⟨upper, edge⟩

/-- The tabulated price algorithm for the padded graph. Each round reads a
single immutable vector and writes one entry per vertex of the next vector. -/
noncomputable def priceTable {m : ℕ} [Nonempty (Fin m)] (W : Fin m → Fin m → ℝ) :
    ℕ → Vector ℝ m
  | 0 => Vector.replicate m 1
  | t+1 =>
    let old := priceTable W t
    Vector.ofFn fun j => max (old.get j)
      (univ.sup' univ_nonempty (fun i => old.get i * W i j))

theorem priceTable_get {m : ℕ} [Nonempty (Fin m)] (W : Fin m → Fin m → ℝ)
    (t : ℕ) (j : Fin m) : (priceTable W t).get j = potentialRound W t j := by
  induction t generalizing j with
  | zero => simp [priceTable, potentialRound, Vector.get]
  | succ t ih =>
    have entry (i : Fin m) : (priceTable W t)[i.val] = potentialRound W t i := ih i
    simp [priceTable, potentialRound, Vector.get, entry]

end EFX.MatchingPaths
