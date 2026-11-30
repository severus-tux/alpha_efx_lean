import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! An allocation names exactly one owner for every good. Each EFX comparison removes
a specified good, including a good worth zero to the observer. -/

namespace EFX

abbrev Profile (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Allocation (n m : ℕ) := Fin m → Fin n

variable {n m : ℕ}

def value (V : Profile n m) (i : Fin n) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, V i g

def bundle (X : Allocation n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => X g = i

@[simp] theorem mem_bundle {X : Allocation n m} {i : Fin n} {g : Fin m} :
    g ∈ bundle X i ↔ X g = i := by simp [bundle]

/-- Definition 3.1. For a partial allocation `B` and a factor `0 < α ≤ 1`,
check every observer, every bundle and every good in that bundle. -/
def ApproxEFX {I G : Type*} [DecidableEq G] (α : ℝ) (v : I → G → ℝ)
    (B : I → Finset G) : Prop :=
  ∀ i j, ∀ h ∈ B j, α * (∑ g ∈ (B j).erase h, v i g) ≤ ∑ g ∈ B i, v i g

/-- The comparison at reciprocal factor `r`, with a complete owner map. -/
def RateEFX (r : ℝ) (V : Profile n m) (X : Allocation n m) : Prop :=
  ∀ i j, ∀ g ∈ bundle X j,
    value V i ((bundle X j).erase g) ≤ r * value V i (bundle X i)

theorem rateEFX_iff_approxEFX {r : ℝ} (hr : 0 < r) (V : Profile n m) (X : Allocation n m) :
    RateEFX r V X ↔ ApproxEFX (1 / r) V (bundle X) := by
  have ratio (x y : ℝ) : x ≤ r * y ↔ (1 / r) * x ≤ y := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hr, mul_comm y r]
  exact ⟨fun h i j g hg => (ratio _ _).1 (h i j g hg),
    fun h i j g hg => (ratio _ _).2 (h i j g hg)⟩

theorem value_nonneg {V : Profile n m} (hV : ∀ i g, 0 ≤ V i g)
    (i : Fin n) (S : Finset (Fin m)) : 0 ≤ value V i S :=
  Finset.sum_nonneg fun g _ => hV i g

theorem value_mono {V : Profile n m} (hV : ∀ i g, 0 ≤ V i g)
    (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : value V i S ≤ value V i T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun g _ _ => hV i g

@[simp] theorem value_empty (V : Profile n m) (i : Fin n) : value V i ∅ = 0 := by
  simp [value]

@[simp] theorem value_singleton (V : Profile n m) (i : Fin n) (g : Fin m) :
    value V i {g} = V i g := by simp [value]

theorem value_insert (V : Profile n m) (i : Fin n) {g : Fin m} {S : Finset (Fin m)}
    (hg : g ∉ S) : value V i (insert g S) = V i g + value V i S :=
  Finset.sum_insert hg

theorem exists_allocation_of_partition (B : Fin n → Finset (Fin m))
    (hu : ∀ i j g, g ∈ B i → g ∈ B j → i = j) (hc : ∀ g, ∃ i, g ∈ B i) :
    ∃ X : Allocation n m, ∀ i, bundle X i = B i := by
  classical
  let X : Allocation n m := fun g => (hc g).choose
  have hX (g : Fin m) : g ∈ B (X g) := (hc g).choose_spec
  refine ⟨X, fun i => Finset.ext fun g => ?_⟩
  rw [mem_bundle]
  exact ⟨fun h => h ▸ hX g, fun h => hu _ _ _ (hX g) h⟩

theorem value_scale (V : Profile n m) (s : Fin n → ℝ) (i : Fin n)
    (S : Finset (Fin m)) :
    value (fun j g => s j * V j g) i S = s i * value V i S := by
  simp only [value, Finset.mul_sum]

theorem rateEFX_scale_iff (r : ℝ) (V : Profile n m) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (X : Allocation n m) :
    RateEFX r (fun i g => s i * V i g) X ↔ RateEFX r V X := by
  unfold RateEFX
  simp only [value_scale]
  constructor <;> intro h i j g hg <;> specialize h i j g hg
  · rw [mul_left_comm r] at h
    exact (mul_le_mul_iff_right₀ (hs i)).mp h
  · rw [mul_left_comm r]
    exact (mul_le_mul_iff_right₀ (hs i)).mpr h

end EFX
