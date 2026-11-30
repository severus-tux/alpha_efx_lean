import EFX.Core
import EFX.Parameters

/-! Unit-normalized matching data and the guarantees of the two passes. -/

noncomputable section

namespace EFX

variable {n m : ℕ} [p : Parameters]

/-- The insertion inequality, checked from the perspective of one observer. -/
def CanAdd (u x : ℝ) : Prop := max p.b u + x ≤ p.r * u

theorem canAdd_iff (u x : ℝ) :
    CanAdd u x ↔ p.b + x ≤ p.r * u ∧ x ≤ (p.r - 1) * u := by
  unfold CanAdd
  rw [← max_add_add_right, max_le_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

theorem canAdd_mono {u u' x : ℝ} (hu : u ≤ u') (hx : CanAdd u x) : CanAdd u' x := by
  obtain ⟨hb, hc⟩ := (canAdd_iff _ _).mp hx
  exact (canAdd_iff _ _).mpr
    ⟨hb.trans (mul_le_mul_of_nonneg_left hu p.r_nonneg),
     hc.trans (mul_le_mul_of_nonneg_left hu p.c_nonneg)⟩

theorem canAdd_of_large {u x : ℝ} (hu : p.b ≤ u) (hx : x ≤ (p.r - 1) * u) :
    CanAdd u x := by
  unfold CanAdd
  rw [max_eq_right hu]
  linarith

theorem canAdd_at_q {u x : ℝ} (hu : p.q ≤ u) (hx : x ≤ 1) : CanAdd u x :=
  canAdd_of_large (p.b_le_q.trans hu)
    (hx.trans (p.unmatched_at_q.trans (mul_le_mul_of_nonneg_left hu p.c_nonneg)))

theorem canAdd_at_d {price z u x : ℝ} (hz : p.Watches price z)
    (hu : p.receiving price z ≤ u) (hx : x ≤ p.remainingCap price z) : CanAdd u x :=
  canAdd_of_large ((p.b_le_d hz).trans hu)
    (hx.trans ((p.s_le_cd hz).trans (mul_le_mul_of_nonneg_left hu p.c_nonneg)))

/-- A matching together with the three price comparisons of equation (2).
The price of `matched i` is its value to agent `i`. -/
structure Matching (w : Profile n m) where
  matched : Fin n → Fin m
  injective : Function.Injective matched
  floor : ∀ i, 1 ≤ w i (matched i)
  price_bound : ∀ i j, w i (matched j) ≤ w j (matched j)
  unmatched_bound : ∀ i g, (∀ j, matched j ≠ g) → w i g ≤ 1

/-- The initial partial allocation from the two passes in Section 5.
In `remaining`, the condition on `g` says that no bundle contains it.
An exceptional row values each other pool good strictly below the initial
utility threshold minus the value of its exceptional good. -/
structure InitialAllocation {w : Profile n m} (D : Matching w) where
  B : Fin n → Finset (Fin m)
  disjoint : ∀ i j g, g ∈ B i → g ∈ B j → i = j
  assigned : ∀ i, ∃ j, D.matched i ∈ B j
  deletion : ∀ i j h, h ∈ B j → value w i ((B j).erase h) ≤ p.r * value w i (B i)
  trimBound : ∀ i j h, h ∈ B j → value w i ((B j).erase h) ≤ p.b + 1
  lower : ∀ i, 1 ≤ value w i (B i)
  small : ∀ i, value w i (B i) < p.b → B i = {D.matched i}
  remaining : ∀ i, (∀ g, (∀ j, g ∉ B j) → CanAdd (value w i (B i)) (w i g)) ∨
    (B i = {D.matched i} ∧ p.r < w i (D.matched i) ∧ w i (D.matched i) < p.q ∧
      ∃ g, (∀ j, g ∉ B j) ∧ (p.r - 1) * value w i (B i) < w i g ∧
        ∀ h, (∀ j, h ∉ B j) → h ≠ g → w i h < p.s (w i g))

/-- The additional pass refines the original seed from each watcher's own matched
price. Its smaller residual bound and its initial deletion allowance are recorded
separately. The initial allowance is only used for rows with a surviving name. -/
structure RepairedAllocation {w : Profile n m} (D : Matching w) extends InitialAllocation D where
  repaired : ∀ i g, (∀ j, g ∉ B j) → ¬ CanAdd (value w i (B i)) (w i g) →
    (∀ h, (∀ j, h ∉ B j) → h ≠ g → w i h < p.remainingCap (w i (D.matched i)) (w i g)) ∧
    ∀ j h, h ∈ B j → value w i ((B j).erase h) ≤ p.initialBudget (w i (D.matched i))

end EFX
