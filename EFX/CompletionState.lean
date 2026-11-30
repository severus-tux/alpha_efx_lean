import EFX.InitialData
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! An agent's role specifies whether they belong to A, are untracked with
utility below `b`, or still track a designated exceptional good. -/

namespace EFX.Completion

variable [p : Parameters] {n m : ℕ} {w : Profile n m}

structure Data (w : Profile n m) where
  matching : Matching w
  residual : Finset (Fin m)
  initialException : Fin n → Option (Fin m)
  nonneg : ∀ i g, 0 ≤ w i g
  unmatched : ∀ g ∈ residual, ∀ i, matching.matched i ≠ g

/-- The fixed matched price of an observer. -/
noncomputable abbrev Data.price (D : Data w) (i : Fin n) := w i (D.matching.matched i)

inductive Role (G : Type) where
  | inA
  | belowThreshold
  | tracked (good : G)
  deriving DecidableEq

structure State (n m : ℕ) where
  bundle : Fin n → Finset (Fin m)
  role : Fin n → Role (Fin m)

def utility (w : Profile n m) (s : State n m) (i : Fin n) : ℝ :=
  value w i (s.bundle i)

def outsideA (s : State n m) (g : Fin m) : Prop :=
  ∀ i, g ∈ s.bundle i → s.role i ≠ .inA

def unassigned (s : State n m) (g : Fin m) : Prop :=
  ∀ i, g ∉ s.bundle i

def untracked (s : State n m) (i : Fin n) : Prop :=
  ∀ e, s.role i ≠ .tracked e

/-- The three admissibility conditions of the completion section, including the
utility lower bound following from each agent's role. -/
structure Valid (D : Data w) (s : State n m) : Prop where
  unique : ∀ i j g, g ∈ s.bundle i → g ∈ s.bundle j → i = j
  coversFixedGoods : ∀ g, g ∉ D.residual → ∃ i, g ∈ s.bundle i
  lower : ∀ i, 1 ≤ utility w s i
  paid : ∀ i j h, h ∈ s.bundle j → value w i ((s.bundle j).erase h) ≤ p.r * utility w s i
  holdsMatched : ∀ i, s.role i ≠ .inA →
    D.matching.matched i ∈ s.bundle i ∧
      ∀ h ∈ s.bundle i, h ≠ D.matching.matched i → h ∈ D.residual
  inA : ∀ i, s.role i = .inA → p.b ≤ utility w s i
  belowThreshold : ∀ i, s.role i = .belowThreshold → utility w s i < p.b
  addition : ∀ i, untracked s i → ∀ h ∈ D.residual, outsideA s h → CanAdd (utility w s i) (w i h)
  tracked : ∀ i e, s.role i = .tracked e →
    e ∈ D.residual ∧ p.r < w i (D.matching.matched i) ∧ w i (D.matching.matched i) < p.q ∧
    utility w s i < p.q ∧ (∀ h ∈ D.residual, h ≠ e → w i h < p.remainingCap (D.price i) (w i e)) ∧
    ∀ j, e ∉ s.bundle j → ∀ h ∈ s.bundle j, value w i ((s.bundle j).erase h) ≤ p.deletionBudget (D.price i) (w i e)
  named : ∀ i e, s.role i = .tracked e → D.initialException i = some e
  trackedRange : ∀ i e, s.role i = .tracked e → p.Watches (D.price i) (w i e)

def agentsInA (s : State n m) : Finset (Fin n) :=
  Finset.univ.filter fun i => s.role i = .inA

/-- Membership in A is equivalent to being untracked with utility at least `b`. -/
theorem inA_iff {D : Data w} {s : State n m} (v : Valid D s) (i : Fin n) :
    s.role i = .inA ↔ untracked s i ∧ p.b ≤ utility w s i := by
  constructor
  · intro hi
    exact ⟨by simp [untracked, hi], v.inA i hi⟩
  · rintro ⟨off, high⟩
    cases hi : s.role i with
    | inA => rfl
    | belowThreshold => exact (not_lt_of_ge high (v.belowThreshold i hi)).elim
    | tracked e => exact (off e hi).elim

def assignedGoods (s : State n m) : Finset (Fin m) :=
  Finset.univ.filter fun g => ∃ i, g ∈ s.bundle i

def totalUtility (w : Profile n m) (s : State n m) : ℝ := ∑ i, utility w s i

omit p in
@[simp] theorem mem_agentsInA (s : State n m) (i : Fin n) :
    i ∈ agentsInA s ↔ s.role i = .inA := by simp [agentsInA]

omit p in
@[simp] theorem mem_assignedGoods (s : State n m) (g : Fin m) :
    g ∈ assignedGoods s ↔ ∃ i, g ∈ s.bundle i := by simp [assignedGoods]

/-- The three successive maxima are the size of A, the number of assigned
goods, and the sum of utilities. -/
structure Extremal (D : Data w) (s : State n m) : Prop where
  rows : ∀ t, Valid D t → (agentsInA t).card ≤ (agentsInA s).card
  goods : ∀ t, Valid D t → (agentsInA s).card ≤ (agentsInA t).card →
    (assignedGoods t).card ≤ (assignedGoods s).card
  welfare : ∀ t, Valid D t → (agentsInA s).card ≤ (agentsInA t).card →
    (assignedGoods s).card ≤ (assignedGoods t).card → totalUtility w t ≤ totalUtility w s

private instance finiteRole (G : Type) [Finite G] : Finite (Role G) :=
  Finite.of_injective (fun r : Role G => match r with
    | .inA => (none : Option (Option G))
    | .belowThreshold => some none
    | .tracked g => some (some g)) (by
      intro r q h
      cases r <;> cases q <;> simp_all)

private instance finiteState (n m : ℕ) : Finite (State n m) :=
  Finite.of_injective (fun s : State n m => (s.bundle, s.role)) (by
    intro s t h
    cases s
    cases t
    simpa using h)

/-- There are finitely many bundle assignments and role assignments. Starting
from one admissible state, maximize each of the three quantities in order. -/
theorem exists_extremal {D : Data w} {seed : State n m} (v : Valid D seed) :
    ∃ s, Valid D s ∧ Extremal D s := by
  classical
  letI := Fintype.ofFinite (State n m)
  let A := Finset.univ.filter (Valid D)
  have inA (s : State n m) : s ∈ A ↔ Valid D s := by simp [A]
  obtain ⟨x, hx, maxRows⟩ := A.exists_max_image (fun s => (agentsInA s).card)
    ⟨seed, (inA seed).2 v⟩
  let B := A.filter fun s => (agentsInA x).card ≤ (agentsInA s).card
  have inB (s : State n m) : s ∈ B ↔ s ∈ A ∧ (agentsInA x).card ≤ (agentsInA s).card :=
    Finset.mem_filter
  obtain ⟨y, hy, maxGoods⟩ := B.exists_max_image (fun s => (assignedGoods s).card)
    ⟨x, (inB x).2 ⟨hx, le_rfl⟩⟩
  let C := B.filter fun s => (assignedGoods y).card ≤ (assignedGoods s).card
  have inC (s : State n m) : s ∈ C ↔ s ∈ B ∧ (assignedGoods y).card ≤ (assignedGoods s).card :=
    Finset.mem_filter
  obtain ⟨z, hz, maxWelfare⟩ := C.exists_max_image (totalUtility w)
    ⟨y, (inC y).2 ⟨hy, le_rfl⟩⟩
  obtain ⟨hzB, hyz⟩ := (inC z).1 hz
  obtain ⟨hzA, hxz⟩ := (inB z).1 hzB
  refine ⟨z, (inA z).1 hzA, ?_⟩
  constructor
  · intro t vt
    exact (maxRows t ((inA t).2 vt)).trans hxz
  · intro t vt hrow
    exact (maxGoods t ((inB t).2 ⟨(inA t).2 vt, hxz.trans hrow⟩)).trans hyz
  · intro t vt hrow hgoods
    exact maxWelfare t ((inC t).2 ⟨(inB t).2 ⟨(inA t).2 vt, hxz.trans hrow⟩, hyz.trans hgoods⟩)

end EFX.Completion
