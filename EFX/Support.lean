import EFX.Core
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! The positive-support reduction. A deficient set of agents can receive its
positive neighbors as singleton bundles. The complementary instance has a
matching saturating its agents on strictly positive edges. -/

namespace EFX
namespace Support

open scoped Classical

variable {I G : Type*} [Fintype I] [Fintype G]

noncomputable def neighbors (v : I → G → ℝ) (L : Finset I) : Finset G :=
  Finset.univ.filter fun g => ∃ i ∈ L, 0 < v i g

omit [Fintype I] in
@[simp] theorem mem_neighbors {v : I → G → ℝ} {L : Finset I} {g : G} :
    g ∈ neighbors v L ↔ ∃ i ∈ L, 0 < v i g := by simp [neighbors]

/-- Agent vertices reached by the alternating search from unmatched agents.
Each step goes forward on a positive nonmatching edge, then back along the
unique matching edge of its good. -/
inductive Reached (v : I → G → ℝ) (matched : Finset I) (F : matched ↪ G) : I → Prop
  | start (i : I) (free : i ∉ matched) : Reached v matched F i
  | step {i : I} (j : matched) (reach : Reached v matched F i)
      (different : i ≠ j.1) (edge : 0 < v i (F j)) : Reached v matched F j.1

noncomputable def reachedAgents (v : I → G → ℝ) (matched : Finset I) (F : matched ↪ G) :
    Finset I := Finset.univ.filter (Reached v matched F)

omit [Fintype G] in
@[simp] theorem mem_reachedAgents {v : I → G → ℝ} {matched : Finset I}
    {F : matched ↪ G} {i : I} : i ∈ reachedAgents v matched F ↔ Reached v matched F i := by
  simp [reachedAgents]

/-- The no-augmenting-path certificate from the maximum-cardinality matching
subroutine implies every property used in the algorithm's support reduction.
The frozen injection sends each good to its original matched partner. -/
theorem alternating_core (v : I → G → ℝ) (matched : Finset I) (F : matched ↪ G)
    (positive : ∀ j, 0 < v j.1 (F j))
    (noAugment : ∀ i, Reached v matched F i → ∀ g, 0 < v i g → ∃ j, F j = g) :
    let L := reachedAgents v matched F
    let T := neighbors v L
    (L = ∅ ∨ T.card < L.card) ∧
      ∃ (frozen : T ↪ L) (b : {i // i ∉ L} ↪ {g // g ∉ T}),
        (∀ g : T, ∃ j : matched, j.1 = (frozen g).1 ∧ F j = g.1) ∧
        (∀ i, 0 < v i.1 (b i).1) := by
  classical
  let L := reachedAgents v matched F
  let T := neighbors v L
  have inside (g : T) : ∃ j : matched, F j = g.1 ∧ j.1 ∈ L := by
    obtain ⟨i, hi, edge⟩ := mem_neighbors.mp g.property
    have ri := mem_reachedAgents.mp hi
    obtain ⟨j, hj⟩ := noAugment i ri g.1 edge
    refine ⟨j,hj,mem_reachedAgents.mpr ?_⟩
    by_cases same : i = j.1
    · exact same ▸ ri
    · exact Reached.step j ri same (hj ▸ edge)
  choose partner isPartner reached using inside
  let frozen : T ↪ L := {
    toFun := fun g => ⟨(partner g).1, reached g⟩
    inj' := by
      intro g h eq
      have p : partner g = partner h := Subtype.ext (congrArg (fun i : L => i.1) eq)
      exact Subtype.ext ((isPartner g).symm.trans (p ▸ isPartner h)) }
  have matchedOutside (i : {i // i ∉ L}) : i.1 ∈ matched := by
    by_contra free
    exact i.property (mem_reachedAgents.mpr (Reached.start i.1 free))
  let old (i : {i // i ∉ L}) : matched := ⟨i.1,matchedOutside i⟩
  have goodOutside (i : {i // i ∉ L}) : F (old i) ∉ T := by
    intro hg
    let g : T := ⟨F (old i),hg⟩
    have eq : partner g = old i := F.injective (isPartner g)
    have member := reached g
    rw [eq] at member
    exact i.property member
  let residual : {i // i ∉ L} ↪ {g // g ∉ T} := {
    toFun := fun i => ⟨F (old i),goodOutside i⟩
    inj' := by
      intro i j eq
      have bound := F.injective (congrArg (fun g : {g // g ∉ T} => g.1) eq)
      exact Subtype.ext (congrArg (fun k : matched => k.1) bound) }
  constructor
  · by_cases emp : L = ∅
    · exact Or.inl emp
    · apply Or.inr
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      have root {k : I} (h : Reached v matched F k) : ∃ z, z ∈ L ∧ z ∉ matched := by
        induction h with
        | start z free => exact ⟨z,mem_reachedAgents.mpr (Reached.start z free),free⟩
        | step _ _ _ _ ih => exact ih
      obtain ⟨z,hz,free⟩ := root (mem_reachedAgents.mp hi)
      have notSurj : ¬ Function.Surjective frozen := by
        intro surj
        obtain ⟨g,over⟩ := surj ⟨z,hz⟩
        have atz : (partner g).1 = z := congrArg Subtype.val over
        exact free (atz ▸ (partner g).property)
      simpa using Fintype.card_lt_of_injective_not_surjective frozen frozen.injective notSurj
  · exact ⟨frozen,residual,fun g => ⟨partner g,rfl,isPartner g⟩,fun i => positive (old i)⟩

/-- The support certificate produced by alternating reachability in the
paper. Maximizing Hall deficiency gives an independent proof of existence.
The strict deficiency alternative supplies an empty agent if the core is empty. -/
theorem exists_positive_core (v : I → G → ℝ) :
    ∃ L : Finset I, (L = ∅ ∨ (neighbors v L).card < L.card) ∧
      ∃ f : {i // i ∉ L} ↪ {g // g ∉ neighbors v L}, ∀ i, 0 < v i.1 (f i).1 := by
  classical
  let deficit (L : Finset I) : ℤ := L.card - (neighbors v L).card
  have choose : ∃ L : Finset I, (∀ S, deficit S ≤ deficit L) ∧
      (L = ∅ ∨ (neighbors v L).card < L.card) := by
    obtain ⟨L, _, maxL⟩ := Finset.exists_max_image Finset.univ deficit Finset.univ_nonempty
    by_cases h : (neighbors v L).card < L.card
    · exact ⟨L, fun S => maxL S (Finset.mem_univ _), Or.inr h⟩
    · refine ⟨∅, fun S => (maxL S (Finset.mem_univ _)).trans ?_, Or.inl rfl⟩
      have emp : neighbors v (∅ : Finset I) = ∅ := by ext; simp
      simp only [deficit, emp, Finset.card_empty, Nat.cast_zero, sub_zero]
      omega
  obtain ⟨L, maximal, size⟩ := choose
  let T := neighbors v L
  let agents := Function.Embedding.subtype (fun i : I => i ∉ L)
  let goods := Function.Embedding.subtype (fun g : G => g ∉ T)
  let rel (i : {i // i ∉ L}) (g : {g // g ∉ T}) := 0 < v i.1 g.1
  apply Exists.intro L
  refine ⟨size, ?_⟩
  have hall (S : Finset {i // i ∉ L}) :
      S.card ≤ (Finset.univ.filter fun g => ∃ i ∈ S, rel i g).card := by
    let U := S.map agents
    let V := (Finset.univ.filter fun g => ∃ i ∈ S, rel i g).map goods
    have disj : Disjoint L U := by
      apply Finset.disjoint_left.mpr
      intro i hi hU
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hU
      exact j.property hi
    have sub : neighbors v (L ∪ U) ⊆ T ∪ V := by
      intro g hg
      obtain ⟨i, hi, pos⟩ := mem_neighbors.mp hg
      by_cases ht : g ∈ T
      · exact Finset.mem_union_left _ ht
      · apply Finset.mem_union_right
        rcases Finset.mem_union.mp hi with hl | hu
        · exact (ht (mem_neighbors.mpr ⟨i, hl, pos⟩)).elim
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
          exact Finset.mem_map.mpr ⟨⟨g, ht⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, j, hj, pos⟩, rfl⟩
    have hbound := (Finset.card_le_card sub).trans (Finset.card_union_le T V)
    have hmax := maximal (L ∪ U)
    change (((L ∪ U).card : ℤ) - (neighbors v (L ∪ U)).card) ≤ (L.card : ℤ) - T.card at hmax
    rw [Finset.card_union_of_disjoint disj] at hmax
    dsimp [U, V] at hmax hbound
    simp only [Finset.card_map] at hmax hbound
    omega
  obtain ⟨f, hf, good⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  exact ⟨⟨f, hf⟩, good⟩

private noncomputable def fixedBundle (L : Finset I) (T : Finset G) (f : T ↪ L) (i : I) :
    Finset G := Finset.univ.filter fun g => ∃ hg : g ∈ T, (f ⟨g,hg⟩).1 = i

omit [Fintype I] in
private theorem fixed_mem {L : Finset I} {T : Finset G} {f : T ↪ L} {i : I} {g : G} :
    g ∈ fixedBundle L T f i ↔ ∃ hg : g ∈ T, (f ⟨g,hg⟩).1 = i := by simp [fixedBundle]

omit [Fintype I] in
private theorem fixed_small {L : Finset I} {T : Finset G} (f : T ↪ L) (i : I) :
    (fixedBundle L T f i).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro g hg h hh
  obtain ⟨hgt, hgi⟩ := fixed_mem.mp hg
  obtain ⟨hht, hhi⟩ := fixed_mem.mp hh
  exact congrArg Subtype.val (f.injective (Subtype.ext (hgi.trans hhi.symm)))

omit [Fintype G] in
private theorem erase_small [DecidableEq G] {S : Finset G} {g : G} (hg : g ∈ S)
    (small : S.card ≤ 1) :
    S.erase g = ∅ := by
  rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hg]
  omega

omit [Fintype I] in
/-- Glue any certified core allocation to the frozen singletons. In particular
this applies to the support partition computed by the paper's alternating search. -/
theorem glue_core [DecidableEq G] {α : ℝ} (v : I → G → ℝ) (hnn : ∀ i g, 0 ≤ v i g)
    (L : Finset I) (T : Finset G) (f : T ↪ L)
    (zero : ∀ i ∈ L, ∀ g ∉ T, v i g = 0)
    (core : {i // i ∉ L} → Finset {g // g ∉ T})
    (covers : ∀ g, ∃! i, g ∈ core i)
    (fair : ApproxEFX α (fun i g => v i.1 g.1) core) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧ ApproxEFX α v B := by
  classical
  let includeGood := Function.Embedding.subtype (fun g : G => g ∉ T)
  let B (i : I) := if hi : i ∈ L then fixedBundle L T f i
                    else (core ⟨i,hi⟩).map includeGood
  have fixed (i : I) (hi : i ∈ L) : B i = fixedBundle L T f i := dif_pos hi
  have free (i : I) (hi : i ∉ L) : B i = (core ⟨i,hi⟩).map includeGood := dif_neg hi
  have core_mem (i : I) (hi : i ∉ L) (g : G) :
      g ∈ B i ↔ ∃ hg : g ∉ T, (⟨g,hg⟩ : {g // g ∉ T}) ∈ core ⟨i,hi⟩ := by
    rw [free i hi, Finset.mem_map]
    exact ⟨fun ⟨⟨z,hz⟩, member, hzg⟩ => hzg ▸ ⟨hz,member⟩,
      fun ⟨hg, member⟩ => ⟨⟨g,hg⟩, member, rfl⟩⟩
  refine ⟨B, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ T
    · let owner := f ⟨g,hg⟩
      refine ⟨owner.1, ?_, ?_⟩
      · change g ∈ B owner.1
        rw [fixed _ owner.property, fixed_mem]
        exact ⟨hg, rfl⟩
      · intro i member
        change g ∈ B i at member
        by_cases hi : i ∈ L
        · rw [fixed _ hi, fixed_mem] at member
          exact member.choose_spec.symm
        · exact ((core_mem i hi g).mp member).choose hg |>.elim
    · obtain ⟨owner, ho, unique⟩ := covers ⟨g,hg⟩
      refine ⟨owner.1, (core_mem _ owner.property _).mpr ⟨hg,ho⟩, ?_⟩
      intro i member
      change g ∈ B i at member
      by_cases hi : i ∈ L
      · rw [fixed _ hi, fixed_mem] at member
        exact (hg member.choose).elim
      · obtain ⟨_, hm⟩ := (core_mem i hi g).mp member
        exact congrArg Subtype.val (unique ⟨i,hi⟩ hm)
  · intro i j g member
    have nonneg : 0 ≤ ∑ h ∈ B i, v i h := Finset.sum_nonneg (fun h _ => hnn i h)
    by_cases hj : j ∈ L
    · have hs : (B j).card ≤ 1 := (fixed j hj) ▸ fixed_small f j
      simpa [erase_small member hs] using nonneg
    · obtain ⟨hg, hm⟩ := (core_mem j hj g).mp member
      by_cases hi : i ∈ L
      · have emptyValue : ∑ h ∈ (B j).erase g, v i h = 0 := by
          apply Finset.sum_eq_zero
          intro h hh
          exact zero i hi h ((core_mem j hj h).mp (Finset.mem_of_mem_erase hh)).choose
        simpa [emptyValue] using nonneg
      · have comp := fair ⟨i,hi⟩ ⟨j,hj⟩ ⟨g,hg⟩ hm
        have eraseMap : (B j).erase g = ((core ⟨j,hj⟩).erase ⟨g,hg⟩).map includeGood := by
          rw [free j hj, Finset.map_erase]
          rfl
        simpa only [eraseMap, free i hi, Finset.sum_map, Function.Embedding.coe_subtype,
          includeGood] using comp

omit [Fintype I] in
/-- If the core is empty, all remaining goods are universally null. Give the
entire remainder to an unused agent, keeping all frozen bundles singletons. -/
theorem glue_empty_core [DecidableEq G] {α : ℝ} (v : I → G → ℝ) (hnn : ∀ i g, 0 ≤ v i g)
    (L : Finset I) (T : Finset G) (f : T ↪ L) (unused : I)
    (spare : ∀ g : T, (f g).1 ≠ unused) (zero : ∀ i g, g ∉ T → v i g = 0) :
    ∃ B : I → Finset G, (∀ g, ∃! i, g ∈ B i) ∧ ApproxEFX α v B := by
  classical
  let B (i : I) := if i = unused then Tᶜ else fixedBundle L T f i
  refine ⟨B, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ T
    · let owner := (f ⟨g,hg⟩).1
      refine ⟨owner, ?_, ?_⟩
      · change g ∈ B owner
        have howner : owner ≠ unused := spare ⟨g,hg⟩
        simp only [B, if_neg howner, fixed_mem]
        exact ⟨hg,rfl⟩
      · intro i member
        change g ∈ B i at member
        by_cases hi : i = unused
        · simp [B,hi,hg] at member
        · simp only [B, if_neg hi, fixed_mem] at member
          exact member.choose_spec.symm
    · refine ⟨unused, ?_, ?_⟩
      · simpa [B] using hg
      · intro i member
        by_contra hi
        change g ∈ B i at member
        simp only [B, if_neg hi, fixed_mem] at member
        exact hg member.choose
  · intro i j g member
    have nonneg : 0 ≤ ∑ h ∈ B i, v i h := Finset.sum_nonneg (fun h _ => hnn i h)
    by_cases hj : j = unused
    · have null : ∑ h ∈ (B j).erase g, v i h = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        apply zero i h
        simpa [B,hj] using Finset.mem_of_mem_erase hh
      simpa [null] using nonneg
    · have hs : (B j).card ≤ 1 := by simpa [B,hj] using fixed_small f j
      simpa [erase_small member hs] using nonneg

/-- A completion theorem on positively matchable, nonempty cores. -/
def CoreSolver (r : ℝ) : Prop :=
  ∀ {k h : ℕ} (v : Profile k h), 0 < k → k < h → (∀ i g, 0 ≤ v i g) →
    (b : Fin k ↪ Fin h) → (∀ i, 0 < v i (b i)) → ∃ X : Allocation k h, RateEFX r v X

end Support

private theorem exists_rateEFX_of_core_data (r : ℝ) (hr : 0 < r) (solve : Support.CoreSolver r)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hnn : ∀ i g, 0 ≤ V i g)
    (L : Finset (Fin n)) (size : L = ∅ ∨ (Support.neighbors V L).card < L.card)
    (f : (Support.neighbors V L) ↪ L)
    (b : {i // i ∉ L} ↪ {g // g ∉ Support.neighbors V L}) (positive : ∀ i, 0 < V i.1 (b i).1) :
    ∃ X : Allocation n m, RateEFX r V X := by
  classical
  let T := Support.neighbors V L
  have count : T.card ≤ L.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding f
  have zero (i : Fin n) (hi : i ∈ L) (g : Fin m) (hg : g ∉ T) : V i g = 0 :=
    le_antisymm (le_of_not_gt (fun pos => hg (Support.mem_neighbors.mpr ⟨i,hi,pos⟩))) (hnn i g)
  have full : ∃ B : Fin n → Finset (Fin m), (∀ g, ∃! i, g ∈ B i) ∧
      ApproxEFX (1/r) V B := by
    by_cases live : Nonempty {i : Fin n // i ∉ L}
    · let agents := Fintype.equivFin {i : Fin n // i ∉ L}
      let goods := Fintype.equivFin {g : Fin m // g ∉ T}
      let V' : Profile (Fintype.card {i : Fin n // i ∉ L}) (Fintype.card {g : Fin m // g ∉ T}) :=
        fun i g => V (agents.symm i).1 (goods.symm g).1
      let b' := agents.symm.toEmbedding.trans (b.trans goods.toEmbedding)
      have hpos (i) : 0 < V' i (b' i) := by
        change 0 < V (agents.symm i).1 (goods.symm (goods (b (agents.symm i)))).1
        rw [goods.symm_apply_apply]
        exact positive (agents.symm i)
      have hmany : Fintype.card {i : Fin n // i ∉ L} < Fintype.card {g : Fin m // g ∉ T} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
        simp only [Fintype.card_fin, Fintype.card_coe]
        have hL : L.card ≤ n := by simpa using Finset.card_le_univ L
        omega
      obtain ⟨Y, valid⟩ := solve V' (Fintype.card_pos_iff.mpr live) hmany
        (fun i g => hnn _ _) b' hpos
      let C (i : {i : Fin n // i ∉ L}) := (bundle Y (agents i)).map goods.symm.toEmbedding
      have member (i) (g) : g ∈ C i ↔ Y (goods g) = agents i := by
        change g ∈ (bundle Y (agents i)).map goods.symm.toEmbedding ↔ _
        rw [Finset.mem_map_equiv, mem_bundle]
        rfl
      apply Support.glue_core V hnn L T f zero C
      · intro g
        refine ⟨agents.symm (Y (goods g)), (member _ g).mpr (by simp), fun i hi => ?_⟩
        exact agents.injective (by simpa using ((member _ _).mp hi).symm)
      · intro i j h hh
        have comp := ((rateEFX_iff_approxEFX hr V' Y).mp valid) (agents i) (agents j)
          (goods h) (mem_bundle.mpr ((member j h).mp hh))
        have eraseMap : (C j).erase h = ((bundle Y (agents j)).erase (goods h)).map
            goods.symm.toEmbedding := by rw [Finset.map_erase]; simp [C]
        rw [eraseMap]
        change (1 / r) * (∑ g ∈ ((bundle Y (agents j)).erase (goods h)).map
          goods.symm.toEmbedding, V i.1 g.1) ≤
          ∑ g ∈ (bundle Y (agents i)).map goods.symm.toEmbedding, V i.1 g.1
        simp only [Finset.sum_map, Equiv.coe_toEmbedding]
        simpa only [V', agents.symm_apply_apply] using comp
    · have allL (i : Fin n) : i ∈ L := by by_contra hi; exact live ⟨⟨i,hi⟩⟩
      have hs : T.card < L.card := by
        rcases size with empty | small
        · have h := allL ⟨0,hn⟩
          simp [empty] at h
        · exact small
      have noSurj : ¬ Function.Surjective f := fun h =>
        (Nat.not_le_of_gt hs) (by simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective f h)
      obtain ⟨unused, spare⟩ : ∃ i : L, ∀ g : T, f g ≠ i := by
        by_contra! allHit
        exact noSurj allHit
      exact Support.glue_empty_core V hnn L T f unused.1
        (fun g he => spare g (Subtype.ext he)) (fun i g => zero i (allL i) g)
  obtain ⟨B, complete, fair⟩ := full
  obtain ⟨X, hX⟩ := exists_allocation_of_partition B
    (fun i j g hi hj => (complete g).unique hi hj)
    (fun g => (complete g).exists)
  refine ⟨X, (rateEFX_iff_approxEFX hr V X).mpr ?_⟩
  rwa [funext hX]

/-- Use the alternating search of the paper's maximum matching, with the
standard subroutine certificate that no reachable agent has a free neighbor. -/
theorem exists_rateEFX_from_support_matching (r : ℝ) (hr : 0 < r) (solve : Support.CoreSolver r)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hnn : ∀ i g, 0 ≤ V i g)
    (matched : Finset (Fin n)) (F : matched ↪ Fin m) (positive : ∀ j, 0 < V j.1 (F j))
    (noAugment : ∀ i, Support.Reached V matched F i → ∀ g, 0 < V i g → ∃ j, F j = g) :
    ∃ X : Allocation n m, RateEFX r V X := by
  obtain ⟨size,f,b,_partners,support⟩ := Support.alternating_core V matched F positive noAugment
  exact exists_rateEFX_of_core_data r hr solve V hn hm hnn
    (Support.reachedAgents V matched F) size f b support

/-- Solve the unrestricted nonnegative case by a positive core. This existence
version obtains a support certificate from Hall's theorem. -/
theorem exists_rateEFX_of_positive_core (r : ℝ) (hr : 0 < r) (solve : Support.CoreSolver r)
    {n m : ℕ} (V : Profile n m) (hn : 0 < n) (hm : n < m) (hnn : ∀ i g, 0 ≤ V i g) :
    ∃ X : Allocation n m, RateEFX r V X := by
  classical
  obtain ⟨L, size, b, positive⟩ := Support.exists_positive_core V
  have count : (Support.neighbors V L).card ≤ L.card := by
    rcases size with empty | small
    · simp [empty,Support.neighbors]
    · exact small.le
  let f : (Support.neighbors V L) ↪ L :=
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using count)).some
  exact exists_rateEFX_of_core_data r hr solve V hn hm hnn L size f b positive

end EFX
