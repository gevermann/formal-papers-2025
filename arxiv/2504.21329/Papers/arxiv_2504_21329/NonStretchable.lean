module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.NonStretchableDefs
public import Papers.arxiv_2504_21329.NonStretchableCurved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Straight-Line Lower Bound for the Non-Stretchable Drawing (Section 3, Lemma `lem:nonstretchable`)

Proves `nsReebGraph_straightLine_crossingCount_ge` (`≥ 16` crossings for every straight-line
drawing of `nsReebGraph`) and `exists_nonstretchable_reebDrawing` (Lemma `lem:nonstretchable`,
`main.tex:490-496`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

private theorem nsReebGraph_a_ordered_of_le (D : ReebDrawing nsReebGraph)
    (hle : D.crossingCount ≤ (15 : ℕ)) :
    StrictMono (fun i : Fin 5 ↦ D.xPos (.a i)) ∨ StrictAnti (fun i : Fin 5 ↦ D.xPos (.a i)) := by
  have hpc : D.pairCrossingCount ≤ 15 := by
    have h1 := le_trans (D.pairCrossingCount_le_crossingCount) hle
    exact_mod_cast h1
  -- Show there exists `c : Fin 16` whose `L_bot` copy has zero internal crossings.
  have hex : ∃ c : Fin 16,
      (∀ i j : Fin 4, i ≠ j →
        ¬ D.EdgePairCrosses s(s(.a i.castSucc, .botU c i), s(.a j.castSucc, .botU c j))) ∧
      (∀ i j : Fin 4, i ≠ j →
        ¬ D.EdgePairCrosses s(s(.botU c i, .a i.succ), s(.botU c j, .a j.succ))) ∧
      (∀ i j : Fin 4,
        ¬ D.EdgePairCrosses s(s(.a i.castSucc, .botU c i), s(.botU c j, .a j.succ))) := by
    by_contra hnone
    rw [not_exists] at hnone
    -- Each `c : Fin 16` has an internal crossing pair `p c ∈ D.pairCrossingSet` mentioning `botU
    -- c`.
    have hpick : ∀ c : Fin 16, ∃ p ∈ D.pairCrossingSet,
        ∃ i₁ i₂ : Fin 4, ∃ j₁ j₂ : Fin 5,
          p = s(s(.botU c i₁, .a j₁), s(.botU c i₂, .a j₂)) := by
      intro c
      have hc0 := hnone c
      simp only [not_and_or, not_forall, Classical.not_not] at hc0
      rcases hc0 with ⟨i, j, _, hc⟩ | ⟨i, j, _, hc⟩ | ⟨i, j, hc⟩
      · refine ⟨s(s(.botU c i, .a i.castSucc), s(.botU c j, .a j.castSucc)), ?_,
          i, j, i.castSucc, j.castSucc, rfl⟩
        simpa [ReebDrawing.mem_pairCrossingSet_iff, Sym2.eq_swap] using hc
      · exact ⟨s(s(.botU c i, .a i.succ), s(.botU c j, .a j.succ)),
          ReebDrawing.mem_pairCrossingSet_iff.mpr hc, i, j, i.succ, j.succ, rfl⟩
      · refine ⟨s(s(.botU c i, .a i.castSucc), s(.botU c j, .a j.succ)), ?_,
          i, j, i.castSucc, j.succ, rfl⟩
        have heq : s(s(NSVert.a i.castSucc, NSVert.botU c i), s(NSVert.botU c j, NSVert.a j.succ)) =
            s(s(NSVert.botU c i, NSVert.a i.castSucc), s(NSVert.botU c j, NSVert.a j.succ)) := by
          rw [Sym2.eq_swap (a := NSVert.a i.castSucc)]
        rw [← heq]
        exact ReebDrawing.mem_pairCrossingSet_iff.mpr hc
    choose p hp hspec using hpick
    have hinj : Function.Injective p := by
      intro c₁ c₂ heq
      obtain ⟨i₁, i₂, j₁, j₂, hp₁⟩ := hspec c₁
      obtain ⟨i₃, i₄, j₃, j₄, hp₂⟩ := hspec c₂
      rw [hp₁, hp₂] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        rcases Sym2.eq_iff.mp hA with ⟨hB, _⟩ | ⟨hB, _⟩ <;> cases hB
      all_goals rfl
    have hcard : 16 ≤ D.pairCrossingCount := by
      rw [ReebDrawing.pairCrossingCount_eq_ncard]
      have h1 : (Set.range p).ncard = 16 := by
        rw [Set.ncard_range_of_injective hinj]; simp
      rw [← h1]
      exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hp) (Set.toFinite _)
    omega
  obtain ⟨c, hnoL, hnoR, _⟩ := hex
  exact uncrossed_zigzag_strictMono_or_strictAnti D NSVert.a (NSVert.botU c)
    (yA := 0) (yU := -((c.val : ℝ) + 1))
    (ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) c.val]))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
    (fun i ↦ Or.inr (Or.inl rfl)) (fun i ↦ Or.inl (Or.inr rfl)) hnoL hnoR

/-- Helper: symmetrically, `D.crossingCount ≤ 15` locks `D.xPos ∘ NSVert.b`. -/
private theorem nsReebGraph_b_ordered_of_le (D : ReebDrawing nsReebGraph)
    (hle : D.crossingCount ≤ (15 : ℕ)) :
    StrictMono (fun i : Fin 5 ↦ D.xPos (.b i)) ∨ StrictAnti (fun i : Fin 5 ↦ D.xPos (.b i)) := by
  have hpc : D.pairCrossingCount ≤ 15 := by
    have h1 := le_trans (D.pairCrossingCount_le_crossingCount) hle
    exact_mod_cast h1
  have hex : ∃ c : Fin 16,
      (∀ i j : Fin 4, i ≠ j →
        ¬ D.EdgePairCrosses s(s(.b i.castSucc, .topU c i), s(.b j.castSucc, .topU c j))) ∧
      (∀ i j : Fin 4, i ≠ j →
        ¬ D.EdgePairCrosses s(s(.topU c i, .b i.succ), s(.topU c j, .b j.succ))) ∧
      (∀ i j : Fin 4,
        ¬ D.EdgePairCrosses s(s(.b i.castSucc, .topU c i), s(.topU c j, .b j.succ))) := by
    by_contra hnone
    rw [not_exists] at hnone
    have hpick : ∀ c : Fin 16, ∃ p ∈ D.pairCrossingSet,
        ∃ i₁ i₂ : Fin 4, ∃ j₁ j₂ : Fin 5,
          p = s(s(.b j₁, .topU c i₁), s(.b j₂, .topU c i₂)) := by
      intro c
      have hc0 := hnone c
      simp only [not_and_or, not_forall, Classical.not_not] at hc0
      rcases hc0 with ⟨i, j, _, hc⟩ | ⟨i, j, _, hc⟩ | ⟨i, j, hc⟩
      · exact ⟨s(s(.b i.castSucc, .topU c i), s(.b j.castSucc, .topU c j)),
          ReebDrawing.mem_pairCrossingSet_iff.mpr hc, i, j, i.castSucc, j.castSucc, rfl⟩
      · refine ⟨s(s(.b i.succ, .topU c i), s(.b j.succ, .topU c j)), ?_,
          i, j, i.succ, j.succ, rfl⟩
        simpa [ReebDrawing.mem_pairCrossingSet_iff, Sym2.eq_swap] using hc
      · refine ⟨s(s(.b i.castSucc, .topU c i), s(.b j.succ, .topU c j)), ?_,
          i, j, i.castSucc, j.succ, rfl⟩
        have heq : s(s(NSVert.b i.castSucc, NSVert.topU c i), s(NSVert.topU c j, NSVert.b j.succ)) =
            s(s(NSVert.b i.castSucc, NSVert.topU c i), s(NSVert.b j.succ, NSVert.topU c j)) := by
          rw [Sym2.eq_swap (a := NSVert.topU c j)]
        rw [← heq]
        exact ReebDrawing.mem_pairCrossingSet_iff.mpr hc
    choose p hp hspec using hpick
    have hinj : Function.Injective p := by
      intro c₁ c₂ heq
      obtain ⟨i₁, i₂, j₁, j₂, hp₁⟩ := hspec c₁
      obtain ⟨i₃, i₄, j₃, j₄, hp₂⟩ := hspec c₂
      rw [hp₁, hp₂] at heq
      rcases Sym2.eq_iff.mp heq with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
        rcases Sym2.eq_iff.mp hA with ⟨_, hB⟩ | ⟨hB, _⟩ <;> cases hB
      all_goals rfl
    have hcard : 16 ≤ D.pairCrossingCount := by
      rw [ReebDrawing.pairCrossingCount_eq_ncard]
      have h1 : (Set.range p).ncard = 16 := by
        rw [Set.ncard_range_of_injective hinj]; simp
      rw [← h1]
      exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hp) (Set.toFinite _)
    omega
  obtain ⟨c, hnoL, hnoR, _⟩ := hex
  exact uncrossed_zigzag_strictMono_or_strictAnti D NSVert.b (NSVert.topU c)
    (yA := 2) (yU := 2 + ((c.val : ℝ) + 1))
    (ne_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) c.val]))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
    (fun i ↦ Or.inl (Or.inl rfl)) (fun i ↦ Or.inr (Or.inr rfl)) hnoL hnoR

/-- Helper: two 2-segment paths sharing height interval `[y₀, y₂]` with middle vertices at `y₁`
must cross if they swap order between `y₀` and `y₂`. -/
private theorem twoStep_cross {V : Type*} {R : ReebGraph V} (D : ReebDrawing R)
    {a₁ m₁ b₁ a₂ m₂ b₂ : V} {y₀ y₁ y₂ : ℝ} (hy01 : y₀ < y₁) (hy12 : y₁ < y₂)
    (ha₁ : R.height a₁ = y₀) (hm₁ : R.height m₁ = y₁) (hb₁ : R.height b₁ = y₂)
    (ha₂ : R.height a₂ = y₀) (hm₂ : R.height m₂ = y₁) (hb₂ : R.height b₂ = y₂)
    (h1a : R.graph.Adj a₁ m₁) (h1b : R.graph.Adj m₁ b₁)
    (h2a : R.graph.Adj a₂ m₂) (h2b : R.graph.Adj m₂ b₂)
    (hm_ne : m₁ ≠ m₂)
    (hlt : D.xPos a₁ < D.xPos a₂) (hgt : D.xPos b₂ < D.xPos b₁) :
    D.EdgePairCrosses s(s(a₁, m₁), s(a₂, m₂)) ∨ D.EdgePairCrosses s(s(m₁, b₁), s(m₂, b₂)) := by
  have hxm_ne : D.xPos m₁ ≠ D.xPos m₂ :=
    D.xPos_ne_of_height_eq hm_ne (hm₁.trans hm₂.symm)
  rcases lt_or_gt_of_ne hxm_ne with hm_lt | hm_gt
  · right
    have hne : s(m₁, b₁) ≠ s(m₂, b₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hm_ne h'
      · linarith [congrArg R.height h']
    have hsub₁ : Icc y₁ y₂ ⊆ Icc (R.lo m₁ b₁) (R.hi m₁ b₁) := by
      rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, hm₁, hb₁, min_eq_left hy12.le,
        max_eq_right hy12.le]
    have hsub₂ : Icc y₁ y₂ ⊆ Icc (R.lo m₂ b₂) (R.hi m₂ b₂) := by
      rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, hm₂, hb₂, min_eq_left hy12.le,
        max_eq_right hy12.le]
    have h1l : D.xEdge h1b y₁ = D.xPos m₁ := by rw [← hm₁, D.xEdge_left]
    have h2l : D.xEdge h2b y₁ = D.xPos m₂ := by rw [← hm₂, D.xEdge_left]
    have h1r : D.xEdge h1b y₂ = D.xPos b₁ := by rw [← hb₁, D.xEdge_right]
    have h2r : D.xEdge h2b y₂ = D.xPos b₂ := by rw [← hb₂, D.xEdge_right]
    obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt h1b h2b hne hy12 hsub₁ hsub₂
      (by linarith) (by linarith)
    exact D.edgePairCrosses_of_crossesAt hc
  · left
    have hne : s(a₁, m₁) ≠ s(a₂, m₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hm_ne h'
      · linarith [congrArg R.height h']
    have hsub₁ : Icc y₀ y₁ ⊆ Icc (R.lo a₁ m₁) (R.hi a₁ m₁) := by
      rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, ha₁, hm₁, min_eq_left hy01.le,
        max_eq_right hy01.le]
    have hsub₂ : Icc y₀ y₁ ⊆ Icc (R.lo a₂ m₂) (R.hi a₂ m₂) := by
      rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, ha₂, hm₂, min_eq_left hy01.le,
        max_eq_right hy01.le]
    have h1l : D.xEdge h1a y₀ = D.xPos a₁ := by rw [← ha₁, D.xEdge_left]
    have h2l : D.xEdge h2a y₀ = D.xPos a₂ := by rw [← ha₂, D.xEdge_left]
    have h1r : D.xEdge h1a y₁ = D.xPos m₁ := by rw [← hm₁, D.xEdge_right]
    have h2r : D.xEdge h2a y₁ = D.xPos m₂ := by rw [← hm₂, D.xEdge_right]
    obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt h1a h2a hne hy01 hsub₁ hsub₂
      (by linarith) (by linarith)
    exact D.edgePairCrosses_of_crossesAt hc

/-- Helper: a single edge spanning `[y₀, y₂]` crossing a 2-step path `a₂ - m₂ - b₂` with `m₂` at
`y₁` must cross at least one of the two path edges if their orders swap between `y₀` and `y₂`. -/
private theorem edge_crosses_twoStep {V : Type*} {R : ReebGraph V} (D : ReebDrawing R)
    {u v a₂ m₂ b₂ : V} {y₀ y₁ y₂ : ℝ} (hy01 : y₀ < y₁) (hy12 : y₁ < y₂)
    (hu : R.height u = y₀) (hv : R.height v ≥ y₂)
    (ha₂ : R.height a₂ = y₀) (hm₂ : R.height m₂ = y₁) (hb₂ : R.height b₂ = y₂)
    (he : R.graph.Adj u v) (h2a : R.graph.Adj a₂ m₂) (h2b : R.graph.Adj m₂ b₂)
    (hswap : (D.xPos u < D.xPos a₂ ∧ D.xPos b₂ < D.xEdge he y₂) ∨
      (D.xPos a₂ < D.xPos u ∧ D.xEdge he y₂ < D.xPos b₂)) :
    D.EdgePairCrosses s(s(u, v), s(a₂, m₂)) ∨ D.EdgePairCrosses s(s(u, v), s(m₂, b₂)) := by
  have huv : y₀ < R.height v := by linarith
  have hlo_e : R.lo u v = y₀ := by rw [ReebGraph.lo_eq_min, hu, min_eq_left huv.le]
  have hhi_e : R.hi u v = R.height v := by rw [ReebGraph.hi_eq_max, hu, max_eq_right huv.le]
  have hxm_ne : D.xEdge he y₁ ≠ D.xPos m₂ := by
    rw [← hm₂]
    exact D.xEdge_ne_vertex he m₂ (by rw [hlo_e, hm₂]; exact hy01) (by rw [hhi_e, hm₂]; linarith)
  have hne1 : s(u, v) ≠ s(a₂, m₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · linarith [congrArg R.height h']
    · linarith [congrArg R.height h']
  have hne2 : s(u, v) ≠ s(m₂, b₂) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · linarith [congrArg R.height h']
    · linarith [congrArg R.height h']
  have hsub_e1 : Icc y₀ y₁ ⊆ Icc (R.lo u v) (R.hi u v) := by
    rw [hlo_e, hhi_e]; intro y hy; exact ⟨hy.1, by linarith [hy.2]⟩
  have hsub_e2 : Icc y₁ y₂ ⊆ Icc (R.lo u v) (R.hi u v) := by
    rw [hlo_e, hhi_e]; intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub_2a : Icc y₀ y₁ ⊆ Icc (R.lo a₂ m₂) (R.hi a₂ m₂) := by
    rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, ha₂, hm₂, min_eq_left hy01.le,
      max_eq_right hy01.le]
  have hsub_2b : Icc y₁ y₂ ⊆ Icc (R.lo m₂ b₂) (R.hi m₂ b₂) := by
    rw [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, hm₂, hb₂, min_eq_left hy12.le,
      max_eq_right hy12.le]
  have h2bl : D.xEdge h2b y₁ = D.xPos m₂ := by rw [← hm₂, D.xEdge_left]
  have h2br : D.xEdge h2b y₂ = D.xPos b₂ := by rw [← hb₂, D.xEdge_right]
  have hel : D.xEdge he y₀ = D.xPos u := by rw [← hu, D.xEdge_left]
  have h2al : D.xEdge h2a y₀ = D.xPos a₂ := by rw [← ha₂, D.xEdge_left]
  have h2ar : D.xEdge h2a y₁ = D.xPos m₂ := by rw [← hm₂, D.xEdge_right]
  rcases hswap with ⟨hlt, hgt⟩ | ⟨hgt, hlt⟩
  · rcases lt_or_gt_of_ne hxm_ne with hm_lt | hm_gt
    · right
      have hx1 : D.xEdge he y₁ < D.xEdge h2b y₁ := by linarith
      have hx2 : D.xEdge h2b y₂ < D.xEdge he y₂ := by linarith
      obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt he h2b hne2 hy12 hsub_e2 hsub_2b hx1 hx2
      exact D.edgePairCrosses_of_crossesAt hc
    · left
      have hx1 : D.xEdge he y₀ < D.xEdge h2a y₀ := by linarith
      have hx2 : D.xEdge h2a y₁ < D.xEdge he y₁ := by linarith
      obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt he h2a hne1 hy01 hsub_e1 hsub_2a hx1 hx2
      exact D.edgePairCrosses_of_crossesAt hc
  · rcases lt_or_gt_of_ne hxm_ne with hm_lt | hm_gt
    · left
      have hx1 : D.xEdge h2a y₀ < D.xEdge he y₀ := by linarith
      have hx2 : D.xEdge he y₁ < D.xEdge h2a y₁ := by linarith
      obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_gt_lt he h2a hne1 hy01 hsub_e1 hsub_2a hx1 hx2
      exact D.edgePairCrosses_of_crossesAt hc
    · right
      have hx1 : D.xEdge h2b y₁ < D.xEdge he y₁ := by linarith
      have hx2 : D.xEdge he y₂ < D.xEdge h2b y₂ := by linarith
      obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_gt_lt he h2b hne2 hy12 hsub_e2 hsub_2b hx1 hx2
      exact D.edgePairCrosses_of_crossesAt hc

/-- **Lower bound**: every straight-line Reeb drawing of `nsReebGraph` has at least `16`
crossings. -/
theorem nsReebGraph_straightLine_crossingCount_ge (D : ReebDrawing nsReebGraph)
    (hs : D.IsStraightLine) : (16 : ℕ∞) ≤ D.crossingCount := by
  by_contra hlt
  have hle15 : D.crossingCount ≤ (15 : ℕ) := by
    have hlt' : D.crossingCount < (16 : ℕ) := not_le.mp hlt
    cases h : D.crossingCount with
    | top => rw [h] at hlt'; exact absurd hlt' (not_lt.mpr le_top)
    | coe n =>
      rw [h] at hlt'
      have hn : n < 16 := by exact_mod_cast hlt'
      exact_mod_cast (by omega : n ≤ 15)
  -- WLOG (replacing `D` by `D.reflect` if needed) `a` is strictly increasing.
  suffices hmain : ∀ (D' : ReebDrawing nsReebGraph), D'.IsStraightLine →
      D'.crossingCount ≤ (15 : ℕ) → StrictMono (fun i : Fin 5 ↦ D'.xPos (.a i)) → False by
    rcases nsReebGraph_a_ordered_of_le D hle15 with hmono | hanti
    · exact hmain D hs hle15 hmono
    · refine hmain D.reflect (ReebDrawing.reflect_isStraightLine hs)
        (by rw [D.reflect_crossingCount]; exact hle15) ?_
      intro i j hij
      simp only [ReebDrawing.reflect_xPos]
      exact neg_lt_neg (hanti hij)
  clear D hs hlt hle15
  intro D hs hle15 ha_mono
  have hpc15 : D.pairCrossingCount ≤ 15 := by
    have h1 := le_trans D.pairCrossingCount_le_crossingCount hle15
    exact_mod_cast h1
  -- Step 1: `b` must also be strictly increasing (otherwise the 16 pillar pairs cross).
  have hb_mono : StrictMono (fun i : Fin 5 ↦ D.xPos (.b i)) := by
    rcases nsReebGraph_b_ordered_of_le D hle15 with hb | hb_anti
    · exact hb
    · exfalso
      have hpick : ∀ c : Fin 16, ∃ p ∈ D.pairCrossingSet,
          p = s(s(.a 0, .pilL c), s(.a 4, .pilR c)) ∨
          p = s(s(.pilL c, .b 0), s(.pilR c, .b 4)) := by
        intro c
        have hcr := twoStep_cross D (a₁ := .a 0) (m₁ := .pilL c) (b₁ := .b 0)
          (a₂ := .a 4) (m₂ := .pilR c) (b₂ := .b 4)
          (y₀ := 0) (y₁ := 1) (y₂ := 2) (by norm_num) (by norm_num)
          rfl rfl rfl rfl rfl rfl
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by intro h; cases h) (ha_mono (by decide)) (hb_anti (by decide))
        rcases hcr with h1 | h2
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h1, Or.inl rfl⟩
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h2, Or.inr rfl⟩
      choose p hp hspec using hpick
      have hinj : Function.Injective p := by
        intro c₁ c₂ heq
        rcases hspec c₁ with h1 | h1 <;> rcases hspec c₂ with h2 | h2 <;> rw [h1, h2] at heq
        all_goals
          rcases Sym2.eq_iff.mp heq with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
          rcases Sym2.eq_iff.mp hA with ⟨hB, hC⟩ | ⟨hB, hC⟩
        all_goals first | cases hB; rfl | cases hC; rfl | cases hB
      have h16 : 16 ≤ D.pairCrossingCount := by
        rw [ReebDrawing.pairCrossingCount_eq_ncard]
        have hr : (Set.range p).ncard = 16 := by rw [Set.ncard_range_of_injective hinj]; simp
        rw [← hr]
        exact Set.ncard_le_ncard (Set.range_subset_iff.mpr hp) (Set.toFinite _)
      omega
  -- Shorthands for `a 1 < a 2 < a 3` and `b 1 < b 2 < b 3` and straight-line `C₆` midpoints.
  have ha12 : D.xPos (.a 1) < D.xPos (.a 2) := ha_mono (by decide)
  have ha23 : D.xPos (.a 2) < D.xPos (.a 3) := ha_mono (by decide)
  have hb12 : D.xPos (.b 1) < D.xPos (.b 2) := hb_mono (by decide)
  have hb23 : D.xPos (.b 2) < D.xPos (.b 3) := hb_mono (by decide)
  have hc6_adj : ∀ {i j : Fin 5},
      (i = 1 ∨ i = 2 ∨ i = 3) → (j = 1 ∨ j = 2 ∨ j = 3) → i ≠ j →
      nsReebGraph.graph.Adj (.a i) (.b j) :=
    fun hi hj hij ↦ Or.inl (by simp [nsEdgeUp_iff, hi, hj, hij])
  have hc6_mid : ∀ {i j : Fin 5} (h : nsReebGraph.graph.Adj (.a i) (.b j)),
      D.xEdge h 1 = (D.xPos (.a i) + D.xPos (.b j)) / 2 := by
    intro i j h
    have hmem : (1 : ℝ) ∈ Icc (nsReebGraph.lo (.a i) (.b j)) (nsReebGraph.hi (.a i) (.b j)) := by
      simp [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, nsReebGraph_height]
    rw [ReebDrawing.isStraightLine_iff.mp hs h 1 hmem]
    simp [nsReebGraph_height, linearInterp_eq]
    ring
  have hc6_ne_w : ∀ {i j : Fin 5} (h : nsReebGraph.graph.Adj (.a i) (.b j)) (w : NSVert),
      nsHeight w = 1 → (D.xPos (.a i) + D.xPos (.b j)) / 2 ≠ D.xPos w := by
    intro i j h w hw
    rw [← hc6_mid h, ← hw]
    exact D.xEdge_ne_vertex h w
      (by simp only [ReebGraph.lo_eq_min, nsReebGraph_height, nsHeight_a, nsHeight_b, hw]; norm_num)
      (by simp only [ReebGraph.hi_eq_max, nsReebGraph_height, nsHeight_a, nsHeight_b, hw]; norm_num)
  -- Helper: crossing between two `C₆` edges when endpoints swap order.
  have hc6_cross : ∀ {i₁ j₁ i₂ j₂ : Fin 5}
      (h₁ : nsReebGraph.graph.Adj (.a i₁) (.b j₁)) (h₂ : nsReebGraph.graph.Adj (.a i₂) (.b j₂)),
      i₁ < i₂ → j₂ < j₁ → s(s(.a i₁, .b j₁), s(.a i₂, .b j₂)) ∈ D.pairCrossingSet := by
    intro i₁ j₁ i₂ j₂ h₁ h₂ hi hj
    have hne : s(NSVert.a i₁, NSVert.b j₁) ≠ s(NSVert.a i₂, NSVert.b j₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · cases h'; exact lt_irrefl _ hi
      · cases h'
    have hsub₁ : Icc (0 : ℝ) 2 ⊆ Icc (nsReebGraph.lo (.a i₁) (.b j₁))
      (nsReebGraph.hi (.a i₁) (.b j₁)) := by
      simp [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, nsReebGraph_height]
    have hsub₂ : Icc (0 : ℝ) 2 ⊆ Icc (nsReebGraph.lo (.a i₂) (.b j₂))
      (nsReebGraph.hi (.a i₂) (.b j₂)) := by
      simp [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, nsReebGraph_height]
    have h1l : D.xEdge h₁ 0 = D.xPos (.a i₁) := by
      have h0 : nsReebGraph.height (.a i₁) = 0 := rfl; rw [← h0, D.xEdge_left]
    have h2l : D.xEdge h₂ 0 = D.xPos (.a i₂) := by
      have h0' : nsReebGraph.height (.a i₂) = 0 := rfl; rw [← h0', D.xEdge_left]
    have h1r : D.xEdge h₁ 2 = D.xPos (.b j₁) := by
      have h2 : nsReebGraph.height (.b j₁) = 2 := rfl; rw [← h2, D.xEdge_right]
    have h2r : D.xEdge h₂ 2 = D.xPos (.b j₂) := by
      have h2' : nsReebGraph.height (.b j₂) = 2 := rfl; rw [← h2', D.xEdge_right]
    obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt h₁ h₂ hne (by norm_num) hsub₁ hsub₂
      (by linarith [ha_mono hi]) (by linarith [hb_mono hj])
    exact ReebDrawing.mem_pairCrossingSet_iff.mpr (D.edgePairCrosses_of_crossesAt hc)
  -- Family 1: the 7 mandatory `C₆ × C₆` crossing pairs.
  let S_c6 : Finset (Sym2 (Sym2 NSVert)) :=
    { s(s(.a 1, .b 2), s(.a 2, .b 1)),
      s(s(.a 1, .b 3), s(.a 2, .b 1)),
      s(s(.a 1, .b 3), s(.a 3, .b 1)),
      s(s(.a 1, .b 2), s(.a 3, .b 1)),
      s(s(.a 1, .b 3), s(.a 3, .b 2)),
      s(s(.a 2, .b 3), s(.a 3, .b 1)),
      s(s(.a 2, .b 3), s(.a 3, .b 2)) }
  have hSc6_card : S_c6.card = 7 := by
    simp only [S_c6]
    repeat (rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      (repeat' constructor) <;> simp)])
    rfl
  have hSc6_sub : (S_c6 : Set (Sym2 (Sym2 NSVert))) ⊆ D.pairCrossingSet := by
    intro p hp
    simp only [Finset.mem_coe, S_c6, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
    · exact hc6_cross (hc6_adj (by simp) (by simp) (by decide))
        (hc6_adj (by simp) (by simp) (by decide)) (by decide) (by decide)
  -- Helper: crossing of a `C₆` edge with copy `k : Fin 3` of `Λ₂`.
  have hlam_hit_a2 : ∀ (j : Fin 5) (hj : j = 1 ∨ j = 3) (k : Fin 3),
      ∃ p ∈ D.pairCrossingSet,
        p = s(s(.a 2, .b j), s(.a 1, .zL k)) ∨ p = s(s(.a 2, .b j), s(.zL k, .w2)) ∨
        p = s(s(.a 2, .b j), s(.a 3, .zR k)) ∨ p = s(s(.a 2, .b j), s(.zR k, .w2)) := by
    intro j hj k
    have he : nsReebGraph.graph.Adj (.a 2) (.b j) :=
      hc6_adj (by simp) (by rcases hj with rfl | rfl <;> simp)
        (by rcases hj with rfl | rfl <;> decide)
    have hne_w2 := hc6_ne_w he .w2 rfl
    rw [← hc6_mid he] at hne_w2
    rcases lt_or_gt_of_ne hne_w2 with hlt | hgt
    · have hcr := edge_crosses_twoStep D (a₂ := .a 1) (m₂ := .zL k) (b₂ := .w2)
        (y₀ := 0) (y₁ := 1 / 2) (y₂ := 1)
        (by norm_num) (by norm_num) rfl (by simp [nsReebGraph_height]) rfl rfl rfl
        he (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
        (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
        (Or.inr ⟨ha12, hlt⟩)
      rcases hcr with h1 | h2
      · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h1, Or.inl rfl⟩
      · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h2, Or.inr (Or.inl rfl)⟩
    · have hcr := edge_crosses_twoStep D (a₂ := .a 3) (m₂ := .zR k) (b₂ := .w2)
        (y₀ := 0) (y₁ := 1 / 2) (y₂ := 1)
        (by norm_num) (by norm_num) rfl (by simp [nsReebGraph_height]) rfl rfl rfl
        he (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
        (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
        (Or.inl ⟨ha23, hgt⟩)
      rcases hcr with h1 | h2
      · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h1, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h2, Or.inr (Or.inr (Or.inr rfl))⟩
  -- Family 2 (base): 6 pairs from `{p₂₁, p₂₃} × Λ₂^(3)`.
  have hpick21 := fun k : Fin 3 ↦ hlam_hit_a2 1 (Or.inl rfl) k
  have hpick23 := fun k : Fin 3 ↦ hlam_hit_a2 3 (Or.inr rfl) k
  choose q21 hq21_mem hq21_spec using hpick21
  choose q23 hq23_mem hq23_spec using hpick23
  -- Helper: extract the `k : Fin 3` and the `C₆` edge from a `Λ₂ × C₆` pair to prove disjointness.
  have hlam_tag : ∀ (k : Fin 3) (i j : Fin 5) (p : Sym2 (Sym2 NSVert)),
      (p = s(s(.a i, .b j), s(.a 1, .zL k)) ∨ p = s(s(.a i, .b j), s(.zL k, .w2)) ∨
       p = s(s(.a i, .b j), s(.a 3, .zR k)) ∨ p = s(s(.a i, .b j), s(.zR k, .w2))) →
      ∀ (k' : Fin 3) (i' j' : Fin 5),
      (p = s(s(.a i', .b j'), s(.a 1, .zL k')) ∨ p = s(s(.a i', .b j'), s(.zL k', .w2)) ∨
       p = s(s(.a i', .b j'), s(.a 3, .zR k')) ∨ p = s(s(.a i', .b j'), s(.zR k', .w2))) →
      k = k' ∧ i = i' ∧ j = j' := by
    intro k i j p hp k' i' j' hp'
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hp' with h | h | h | h
    all_goals
      simp only [Sym2.eq_iff, NSVert.a.injEq, NSVert.b.injEq, NSVert.zL.injEq, NSVert.zR.injEq,
        reduceCtorEq, false_and, and_false, or_false, true_and, and_true] at h
    all_goals exact ⟨h.2, h.1.1, h.1.2⟩
  have hlam_not_c6 : ∀ (k : Fin 3) (i j : Fin 5) (p : Sym2 (Sym2 NSVert)),
      (p = s(s(.a i, .b j), s(.a 1, .zL k)) ∨ p = s(s(.a i, .b j), s(.zL k, .w2)) ∨
       p = s(s(.a i, .b j), s(.a 3, .zR k)) ∨ p = s(s(.a i, .b j), s(.zR k, .w2))) →
      p ∉ S_c6 := by
    intro k i j p hp hmem
    simp only [S_c6, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hmem with h | h | h | h | h | h | h <;>
      simp at h
  let S_lam : Finset (Sym2 (Sym2 NSVert)) :=
    (Finset.univ.image q21) ∪ (Finset.univ.image q23)
  have hSlam_disj_parts : Disjoint (Finset.univ.image q21) (Finset.univ.image q23) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k₂, _, heq⟩
    have := hlam_tag k₁ 2 1 (q21 k₁) (hq21_spec k₁) k₂ 2 3 (heq.symm ▸ hq23_spec k₂)
    exact absurd this.2.2 (by decide)
  have hq21_inj : Function.Injective q21 := fun k₁ k₂ heq ↦
    (hlam_tag k₁ 2 1 (q21 k₁) (hq21_spec k₁) k₂ 2 1 (heq ▸ hq21_spec k₂)).1
  have hq23_inj : Function.Injective q23 := fun k₁ k₂ heq ↦
    (hlam_tag k₁ 2 3 (q23 k₁) (hq23_spec k₁) k₂ 2 3 (heq ▸ hq23_spec k₂)).1
  have hSlam_card : S_lam.card = 6 := by
    rw [Finset.card_union_of_disjoint hSlam_disj_parts,
      Finset.card_image_of_injective _ hq21_inj, Finset.card_image_of_injective _ hq23_inj]
    simp
  have hSlam_sub : (S_lam : Set (Sym2 (Sym2 NSVert))) ⊆ D.pairCrossingSet := by
    intro p hp
    simp only [Finset.mem_coe, S_lam, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hq21_mem k
    · exact hq23_mem k
  have hSc6_disj_Slam : Disjoint S_c6 S_lam := by
    rw [Finset.disjoint_right]
    intro p hp
    simp only [S_lam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hlam_not_c6 k 2 1 _ (hq21_spec k)
    · exact hlam_not_c6 k 2 3 _ (hq23_spec k)
  -- Step 2: Deduce `p₁₃(1) < w2 < p₃₁(1)` (else 3 more crossings in `Λ₂^(3)` give `7 + 6 + 3 =
  -- 16`).
  have hp13_lt_w2 : (D.xPos (.a 1) + D.xPos (.b 3)) / 2 < D.xPos .w2 := by
    have he13 : nsReebGraph.graph.Adj (.a 1) (.b 3) := hc6_adj (by simp) (by simp) (by decide)
    have hne := hc6_ne_w he13 .w2 rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      have hpick13 : ∀ k : Fin 3, ∃ p ∈ D.pairCrossingSet,
          p = s(s(.a 1, .b 3), s(.a 3, .zR k)) ∨ p = s(s(.a 1, .b 3), s(.zR k, .w2)) := by
        intro k
        have hcr := edge_crosses_twoStep D (a₂ := .a 3) (m₂ := .zR k) (b₂ := .w2)
          (y₀ := 0) (y₁ := 1 / 2) (y₂ := 1)
          (by norm_num) (by norm_num) rfl (by simp [nsReebGraph_height]) rfl rfl rfl
          he13 (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (Or.inl ⟨lt_trans ha12 ha23, by rw [hc6_mid he13]; exact hgt⟩)
        rcases hcr with h1 | h2
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h1, Or.inl rfl⟩
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h2, Or.inr rfl⟩
      choose q13 hq13_mem hq13_spec using hpick13
      have hq13_tag : ∀ k : Fin 3,
          q13 k = s(s(.a 1, .b 3), s(.a 1, .zL k)) ∨ q13 k = s(s(.a 1, .b 3), s(.zL k, .w2)) ∨
          q13 k = s(s(.a 1, .b 3), s(.a 3, .zR k)) ∨ q13 k = s(s(.a 1, .b 3), s(.zR k, .w2)) :=
        fun k ↦ Or.inr (Or.inr (hq13_spec k))
      have hq13_inj : Function.Injective q13 := fun k₁ k₂ heq ↦
        (hlam_tag k₁ 1 3 (q13 k₁) (hq13_tag k₁) k₂ 1 3 (heq ▸ hq13_tag k₂)).1
      let S_extra := Finset.univ.image q13
      have hdisj : Disjoint (S_c6 ∪ S_lam) S_extra := by
        rw [Finset.disjoint_right]
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        simp only [Finset.mem_union, not_or]
        refine ⟨hlam_not_c6 k 1 3 _ (hq13_tag k), ?_⟩
        simp only [S_lam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
        refine ⟨fun ⟨k', heq⟩ ↦ ?_, fun ⟨k', heq⟩ ↦ ?_⟩
        · have := hlam_tag k 1 3 (q13 k) (hq13_tag k) k' 2 1 (heq.symm ▸ hq21_spec k')
          exact absurd this.2.1 (by decide)
        · have := hlam_tag k 1 3 (q13 k) (hq13_tag k) k' 2 3 (heq.symm ▸ hq23_spec k')
          exact absurd this.2.1 (by decide)
      have hsub : ((S_c6 ∪ S_lam ∪ S_extra : Finset _) : Set _) ⊆ D.pairCrossingSet := by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_union] at hp
        rcases hp with (h | h) | h
        · exact hSc6_sub h
        · exact hSlam_sub h
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hq13_mem k
      have hcard : 16 ≤ D.pairCrossingCount := by
        rw [ReebDrawing.pairCrossingCount_eq_ncard]
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_union_of_disjoint hSc6_disj_Slam, hSc6_card, hSlam_card,
          Finset.card_image_of_injective _ hq13_inj] at h1
        simpa using h1
      omega
  have hw2_lt_p31 : D.xPos .w2 < (D.xPos (.a 3) + D.xPos (.b 1)) / 2 := by
    have he31 : nsReebGraph.graph.Adj (.a 3) (.b 1) := hc6_adj (by simp) (by simp) (by decide)
    have hne := hc6_ne_w he31 .w2 rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      have hpick31 : ∀ k : Fin 3, ∃ p ∈ D.pairCrossingSet,
          p = s(s(.a 3, .b 1), s(.a 1, .zL k)) ∨ p = s(s(.a 3, .b 1), s(.zL k, .w2)) := by
        intro k
        have hcr := edge_crosses_twoStep D (a₂ := .a 1) (m₂ := .zL k) (b₂ := .w2)
          (y₀ := 0) (y₁ := 1 / 2) (y₂ := 1)
          (by norm_num) (by norm_num) rfl (by simp [nsReebGraph_height]) rfl rfl rfl
          he31 (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (by simp [nsReebGraph_adj_iff, nsEdgeUp_iff])
          (Or.inr ⟨lt_trans ha12 ha23, by rw [hc6_mid he31]; exact hlt⟩)
        rcases hcr with h1 | h2
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h1, Or.inl rfl⟩
        · exact ⟨_, ReebDrawing.mem_pairCrossingSet_iff.mpr h2, Or.inr rfl⟩
      choose q31 hq31_mem hq31_spec using hpick31
      have hq31_tag : ∀ k : Fin 3,
          q31 k = s(s(.a 3, .b 1), s(.a 1, .zL k)) ∨ q31 k = s(s(.a 3, .b 1), s(.zL k, .w2)) ∨
          q31 k = s(s(.a 3, .b 1), s(.a 3, .zR k)) ∨ q31 k = s(s(.a 3, .b 1), s(.zR k, .w2)) :=
        fun k ↦ by
          rcases hq31_spec k with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hq31_inj : Function.Injective q31 := fun k₁ k₂ heq ↦
        (hlam_tag k₁ 3 1 (q31 k₁) (hq31_tag k₁) k₂ 3 1 (heq ▸ hq31_tag k₂)).1
      let S_extra := Finset.univ.image q31
      have hdisj : Disjoint (S_c6 ∪ S_lam) S_extra := by
        rw [Finset.disjoint_right]
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
        simp only [Finset.mem_union, not_or]
        refine ⟨hlam_not_c6 k 3 1 _ (hq31_tag k), ?_⟩
        simp only [S_lam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
        refine ⟨fun ⟨k', heq⟩ ↦ ?_, fun ⟨k', heq⟩ ↦ ?_⟩
        · have := hlam_tag k 3 1 (q31 k) (hq31_tag k) k' 2 1 (heq.symm ▸ hq21_spec k')
          exact absurd this.2.1 (by decide)
        · have := hlam_tag k 3 1 (q31 k) (hq31_tag k) k' 2 3 (heq.symm ▸ hq23_spec k')
          exact absurd this.2.1 (by decide)
      have hsub : ((S_c6 ∪ S_lam ∪ S_extra : Finset _) : Set _) ⊆ D.pairCrossingSet := by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_union] at hp
        rcases hp with (h | h) | h
        · exact hSc6_sub h
        · exact hSlam_sub h
        · rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩; exact hq31_mem k
      have hcard : 16 ≤ D.pairCrossingCount := by
        rw [ReebDrawing.pairCrossingCount_eq_ncard]
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_union_of_disjoint hSc6_disj_Slam, hSc6_card, hSlam_card,
          Finset.card_image_of_injective _ hq31_inj] at h1
        simpa using h1
      omega
    · exact hgt
  have hp13_lt_p31 :
      (D.xPos (.a 1) + D.xPos (.b 3)) / 2 < (D.xPos (.a 3) + D.xPos (.b 1)) / 2 :=
    lt_trans hp13_lt_w2 hw2_lt_p31
  -- Step 3: Helper for `V₁` and `V₃` crossing a `C₆` edge on `(1, 2)`.
  have htop_cross : ∀ {w : NSVert} (hw : nsHeight w = 1) {jb i j : Fin 5}
      (hw_adj : nsReebGraph.graph.Adj w (.b jb))
      (he : nsReebGraph.graph.Adj (.a i) (.b j)),
      (((D.xPos (.a i) + D.xPos (.b j)) / 2 < D.xPos w ∧ D.xPos (.b jb) < D.xPos (.b j)) ∨
       (D.xPos w < (D.xPos (.a i) + D.xPos (.b j)) / 2 ∧ D.xPos (.b j) < D.xPos (.b jb))) →
      s(s(.a i, .b j), s(w, .b jb)) ∈ D.pairCrossingSet := by
    intro w hw jb i j hw_adj he hswap
    have hne : s(NSVert.a i, NSVert.b j) ≠ s(w, NSVert.b jb) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · have := congrArg nsHeight h'; rw [hw] at this; simp at this
      · have := congrArg nsHeight h'; rw [hw] at this; simp at this
    have hsub₁ : Icc (1 : ℝ) 2 ⊆ Icc (nsReebGraph.lo (.a i) (.b j)) (nsReebGraph.hi (.a i) (.b j))
      := by
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, nsReebGraph_height, nsHeight_a,
        nsHeight_b]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hsub₂ : Icc (1 : ℝ) 2 ⊆ Icc (nsReebGraph.lo w (.b jb)) (nsReebGraph.hi w (.b jb)) := by
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, nsReebGraph_height, nsHeight_b, hw]
      exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hw1 : D.xEdge hw_adj 1 = D.xPos w := by
      have hw' : nsReebGraph.height w = 1 := hw
      rw [← hw', D.xEdge_left]
    have hw2 : D.xEdge hw_adj 2 = D.xPos (.b jb) := by
      have h2 : nsReebGraph.height (.b jb) = 2 := rfl; rw [← h2, D.xEdge_right]
    have he2 : D.xEdge he 2 = D.xPos (.b j) := by
      have h2 : nsReebGraph.height (.b j) = 2 := rfl; rw [← h2, D.xEdge_right]
    rcases hswap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt he hw_adj hne (by norm_num) hsub₁ hsub₂
        (by rw [hc6_mid he, hw1]; exact h1) (by rw [hw2, he2]; exact h2)
      exact ReebDrawing.mem_pairCrossingSet_iff.mpr (D.edgePairCrosses_of_crossesAt hc)
    · obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_gt_lt he hw_adj hne (by norm_num) hsub₁ hsub₂
        (by rw [hc6_mid he, hw1]; exact h1) (by rw [hw2, he2]; exact h2)
      exact ReebDrawing.mem_pairCrossingSet_iff.mpr (D.edgePairCrosses_of_crossesAt hc)
  -- Helper: any `C₆ × V₁` or `C₆ × V₃` pair is disjoint from `S_c6 ∪ S_lam`, and `V₁` ≠ `V₃`.
  have hv_not_base : ∀ (w : NSVert) (_ : w = .w1 ∨ w = .w3) (i j jb : Fin 5),
      s(s(.a i, .b j), s(w, .b jb)) ∉ S_c6 ∪ S_lam := by
    intro w hw i j jb hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with hc6 | hlam
    · simp only [S_c6, Finset.mem_insert, Finset.mem_singleton] at hc6
      rcases hw with rfl | rfl <;>
        rcases hc6 with h | h | h | h | h | h | h <;>
        simp at h
    · simp only [S_lam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hlam
      rcases hlam with ⟨k, heq⟩ | ⟨k, heq⟩
      · have hsp := hq21_spec k
        rw [heq] at hsp
        rcases hw with rfl | rfl <;> rcases hsp with h | h | h | h <;> simp at h
      · have hsp := hq23_spec k
        rw [heq] at hsp
        rcases hw with rfl | rfl <;> rcases hsp with h | h | h | h <;> simp at h
  have hv1_ne_v3 : ∀ (i₁ j₁ jb₁ i₂ j₂ jb₂ : Fin 5),
      s(s(NSVert.a i₁, NSVert.b j₁), s(NSVert.w1, NSVert.b jb₁)) ≠
      s(s(NSVert.a i₂, NSVert.b j₂), s(NSVert.w3, NSVert.b jb₂)) := by
    intro i₁ j₁ jb₁ i₂ j₂ jb₂ h; simp at h
  -- Show `V₁` always yields ≥ 1 crossing, and ≥ 2 unless `p₂₁(1) < w1 < p₁₂(1)`.
  have hV1 : ∃ S1 : Finset (Sym2 (Sym2 NSVert)),
      (∀ p ∈ S1, p ∈ D.pairCrossingSet ∧ ∃ i j jb, p = s(s(.a i, .b j), s(.w1, .b jb))) ∧
      1 ≤ S1.card ∧
      (¬ ((D.xPos (.a 2) + D.xPos (.b 1)) / 2 < D.xPos .w1 ∧
          D.xPos .w1 < (D.xPos (.a 1) + D.xPos (.b 2)) / 2) → 2 ≤ S1.card) := by
    have he13 : nsReebGraph.graph.Adj (.a 1) (.b 3) := hc6_adj (by simp) (by simp) (by decide)
    have he31 : nsReebGraph.graph.Adj (.a 3) (.b 1) := hc6_adj (by simp) (by simp) (by decide)
    have he21 : nsReebGraph.graph.Adj (.a 2) (.b 1) := hc6_adj (by simp) (by simp) (by decide)
    have he12 : nsReebGraph.graph.Adj (.a 1) (.b 2) := hc6_adj (by simp) (by simp) (by decide)
    have hw11 : nsReebGraph.graph.Adj .w1 (.b 1) := Or.inl (Or.inl rfl)
    have hw12 : nsReebGraph.graph.Adj .w1 (.b 2) := Or.inl (Or.inr rfl)
    rcases lt_or_gt_of_ne (hc6_ne_w he13 .w1 rfl) with hp13_lt | hw1_lt
    · have hcard2 : ({s(s(NSVert.a 1, NSVert.b 3), s(NSVert.w1, NSVert.b 1)),
          s(s(NSVert.a 1, NSVert.b 3), s(NSVert.w1, NSVert.b 2))} : Finset _).card = 2 :=
        Finset.card_pair (by simp)
      refine ⟨{s(s(.a 1, .b 3), s(.w1, .b 1)), s(s(.a 1, .b 3), s(.w1, .b 2))}, ?_,
        by omega, fun _ ↦ by omega⟩
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨htop_cross rfl hw11 he13 (Or.inl ⟨hp13_lt, lt_trans hb12 hb23⟩), 1, 3, 1, rfl⟩
      · exact ⟨htop_cross rfl hw12 he13 (Or.inl ⟨hp13_lt, hb23⟩), 1, 3, 2, rfl⟩
    · have hw1_lt31 : D.xPos .w1 < (D.xPos (.a 3) + D.xPos (.b 1)) / 2 :=
        lt_trans hw1_lt hp13_lt_p31
      have hc31 : s(s(.a 3, .b 1), s(.w1, .b 2)) ∈ D.pairCrossingSet :=
        htop_cross rfl hw12 he31 (Or.inr ⟨hw1_lt31, hb12⟩)
      by_cases hgood : (D.xPos (.a 2) + D.xPos (.b 1)) / 2 < D.xPos .w1 ∧
          D.xPos .w1 < (D.xPos (.a 1) + D.xPos (.b 2)) / 2
      · refine ⟨{s(s(.a 3, .b 1), s(.w1, .b 2))}, ?_, by simp, fun hbad ↦ absurd hgood hbad⟩
        intro p hp; simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨hc31, 3, 1, 2, rfl⟩
      · rcases lt_or_gt_of_ne (hc6_ne_w he21 .w1 rfl) with h21_lt | hw1_lt21
        · have h12_lt : (D.xPos (.a 1) + D.xPos (.b 2)) / 2 < D.xPos .w1 := by
            rcases lt_or_gt_of_ne (hc6_ne_w he12 .w1 rfl) with h | h
            · exact h
            · exact absurd ⟨h21_lt, h⟩ hgood
          have hcard2 : ({s(s(NSVert.a 3, NSVert.b 1), s(NSVert.w1, NSVert.b 2)),
              s(s(NSVert.a 1, NSVert.b 2), s(NSVert.w1, NSVert.b 1))} : Finset _).card = 2 :=
            Finset.card_pair (by simp)
          refine ⟨{s(s(.a 3, .b 1), s(.w1, .b 2)), s(s(.a 1, .b 2), s(.w1, .b 1))}, ?_,
            by omega, fun _ ↦ by omega⟩
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨hc31, 3, 1, 2, rfl⟩
          · exact ⟨htop_cross rfl hw11 he12 (Or.inl ⟨h12_lt, hb12⟩), 1, 2, 1, rfl⟩
        · have hcard2 : ({s(s(NSVert.a 3, NSVert.b 1), s(NSVert.w1, NSVert.b 2)),
              s(s(NSVert.a 2, NSVert.b 1), s(NSVert.w1, NSVert.b 2))} : Finset _).card = 2 :=
            Finset.card_pair (by simp)
          refine ⟨{s(s(.a 3, .b 1), s(.w1, .b 2)), s(s(.a 2, .b 1), s(.w1, .b 2))}, ?_,
            by omega, fun _ ↦ by omega⟩
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨hc31, 3, 1, 2, rfl⟩
          · exact ⟨htop_cross rfl hw12 he21 (Or.inr ⟨hw1_lt21, hb12⟩), 2, 1, 2, rfl⟩
  -- Show `V₃` always yields ≥ 1 crossing, and ≥ 2 unless `p₃₂(1) < w3 < p₂₃(1)`.
  have hV3 : ∃ S3 : Finset (Sym2 (Sym2 NSVert)),
      (∀ p ∈ S3, p ∈ D.pairCrossingSet ∧ ∃ i j jb, p = s(s(.a i, .b j), s(.w3, .b jb))) ∧
      1 ≤ S3.card ∧
      (¬ ((D.xPos (.a 3) + D.xPos (.b 2)) / 2 < D.xPos .w3 ∧
          D.xPos .w3 < (D.xPos (.a 2) + D.xPos (.b 3)) / 2) → 2 ≤ S3.card) := by
    have he13 : nsReebGraph.graph.Adj (.a 1) (.b 3) := hc6_adj (by simp) (by simp) (by decide)
    have he31 : nsReebGraph.graph.Adj (.a 3) (.b 1) := hc6_adj (by simp) (by simp) (by decide)
    have he23 : nsReebGraph.graph.Adj (.a 2) (.b 3) := hc6_adj (by simp) (by simp) (by decide)
    have he32 : nsReebGraph.graph.Adj (.a 3) (.b 2) := hc6_adj (by simp) (by simp) (by decide)
    have hw32 : nsReebGraph.graph.Adj .w3 (.b 2) := Or.inl (Or.inl rfl)
    have hw33 : nsReebGraph.graph.Adj .w3 (.b 3) := Or.inl (Or.inr rfl)
    rcases lt_or_gt_of_ne (hc6_ne_w he31 .w3 rfl) with hp31_lt | hw3_lt
    · have hp13_lt : (D.xPos (.a 1) + D.xPos (.b 3)) / 2 < D.xPos .w3 :=
        lt_trans hp13_lt_p31 hp31_lt
      have hc13 : s(s(.a 1, .b 3), s(.w3, .b 2)) ∈ D.pairCrossingSet :=
        htop_cross rfl hw32 he13 (Or.inl ⟨hp13_lt, hb23⟩)
      by_cases hgood : (D.xPos (.a 3) + D.xPos (.b 2)) / 2 < D.xPos .w3 ∧
          D.xPos .w3 < (D.xPos (.a 2) + D.xPos (.b 3)) / 2
      · refine ⟨{s(s(.a 1, .b 3), s(.w3, .b 2))}, ?_, by simp, fun hbad ↦ absurd hgood hbad⟩
        intro p hp; simp only [Finset.mem_singleton] at hp; subst hp
        exact ⟨hc13, 1, 3, 2, rfl⟩
      · rcases lt_or_gt_of_ne (hc6_ne_w he32 .w3 rfl) with h32_lt | hw3_lt32
        · have h23_lt : (D.xPos (.a 2) + D.xPos (.b 3)) / 2 < D.xPos .w3 := by
            rcases lt_or_gt_of_ne (hc6_ne_w he23 .w3 rfl) with h | h
            · exact h
            · exact absurd ⟨h32_lt, h⟩ hgood
          have hcard2 : ({s(s(NSVert.a 1, NSVert.b 3), s(NSVert.w3, NSVert.b 2)),
              s(s(NSVert.a 2, NSVert.b 3), s(NSVert.w3, NSVert.b 2))} : Finset _).card = 2 :=
            Finset.card_pair (by simp)
          refine ⟨{s(s(.a 1, .b 3), s(.w3, .b 2)), s(s(.a 2, .b 3), s(.w3, .b 2))}, ?_,
            by omega, fun _ ↦ by omega⟩
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨hc13, 1, 3, 2, rfl⟩
          · exact ⟨htop_cross rfl hw32 he23 (Or.inl ⟨h23_lt, hb23⟩), 2, 3, 2, rfl⟩
        · have hcard2 : ({s(s(NSVert.a 1, NSVert.b 3), s(NSVert.w3, NSVert.b 2)),
              s(s(NSVert.a 3, NSVert.b 2), s(NSVert.w3, NSVert.b 3))} : Finset _).card = 2 :=
            Finset.card_pair (by simp)
          refine ⟨{s(s(.a 1, .b 3), s(.w3, .b 2)), s(s(.a 3, .b 2), s(.w3, .b 3))}, ?_,
            by omega, fun _ ↦ by omega⟩
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact ⟨hc13, 1, 3, 2, rfl⟩
          · exact ⟨htop_cross rfl hw33 he32 (Or.inr ⟨hw3_lt32, hb23⟩), 3, 2, 3, rfl⟩
    · have hcard2 : ({s(s(NSVert.a 3, NSVert.b 1), s(NSVert.w3, NSVert.b 2)),
          s(s(NSVert.a 3, NSVert.b 1), s(NSVert.w3, NSVert.b 3))} : Finset _).card = 2 :=
        Finset.card_pair (by simp)
      refine ⟨{s(s(.a 3, .b 1), s(.w3, .b 2)), s(s(.a 3, .b 1), s(.w3, .b 3))}, ?_,
        by omega, fun _ ↦ by omega⟩
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨htop_cross rfl hw32 he31 (Or.inr ⟨hw3_lt, hb12⟩), 3, 1, 2, rfl⟩
      · exact ⟨htop_cross rfl hw33 he31 (Or.inr ⟨hw3_lt, lt_trans hb12 hb23⟩), 3, 1, 3, rfl⟩
  -- Step 4: Combine the 4 disjoint crossing sets and derive the linear contradiction!
  obtain ⟨S1, hS1_spec, hS1_ge1, hS1_ge2⟩ := hV1
  obtain ⟨S3, hS3_spec, hS3_ge1, hS3_ge2⟩ := hV3
  have hdisj1 : Disjoint (S_c6 ∪ S_lam) S1 := by
    rw [Finset.disjoint_right]
    intro p hp
    obtain ⟨_, i, j, jb, rfl⟩ := hS1_spec p hp
    exact hv_not_base .w1 (Or.inl rfl) i j jb
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro p h1 h3
    obtain ⟨_, i₁, j₁, jb₁, rfl⟩ := hS1_spec p h1
    obtain ⟨_, i₂, j₂, jb₂, heq⟩ := hS3_spec _ h3
    exact hv1_ne_v3 i₁ j₁ jb₁ i₂ j₂ jb₂ heq
  have hdisj3 : Disjoint (S_c6 ∪ S_lam ∪ S1) S3 := by
    rw [Finset.disjoint_right]
    intro p hp
    obtain ⟨_, i, j, jb, rfl⟩ := hS3_spec p hp
    simp only [Finset.mem_union, not_or]
    exact ⟨Finset.notMem_union.mp (hv_not_base .w3 (Or.inr rfl) i j jb),
      fun h1 ↦ Finset.disjoint_left.mp hdisj13 h1 hp⟩
  have htotal_sub : ((S_c6 ∪ S_lam ∪ S1 ∪ S3 : Finset _) : Set _) ⊆ D.pairCrossingSet := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_union] at hp
    rcases hp with ((h | h) | h) | h
    · exact hSc6_sub h
    · exact hSlam_sub h
    · exact (hS1_spec p h).1
    · exact (hS3_spec p h).1
  have hsum_le : S1.card + S3.card ≤ 2 := by
    have h1 := Set.ncard_le_ncard htotal_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj3,
      Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hSc6_disj_Slam,
      hSc6_card, hSlam_card] at h1
    rw [← ReebDrawing.pairCrossingCount_eq_ncard] at h1
    omega
  have hgood1 : (D.xPos (.a 2) + D.xPos (.b 1)) / 2 < D.xPos .w1 ∧
      D.xPos .w1 < (D.xPos (.a 1) + D.xPos (.b 2)) / 2 := by
    by_contra hbad
    have := hS1_ge2 hbad
    omega
  have hgood3 : (D.xPos (.a 3) + D.xPos (.b 2)) / 2 < D.xPos .w3 ∧
      D.xPos .w3 < (D.xPos (.a 2) + D.xPos (.b 3)) / 2 := by
    by_contra hbad
    have := hS3_ge2 hbad
    omega
  linarith [hgood1.1, hgood1.2, hgood3.1, hgood3.2, hp13_lt_p31]

/-- **Lemma (Non-Stretchable Graph Drawing, `main.tex:490-496`):** There exists a finite Reeb graph
`(G = (V, E), h)` and an `xy`-monotone Reeb drawing `Γ` of `G` with `k` crossings (specifically
`k = 15`) such that no straight-line Reeb drawing of `G` has `≤ k` crossings. -/
theorem exists_nonstretchable_reebDrawing :
    ∃ (V : Type) (_ : Finite V) (R : ReebGraph V) (Γ : ReebDrawing R) (k : ℕ),
      Γ.IsXYMonotone ∧ Γ.crossingCount = k ∧
      ∀ D : ReebDrawing R, D.IsStraightLine → ¬ D.crossingCount ≤ k := by
  refine ⟨NSVert, inferInstance, nsReebGraph, nsCurvedDrawing, 15,
    nsCurvedDrawing_isXYMonotone, nsCurvedDrawing_crossingCount, ?_⟩
  intro D hs hle
  have hge := nsReebGraph_straightLine_crossingCount_ge D hs
  have h16 : (16 : ℕ∞) ≤ (15 : ℕ) := le_trans hge hle
  exact absurd (by exact_mod_cast h16 : 16 ≤ 15) (by omega)

end

end Papers.arxiv_2504_21329
