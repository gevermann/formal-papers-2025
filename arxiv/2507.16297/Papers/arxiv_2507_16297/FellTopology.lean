module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dietmar Ferger, "Epi-convergence in distribution of normal integrands with applications to sets
of epsilon-optimal solutions", arXiv:2507.16297 (v1), https://arxiv.org/abs/2507.16297. Original
paper copyright (c) 2025 Dietmar Ferger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.ProperMetric.Vaughan
public import Papers.arxiv_2507_16297.UpperFell

import Mathlib.Analysis.Real.Cardinality

/-!
# Fell Continuity Sets and the Convergence-Determining Class $\mathcal{U}(D)$

This module develops Section 2 (plus the random closed set distributional reformulation in
Section 1) of Dietmar Ferger, *"Epi-convergence in distribution of normal integrands with
applications to sets of epsilon-optimal solutions"* (`arXiv:2507.16297v1`), in Lean with standard
axioms:

1. **Fell interior, boundary, and $Q$-continuity sets**
   (`Papers.arxiv_2507_16297.ChabautyCloseds.interior_chabautyHit_eq`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.frontier_chabautyHit_eq`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.IsContinuitySet`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.isContinuitySet_iff_measure_hit_eq`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.disjoint_frontier_chabautyHit_closedBall`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.countable_not_isContinuitySet_closedBall`):
   exact formula $\mathrm{int}_F(\mathcal{H}(K)) = \mathcal{H}(K^0)$ on Hausdorff spaces,
   characterization via $Q(\mathcal{H}(K)) = Q(\mathcal{H}(K^0))$, and
   pairwise disjointness of $\partial_F \mathcal{H}(\overline{B}(x, t))$ as the radius $t$ varies.
2. **Countable Fell basis and continuity-ball class $\mathcal{U}(D)$**
   (`Papers.arxiv_2507_16297.ChabautyCloseds.countableBaseSet`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.isTopologicalBasis_countableBaseSet`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.goodBallRadii`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.ballUnionClass`):
   countable basis (with $m \in \mathbb{N}_0$, together with a counterexample
   showing that $m \ge 1$ excludes the full space $E$), construction of the countable dense
   continuity radius set $D(E_0, Q)$, and compact finite unions $\mathcal{U}(D)$.
3. **$\pi$-system finite-union convergence and Theorem 1**
   (`Papers.arxiv_2507_16297.tendsto_measure_iUnion_of_piSystem`,
   `Papers.arxiv_2507_16297.ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit`,
   `ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit_vaughan`,
   `Papers.arxiv_2507_16297.tendstoInDistribution_chabautyCloseds_iff`):
   Section 2 (Theorem 1 and random closed set convergence in distribution), proved directly for
   proper metric spaces and via Vaughan's proper metric on locally compact Hausdorff
   second-countable spaces, verified on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2507_16297.ChabautyCloseds.interior_chabautyHit_eq`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.frontier_chabautyHit_eq`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.IsContinuitySet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.isContinuitySet_iff_measure_hit_eq`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.disjoint_frontier_chabautyHit_closedBall`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.not_disjoint_chabautyHit_closedBall`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.countable_not_isContinuitySet_closedBall`: Fell
  continuity sets and disjointness of ball boundaries.
- `Papers.arxiv_2507_16297.ChabautyCloseds.countableBaseSet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.not_mem_countableBaseSet_pos_top`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.isTopologicalBasis_countableBaseSet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.goodRadiusShiftSet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.goodBallRadii`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.rawGoodBallRadii`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.ballUnionClass`: countable basis, $D(E_0, Q)$, and
  $\mathcal{U}(D)$.
- `Papers.arxiv_2507_16297.tendsto_measure_iUnion_of_piSystem`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_raw_tendsto_hit`,
  `ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit_vaughan`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_chabautyCloseds_iff`,
  `Papers.arxiv_2507_16297.measure_inter_ballUnionClass_eq_interior`: Theorem 1 and random closed
  set convergence in distribution.

## Source correspondence

In `Epi_convergence_in_distribution.tex` (`arXiv:2507.16297v1`):
- Section 2, lines 234–271 ($\mathcal{U}(D)$, $Q$-continuity sets):
  `Papers.arxiv_2507_16297.ChabautyCloseds.isContinuitySet_iff_measure_hit_eq`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.disjoint_frontier_chabautyHit_closedBall`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.goodRadiusShiftSet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.goodBallRadii`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.ballUnionClass`.
- Section 2, lines 274–372 (Theorem 1, countable basis, random closed set convergence in
  distribution):
  `Papers.arxiv_2507_16297.ChabautyCloseds.isTopologicalBasis_countableBaseSet`,
  `Papers.arxiv_2507_16297.ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit`,
  `ChabautyCloseds.tendsto_iff_forall_mem_ballUnionClass_tendsto_hit_vaughan`,
  `Papers.arxiv_2507_16297.tendstoInDistribution_chabautyCloseds_iff`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_16297

open TopologicalSpace TopologicalSpace.ChabautyCloseds

namespace ChabautyCloseds

/-! ### 1. Fell interior, boundary, continuity sets, and disjoint ball boundaries -/

section ContinuitySets

variable {Y : Type*} [TopologicalSpace Y]

/-- **Fell interior of a hitting set**: on any Hausdorff space `Y`, the interior of `chabautyHit K`
in `ChabautyCloseds Y` equals `chabautyHit (interior K)`. -/
theorem interior_chabautyHit_eq [T2Space Y] (K : Set Y) :
    interior (chabautyHit K) = chabautyHit (interior K) := by
  refine Subset.antisymm ?_ (interior_maximal (chabautyHit_mono interior_subset)
    (isOpen_chabautyHit isOpen_interior))
  intro F hF
  obtain ⟨C, n, O, hC, hO, hFbasic, hbasic_sub⟩ :=
    ChabautyCloseds.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hF)
  by_contra hnot
  have hz_ex : ∀ i : Fin n, ∃ z : Y, z ∈ O i ∧ z ∉ C ∧ z ∉ K := fun i ↦ by
    obtain ⟨y, hyF, hyO⟩ := mem_iInter.mp hFbasic.2 i
    have hyC : y ∉ C := Disjoint.notMem_of_mem_left hFbasic.1 hyF
    have hyIntK : y ∉ interior K := fun hyI ↦ hnot ⟨y, hyF, hyI⟩
    have hopen : IsOpen (O i ∩ Cᶜ) := (hO i).inter hC.isClosed.isOpen_compl
    have hnsub : ¬ (O i ∩ Cᶜ ⊆ K) := fun hsub ↦
      hyIntK (interior_maximal hsub hopen ⟨hyO, hyC⟩)
    rw [not_subset] at hnsub
    obtain ⟨z, ⟨hzO, hzC⟩, hzK⟩ := hnsub
    exact ⟨z, hzO, hzC, hzK⟩
  choose z hzO hzC hzK using hz_ex
  have hcl : IsClosed (Set.range z) := (Set.finite_range z).isClosed
  let F' : ChabautyCloseds Y := ⟨⟨Set.range z, hcl⟩⟩
  have hF'basic : F' ∈ chabautyBasic C O := by
    rw [mem_chabautyBasic]
    refine ⟨disjoint_left.mpr ?_, fun i ↦ ⟨z i, mem_range_self i, hzO i⟩⟩
    rintro _ ⟨i, rfl⟩
    exact hzC i
  obtain ⟨w, ⟨i, rfl⟩, hwK⟩ := hbasic_sub hF'basic
  exact hzK i hwK

/-- **Fell boundary of a compact hitting set**: on any Hausdorff space `Y`, for compact `K`,
`frontier (chabautyHit K) = chabautyHit K \ chabautyHit (interior K)`. -/
theorem frontier_chabautyHit_eq [T2Space Y] {K : Set Y} (hK : IsCompact K) :
    frontier (chabautyHit K) = chabautyHit K \ chabautyHit (interior K) := by
  rw [frontier, (isClosed_chabautyHit hK).closure_eq, interior_chabautyHit_eq]

/-- A subset `K ⊆ Y` is a **$Q$-continuity set** for a
probability measure `Q` on `ChabautyCloseds Y` if `Q` assigns measure zero to the Fell boundary
`frontier (chabautyHit K)`. -/
@[expose, nolint defsWithUnderscore]
def IsContinuitySet (Q : ProbabilityMeasure (ChabautyCloseds Y)) (K : Set Y) : Prop :=
  (Q : Measure (ChabautyCloseds Y)) (frontier (chabautyHit K)) = 0

/-- Definitional unfolding of `ChabautyCloseds.IsContinuitySet`. -/
theorem isContinuitySet_def (Q : ProbabilityMeasure (ChabautyCloseds Y)) (K : Set Y) :
    IsContinuitySet Q K = ((Q : Measure (ChabautyCloseds Y)) (frontier (chabautyHit K)) = 0) :=
  rfl

@[simp, grind =]
theorem isContinuitySet_iff {Q : ProbabilityMeasure (ChabautyCloseds Y)} {K : Set Y} :
    IsContinuitySet Q K ↔ (Q : Measure (ChabautyCloseds Y)) (frontier (chabautyHit K)) = 0 :=
  Iff.rfl

/-- Characterization of compact $Q$-continuity sets on Hausdorff spaces:
`IsContinuitySet Q K ↔ Q (chabautyHit K) = Q (chabautyHit (interior K))`. -/
theorem isContinuitySet_iff_measure_hit_eq [T2Space Y]
    {Q : ProbabilityMeasure (ChabautyCloseds Y)} {K : Set Y} (hK : IsCompact K) :
    IsContinuitySet Q K ↔
      (Q : Measure (ChabautyCloseds Y)) (chabautyHit K) =
        (Q : Measure (ChabautyCloseds Y)) (chabautyHit (interior K)) := by
  rw [isContinuitySet_iff, frontier_chabautyHit_eq hK]
  have hsub : chabautyHit (interior K) ⊆ chabautyHit K := chabautyHit_mono interior_subset
  have hmeas_int : MeasurableSet (chabautyHit (interior K)) :=
    (isOpen_chabautyHit isOpen_interior).measurableSet
  have hfin : (Q : Measure (ChabautyCloseds Y)) (chabautyHit (interior K)) ≠ ⊤ :=
    measure_ne_top _ _
  rw [measure_sdiff hsub hmeas_int.nullMeasurableSet hfin, tsub_eq_zero_iff_le]
  exact ⟨fun hle ↦ le_antisymm hle (measure_mono hsub), fun heq ↦ heq.le⟩

/-- The empty set is always a $Q$-continuity set. -/
theorem isContinuitySet_empty (Q : ProbabilityMeasure (ChabautyCloseds Y)) :
    IsContinuitySet Q (∅ : Set Y) := by
  simp [IsContinuitySet]

/-- The class of $Q$-continuity sets is closed under binary unions. -/
theorem IsContinuitySet.union {Q : ProbabilityMeasure (ChabautyCloseds Y)} {K₁ K₂ : Set Y}
    (h₁ : IsContinuitySet Q K₁) (h₂ : IsContinuitySet Q K₂) :
    IsContinuitySet Q (K₁ ∪ K₂) := by
  rw [isContinuitySet_iff] at h₁ h₂ ⊢
  rw [chabautyHit_union]
  have hsub : frontier (chabautyHit K₁ ∪ chabautyHit K₂) ⊆
      frontier (chabautyHit K₁) ∪ frontier (chabautyHit K₂) :=
    (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)
  exact measure_mono_null hsub (measure_union_null h₁ h₂)

/-- The class of $Q$-continuity sets is closed under finite indexed unions. -/
theorem isContinuitySet_biUnion {ι : Type*} (Q : ProbabilityMeasure (ChabautyCloseds Y))
    (s : Finset ι) (K : ι → Set Y) (hK : ∀ i ∈ s, IsContinuitySet Q (K i)) :
    IsContinuitySet Q (⋃ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsContinuitySet]
  | @insert a t hat ih =>
    have hK_a : IsContinuitySet Q (K a) := hK a (Finset.mem_insert_self a t)
    have hK_t : IsContinuitySet Q (⋃ i ∈ t, K i) :=
      ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using hK_a.union hK_t

/-- In any proper metric space `E`, the Fell boundaries
`frontier (chabautyHit (closedBall x t))` are pairwise disjoint as the radius `t : ℝ` varies. -/
theorem disjoint_frontier_chabautyHit_closedBall {E : Type*} [MetricSpace E] [ProperSpace E]
    (x : E) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    Disjoint (frontier (chabautyHit (closedBall x t₁)))
      (frontier (chabautyHit (closedBall x t₂))) := by
  rw [frontier_chabautyHit_eq (isCompact_closedBall x t₁),
    frontier_chabautyHit_eq (isCompact_closedBall x t₂), disjoint_left]
  rintro F ⟨hF1, -⟩ ⟨-, hF2⟩
  refine hF2 (chabautyHit_mono ?_ hF1)
  exact (closedBall_subset_ball ht).trans (interior_maximal ball_subset_closedBall isOpen_ball)

/-- Sharpness check for line 256 of `arXiv:2507.16297v1`: the hitting sets
`chabautyHit (closedBall x (r + s))` themselves are *not* pairwise disjoint for `s > 0`
(whenever `0 ≤ r + s₁` and `s₁ ≤ s₂`, both contain `ChabautyCloseds.singleton x`). -/
theorem not_disjoint_chabautyHit_closedBall {E : Type*} [MetricSpace E]
    (x : E) {r s₁ s₂ : ℝ} (hs₁ : 0 ≤ r + s₁) (hs₁₂ : s₁ ≤ s₂) :
    ¬ Disjoint (chabautyHit (closedBall x (r + s₁)))
      (chabautyHit (closedBall x (r + s₂))) := by
  rw [Set.not_disjoint_iff]
  refine ⟨ChabautyCloseds.singleton x, ?_, ?_⟩
  · exact ⟨x, rfl, mem_closedBall_self hs₁⟩
  · exact ⟨x, rfl, mem_closedBall_self (by linarith)⟩

/-- For a fixed center `x : E` in a proper metric space, at most countably many radii `t : ℝ`
fail to give a $Q$-continuity closed ball `closedBall x t`. -/
theorem countable_not_isContinuitySet_closedBall {E : Type*} [MetricSpace E] [ProperSpace E]
    (Q : ProbabilityMeasure (ChabautyCloseds E)) (x : E) :
    {t : ℝ | ¬ IsContinuitySet Q (closedBall x t)}.Countable := by
  have heq : {t : ℝ | ¬ IsContinuitySet Q (closedBall x t)} =
      {t : ℝ | 0 < (Q : Measure (ChabautyCloseds E))
        (frontier (chabautyHit (closedBall x t)))} := by
    ext t
    simp [IsContinuitySet, pos_iff_ne_zero]
  rw [heq]
  refine Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_frontier.measurableSet)
    fun t₁ t₂ hne ↦ ?_
  rcases hne.lt_or_gt with hlt | hlt
  · exact disjoint_frontier_chabautyHit_closedBall x hlt
  · exact (disjoint_frontier_chabautyHit_closedBall x hlt).symm

end ContinuitySets

/-! ### 2. Countable Fell basis, $\mathcal{U}(D)$, $\pi$-system convergence, and Theorem 1 -/

section TheoremUD

section CountableBasis

variable {E : Type*} [MetricSpace E]

variable (E) in
/-- Closed metric balls centered in `E₀` with positive rational radii ($\overline{\mathcal{D}}$). -/
@[expose, nolint defsWithUnderscore]
def qClosedBallClass (E₀ : Set E) : Set (Set E) :=
  {K : Set E | ∃ x ∈ E₀, ∃ r : ℚ, 0 < r ∧ K = closedBall x (r : ℝ)}

variable (E) in
/-- Open metric balls centered in `E₀` with positive rational radii ($\mathcal{D}$). -/
@[expose, nolint defsWithUnderscore]
def qOpenBallClass (E₀ : Set E) : Set (Set E) :=
  {U : Set E | ∃ x ∈ E₀, ∃ r : ℚ, 0 < r ∧ U = ball x (r : ℝ)}

variable (E) in
/-- Countable basis for the Chabauty–Fell topology on `ChabautyCloseds E`
(with `m : ℕ`, `k : ℕ` including `m = 0` so that the full space `⊤` is covered). -/
@[expose, nolint defsWithUnderscore]
def countableBaseSet (E₀ : Set E) : Set (Set (ChabautyCloseds E)) :=
  {B : Set (ChabautyCloseds E) |
    ∃ (m k : ℕ) (C : Fin m → Set E) (D : Fin k → Set E),
      (∀ i, C i ∈ qClosedBallClass E E₀) ∧ (∀ j, D j ∈ qOpenBallClass E E₀) ∧
      B = (⋂ i, chabautyMiss (C i)) ∩ ⋂ j, chabautyHit (D j)}

/-- Sharpness check for the countable basis (line 290 of `arXiv:2507.16297v1`): when `m > 0`, no
intersection `(⋂ i : Fin m, chabautyMiss (C i)) ∩ ...` with `C i ∈ qClosedBallClass E E₀` can
contain the full space `⊤ : ChabautyCloseds E` (since `qClosedBallClass` balls are nonempty). -/
theorem not_mem_countableBaseSet_pos_top (E₀ : Set E) {m k : ℕ} (hm : 0 < m)
    {C : Fin m → Set E} {D : Fin k → Set E} (hC : ∀ i, C i ∈ qClosedBallClass E E₀) :
    (⊤ : ChabautyCloseds E) ∉ (⋂ i, chabautyMiss (C i)) ∩ ⋂ j, chabautyHit (D j) := by
  rintro ⟨hmiss, -⟩
  obtain ⟨x, -, r, hr, hCx⟩ := hC ⟨0, hm⟩
  have hmem : Disjoint ((⊤ : ChabautyCloseds E) : Set E) (C ⟨0, hm⟩) :=
    mem_chabautyMiss.mp (mem_iInter.mp hmiss ⟨0, hm⟩)
  have hxC : x ∈ C ⟨0, hm⟩ := hCx ▸ mem_closedBall_self (by exact_mod_cast hr.le)
  exact Disjoint.notMem_of_mem_left hmem (mem_top x) hxC

/-- Countability of `qClosedBallClass E E₀` when `E₀` is countable. -/
theorem countable_qClosedBallClass {E₀ : Set E} (hE₀ : E₀.Countable) :
    (qClosedBallClass E E₀).Countable := by
  have himg : qClosedBallClass E E₀ ⊆
      (fun p : E₀ × {r : ℚ // 0 < r} ↦ closedBall p.1.1 (p.2.1 : ℝ)) '' univ := by
    rintro K ⟨x, hx, r, hr, rfl⟩
    exact ⟨⟨⟨x, hx⟩, ⟨r, hr⟩⟩, mem_univ _, rfl⟩
  have : Countable E₀ := hE₀.to_subtype
  exact (countable_univ.image _).mono himg

/-- Countability of `qOpenBallClass E E₀` when `E₀` is countable. -/
theorem countable_qOpenBallClass {E₀ : Set E} (hE₀ : E₀.Countable) :
    (qOpenBallClass E E₀).Countable := by
  have himg : qOpenBallClass E E₀ ⊆
      (fun p : E₀ × {r : ℚ // 0 < r} ↦ ball p.1.1 (p.2.1 : ℝ)) '' univ := by
    rintro U ⟨x, hx, r, hr, rfl⟩
    exact ⟨⟨⟨x, hx⟩, ⟨r, hr⟩⟩, mem_univ _, rfl⟩
  have : Countable E₀ := hE₀.to_subtype
  exact (countable_univ.image _).mono himg

/-- Countability of `countableBaseSet E₀` when `E₀` is countable. -/
theorem countable_countableBaseSet {E₀ : Set E} (hE₀ : E₀.Countable) :
    (countableBaseSet E E₀).Countable := by
  let Ccls := qClosedBallClass E E₀
  let Dcls := qOpenBallClass E E₀
  have : Countable Ccls := (countable_qClosedBallClass hE₀).to_subtype
  have : Countable Dcls := (countable_qOpenBallClass hE₀).to_subtype
  have himg : countableBaseSet E E₀ ⊆
      (fun p : Σ (mk : ℕ × ℕ), (Fin mk.1 → Ccls) × (Fin mk.2 → Dcls) ↦
        (⋂ i, chabautyMiss (p.2.1 i).1) ∩ ⋂ j, chabautyHit (p.2.2 j).1) '' univ := by
    rintro B ⟨m, k, C, D, hC, hD, rfl⟩
    refine ⟨⟨(m, k), (fun i ↦ ⟨C i, hC i⟩, fun j ↦ ⟨D j, hD j⟩)⟩, mem_univ _, rfl⟩
  exact (countable_univ.image _).mono himg

/-- In a proper metric space `E`, for every dense subset `E₀ ⊆ E`, `countableBaseSet E E₀` is a
topological basis for `ChabautyCloseds E`. -/
theorem isTopologicalBasis_countableBaseSet [ProperSpace E] {E₀ : Set E} (hE₀ : Dense E₀) :
    IsTopologicalBasis (countableBaseSet E E₀) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun F W hFW hW ↦ ?_
  · rintro B ⟨m, k, C, D, hC, hD, rfl⟩
    refine (isOpen_iInter_of_finite fun i ↦ ?_).inter (isOpen_iInter_of_finite fun j ↦ ?_)
    · obtain ⟨x, -, r, -, hCx⟩ := hC i
      rw [hCx]
      exact isOpen_chabautyMiss (isCompact_closedBall x (r : ℝ))
    · obtain ⟨x, -, r, -, hDx⟩ := hD j
      rw [hDx]
      exact isOpen_chabautyHit isOpen_ball
  · obtain ⟨K, k, O, hK, hO, ⟨hFK, hFO⟩, hbasic_sub⟩ :=
      ChabautyCloseds.mem_nhds_iff.mp (hW.mem_nhds hFW)
    have hK_cov : ∀ y : K, ∃ (x : E) (r : ℚ), x ∈ E₀ ∧ 0 < r ∧
        (y : E) ∈ ball x (r : ℝ) ∧ closedBall x (r : ℝ) ⊆ (F : Set E)ᶜ := by
      rintro ⟨y, hyK⟩
      have hy_compl : y ∈ (F : Set E)ᶜ := Disjoint.notMem_of_mem_right hFK hyK
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp F.isClosed.isOpen_compl y hy_compl
      obtain ⟨r, hr_pos_r, hr_lt⟩ := exists_rat_btwn (half_pos hδ_pos)
      have hr_pos : (0 : ℚ) < r := Rat.cast_pos.mp hr_pos_r
      obtain ⟨x, hxy, hxE₀⟩ := Metric.dense_iff.mp hE₀ y (r : ℝ) hr_pos_r
      rw [mem_ball] at hxy
      refine ⟨x, r, hxE₀, hr_pos, by simpa [mem_ball, dist_comm] using hxy, fun z hz ↦ ?_⟩
      refine hδ_sub (mem_ball.mpr ?_)
      have hzx : dist z x ≤ (r : ℝ) := mem_closedBall.mp hz
      calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
        _ < (r : ℝ) + (r : ℝ) := add_lt_add_of_le_of_lt hzx hxy
        _ < δ := by linarith
    choose x r hxE₀ hr_pos hy_ball hcl_sub using hK_cov
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun p : K ↦ ball (x p) (r p : ℝ))
      (fun _ ↦ isOpen_ball) fun y hyK ↦ mem_iUnion.mpr ⟨⟨y, hyK⟩, hy_ball ⟨y, hyK⟩⟩
    let eqv := t.equivFin
    let m : ℕ := t.card
    let C : Fin m → Set E := fun i ↦ closedBall (x (eqv.symm i)) (r (eqv.symm i) : ℝ)
    have hC_cls : ∀ i, C i ∈ qClosedBallClass E E₀ := fun i ↦
      ⟨x (eqv.symm i), hxE₀ _, r (eqv.symm i), hr_pos _, rfl⟩
    have hO_cov : ∀ j : Fin k, ∃ (z : E) (q : ℚ), z ∈ E₀ ∧ 0 < q ∧
        ((F : Set E) ∩ ball z (q : ℝ)).Nonempty ∧ ball z (q : ℝ) ⊆ O j := fun j ↦ by
      obtain ⟨y, hyF, hyO⟩ := mem_iInter.mp hFO j
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hO j) y hyO
      obtain ⟨q, hq_pos_r, hq_lt⟩ := exists_rat_btwn (half_pos hδ_pos)
      have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_pos_r
      obtain ⟨z, hzy, hzE₀⟩ := Metric.dense_iff.mp hE₀ y (q : ℝ) hq_pos_r
      rw [mem_ball] at hzy
      refine ⟨z, q, hzE₀, hq_pos, ⟨y, hyF, by simpa [mem_ball, dist_comm] using hzy⟩,
        fun w hw ↦ hδ_sub (mem_ball.mpr ?_)⟩
      have hwz : dist w z < (q : ℝ) := mem_ball.mp hw
      calc dist w y ≤ dist w z + dist z y := dist_triangle w z y
        _ < (q : ℝ) + (q : ℝ) := add_lt_add hwz hzy
        _ < δ := by linarith
    choose z q hzE₀ hq_pos hFz hq_sub using hO_cov
    let D : Fin k → Set E := fun j ↦ ball (z j) (q j : ℝ)
    have hD_cls : ∀ j, D j ∈ qOpenBallClass E E₀ := fun j ↦
      ⟨z j, hzE₀ j, q j, hq_pos j, rfl⟩
    let B : Set (ChabautyCloseds E) := (⋂ i, chabautyMiss (C i)) ∩ ⋂ j, chabautyHit (D j)
    refine ⟨B, ⟨m, k, C, D, hC_cls, hD_cls, rfl⟩, ⟨mem_iInter.mpr fun i ↦ ?_,
      mem_iInter.mpr fun j ↦ hFz j⟩, fun G hGB ↦ hbasic_sub ⟨?_, ?_⟩⟩
    · rw [mem_chabautyMiss]
      exact disjoint_compl_right.mono_right (hcl_sub (eqv.symm i))
    · rw [mem_chabautyMiss, disjoint_right]
      intro y hyK hyG
      obtain ⟨p, hpt, hyp⟩ := mem_iUnion₂.mp (ht_sub hyK)
      have hGmiss : Disjoint (G : Set E) (C (eqv ⟨p, hpt⟩)) :=
        mem_chabautyMiss.mp (mem_iInter.mp hGB.1 (eqv ⟨p, hpt⟩))
      have hyC : y ∈ C (eqv ⟨p, hpt⟩) := by
        simpa [C] using ball_subset_closedBall hyp
      exact Disjoint.notMem_of_mem_left hGmiss hyG hyC
    · refine mem_iInter.mpr fun j ↦ ?_
      exact chabautyHit_mono (hq_sub j) (mem_iInter.mp hGB.2 j)

end CountableBasis

section ContinuityRadiiAndUD

variable {E : Type*} [MetricSpace E] [ProperSpace E]

/-- The set $R = \bigcap_{x \in E_0, r \in \mathbb{Q}_+} (R_+(x, r) \cap R_-(x, r))$ of positive
shifts `s > 0` for which every `closedBall x (r + s)` and `closedBall x (r - s)` (`x ∈ E₀`,
`r ∈ ℚ_+`) is a `Q`-continuity set. -/
@[expose, nolint defsWithUnderscore]
def goodRadiusShiftSet (E₀ : Set E) (Q : ProbabilityMeasure (ChabautyCloseds E)) : Set ℝ :=
  {s : ℝ | 0 < s ∧ ∀ x ∈ E₀, ∀ r : ℚ, 0 < r →
    IsContinuitySet Q (closedBall x ((r : ℝ) + s)) ∧
      IsContinuitySet Q (closedBall x ((r : ℝ) - s))}

omit [ProperSpace E] in
/-- Definitional unfolding of `ChabautyCloseds.goodRadiusShiftSet`. -/
theorem goodRadiusShiftSet_def (E₀ : Set E) (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    goodRadiusShiftSet E₀ Q =
      {s : ℝ | 0 < s ∧ ∀ x ∈ E₀, ∀ r : ℚ, 0 < r →
        IsContinuitySet Q (closedBall x ((r : ℝ) + s)) ∧
          IsContinuitySet Q (closedBall x ((r : ℝ) - s))} := rfl

omit [ProperSpace E] in
@[simp, grind =]
theorem mem_goodRadiusShiftSet_iff {E₀ : Set E} {Q : ProbabilityMeasure (ChabautyCloseds E)}
    {s : ℝ} :
    s ∈ goodRadiusShiftSet E₀ Q ↔
      0 < s ∧ ∀ x ∈ E₀, ∀ r : ℚ, 0 < r →
        IsContinuitySet Q (closedBall x ((r : ℝ) + s)) ∧
          IsContinuitySet Q (closedBall x ((r : ℝ) - s)) := Iff.rfl

/-- When `E₀` is countable, the complement of `goodRadiusShiftSet E₀ Q` in `(0, ∞)` is countable. -/
theorem countable_Ioi_diff_goodRadiusShiftSet {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    (Ioi (0 : ℝ) \ goodRadiusShiftSet E₀ Q).Countable := by
  let bad : E₀ × {r : ℚ // 0 < r} → Set ℝ := fun p ↦
    ((fun s : ℝ ↦ (p.2.1 : ℝ) + s) ⁻¹' {t : ℝ | ¬ IsContinuitySet Q (closedBall p.1.1 t)}) ∪
      ((fun s : ℝ ↦ (p.2.1 : ℝ) - s) ⁻¹' {t : ℝ | ¬ IsContinuitySet Q (closedBall p.1.1 t)})
  have hbad_count : ∀ p, (bad p).Countable := fun ⟨⟨x, _⟩, ⟨r, _⟩⟩ ↦ by
    have hcont := countable_not_isContinuitySet_closedBall Q x
    exact (hcont.preimage (add_right_injective (r : ℝ))).union
      (hcont.preimage fun a b hab ↦ by dsimp only at hab; linarith)
  have : Countable E₀ := hE₀.to_subtype
  have hsub : Ioi (0 : ℝ) \ goodRadiusShiftSet E₀ Q ⊆ ⋃ p, bad p := by
    intro s ⟨hs0, hsnot⟩
    rw [mem_goodRadiusShiftSet_iff] at hsnot
    push Not at hsnot
    obtain ⟨x, hx, r, hr, hnot⟩ := hsnot hs0
    refine mem_iUnion.mpr ⟨⟨⟨x, hx⟩, ⟨r, hr⟩⟩, ?_⟩
    by_cases hp : IsContinuitySet Q (closedBall x ((r : ℝ) + s))
    · exact Or.inr (hnot hp)
    · exact Or.inl hp
  exact (countable_iUnion hbad_count).mono hsub

/-- Existence of a strictly decreasing sequence `s_k ↓ 0` inside `goodRadiusShiftSet E₀ Q`. -/
theorem exists_goodRadiusSeq {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ goodRadiusShiftSet E₀ Q) ∧ StrictAnti s ∧
      Tendsto s atTop (𝓝 0) := by
  have hex : ∀ u : ℝ, 0 < u → ∃ v : ℝ, v ∈ Ioo (0 : ℝ) u ∩ goodRadiusShiftSet E₀ Q := by
    intro u hu
    have hunc : ¬ (Ioo (0 : ℝ) u).Countable := by
      rw [Cardinal.Real.Ioo_countable_iff, not_le]
      exact hu
    by_contra hnone
    have hsub : Ioo (0 : ℝ) u ⊆ Ioi (0 : ℝ) \ goodRadiusShiftSet E₀ Q := by
      intro v hv
      exact ⟨hv.1, fun hvgood ↦ hnone ⟨v, hv, hvgood⟩⟩
    exact hunc ((countable_Ioi_diff_goodRadiusShiftSet hE₀ Q).mono hsub)
  let pair : ℕ → {v : ℝ // 0 < v ∧ v ∈ goodRadiusShiftSet E₀ Q ∧
      v < 1 / ((Nat.zero : ℝ) + 1)} :=
    Nat.rec
      (let p := (hex 1 zero_lt_one).choose
       let hp := (hex 1 zero_lt_one).choose_spec
       ⟨p, hp.1.1, hp.2, by simpa using hp.1.2⟩)
      fun k prev ↦
        let bound : ℝ := min prev.1 (1 / ((k : ℝ) + 2))
        have hbound : 0 < bound := lt_min prev.2.1 (by positivity)
        let p := (hex bound hbound).choose
        let hp := (hex bound hbound).choose_spec
        ⟨p, hp.1.1, hp.2, hp.1.2.trans_le ((min_le_left _ _).trans prev.2.2.2.le)⟩
  let s : ℕ → ℝ := fun k ↦ (pair k).1
  have hs_mem : ∀ k, s k ∈ goodRadiusShiftSet E₀ Q := fun k ↦ (pair k).2.2.1
  have hs_step : ∀ k, s (k + 1) < s k := fun k ↦ by
    have hp := (hex (min (pair k).1 (1 / ((k : ℝ) + 2)))
      (lt_min (pair k).2.1 (by positivity))).choose_spec.1.2
    exact hp.trans_le (min_le_left _ _)
  have hs_bound : ∀ k, 0 < s k ∧ s k < 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero => exact ⟨(pair 0).2.1, by simpa using (pair 0).2.2.2⟩
    | succ k =>
      have hp := (hex (min (pair k).1 (1 / ((k : ℝ) + 2)))
        (lt_min (pair k).2.1 (by positivity))).choose_spec.1
      refine ⟨hp.1, hp.2.trans_le ((min_le_right _ _).trans_eq ?_)⟩
      push_cast
      ring
  refine ⟨s, hs_mem, strictAnti_nat_of_succ_lt hs_step,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hs_bound k).1.le)
      fun k ↦ (hs_bound k).2.le⟩

/-- Chosen sequence `(s_k)_{k ∈ ℕ}` in `goodRadiusShiftSet E₀ Q` strictly decreasing to `0`. -/
@[nolint defsWithUnderscore]
noncomputable def goodRadiusSeq {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) : ℕ → ℝ :=
  (exists_goodRadiusSeq hE₀ Q).choose

theorem goodRadiusSeq_mem {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) (k : ℕ) :
    goodRadiusSeq hE₀ Q k ∈ goodRadiusShiftSet E₀ Q :=
  (exists_goodRadiusSeq hE₀ Q).choose_spec.1 k

theorem goodRadiusSeq_pos {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) (k : ℕ) :
    0 < goodRadiusSeq hE₀ Q k :=
  (goodRadiusSeq_mem hE₀ Q k).1

theorem strictAnti_goodRadiusSeq {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    StrictAnti (goodRadiusSeq hE₀ Q) :=
  (exists_goodRadiusSeq hE₀ Q).choose_spec.2.1

theorem tendsto_goodRadiusSeq {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    Tendsto (goodRadiusSeq hE₀ Q) atTop (𝓝 0) :=
  (exists_goodRadiusSeq hE₀ Q).choose_spec.2.2

/-- The countable dense set $D(E_0, Q) \subseteq (0, \infty)$ of positive continuity ball radii
generated by `goodRadiusSeq` (`r + s_k` and positive `r - s_k`). -/
@[expose, nolint defsWithUnderscore]
def goodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ (r : ℚ) (k : ℕ), 0 < r ∧
    (t = (r : ℝ) + goodRadiusSeq hE₀ Q k ∨ t = (r : ℝ) - goodRadiusSeq hE₀ Q k)}

/-- The unrestricted radius set $\{r + s_k : r \in \mathbb{Q}_+, k \in \mathbb{N}\} \cup
\{r - s_k : r \in \mathbb{Q}_+, k \in \mathbb{N}\}$ from line 269 of `arXiv:2507.16297v1`. -/
@[expose, nolint defsWithUnderscore]
def rawGoodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) : Set ℝ :=
  {t : ℝ | ∃ (r : ℚ) (k : ℕ), 0 < r ∧
    (t = (r : ℝ) + goodRadiusSeq hE₀ Q k ∨ t = (r : ℝ) - goodRadiusSeq hE₀ Q k)}

theorem goodBallRadii_subset_Ioi {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    goodBallRadii hE₀ Q ⊆ Ioi (0 : ℝ) :=
  fun _ ht ↦ ht.1

theorem goodBallRadii_subset_raw {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    goodBallRadii hE₀ Q ⊆ rawGoodBallRadii hE₀ Q :=
  fun _ ht ↦ ht.2

theorem countable_rawGoodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    (rawGoodBallRadii hE₀ Q).Countable := by
  have himg : rawGoodBallRadii hE₀ Q ⊆
      (fun p : ℚ × ℕ × Bool ↦
        if p.2.2 then (p.1 : ℝ) + goodRadiusSeq hE₀ Q p.2.1
        else (p.1 : ℝ) - goodRadiusSeq hE₀ Q p.2.1) '' univ := by
    rintro t ⟨r, k, -, rfl | rfl⟩
    · exact ⟨(r, k, true), mem_univ _, rfl⟩
    · exact ⟨(r, k, false), mem_univ _, rfl⟩
  exact (countable_univ.image _).mono himg

theorem countable_goodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    (goodBallRadii hE₀ Q).Countable :=
  (countable_rawGoodBallRadii hE₀ Q).mono (goodBallRadii_subset_raw hE₀ Q)

/-- Density of `goodBallRadii hE₀ Q` in `[0, ∞)`. -/
theorem Ici_zero_subset_closure_goodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) :
    Ici (0 : ℝ) ⊆ closure (goodBallRadii hE₀ Q) := by
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_goodRadiusSeq hE₀ Q).eventually
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hε))).exists
  have hsk_pos : 0 < goodRadiusSeq hE₀ Q k := goodRadiusSeq_pos hE₀ Q k
  have hsk_lt : goodRadiusSeq hE₀ Q k < ε / 2 := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hsk_pos] using hk
  let hi : ℝ := a + ε / 2 - goodRadiusSeq hE₀ Q k
  let lo : ℝ := max 0 (a - ε / 2 - goodRadiusSeq hE₀ Q k)
  have hlo_lt_hi : lo < hi := by
    have ha0 : 0 ≤ a := ha
    dsimp [lo, hi]
    rw [max_lt_iff]
    constructor <;> linarith
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hr_pos : (0 : ℚ) < r := by
    exact_mod_cast (le_max_left _ _).trans_lt hr_lo
  let t : ℝ := (r : ℝ) + goodRadiusSeq hE₀ Q k
  have ht_pos : 0 < t := by
    have : (0 : ℝ) < r := by exact_mod_cast hr_pos
    dsimp [t]
    linarith
  have ht_mem : t ∈ goodBallRadii hE₀ Q := ⟨ht_pos, r, k, hr_pos, Or.inl rfl⟩
  have ht_dist : dist a t < ε := by
    rw [Real.dist_eq, abs_lt]
    have hlow : a - ε / 2 - goodRadiusSeq hE₀ Q k < r :=
      (le_max_right _ _).trans_lt hr_lo
    dsimp [t, hi] at hr_hi ⊢
    constructor <;> linarith
  exact ⟨t, ht_mem, ht_dist⟩

/-- Every closed ball with center in `E₀` and radius in `rawGoodBallRadii hE₀ Q` (in particular
every `goodBallRadii hE₀ Q`) is a $Q$-continuity set. -/
theorem isContinuitySet_closedBall_of_mem_rawGoodBallRadii {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) {x : E} (hx : x ∈ E₀) {t : ℝ}
    (ht : t ∈ rawGoodBallRadii hE₀ Q) :
    IsContinuitySet Q (closedBall x t) := by
  obtain ⟨r, k, hr, rfl | rfl⟩ := ht
  · exact ((goodRadiusSeq_mem hE₀ Q k).2 x hx r hr).1
  · exact ((goodRadiusSeq_mem hE₀ Q k).2 x hx r hr).2

variable (E) in
/-- The convergence-determining family $\mathcal{U}(D)$ of finite nonempty unions of
closed balls centered in `E₀` with radii in `D`. -/
@[expose, nolint defsWithUnderscore]
def ballUnionClass (E₀ : Set E) (D : Set ℝ) : Set (Set E) :=
  {U : Set E | ∃ (m : ℕ) (_ : 0 < m) (x : Fin m → E) (r : Fin m → ℝ),
    (∀ i, x i ∈ E₀ ∧ r i ∈ D) ∧ U = ⋃ i, closedBall (x i) (r i)}

/-- Every `U ∈ ballUnionClass E E₀ D` is compact when `E` is a proper metric space. -/
theorem isCompact_of_mem_ballUnionClass {E₀ : Set E} {D : Set ℝ} {U : Set E}
    (hU : U ∈ ballUnionClass E E₀ D) : IsCompact U := by
  obtain ⟨m, -, x, r, -, rfl⟩ := hU
  exact isCompact_iUnion fun i ↦ isCompact_closedBall (x i) (r i)

/-- Every `U ∈ ballUnionClass E E₀ (rawGoodBallRadii hE₀ Q)` is a $Q$-continuity set. -/
theorem isContinuitySet_of_mem_ballUnionClass {E₀ : Set E} (hE₀ : E₀.Countable)
    (Q : ProbabilityMeasure (ChabautyCloseds E)) {U : Set E}
    (hU : U ∈ ballUnionClass E E₀ (rawGoodBallRadii hE₀ Q)) :
    IsContinuitySet Q U := by
  obtain ⟨m, -, x, r, hxr, rfl⟩ := hU
  have heq : ⋃ i : Fin m, closedBall (x i) (r i) =
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), closedBall (x i) (r i) := by
    ext y; simp
  rw [heq]
  exact isContinuitySet_biUnion Q Finset.univ (fun i ↦ closedBall (x i) (r i))
    fun i _ ↦ isContinuitySet_closedBall_of_mem_rawGoodBallRadii hE₀ Q (hxr i).1 (hxr i).2

omit [ProperSpace E] in
/-- Binary union closure of `ballUnionClass E E₀ D`. -/
theorem ballUnionClass_union {E₀ : Set E} {D : Set ℝ} {U₁ U₂ : Set E}
    (h₁ : U₁ ∈ ballUnionClass E E₀ D) (h₂ : U₂ ∈ ballUnionClass E E₀ D) :
    U₁ ∪ U₂ ∈ ballUnionClass E E₀ D := by
  obtain ⟨m₁, hm₁, x₁, r₁, hxr₁, rfl⟩ := h₁
  obtain ⟨m₂, hm₂, x₂, r₂, hxr₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, Fin.append x₁ x₂, Fin.append r₁ r₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [Fin.append_left]
      exact hxr₁ i₁
    · simp only [Fin.append_right]
      exact hxr₂ i₂
  · ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩)
      · refine ⟨Fin.castAdd m₂ i₁, ?_⟩
        simpa [Fin.append_left] using hi₁
      · refine ⟨Fin.natAdd m₁ i₂, ?_⟩
        simpa [Fin.append_right] using hi₂
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun i₁ h ↦ Or.inl ⟨i₁, by simpa [Fin.append_left] using h⟩)
        (fun i₂ h ↦ Or.inr ⟨i₂, by simpa [Fin.append_right] using h⟩) i hi

/-- **Arbitrary-filter finite-union convergence on a $\pi$-system**: if `P_sys` is closed under
binary intersections and the `Qs i`-measure of every set in `P_sys` converges along `l` to the
`Q`-measure, then the same convergence holds for every finite union of sets in `P_sys`. -/
theorem tendsto_measure_iUnion_of_piSystem {ι X : Type*}
    [MeasurableSpace X] {Qs : ι → ProbabilityMeasure X} {l : Filter ι} {Q : ProbabilityMeasure X}
    {P_sys : Set (Set X)} (h_inter : ∀ A ∈ P_sys, ∀ B ∈ P_sys, A ∩ B ∈ P_sys)
    (h_meas : ∀ A ∈ P_sys, MeasurableSet A)
    (h_conv : ∀ A ∈ P_sys, Tendsto (fun i ↦ (Qs i : Measure X) A) l (𝓝 ((Q : Measure X) A))) :
    ∀ (n : ℕ) (A : Fin n → Set X), (∀ j, A j ∈ P_sys) →
      Tendsto (fun i ↦ (Qs i : Measure X) (⋃ j, A j)) l (𝓝 ((Q : Measure X) (⋃ j, A j))) := by
  intro n
  induction n with
  | zero =>
    intro A _
    simp only [iUnion_of_empty, measure_empty]
    exact tendsto_const_nhds
  | succ n ih =>
    intro A hA
    let U₀ : Set X := A 0
    let U₁ : Set X := ⋃ j : Fin n, A j.succ
    have hU_eq : (⋃ j : Fin (n + 1), A j) = U₀ ∪ U₁ := by
      ext x
      simp only [mem_iUnion, mem_union, U₀, U₁]
      exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases (fun h ↦ Or.inl h) (fun j' h ↦ Or.inr ⟨j', h⟩) j hj,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j', hj'⟩ ↦ ⟨j'.succ, hj'⟩⟩
    have h_inter_eq : U₀ ∩ U₁ = ⋃ j : Fin n, (A 0 ∩ A j.succ) := by
      ext x
      simp [U₀, U₁, mem_inter_iff, mem_iUnion]
    have ht0 : Tendsto (fun i ↦ (Qs i : Measure X).real U₀) l (𝓝 ((Q : Measure X).real U₀)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (h_conv U₀ (hA 0))
    have ht1 : Tendsto (fun i ↦ (Qs i : Measure X).real U₁) l (𝓝 ((Q : Measure X).real U₁)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (ih (fun j ↦ A j.succ) (fun j ↦ hA j.succ))
    have ht01 :
        Tendsto (fun i ↦ (Qs i : Measure X).real (U₀ ∩ U₁)) l
          (𝓝 ((Q : Measure X).real (U₀ ∩ U₁))) := by
      rw [h_inter_eq]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (ih (fun j ↦ A 0 ∩ A j.succ) (fun j ↦ h_inter _ (hA 0) _ (hA j.succ)))
    have hU₁_meas : MeasurableSet U₁ := MeasurableSet.iUnion fun j ↦ h_meas _ (hA j.succ)
    have h_add_eq : ∀ ν : ProbabilityMeasure X,
        (ν : Measure X).real (U₀ ∪ U₁) =
          (ν : Measure X).real U₀ + (ν : Measure X).real U₁ -
            (ν : Measure X).real (U₀ ∩ U₁) := fun ν ↦ by
      have h := measureReal_union_add_inter hU₁_meas (measure_ne_top (ν : Measure X) U₀)
        (measure_ne_top (ν : Measure X) U₁)
      linarith
    have h_real :
        Tendsto (fun i ↦ (Qs i : Measure X).real (U₀ ∪ U₁)) l
          (𝓝 ((Q : Measure X).real (U₀ ∪ U₁))) := by
      simp_rw [h_add_eq]
      exact (ht0.add ht1).sub ht01
    rw [hU_eq]
    have h_back : ∀ (ν : ProbabilityMeasure X) (S : Set X),
        ENNReal.ofReal ((ν : Measure X).real S) = (ν : Measure X) S := fun ν _ ↦
      MeasureTheory.ofReal_measureReal (measure_ne_top _ _)
    have h_enn := (ENNReal.continuous_ofReal.tendsto _).comp h_real
    simpa only [Function.comp_def, h_back] using h_enn

private lemma closedBall_add_seq_eventually_disjoint {x : E} {r : ℝ} {s : ℕ → ℝ}
    (hs_lim : Tendsto s atTop (𝓝 0))
    {F : ChabautyCloseds E} (hF : Disjoint (F : Set E) (closedBall x r)) :
    ∃ k : ℕ, Disjoint (F : Set E) (closedBall x (r + s k)) := by
  by_contra hnot
  push Not at hnot
  let K : ℕ → Set E := fun k ↦ (F : Set E) ∩ closedBall x (r + s k)
  have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ Set.not_disjoint_iff_nonempty_inter.mp (hnot k)
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    (isCompact_closedBall x (r + s k)).inter_left F.isClosed
  have hK_cl : ∀ k, IsClosed (K k) := fun k ↦ F.isClosed.inter isClosed_closedBall
  have h_dir : Directed (· ⊇ ·) K := fun a b ↦ by
    rcases le_total (s a) (s b) with hab | hba
    · exact ⟨a, Subset.rfl, inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))⟩
    · exact ⟨b, inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)), Subset.rfl⟩
  obtain ⟨y, hy_inter⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K h_dir hK_ne hK_comp hK_cl
  have hyF : y ∈ (F : Set E) := (mem_iInter.mp hy_inter 0).1
  have h_add : Tendsto (fun k ↦ r + s k) atTop (𝓝 r) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add hs_lim
  have hy_le : dist y x ≤ r := le_of_tendsto_of_tendsto tendsto_const_nhds h_add
    (Eventually.of_forall fun k ↦ (mem_iInter.mp hy_inter k).2)
  exact hF.notMem_of_mem_left hyF hy_le

private lemma chabautyMiss_closedBall_eq_iUnion {x : E} {r : ℝ} {s : ℕ → ℝ}
    (hs_pos : ∀ k, 0 < s k) (hs_lim : Tendsto s atTop (𝓝 0)) :
    chabautyMiss (closedBall x r) = ⋃ k : ℕ, chabautyMiss (closedBall x (r + s k)) := by
  refine Subset.antisymm (fun F hF ↦ ?_) (iUnion_subset fun k ↦ ?_)
  · obtain ⟨k, hk⟩ := closedBall_add_seq_eventually_disjoint hs_lim hF
    exact mem_iUnion.mpr ⟨k, hk⟩
  · exact chabautyMiss_anti (closedBall_subset_closedBall (by linarith [hs_pos k]))

omit [ProperSpace E] in
private lemma ball_eq_iUnion_closedBall_sub {z : E} {t : ℝ} {s : ℕ → ℝ}
    (hs_pos : ∀ l, 0 < s l) (hs_lim : Tendsto s atTop (𝓝 0)) :
    ball z t = ⋃ l ∈ {l : ℕ | s l < t}, closedBall z (t - s l) := by
  refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset fun l hl ↦ ?_)
  · have hy_lt : dist y z < t := mem_ball.mp hy
    obtain ⟨l, hl⟩ := (hs_lim.eventually (gt_mem_nhds (sub_pos.mpr hy_lt))).exists
    refine mem_iUnion₂.mpr ⟨l, ?_, ?_⟩
    · exact (lt_sub_iff_add_lt.mp hl).trans_le' (by linarith [dist_nonneg (x := y) (y := z)])
    · rw [mem_closedBall]
      linarith
  · exact closedBall_subset_ball (by linarith [hs_pos l])

/-- **Theorem 1 (Weak convergence on $(\mathcal{F}, \tau_F)$ via $\mathcal{U}(D)$)**:
on any proper metric space `E` with countable dense subset `E₀`, a filter-indexed family `Qs` of
probability measures on `ChabautyCloseds E` converges weakly to `Q` if and only if
`Qs i (chabautyHit U) → Q (chabautyHit U)` for all
`U ∈ ballUnionClass E E₀ (goodBallRadii hE₀ Q)`. -/
theorem tendsto_iff_forall_mem_ballUnionClass_tendsto_hit {ι : Type*}
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Qs : ι → ProbabilityMeasure (ChabautyCloseds E)} {l : Filter ι}
    {Q : ProbabilityMeasure (ChabautyCloseds E)} :
    Tendsto Qs l (𝓝 Q) ↔
      ∀ U ∈ ballUnionClass E E₀ (goodBallRadii hE₀_count Q),
        Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)) (chabautyHit U)) l
          (𝓝 ((Q : Measure (ChabautyCloseds E)) (chabautyHit U))) := by
  constructor
  · intro hQ U hU
    have hU_cont : IsContinuitySet Q U := isContinuitySet_of_mem_ballUnionClass hE₀_count Q
      (by obtain ⟨m, hm, x, r, hxr, rfl⟩ := hU
          exact ⟨m, hm, x, r, fun i ↦ ⟨(hxr i).1, (hxr i).2.2⟩, rfl⟩)
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ
      (isContinuitySet_iff.mp hU_cont)
  · intro h_hit
    rcases l.eq_or_neBot with rfl | hl
    · exact tendsto_bot
    let D := goodBallRadii hE₀_count Q
    let isGoodBall : Set E → Prop := fun B ↦ ∃ x ∈ E₀, ∃ r ∈ D, B = closedBall x r
    let 𝒞 : Set (Set (ChabautyCloseds E)) :=
      {S | ∃ (U : Set E) (k : ℕ) (B : Fin k → Set E),
        (U = ∅ ∨ U ∈ ballUnionClass E E₀ D) ∧ (∀ j, isGoodBall (B j)) ∧
        S = chabautyMiss U ∩ ⋂ j, chabautyHit (B j)}
    have h_inter_𝒞 : ∀ S₁ ∈ 𝒞, ∀ S₂ ∈ 𝒞, S₁ ∩ S₂ ∈ 𝒞 := by
      rintro S₁ ⟨U₁, k₁, B₁, hU₁, hB₁, rfl⟩ S₂ ⟨U₂, k₂, B₂, hU₂, hB₂, rfl⟩
      have hU_union : U₁ ∪ U₂ = ∅ ∨ U₁ ∪ U₂ ∈ ballUnionClass E E₀ D := by
        rcases hU₁ with rfl | h₁ <;> rcases hU₂ with rfl | h₂
        · exact Or.inl (empty_union ∅)
        · exact Or.inr (by simpa using h₂)
        · exact Or.inr (by simpa using h₁)
        · exact Or.inr (ballUnionClass_union h₁ h₂)
      refine ⟨U₁ ∪ U₂, k₁ + k₂, Fin.append B₁ B₂, hU_union, fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · simpa [Fin.append_left] using hB₁ j₁
        · simpa [Fin.append_right] using hB₂ j₂
      · ext F
        simp only [mem_inter_iff, mem_chabautyMiss, chabautyMiss_union, mem_iInter]
        constructor
        · rintro ⟨⟨hF1, hFB1⟩, ⟨hF2, hFB2⟩⟩
          refine ⟨⟨hF1, hF2⟩, fun j ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j⟩
          · simpa [Fin.append_left] using hFB1 j₁
          · simpa [Fin.append_right] using hFB2 j₂
        · rintro ⟨⟨hF1, hF2⟩, hFB⟩
          refine ⟨⟨hF1, fun j₁ ↦ ?_⟩, ⟨hF2, fun j₂ ↦ ?_⟩⟩
          · simpa [Fin.append_left] using hFB (Fin.castAdd k₂ j₁)
          · simpa [Fin.append_right] using hFB (Fin.natAdd k₁ j₂)
    have h_meas_𝒞 : ∀ S ∈ 𝒞, MeasurableSet S := by
      rintro S ⟨U, k, B, hU, hB, rfl⟩
      have hU_comp : IsCompact U := by
        rcases hU with rfl | hU_cls
        · exact isCompact_empty
        · exact isCompact_of_mem_ballUnionClass hU_cls
      have hB_comp : ∀ j, IsCompact (B j) := fun j ↦ by
        obtain ⟨x, -, r, -, hBj⟩ := hB j
        rw [hBj]
        exact isCompact_closedBall x r
      exact (isOpen_chabautyMiss hU_comp).measurableSet.inter
        (MeasurableSet.iInter fun j ↦ (isClosed_chabautyHit (hB_comp j)).measurableSet)
    have h_conv_step : ∀ (k : ℕ) (U : Set E) (B : Fin k → Set E),
        (U = ∅ ∨ U ∈ ballUnionClass E E₀ D) → (∀ j, isGoodBall (B j)) →
        Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E))
            (chabautyMiss U ∩ ⋂ j, chabautyHit (B j))) l
          (𝓝 ((Q : Measure (ChabautyCloseds E)) (chabautyMiss U ∩ ⋂ j, chabautyHit (B j)))) := by
      intro k
      induction k with
      | zero =>
        intro U B hU _
        simp_rw [show chabautyMiss U ∩ ⋂ j : Fin 0, chabautyHit (B j) = chabautyMiss U by
          ext F; simp]
        rcases hU with rfl | hU_cls
        · simp only [chabautyMiss_empty, measure_univ]
          exact tendsto_const_nhds
        · have h_hit := h_hit U hU_cls
          have h_miss_eq : ∀ ν : ProbabilityMeasure (ChabautyCloseds E),
              (ν : Measure (ChabautyCloseds E)) (chabautyMiss U) =
                1 - (ν : Measure (ChabautyCloseds E)) (chabautyHit U) := fun ν ↦ by
            rw [← compl_chabautyHit, measure_compl
              (isClosed_chabautyHit (isCompact_of_mem_ballUnionClass hU_cls)).measurableSet
              (measure_ne_top _ _), measure_univ]
          simp_rw [h_miss_eq]
          exact ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h_hit
            (Or.inl ENNReal.one_ne_top)
      | succ k ih =>
        intro U B hU hB
        let S₀ : Set (ChabautyCloseds E) := chabautyMiss U ∩ ⋂ j : Fin k, chabautyHit (B j.castSucc)
        let Bk : Set E := B (Fin.last k)
        let S₁ : Set (ChabautyCloseds E) :=
          chabautyMiss (U ∪ Bk) ∩ ⋂ j : Fin k, chabautyHit (B j.castSucc)
        have hBk_cls : Bk ∈ ballUnionClass E E₀ D := by
          obtain ⟨x, hx, r, hr, hBk⟩ := hB (Fin.last k)
          exact ⟨1, zero_lt_one, fun _ ↦ x, fun _ ↦ r, fun _ ↦ ⟨hx, hr⟩,
            by ext y; simp [Bk, hBk]⟩
        have hU_Bk : U ∪ Bk = ∅ ∨ U ∪ Bk ∈ ballUnionClass E E₀ D := by
          rcases hU with rfl | hU_cls
          · exact Or.inr (by simpa using hBk_cls)
          · exact Or.inr (ballUnionClass_union hU_cls hBk_cls)
        have ht₀ := ih U (fun j ↦ B j.castSucc) hU (fun j ↦ hB j.castSucc)
        have ht₁ := ih (U ∪ Bk) (fun j ↦ B j.castSucc) hU_Bk (fun j ↦ hB j.castSucc)
        have hS₁_sub : S₁ ⊆ S₀ := fun F ⟨hmiss, hhit⟩ ↦
          ⟨chabautyMiss_anti subset_union_left hmiss, hhit⟩
        have hS_diff : chabautyMiss U ∩ ⋂ j : Fin (k + 1), chabautyHit (B j) = S₀ \ S₁ := by
          ext F
          simp only [S₀, S₁, Bk, mem_inter_iff, Set.mem_sdiff, mem_chabautyMiss,
            chabautyMiss_union, mem_iInter, Fin.forall_fin_succ', mem_chabautyHit,
            ← Set.not_disjoint_iff_nonempty_inter]
          tauto
        have hS₁_meas : MeasurableSet S₁ := h_meas_𝒞 S₁ ⟨U ∪ Bk, k, fun j ↦ B j.castSucc,
          hU_Bk, fun j ↦ hB j.castSucc, rfl⟩
        have ht₀_real : Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)).real S₀) l
            (𝓝 ((Q : Measure (ChabautyCloseds E)).real S₀)) :=
          (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht₀
        have ht₁_real : Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)).real S₁) l
            (𝓝 ((Q : Measure (ChabautyCloseds E)).real S₁)) :=
          (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht₁
        have h_real : Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)).real (S₀ \ S₁)) l
            (𝓝 ((Q : Measure (ChabautyCloseds E)).real (S₀ \ S₁))) := by
          simp_rw [measureReal_sdiff hS₁_sub hS₁_meas (measure_ne_top _ _)]
          exact ht₀_real.sub ht₁_real
        have h_back : ∀ (ν : ProbabilityMeasure (ChabautyCloseds E)),
            ENNReal.ofReal ((ν : Measure (ChabautyCloseds E)).real (S₀ \ S₁)) =
              (ν : Measure (ChabautyCloseds E)) (S₀ \ S₁) := fun _ ↦
          MeasureTheory.ofReal_measureReal (measure_ne_top _ _)
        have h_enn := (ENNReal.continuous_ofReal.tendsto _).comp h_real
        rw [hS_diff]
        simpa only [Function.comp_def, h_back] using h_enn
    have h_conv_𝒞 : ∀ S ∈ 𝒞,
        Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)) S) l
          (𝓝 ((Q : Measure (ChabautyCloseds E)) S)) := by
      rintro S ⟨U, k, B, hU, hB, rfl⟩
      exact h_conv_step k U B hU hB
    have h_finUnion := tendsto_measure_iUnion_of_piSystem h_inter_𝒞 h_meas_𝒞 h_conv_𝒞
    have h_base_decomp : ∀ B ∈ countableBaseSet E E₀,
        ∃ (I : Type) (_ : Countable I) (C : I → Set (ChabautyCloseds E)),
          (∀ p, C p ∈ 𝒞) ∧ B = ⋃ p, C p := by
      rintro B ⟨m, k, C, D, hC_cls, hD_cls, rfl⟩
      choose x hxE₀ r hr_pos hCx using hC_cls
      choose z hzE₀ t ht_pos hDt using hD_cls
      let s := goodRadiusSeq hE₀_count Q
      have hs_pos : ∀ n, 0 < s n := goodRadiusSeq_pos hE₀_count Q
      have hs_lim : Tendsto s atTop (𝓝 0) := tendsto_goodRadiusSeq hE₀_count Q
      let idxType := (Fin m → ℕ) × {v : Fin k → ℕ // ∀ j, s (v j) < (t j : ℝ)}
      have hC_miss : ∀ i : Fin m, chabautyMiss (C i) =
          ⋃ n : ℕ, chabautyMiss (closedBall (x i) ((r i : ℝ) + s n)) := fun i ↦ by
        rw [hCx i]
        exact chabautyMiss_closedBall_eq_iUnion hs_pos hs_lim
      have hD_hit : ∀ j : Fin k, chabautyHit (D j) =
          ⋃ l ∈ {n : ℕ | s n < (t j : ℝ)},
            chabautyHit (closedBall (z j) ((t j : ℝ) - s l)) := fun j ↦ by
        rw [hDt j, ball_eq_iUnion_closedBall_sub hs_pos hs_lim, chabautyHit_biUnion]
      let fam : idxType → Set (ChabautyCloseds E) := fun ⟨u, v⟩ ↦
        chabautyMiss (⋃ i : Fin m, closedBall (x i) ((r i : ℝ) + s (u i))) ∩
          ⋂ j : Fin k, chabautyHit (closedBall (z j) ((t j : ℝ) - s (v.1 j)))
      refine ⟨idxType, inferInstance, fam, fun ⟨u, v⟩ ↦ ?_, ?_⟩
      · have hU_cls : (⋃ i : Fin m, closedBall (x i) ((r i : ℝ) + s (u i))) = ∅ ∨
            (⋃ i : Fin m, closedBall (x i) ((r i : ℝ) + s (u i))) ∈
              ballUnionClass E E₀ (goodBallRadii hE₀_count Q) := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · exact Or.inl (by simp)
          · refine Or.inr ⟨m, hm_pos, x, fun i ↦ (r i : ℝ) + s (u i), fun i ↦ ⟨hxE₀ i, ?_⟩, rfl⟩
            have hr_real : (0 : ℝ) < r i := by exact_mod_cast hr_pos i
            exact ⟨by linarith [hs_pos (u i)], r i, u i, hr_pos i, Or.inl rfl⟩
        refine ⟨_, k, fun j ↦ closedBall (z j) ((t j : ℝ) - s (v.1 j)), hU_cls, fun j ↦ ?_, rfl⟩
        have hpos : 0 < (t j : ℝ) - s (v.1 j) := sub_pos.mpr (v.2 j)
        exact ⟨z j, hzE₀ j, (t j : ℝ) - s (v.1 j), ⟨hpos, t j, v.1 j, ht_pos j, Or.inr rfl⟩, rfl⟩
      · ext F
        simp only [fam, mem_inter_iff, chabautyMiss_iUnion, mem_iInter, mem_iUnion]
        constructor
        · rintro ⟨hFmiss, hFhit⟩
          have hu_ex : ∀ i : Fin m, ∃ n : ℕ,
              F ∈ chabautyMiss (closedBall (x i) ((r i : ℝ) + s n)) :=
            fun i ↦ mem_iUnion.mp ((hC_miss i) ▸ hFmiss i)
          choose u hu using hu_ex
          have hv_ex : ∀ j : Fin k, ∃ n : ℕ, s n < (t j : ℝ) ∧
              F ∈ chabautyHit (closedBall (z j) ((t j : ℝ) - s n)) := fun j ↦ by
            have hj := hFhit j
            rw [hD_hit j] at hj
            simpa only [mem_iUnion₂, mem_ofPred_eq, exists_prop] using hj
          choose v hv1 hv2 using hv_ex
          exact ⟨⟨u, ⟨v, hv1⟩⟩, mem_iInter.mpr hu, mem_iInter.mpr hv2⟩
        · rintro ⟨⟨u, v⟩, hu, hv⟩
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · rw [hC_miss i]
            exact mem_iUnion.mpr ⟨u i, mem_iInter.mp hu i⟩
          · rw [hD_hit j]
            exact mem_iUnion₂.mpr ⟨v.1 j, v.2 j, mem_iInter.mp hv j⟩
    rw [ProbabilityMeasure.tendsto_iff_tendstoTopsoe]
    intro O hO
    let ℬ₀ := {B ∈ countableBaseSet E E₀ | B ⊆ O}
    have hℬ₀_count : ℬ₀.Countable := (countable_countableBaseSet hE₀_count).mono (sep_subset _ _)
    have hO_eq : O = ⋃ B ∈ ℬ₀, B := Subset.antisymm (fun F hFO ↦ by
      obtain ⟨B, hB_cls, hFB, hBO⟩ :=
        (isTopologicalBasis_countableBaseSet hE₀_dense).exists_subset_of_mem_open hFO hO
      exact mem_iUnion₂.mpr ⟨B, ⟨hB_cls, hBO⟩, hFB⟩) (iUnion₂_subset fun _ hB ↦ hB.2)
    have : Countable ℬ₀ := hℬ₀_count.to_subtype
    let parts : ℬ₀ → Σ (I : Type), {p : I → Set (ChabautyCloseds E) //
        Countable I ∧ ∀ x, p x ∈ 𝒞} := fun B ↦
      ⟨(h_base_decomp B.1 B.2.1).choose,
        (h_base_decomp B.1 B.2.1).choose_spec.choose_spec.choose,
        (h_base_decomp B.1 B.2.1).choose_spec.choose,
        (h_base_decomp B.1 B.2.1).choose_spec.choose_spec.choose_spec.1⟩
    let idx := Σ B : ℬ₀, (parts B).1
    have : Countable idx := @instCountableSigma ℬ₀ (fun B ↦ (parts B).1) _
      fun B ↦ (parts B).2.2.1
    let g : idx → Set (ChabautyCloseds E) := fun ⟨B, x⟩ ↦ (parts B).2.1 x
    have hg_mem : ∀ p : idx, g p ∈ 𝒞 := fun ⟨B, x⟩ ↦ (parts B).2.2.2 x
    have hO_idx : O = ⋃ p : idx, g p := by
      refine Subset.antisymm (fun F hFO ↦ ?_) (iUnion_subset fun ⟨B, x⟩ ↦ ?_)
      · rw [hO_eq] at hFO
        obtain ⟨B, hB, hFB⟩ := mem_iUnion₂.mp hFO
        have hBeq := (h_base_decomp B hB.1).choose_spec.choose_spec.choose_spec.2
        rw [hBeq] at hFB
        obtain ⟨x, hx⟩ := mem_iUnion.mp hFB
        exact mem_iUnion.mpr ⟨⟨⟨B, hB⟩, x⟩, hx⟩
      · have hBeq := (h_base_decomp B.1 B.2.1).choose_spec.choose_spec.choose_spec.2
        have hBsub : B.1 ⊆ O := B.2.2
        refine Subset.trans ?_ hBsub
        rw [hBeq]
        exact subset_iUnion _ x
    rcases isEmpty_or_nonempty idx with _ | _
    · have hO_empty : O = ∅ := by rw [hO_idx, iUnion_of_empty]
      rw [hO_empty, measure_empty]
      exact bot_le
    · obtain ⟨f, hf⟩ := exists_surjective_nat idx
      let seq : ℕ → Set (ChabautyCloseds E) := g ∘ f
      have hseq_mem : ∀ n, seq n ∈ 𝒞 := fun n ↦ hg_mem (f n)
      have hO_iUnion : O = ⋃ n : ℕ, seq n := by
        rw [hO_idx]
        exact Subset.antisymm
          (iUnion_subset fun p ↦ let ⟨n, hn⟩ := hf p; hn ▸ subset_iUnion seq n)
          (iUnion_subset fun n ↦ subset_iUnion g (f n))
      have hO_eq_N : (Q : Measure (ChabautyCloseds E)) O =
          ⨆ N : ℕ, (Q : Measure (ChabautyCloseds E)) (⋃ n : Fin N, seq n) := by
        have h_mono : Monotone (fun N : ℕ ↦ ⋃ n : Fin N, seq n) := fun m n hmn F hF ↦ by
          obtain ⟨j, hj⟩ := mem_iUnion.mp hF
          exact mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hmn⟩, hj⟩
        have h_un : (⋃ N : ℕ, ⋃ n : Fin N, seq n) = O := by
          rw [hO_iUnion]
          ext F
          simp only [mem_iUnion]
          exact ⟨fun ⟨N, j, hj⟩ ↦ ⟨j.1, hj⟩,
            fun ⟨n, hn⟩ ↦ ⟨n + 1, ⟨n, Nat.lt_succ_self n⟩, hn⟩⟩
        rw [← h_un, h_mono.measure_iUnion]
      rw [hO_eq_N]
      refine iSup_le fun N ↦ ?_
      have h_fin_lim : (Q : Measure (ChabautyCloseds E)) (⋃ n : Fin N, seq n) =
          l.liminf fun i ↦ (Qs i : Measure (ChabautyCloseds E)) (⋃ n : Fin N, seq n) :=
        (h_finUnion N (fun j ↦ seq j.1) (fun j ↦ hseq_mem j.1)).liminf_eq.symm
      rw [h_fin_lim]
      refine liminf_le_liminf (Eventually.of_forall fun i ↦ measure_mono ?_)
      rw [hO_iUnion]
      exact iUnion_subset fun j ↦ subset_iUnion seq j.1

/-- Unrestricted-radius variant of Theorem 1 using `rawGoodBallRadii`
(`\{r \pm s_k : r \in \mathbb{Q}_+, k \in \mathbb{N}\}`). -/
theorem tendsto_iff_forall_mem_ballUnionClass_raw_tendsto_hit {ι : Type*}
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Qs : ι → ProbabilityMeasure (ChabautyCloseds E)} {l : Filter ι}
    {Q : ProbabilityMeasure (ChabautyCloseds E)} :
    Tendsto Qs l (𝓝 Q) ↔
      ∀ U ∈ ballUnionClass E E₀ (rawGoodBallRadii hE₀_count Q),
        Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)) (chabautyHit U)) l
          (𝓝 ((Q : Measure (ChabautyCloseds E)) (chabautyHit U))) := by
  constructor
  · intro hQ U hU
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hQ
      (isContinuitySet_iff.mp (isContinuitySet_of_mem_ballUnionClass hE₀_count Q hU))
  · intro h_raw
    refine (tendsto_iff_forall_mem_ballUnionClass_tendsto_hit hE₀_count hE₀_dense).mpr fun U hU ↦
      h_raw U ?_
    obtain ⟨m, hm, x, r, hxr, rfl⟩ := hU
    exact ⟨m, hm, x, r, fun i ↦ ⟨(hxr i).1, goodBallRadii_subset_raw hE₀_count Q (hxr i).2⟩, rfl⟩

end ContinuityRadiiAndUD

section VaughanUD

/-- **Theorem 1 via Vaughan's proper metric**: on any locally compact, Hausdorff,
second-countable topological space `E`, equipping `E` with `vaughanMetricSpace E` (whose
induced topology is definitionally identical to that of `E`) produces a countable dense set `E₀`
and countable dense radius set `D(E₀, Q)` such that `Qs → Q` weakly on `(ChabautyCloseds E, τ_F)`
along an arbitrary filter `l` if and only if hitting probabilities converge on `𝒰(D(E₀, Q))`. -/
theorem tendsto_iff_forall_mem_ballUnionClass_tendsto_hit_vaughan {ι E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {Qs : ι → ProbabilityMeasure (ChabautyCloseds E)} {l : Filter ι}
    {Q : ProbabilityMeasure (ChabautyCloseds E)} :
    Tendsto Qs l (𝓝 Q) ↔
      let mE : MetricSpace E := vaughanMetricSpace E
      have hP : @ProperSpace E mE.toPseudoMetricSpace := properSpace_vaughanMetricSpace E
      ∀ U ∈ @ballUnionClass E mE E₀ (@goodBallRadii E mE hP E₀ hE₀_count Q),
        Tendsto (fun i ↦ (Qs i : Measure (ChabautyCloseds E)) (chabautyHit U)) l
          (𝓝 ((Q : Measure (ChabautyCloseds E)) (chabautyHit U))) := by
  let mE : MetricSpace E := vaughanMetricSpace E
  have hP : @ProperSpace E mE.toPseudoMetricSpace := properSpace_vaughanMetricSpace E
  exact @tendsto_iff_forall_mem_ballUnionClass_tendsto_hit E mE hP ι E₀ hE₀_count hE₀_dense Qs l Q

end VaughanUD

end TheoremUD

end ChabautyCloseds

/-! ### 3. Random closed set convergence in distribution and `ℝ` witnesses -/

open ChabautyCloseds TopologicalSpace.ChabautyCloseds

section DistributionalUD

/-- **Random closed set convergence in distribution**: on any proper metric space
`E` with countable dense subset `E₀`, a family of random closed sets `(C i)` converges in
distribution to `C₀` in `(ChabautyCloseds E, τ_F)` along an arbitrary filter `l` if and only if
`P i {ω | ((C i ω : Set E) ∩ U).Nonempty} → P' {ω' | ((C₀ ω' : Set E) ∩ U).Nonempty}` for every
`U ∈ ballUnionClass E E₀ (goodBallRadii hE₀_count Q₀)` (where `Q₀` is the law of `C₀`). -/
theorem tendstoInDistribution_chabautyCloseds_iff {ι E Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable) (hE₀_dense : Dense E₀)
    {C : (i : ι) → Ω i → ChabautyCloseds E} {l : Filter ι} {C₀ : Ω' → ChabautyCloseds E}
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hC : ∀ i, AEMeasurable (C i) (P i)) (hC₀ : AEMeasurable C₀ P') :
    TendstoInDistribution C l C₀ P P' ↔
      ∀ U ∈ ballUnionClass E E₀
          (goodBallRadii hE₀_count (⟨P'.map C₀, inferInstance⟩)),
        Tendsto (fun i ↦ P i {ω | ((C i ω : Set E) ∩ U).Nonempty}) l
          (𝓝 (P' {ω' | ((C₀ ω' : Set E) ∩ U).Nonempty})) := by
  let Qs : ι → ProbabilityMeasure (ChabautyCloseds E) :=
    fun i ↦ ⟨(P i).map (C i), inferInstance⟩
  let Q₀ : ProbabilityMeasure (ChabautyCloseds E) :=
    ⟨P'.map C₀, inferInstance⟩
  have heq : TendstoInDistribution C l C₀ P P' ↔ Tendsto Qs l (𝓝 Q₀) :=
    ⟨fun h ↦ h.tendsto, fun h ↦ ⟨hC, hC₀, h⟩⟩
  rw [heq, tendsto_iff_forall_mem_ballUnionClass_tendsto_hit hE₀_count hE₀_dense]
  refine forall₂_congr fun U hU ↦ ?_
  have hU_comp : IsCompact U := isCompact_of_mem_ballUnionClass hU
  have hU_meas : MeasurableSet (chabautyHit U) := (isClosed_chabautyHit hU_comp).measurableSet
  have h_map_i : ∀ i, (Qs i : Measure (ChabautyCloseds E)) (chabautyHit U) =
      P i {ω | ((C i ω : Set E) ∩ U).Nonempty} := fun i ↦ by
    change (P i).map (C i) (chabautyHit U) = P i ((C i) ⁻¹' chabautyHit U)
    exact Measure.map_apply_of_aemeasurable (hC i) hU_meas
  have h_map_0 : (Q₀ : Measure (ChabautyCloseds E)) (chabautyHit U) =
      P' {ω' | ((C₀ ω' : Set E) ∩ U).Nonempty} := by
    change P'.map C₀ (chabautyHit U) = P' (C₀ ⁻¹' chabautyHit U)
    exact Measure.map_apply_of_aemeasurable hC₀ hU_meas
  simp_rw [h_map_i, h_map_0]

/-- Hitting probability equality `P' {C₀ ∩ U ≠ ∅} = P' {C₀ ∩ interior U ≠ ∅}` for every
`U ∈ ballUnionClass E E₀ (goodBallRadii hE₀_count Q₀)` (lines 371 of `arXiv:2507.16297v1`). -/
theorem measure_inter_ballUnionClass_eq_interior {E Ω' : Type*} {m' : MeasurableSpace Ω'}
    [MetricSpace E] [ProperSpace E]
    {E₀ : Set E} (hE₀_count : E₀.Countable)
    {C₀ : Ω' → ChabautyCloseds E} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hC₀ : AEMeasurable C₀ P') {U : Set E}
    (hU : U ∈ ballUnionClass E E₀
      (goodBallRadii hE₀_count (⟨P'.map C₀, inferInstance⟩))) :
    P' {ω' | ((C₀ ω' : Set E) ∩ U).Nonempty} =
      P' {ω' | ((C₀ ω' : Set E) ∩ interior U).Nonempty} := by
  let Q₀ : ProbabilityMeasure (ChabautyCloseds E) :=
    ⟨P'.map C₀, inferInstance⟩
  have hU_comp : IsCompact U := isCompact_of_mem_ballUnionClass hU
  have hU_cont : IsContinuitySet Q₀ U := isContinuitySet_of_mem_ballUnionClass hE₀_count Q₀
    (by obtain ⟨m, hm, x, r, hxr, rfl⟩ := hU
        exact ⟨m, hm, x, r, fun i ↦ ⟨(hxr i).1, goodBallRadii_subset_raw hE₀_count Q₀ (hxr i).2⟩,
          rfl⟩)
  have h_eq := (isContinuitySet_iff_measure_hit_eq hU_comp).mp hU_cont
  have h_lhs : (Q₀ : Measure (ChabautyCloseds E)) (chabautyHit U) =
      P' {ω' | ((C₀ ω' : Set E) ∩ U).Nonempty} :=
    Measure.map_apply_of_aemeasurable hC₀ (isClosed_chabautyHit hU_comp).measurableSet
  have h_rhs : (Q₀ : Measure (ChabautyCloseds E)) (chabautyHit (interior U)) =
      P' {ω' | ((C₀ ω' : Set E) ∩ interior U).Nonempty} :=
    Measure.map_apply_of_aemeasurable hC₀ (isOpen_chabautyHit isOpen_interior).measurableSet
  exact h_lhs.symm.trans (h_eq.trans h_rhs)

end DistributionalUD

section RealWitnesses

/-- Concrete convergence witness in `(ChabautyCloseds ℝ, τ_F)`: the deterministic singleton
sequence `{1 / (n + 1 : ℝ)}` converges weakly to `{0}` along `atTop`. -/
theorem tendsto_dirac_singleton_inv_add_one_real :
    Tendsto (fun n : ℕ ↦ diracProba (ChabautyCloseds.singleton (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (diracProba (ChabautyCloseds.singleton (0 : ℝ)))) := by
  have h_sgl : Tendsto
      (fun n : ℕ ↦ (ChabautyCloseds.singleton (1 / ((n : ℝ) + 1)) : ChabautyCloseds ℝ)) atTop
      (𝓝 (ChabautyCloseds.singleton (0 : ℝ))) :=
    (ChabautyCloseds.continuous_singleton.tendsto (0 : ℝ)).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact (continuous_diracProba.tendsto (ChabautyCloseds.singleton (0 : ℝ))).comp h_sgl

/-- The `ballUnionClass` hitting probabilities of `diracProba (singleton (1 / (n + 1 : ℝ)))`
converge to those of `diracProba (singleton (0 : ℝ))` for `E₀ = Set.range ((↑) : ℚ → ℝ)`. -/
theorem tendsto_dirac_singleton_inv_add_one_real_ballUnionClass :
    let E₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    let Q₀ : ProbabilityMeasure (ChabautyCloseds ℝ) :=
      diracProba (ChabautyCloseds.singleton (0 : ℝ))
    ∀ U ∈ ballUnionClass ℝ E₀ (goodBallRadii (countable_range ((↑) : ℚ → ℝ)) Q₀),
      Tendsto (fun n : ℕ ↦
          (diracProba (ChabautyCloseds.singleton (1 / ((n : ℝ) + 1))) :
              Measure (ChabautyCloseds ℝ))
            (chabautyHit U))
        atTop (𝓝 ((Q₀ : Measure (ChabautyCloseds ℝ)) (chabautyHit U))) := by
  intro E₀ Q₀
  exact (tendsto_iff_forall_mem_ballUnionClass_tendsto_hit (countable_range ((↑) : ℚ → ℝ))
    Rat.denseRange_cast).mp tendsto_dirac_singleton_inv_add_one_real

end RealWitnesses

end Papers.arxiv_2507_16297
