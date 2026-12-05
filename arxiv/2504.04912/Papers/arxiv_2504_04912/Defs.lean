module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yair Censor and Alexander J. Zaslavski, "An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets", arXiv:2504.04912 (v1),
https://arxiv.org/abs/2504.04912v1.
Original paper copyright (c) 2025 Yair Censor and Alexander J. Zaslavski (and supplied notice
"(c) 2022 Communications in Optimization Theory"), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2504_04912/README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Unions of Convex Sets, Metric Projections, and Convex-Domain Piece Selection

This module formalizes under standard Lean axioms the foundational definitions, metric-projection
identities, closed-ball projection formulas, and convex-domain piece-selection theorem from
Yair Censor and Alexander J. Zaslavski, *An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets*, `arXiv:2504.04912v1`.

Working over an arbitrary real inner product / Hilbert space `H` (without any finite-dimensionality
restriction), we connect orthogonal projections onto nonempty complete/closed convex subsets
(`GameTheory.hilbertProjection`) and closed balls (`TauCeti.projClosedBall`) with set-valued metric
projections (`NormedSpace.metricProjSet`), define pairwise-disjoint finite unions of nonempty closed
convex sets (UCS decompositions and UCS sets), establish the finite-piece decomposition and
proximinality of metric projections onto UCS sets, give a concrete non-uniqueness witness on `ℝ`,
and prove that whenever the metric projection onto a UCS set is single-valued throughout a nonempty
convex domain `D`, a single piece strictly dominates all others across the entire domain `D`.

## Main declarations

* `Papers.arxiv_2504_04912.norm_sub_hilbertProjection_eq_infDist`,
  `Papers.arxiv_2504_04912.hilbertProjection_mem_metricProjSet`,
  `Papers.arxiv_2504_04912.metricProjSet_eq_singleton_hilbertProjection`,
  `Papers.arxiv_2504_04912.norm_sub_hilbertProjection_sq_add_le`,
  `Papers.arxiv_2504_04912.existsUnique_mem_and_norm_sub_eq_infDist`,
  `isChebyshev_of_isClosed_convex`: metric-projection and Fejér obtuse-angle bridges
  for nonempty complete/closed convex subsets in real inner product and Hilbert spaces.
* `Papers.arxiv_2504_04912.closedBall_add_singleton`,
  `Papers.arxiv_2504_04912.infDist_closedBall_eq_max`,
  `Papers.arxiv_2504_04912.metricProjSet_closedBall_eq_singleton_projClosedBall`,
  `hilbertProjection_closedBall_eq_projClosedBall`: pointwise translation, exact
  infimum distance, and metric/Hilbert projection formulas for closed balls.
* `Papers.arxiv_2504_04912.IsUCSDecomposition`, `Papers.arxiv_2504_04912.isUCSDecomposition_def`,
  `isUCSDecomposition_iff`, `isUCSDecomposition_iff_inter_eq_empty`,
  `IsUCSSet`, `isUCSSet_def`, `isUCSSet_iff`:
  finite decompositions into pairwise-disjoint nonempty closed convex pieces and UCS sets, together
  with nonemptiness and closedness of the finite union.
* `Papers.arxiv_2504_04912.mem_metricProjSet_iUnion_iff`, `Papers.arxiv_2504_04912.ucsPieceProj`,
  `Papers.arxiv_2504_04912.ucsPieceProj_def`, `Papers.arxiv_2504_04912.ucsPieceProj_mem`,
  `Papers.arxiv_2504_04912.norm_sub_ucsPieceProj_eq_infDist`,
  `metricProjSet_piece_eq_singleton`, `ucsPieceProj_eq_self`,
  `ucsPieceProj_injective`, `lipschitzWith_one_ucsPieceProj`,
  `continuous_ucsPieceProj`, `norm_sub_ucsPieceProj_sq_add_le`:
  metric projections onto UCS unions and component Hilbert projections onto individual pieces.
* `Papers.arxiv_2504_04912.nearestPieceIndices`, `Papers.arxiv_2504_04912.nearestPieceIndices_def`,
  `mem_nearestPieceIndices_iff`, `nearestPieceIndices_nonempty`,
  `Papers.arxiv_2504_04912.nearestPieceIndices_eq_singleton_iff`,
  `Papers.arxiv_2504_04912.infDist_iUnion_eq_of_mem_nearestPieceIndices`,
  `Papers.arxiv_2504_04912.mem_nearestPieceIndices_iff_norm_sub_ucsPieceProj_le`,
  `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_image_nearestPieceIndices`,
  `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_setOf_ucsPieceProj`,
  `Papers.arxiv_2504_04912.metricProjSet_iUnion_nonempty`,
  `Papers.arxiv_2504_04912.IsUCSDecomposition.isProximinal_iUnion`,
  `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_of_forall_infDist_lt`,
  `Papers.arxiv_2504_04912.subsingleton_metricProjSet_iUnion_iff`,
  `Papers.arxiv_2504_04912.exists_eq_singleton_metricProjSet_iUnion_iff`,
  `Papers.arxiv_2504_04912.subsingleton_metricProjSet_iUnion_iff_existsUnique`,
  `Papers.arxiv_2504_04912.exists_isUCSDecomposition_not_subsingleton_metricProjSet`:
  nearest-piece index sets, finite-piece projection representation, proximinality, singleton
  characterization via strict distance gap, and non-uniqueness witness on `ℝ`.
* `Papers.arxiv_2504_04912.existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex`,
  `Papers.arxiv_2504_04912.existsUnique_piece_metricProjSet_eq_singleton_and_infDist_lt_of_convex`,
  `exists_piece_metricProjSet_subset_of_convex`: uniform nearest-piece selection over
  nonempty convex domains on which the UCS metric projection is single-valued.

## Source correspondence

* Section 2 (`\label{sec:preliminaries}`, lines 141–160):
  - Closed-ball and distance preliminaries: `Papers.arxiv_2504_04912.closedBall_add_singleton`,
    `Papers.arxiv_2504_04912.infDist_closedBall_eq_max`,
    `Papers.arxiv_2504_04912.metricProjSet_closedBall_eq_singleton_projClosedBall`,
    `Papers.arxiv_2504_04912.hilbertProjection_closedBall_eq_projClosedBall`.
  - Orthogonal projection onto nonempty closed convex sets (`\eqref{eq:2.1}`):
    `Papers.arxiv_2504_04912.norm_sub_hilbertProjection_eq_infDist`,
    `Papers.arxiv_2504_04912.hilbertProjection_mem_metricProjSet`,
    `Papers.arxiv_2504_04912.metricProjSet_eq_singleton_hilbertProjection`,
    `Papers.arxiv_2504_04912.existsUnique_mem_and_norm_sub_eq_infDist`,
    `Papers.arxiv_2504_04912.isChebyshev_of_isClosed_convex`.
  - Fejér / Pythagorean projection inequality (`\eqref{eq:eq (26)}`):
    `Papers.arxiv_2504_04912.norm_sub_hilbertProjection_sq_add_le`,
    `Papers.arxiv_2504_04912.norm_sub_ucsPieceProj_sq_add_le`.
* Section 3 (`\label{sec:the-problem}`, lines 162–215):
  - Definition 3.1 (`\label{def:UCS}`, `\eqref{eq:pairwise-disjoint}`, `\eqref{eq:USC-set}`):
    `IsUCSDecomposition`, `isUCSDecomposition_iff_inter_eq_empty`,
    `Papers.arxiv_2504_04912.IsUCSSet`.
  - Definition 3.2 (`\label{def:proj-on-ucs}`): `mem_metricProjSet_iUnion_iff`.
  - Remark 3.3 (`\label{remark:proj}`): `Papers.arxiv_2504_04912.ucsPieceProj`,
    `nearestPieceIndices`, `nearestPieceIndices_nonempty`,
    `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_image_nearestPieceIndices`,
    `Papers.arxiv_2504_04912.metricProjSet_iUnion_eq_setOf_ucsPieceProj`,
    `Papers.arxiv_2504_04912.metricProjSet_iUnion_nonempty`,
    `Papers.arxiv_2504_04912.IsUCSDecomposition.isProximinal_iUnion`,
    `Papers.arxiv_2504_04912.subsingleton_metricProjSet_iUnion_iff`,
    `Papers.arxiv_2504_04912.exists_eq_singleton_metricProjSet_iUnion_iff`.
* Section 4 non-uniqueness remark (lines 273–277):
  `Papers.arxiv_2504_04912.exists_isUCSDecomposition_not_subsingleton_metricProjSet`.
* Section 4, Proposition 4.3 (`\label{prop:prop2.1}`, lines 481–524):
  `Papers.arxiv_2504_04912.exists_piece_metricProjSet_subset_of_convex`,
  `Papers.arxiv_2504_04912.existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex`,
  `Papers.arxiv_2504_04912.existsUnique_piece_metricProjSet_eq_singleton_and_infDist_lt_of_convex`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2504_04912

/-! ### Closed-ball translation and radial distance in normed spaces -/

section NormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H]

/-- Pointwise translation of a closed ball `Metric.closedBall c r` by a singleton `{v}` shifts its
center to `c + v`. -/
theorem closedBall_add_singleton (c : H) (r : ℝ) (v : H) :
    Metric.closedBall c r + ({v} : Set H) = Metric.closedBall (c + v) r := by
  ext y
  simp only [Set.add_singleton, Set.mem_image, mem_closedBall_iff_norm]
  refine ⟨?_, fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩⟩
  · rintro ⟨a, ha, rfl⟩
    have hsub : a + v - (c + v) = a - c := by abel
    rwa [hsub]
  · have hsub : y - v - c = y - (c + v) := by abel
    rwa [hsub]

/-- The set of indices in `Fin n` attaining the minimal distance `Metric.infDist x (Ω t)` among all
pieces `Ω s`. -/
def nearestPieceIndices {n : ℕ} (Ω : Fin n → Set H) (x : H) : Set (Fin n) :=
  {t : Fin n | ∀ s : Fin n, Metric.infDist x (Ω t) ≤ Metric.infDist x (Ω s)}

/-- Defining formula for `Papers.arxiv_2504_04912.nearestPieceIndices`. -/
theorem nearestPieceIndices_def {n : ℕ} (Ω : Fin n → Set H) (x : H) :
    nearestPieceIndices Ω x =
      {t : Fin n | ∀ s : Fin n, Metric.infDist x (Ω t) ≤ Metric.infDist x (Ω s)} := rfl

/-- Membership in `nearestPieceIndices Ω x` holds if and only if `Ω t` has minimal
infimum distance to `x` among all `s : Fin n`. -/
@[simp, grind =]
theorem mem_nearestPieceIndices_iff {n : ℕ} {Ω : Fin n → Set H} {x : H} {t : Fin n} :
    t ∈ nearestPieceIndices Ω x ↔
      ∀ s : Fin n, Metric.infDist x (Ω t) ≤ Metric.infDist x (Ω s) := Iff.rfl

/-- For `0 < n`, the set of nearest piece indices `nearestPieceIndices Ω x` is nonempty. -/
theorem nearestPieceIndices_nonempty {n : ℕ} (hn : 0 < n) (Ω : Fin n → Set H) (x : H) :
    (nearestPieceIndices Ω x).Nonempty := by
  have hfin : (Finset.univ : Finset (Fin n)).Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.univ_nonempty
  obtain ⟨t, -, ht⟩ :=
    Finset.exists_min_image Finset.univ (fun s ↦ Metric.infDist x (Ω s)) hfin
  exact ⟨t, fun s ↦ ht s (Finset.mem_univ s)⟩

/-- The nearest-piece index set `nearestPieceIndices Ω x` equals the singleton `{t}` if and only if
`Ω t` is strictly closer to `x` than every other piece `Ω s` (`s ≠ t`). -/
theorem nearestPieceIndices_eq_singleton_iff {n : ℕ} {Ω : Fin n → Set H} {x : H} {t : Fin n} :
    nearestPieceIndices Ω x = {t} ↔
      ∀ s : Fin n, s ≠ t → Metric.infDist x (Ω t) < Metric.infDist x (Ω s) := by
  refine ⟨fun h s hst ↦ ?_, fun ht ↦ ?_⟩
  · have ht_mem : t ∈ nearestPieceIndices Ω x := h ▸ Set.mem_singleton t
    refine lt_of_le_of_ne (ht_mem s) fun heq ↦ hst ?_
    have hs_mem : s ∈ nearestPieceIndices Ω x :=
      mem_nearestPieceIndices_iff.mpr fun u ↦ heq ▸ ht_mem u
    rwa [h, Set.mem_singleton_iff] at hs_mem
  · ext u
    simp only [mem_nearestPieceIndices_iff, Set.mem_singleton_iff]
    refine ⟨fun hu ↦ by_contra fun hut ↦ (lt_of_le_of_lt (hu t) (ht u hut)).false, ?_⟩
    rintro rfl
    intro s
    rcases eq_or_ne s u with rfl | hsu
    · exact le_rfl
    · exact (ht s hsu).le

end NormedAddCommGroup

section NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- In a real normed space, the infimum distance from `x` to a closed ball `Metric.closedBall c r`
of nonnegative radius `0 ≤ r` equals `max (‖x - c‖ - r) 0`. -/
theorem infDist_closedBall_eq_max {c : H} {r : ℝ} (hr : 0 ≤ r) (x : H) :
    Metric.infDist x (Metric.closedBall c r) = max (‖x - c‖ - r) 0 := by
  by_cases hx : ‖x - c‖ ≤ r
  · have hmem : x ∈ Metric.closedBall c r := mem_closedBall_iff_norm.mpr hx
    rw [infDist_zero_of_mem hmem, max_eq_right (sub_nonpos.mpr hx)]
  · have hlt : r < ‖x - c‖ := not_le.mp hx
    have hpos : 0 < ‖x - c‖ := hr.trans_lt hlt
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    refine le_antisymm ?_ ?_
    · have hp_mem : TauCeti.projClosedBall c r x ∈ Metric.closedBall c r :=
        TauCeti.mem_closedBall_projClosedBall hr x
      calc Metric.infDist x (Metric.closedBall c r)
          ≤ dist x (TauCeti.projClosedBall c r x) := infDist_le_dist_of_mem hp_mem
        _ = ‖x - (c + (r / ‖x - c‖) • (x - c))‖ := by
            rw [dist_eq_norm, TauCeti.projClosedBall_of_lt_norm_sub hlt]
        _ = ‖(1 - r / ‖x - c‖) • (x - c)‖ := by
            congr 1
            rw [sub_smul, one_smul]
            abel
        _ = ‖x - c‖ - r := by
            have hnonneg : 0 ≤ 1 - r / ‖x - c‖ := sub_nonneg.mpr ((div_le_one hpos).mpr hlt.le)
            rw [norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, one_mul,
              div_mul_cancel₀ _ hpos.ne']
    · refine (le_infDist (nonempty_closedBall.mpr hr)).mpr fun y hy ↦ ?_
      rw [mem_closedBall_iff_norm] at hy
      rw [dist_eq_norm]
      have htri : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := norm_sub_le_norm_sub_add_norm_sub x y c
      linarith

end NormedSpace

/-! ### Hilbert convex projections and closed-ball metric projections -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The distance from `x` to `GameTheory.hilbertProjection K hne hcomp hconv x` equals the infimum
distance `Metric.infDist x K`. -/
theorem norm_sub_hilbertProjection_eq_infDist {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : H) :
    ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ = Metric.infDist x K := by
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf K hne hcomp hconv x, Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]

/-- For a nonempty complete convex set `K`, `GameTheory.hilbertProjection K hne hcomp hconv x`
belongs to `NormedSpace.metricProjSet K x`. -/
theorem hilbertProjection_mem_metricProjSet {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : H) :
    GameTheory.hilbertProjection K hne hcomp hconv x ∈ NormedSpace.metricProjSet K x :=
  NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mpr
    ⟨GameTheory.hilbertProjection_mem K hne hcomp hconv x,
      norm_sub_hilbertProjection_eq_infDist hne hcomp hconv x⟩

/-- For a nonempty complete convex set `K` in a real inner product space, the metric projection set
`NormedSpace.metricProjSet K x` is the singleton
`{GameTheory.hilbertProjection K hne hcomp hconv x}`. -/
theorem metricProjSet_eq_singleton_hilbertProjection {K : Set H} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (x : H) :
    NormedSpace.metricProjSet K x = {GameTheory.hilbertProjection K hne hcomp hconv x} := by
  ext y
  rw [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hilbertProjection_mem_metricProjSet hne hcomp hconv x⟩
  obtain ⟨hyK, hyd⟩ := (NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne).mp hy
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  have hpK : p ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv x
  have hle : ‖x - y‖ ≤ ‖x - p‖ := hyd p hpK
  have hsq : ‖y - p‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hexp : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 - 2 * ⟪y - p, x - p⟫ + ‖x - p‖ ^ 2 := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (y - p) (x - p)
    have hvi : ⟪y - p, x - p⟫ ≤ 0 := by
      rw [real_inner_comm]
      exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hyK
    linarith
  rw [norm_sub_rev y x] at hsq
  have hle_sq : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hzero : ‖y - p‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

/-- **Fejér / Pythagorean obtuse-angle inequality** for `GameTheory.hilbertProjection`: for every
`z ∈ K`, `‖z - p‖ ^ 2 + ‖x - p‖ ^ 2 ≤ ‖z - x‖ ^ 2` where
`p = GameTheory.hilbertProjection K hne hcomp hconv x`. -/
theorem norm_sub_hilbertProjection_sq_add_le {K : Set H} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (x : H) {z : H} (hz : z ∈ K) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 +
      ‖x - GameTheory.hilbertProjection K hne hcomp hconv x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv x
  have hexp : ‖z - x‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, x - p⟫ + ‖x - p‖ ^ 2 := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (z - p) (x - p)
  have hvi : ⟪z - p, x - p⟫ ≤ 0 := by
    rw [real_inner_comm]
    exact GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv x hz
  linarith

/-- In any real inner product space (without assuming completeness), the metric projection set onto
`Metric.closedBall c r` for `0 ≤ r` is the singleton `{TauCeti.projClosedBall c r x}`. -/
theorem metricProjSet_closedBall_eq_singleton_projClosedBall {c : H} {r : ℝ} (hr : 0 ≤ r)
    (x : H) :
    NormedSpace.metricProjSet (Metric.closedBall c r) x = {TauCeti.projClosedBall c r x} := by
  have hne : (Metric.closedBall c r).Nonempty := nonempty_closedBall.mpr hr
  set p := TauCeti.projClosedBall c r x
  have hp_mem : p ∈ Metric.closedBall c r := TauCeti.mem_closedBall_projClosedBall hr x
  ext y
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne, Set.mem_singleton_iff]
  refine ⟨fun ⟨hy_mem, hy_le⟩ ↦ ?_, ?_⟩
  · have hpy := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le c r x hy_mem
    have hle_sq : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hy_le p hp_mem) 2
    have hzero : ‖p - y‖ ^ 2 ≤ 0 := by linarith
    have heq : p = y :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))
    exact heq.symm
  · rintro rfl
    refine ⟨hp_mem, fun z hz ↦ ?_⟩
    have hsq := TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le c r x hz
    have hle_sq : ‖x - p‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      linarith [sq_nonneg ‖p - z‖]
    by_contra! hlt
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - z)]

/-! ### UCS decompositions and UCS sets -/

/-- A finite family `Ω : Fin n → Set H` is a **UCS (union of convex sets) decomposition** if
`0 < n`, every piece `Ω s` is nonempty, closed, and convex over `ℝ`, and distinct pieces are
pairwise disjoint. -/
def IsUCSDecomposition {n : ℕ} (Ω : Fin n → Set H) : Prop :=
  0 < n ∧ (∀ s : Fin n, (Ω s).Nonempty ∧ IsClosed (Ω s) ∧ Convex ℝ (Ω s)) ∧
    Pairwise (fun s t ↦ Disjoint (Ω s) (Ω t))

/-- Defining formula for `Papers.arxiv_2504_04912.IsUCSDecomposition`. -/
theorem isUCSDecomposition_def {n : ℕ} (Ω : Fin n → Set H) :
    IsUCSDecomposition Ω =
      (0 < n ∧ (∀ s : Fin n, (Ω s).Nonempty ∧ IsClosed (Ω s) ∧ Convex ℝ (Ω s)) ∧
        Pairwise (fun s t ↦ Disjoint (Ω s) (Ω t))) := rfl

/-- Unfolding characterization of `Papers.arxiv_2504_04912.IsUCSDecomposition`. -/
@[simp, grind =]
theorem isUCSDecomposition_iff {n : ℕ} {Ω : Fin n → Set H} :
    IsUCSDecomposition Ω ↔
      0 < n ∧ (∀ s : Fin n, (Ω s).Nonempty ∧ IsClosed (Ω s) ∧ Convex ℝ (Ω s)) ∧
        Pairwise (fun s t ↦ Disjoint (Ω s) (Ω t)) := Iff.rfl

/-- Characterization of `IsUCSDecomposition` writing pairwise disjointness as
`Ω s ∩ Ω t = ∅` for all `s ≠ t`. -/
theorem isUCSDecomposition_iff_inter_eq_empty {n : ℕ} {Ω : Fin n → Set H} :
    IsUCSDecomposition Ω ↔
      0 < n ∧ (∀ s : Fin n, (Ω s).Nonempty ∧ IsClosed (Ω s) ∧ Convex ℝ (Ω s)) ∧
        ∀ s t : Fin n, s ≠ t → Ω s ∩ Ω t = ∅ := by
  rw [isUCSDecomposition_iff]
  refine and_congr_right' (and_congr_right' ⟨fun h s t hst ↦ ?_, fun h s t hst ↦ ?_⟩)
  · exact Set.disjoint_iff_inter_eq_empty.mp (h hst)
  · exact Set.disjoint_iff_inter_eq_empty.mpr (h s t hst)

namespace IsUCSDecomposition

/-- A UCS decomposition has a positive number of pieces `0 < n`. -/
theorem pos {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) : 0 < n := hΩ.1

/-- Every piece `Ω s` of a UCS decomposition is nonempty. -/
theorem nonempty {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (s : Fin n) :
    (Ω s).Nonempty := (hΩ.2.1 s).1

/-- Every piece `Ω s` of a UCS decomposition is closed in `H`. -/
theorem isClosed {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (s : Fin n) :
    IsClosed (Ω s) := (hΩ.2.1 s).2.1

/-- Every piece `Ω s` of a UCS decomposition is convex over `ℝ`. -/
theorem convex {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (s : Fin n) :
    Convex ℝ (Ω s) := (hΩ.2.1 s).2.2

/-- The pieces of a UCS decomposition are pairwise disjoint. -/
theorem pairwise_disjoint {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) :
    Pairwise (fun s t ↦ Disjoint (Ω s) (Ω t)) := hΩ.2.2

/-- Any two distinct pieces `s ≠ t` of a UCS decomposition are disjoint. -/
theorem disjoint {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) {s t : Fin n}
    (hst : s ≠ t) : Disjoint (Ω s) (Ω t) := hΩ.2.2 hst

/-- Any two distinct pieces `s ≠ t` of a UCS decomposition have empty intersection
`Ω s ∩ Ω t = ∅`. -/
theorem inter_eq_empty {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) {s t : Fin n}
    (hst : s ≠ t) : Ω s ∩ Ω t = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (hΩ.disjoint hst)

/-- The union `⋃ s, Ω s` of a UCS decomposition is nonempty. -/
theorem nonempty_iUnion {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) :
    (⋃ s, Ω s).Nonempty :=
  (hΩ.nonempty ⟨0, hΩ.pos⟩).mono (Set.subset_iUnion Ω _)

/-- The union `⋃ s, Ω s` of a UCS decomposition is closed in `H`. -/
theorem isClosed_iUnion {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) :
    IsClosed (⋃ s, Ω s) :=
  isClosed_iUnion_of_finite hΩ.isClosed

end IsUCSDecomposition

/-- A subset `S : Set H` is a **union of convex sets (UCS) set** if it is the union `⋃ s, Ω s` of a
UCS decomposition `Ω : Fin n → Set H`. -/
def IsUCSSet (S : Set H) : Prop :=
  ∃ (n : ℕ) (Ω : Fin n → Set H), IsUCSDecomposition Ω ∧ S = ⋃ s, Ω s

/-- Defining formula for `Papers.arxiv_2504_04912.IsUCSSet`. -/
theorem isUCSSet_def (S : Set H) :
    IsUCSSet S = ∃ (n : ℕ) (Ω : Fin n → Set H), IsUCSDecomposition Ω ∧ S = ⋃ s, Ω s := rfl

/-- Unfolding characterization of `Papers.arxiv_2504_04912.IsUCSSet`. -/
@[simp, grind =]
theorem isUCSSet_iff {S : Set H} :
    IsUCSSet S ↔ ∃ (n : ℕ) (Ω : Fin n → Set H), IsUCSDecomposition Ω ∧ S = ⋃ s, Ω s := Iff.rfl

/-- The union `⋃ s, Ω s` of any UCS decomposition is a UCS set. -/
theorem IsUCSDecomposition.isUCSSet_iUnion {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) : IsUCSSet (⋃ s, Ω s) :=
  ⟨n, Ω, hΩ, rfl⟩

/-- Every UCS set is nonempty. -/
theorem IsUCSSet.nonempty {S : Set H} (hS : IsUCSSet S) : S.Nonempty := by
  rcases hS with ⟨_, _, hΩ, rfl⟩
  exact hΩ.nonempty_iUnion

/-- Every UCS set is closed in `H`. -/
theorem IsUCSSet.isClosed {S : Set H} (hS : IsUCSSet S) : IsClosed S := by
  rcases hS with ⟨_, _, hΩ, rfl⟩
  exact hΩ.isClosed_iUnion

/-- Metric projection characterization onto a UCS union `⋃ s, Ω s`: `y` belongs to
`NormedSpace.metricProjSet (⋃ s, Ω s) x` if and only if `y ∈ ⋃ s, Ω s` and `‖x - y‖ ≤ ‖z - x‖` for
every `z ∈ ⋃ s, Ω s`. -/
theorem mem_metricProjSet_iUnion_iff {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    {x y : H} :
    y ∈ NormedSpace.metricProjSet (⋃ s, Ω s) x ↔
      y ∈ ⋃ s, Ω s ∧ ∀ z ∈ ⋃ s, Ω s, ‖x - y‖ ≤ ‖z - x‖ := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hΩ.nonempty_iUnion]
  exact and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ by rw [norm_sub_rev x z]

/-- For a UCS decomposition `Ω`, an index `t : Fin n` lies in `nearestPieceIndices Ω x` if and only
if `Metric.infDist x (Ω t)` equals the distance `Metric.infDist x (⋃ s, Ω s)` to the full union. -/
theorem infDist_iUnion_eq_of_mem_nearestPieceIndices {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} {t : Fin n} :
    t ∈ nearestPieceIndices Ω x ↔ Metric.infDist x (Ω t) = Metric.infDist x (⋃ s, Ω s) := by
  rw [mem_nearestPieceIndices_iff]
  refine ⟨fun ht ↦ le_antisymm ?_
      (infDist_le_infDist_of_subset (Set.subset_iUnion Ω t) (hΩ.nonempty t)), fun heq s ↦ ?_⟩
  · refine (le_infDist hΩ.nonempty_iUnion).mpr fun z hz ↦ ?_
    obtain ⟨s, hzs⟩ := Set.mem_iUnion.mp hz
    exact (ht s).trans (infDist_le_dist_of_mem hzs)
  · rw [heq]
    exact infDist_le_infDist_of_subset (Set.subset_iUnion Ω s) (hΩ.nonempty s)

end InnerProductSpace

/-! ### Complete Hilbert space projections, UCS proximinality, and convex-domain piece selection -/

section CompleteSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a complete real Hilbert space, every nonempty closed convex subset `K` admits a unique point
`p ∈ K` attaining `‖x - p‖ = Metric.infDist x K`. -/
theorem existsUnique_mem_and_norm_sub_eq_infDist {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (x : H) :
    ∃! p : H, p ∈ K ∧ ‖x - p‖ = Metric.infDist x K := by
  have hsing := metricProjSet_eq_singleton_hilbertProjection hne hcl.isComplete hconv x
  refine ⟨GameTheory.hilbertProjection K hne hcl.isComplete hconv x, ?_, fun p hp ↦ ?_⟩
  · exact NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mp
      (hsing ▸ Set.mem_singleton _)
  · have hp_mem : p ∈ NormedSpace.metricProjSet K x :=
      NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mpr hp
    rwa [hsing, Set.mem_singleton_iff] at hp_mem

/-- Every nonempty closed convex subset of a complete real Hilbert space is a Chebyshev set. -/
theorem isChebyshev_of_isClosed_convex {K : Set H} (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) :
    NormedSpace.IsChebyshev K := by
  rw [NormedSpace.isChebyshev_iff]
  intro x
  simp_rw [dist_eq_norm]
  exact existsUnique_mem_and_norm_sub_eq_infDist hne hcl hconv x

/-- In a complete real Hilbert space, `GameTheory.hilbertProjection` onto a closed ball
`Metric.closedBall c r` (`0 ≤ r`) agrees with the explicit radial formula
`TauCeti.projClosedBall c r x`. -/
theorem hilbertProjection_closedBall_eq_projClosedBall {c : H} {r : ℝ} (hr : 0 ≤ r) (x : H) :
    GameTheory.hilbertProjection (Metric.closedBall c r) (Metric.nonempty_closedBall.mpr hr)
      Metric.isClosed_closedBall.isComplete (convex_closedBall c r) x =
      TauCeti.projClosedBall c r x := by
  symm
  exact (GameTheory.eq_hilbertProjection_iff (Metric.nonempty_closedBall.mpr hr)
    Metric.isClosed_closedBall.isComplete (convex_closedBall c r)).mpr
    ⟨TauCeti.mem_closedBall_projClosedBall hr x,
      fun y hy ↦ TauCeti.inner_sub_projClosedBall_nonpos c r x hy⟩

/-- Orthogonal projection `P_{Ω_s}(x)` onto the `s`-th convex piece `Ω s` of a UCS decomposition in
a complete real Hilbert space. -/
noncomputable def ucsPieceProj {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) (x : H) : H :=
  GameTheory.hilbertProjection (Ω s) (hΩ.nonempty s) (hΩ.isClosed s).isComplete (hΩ.convex s) x

/-- Defining formula for `Papers.arxiv_2504_04912.ucsPieceProj`. -/
theorem ucsPieceProj_def {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (s : Fin n)
    (x : H) :
    ucsPieceProj hΩ s x =
      GameTheory.hilbertProjection (Ω s) (hΩ.nonempty s) (hΩ.isClosed s).isComplete
        (hΩ.convex s) x := rfl

/-- The piece projection `ucsPieceProj hΩ s x` belongs to `Ω s`. -/
@[simp, grind .]
theorem ucsPieceProj_mem {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (s : Fin n)
    (x : H) :
    ucsPieceProj hΩ s x ∈ Ω s :=
  GameTheory.hilbertProjection_mem (Ω s) (hΩ.nonempty s) (hΩ.isClosed s).isComplete (hΩ.convex s) x

/-- The distance `‖x - ucsPieceProj hΩ s x‖` equals `Metric.infDist x (Ω s)`. -/
@[simp, grind =]
theorem norm_sub_ucsPieceProj_eq_infDist {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) (x : H) :
    ‖x - ucsPieceProj hΩ s x‖ = Metric.infDist x (Ω s) :=
  norm_sub_hilbertProjection_eq_infDist (hΩ.nonempty s) (hΩ.isClosed s).isComplete (hΩ.convex s) x

/-- The metric projection set onto piece `Ω s` is the singleton `{ucsPieceProj hΩ s x}`. -/
theorem metricProjSet_piece_eq_singleton {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) (x : H) :
    NormedSpace.metricProjSet (Ω s) x = {ucsPieceProj hΩ s x} :=
  metricProjSet_eq_singleton_hilbertProjection (hΩ.nonempty s) (hΩ.isClosed s).isComplete
    (hΩ.convex s) x

/-- If `x ∈ Ω s`, then `ucsPieceProj hΩ s x = x`. -/
theorem ucsPieceProj_eq_self {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) {s : Fin n}
    {x : H} (hx : x ∈ Ω s) :
    ucsPieceProj hΩ s x = x :=
  GameTheory.hilbertProjection_eq_self (hΩ.nonempty s) (hΩ.isClosed s).isComplete (hΩ.convex s) hx

/-- Because distinct pieces of a UCS decomposition are disjoint, the map `s ↦ ucsPieceProj hΩ s x`
is injective for every `x : H`. -/
theorem ucsPieceProj_injective {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) (x : H) :
    Function.Injective (fun s : Fin n ↦ ucsPieceProj hΩ s x) := by
  intro s t hst
  dsimp only at hst
  by_contra hne
  have hmem : ucsPieceProj hΩ s x ∈ Ω t := by
    rw [hst]
    exact ucsPieceProj_mem hΩ t x
  exact Set.disjoint_left.mp (hΩ.disjoint hne) (ucsPieceProj_mem hΩ s x) hmem

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `ucsPieceProj hΩ s`. -/
theorem lipschitzWith_one_ucsPieceProj {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) :
    LipschitzWith 1 (ucsPieceProj hΩ s) :=
  GameTheory.lipschitzWith_one_hilbertProjection (Ω s) (hΩ.nonempty s) (hΩ.isClosed s).isComplete
    (hΩ.convex s)

/-- Continuity of `ucsPieceProj hΩ s`. -/
theorem continuous_ucsPieceProj {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) :
    Continuous (ucsPieceProj hΩ s) :=
  GameTheory.continuous_hilbertProjection (Ω s) (hΩ.nonempty s) (hΩ.isClosed s).isComplete
    (hΩ.convex s)

/-- Fejér / Pythagorean inequality for `ucsPieceProj hΩ s`: for every `z ∈ Ω s`,
`‖z - ucsPieceProj hΩ s x‖ ^ 2 + ‖x - ucsPieceProj hΩ s x‖ ^ 2 ≤ ‖z - x‖ ^ 2`. -/
theorem norm_sub_ucsPieceProj_sq_add_le {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (s : Fin n) (x : H) {z : H} (hz : z ∈ Ω s) :
    ‖z - ucsPieceProj hΩ s x‖ ^ 2 + ‖x - ucsPieceProj hΩ s x‖ ^ 2 ≤ ‖z - x‖ ^ 2 :=
  norm_sub_hilbertProjection_sq_add_le (hΩ.nonempty s) (hΩ.isClosed s).isComplete (hΩ.convex s) x
    hz

/-- Characterization of `nearestPieceIndices Ω x` in terms of piece-projection distances
`‖x - ucsPieceProj hΩ s x‖`. -/
theorem mem_nearestPieceIndices_iff_norm_sub_ucsPieceProj_le {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} {t : Fin n} :
    t ∈ nearestPieceIndices Ω x ↔
      ∀ s : Fin n, ‖x - ucsPieceProj hΩ t x‖ ≤ ‖x - ucsPieceProj hΩ s x‖ := by
  simp only [mem_nearestPieceIndices_iff, norm_sub_ucsPieceProj_eq_infDist]

/-- Decomposition of the metric projection set onto a UCS union `⋃ s, Ω s` as the image of
`nearestPieceIndices Ω x` under `t ↦ ucsPieceProj hΩ t x`. -/
theorem metricProjSet_iUnion_eq_image_nearestPieceIndices {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) (x : H) :
    NormedSpace.metricProjSet (⋃ s, Ω s) x =
      (fun t ↦ ucsPieceProj hΩ t x) '' nearestPieceIndices Ω x := by
  ext y
  simp only [Set.mem_image]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨hyU, hyd⟩ := NormedSpace.mem_metricProjSet_iff.mp hy
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp hyU
    have hle₁ : Metric.infDist x (⋃ s, Ω s) ≤ Metric.infDist x (Ω t) :=
      infDist_le_infDist_of_subset (Set.subset_iUnion Ω t) (hΩ.nonempty t)
    have hle₂ : Metric.infDist x (Ω t) ≤ dist x y := infDist_le_dist_of_mem hyt
    have heq_inf : Metric.infDist x (Ω t) = Metric.infDist x (⋃ s, Ω s) :=
      le_antisymm (hle₂.trans_eq hyd) hle₁
    have hy_piece : y ∈ NormedSpace.metricProjSet (Ω t) x :=
      NormedSpace.mem_metricProjSet_iff.mpr ⟨hyt, hyd.trans heq_inf.symm⟩
    rw [metricProjSet_piece_eq_singleton hΩ t x, Set.mem_singleton_iff] at hy_piece
    exact ⟨t, (infDist_iUnion_eq_of_mem_nearestPieceIndices hΩ).mpr heq_inf, hy_piece.symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist.mpr
      ⟨Set.mem_iUnion.mpr ⟨t, ucsPieceProj_mem hΩ t x⟩, ?_⟩
    rw [norm_sub_ucsPieceProj_eq_infDist,
      (infDist_iUnion_eq_of_mem_nearestPieceIndices hΩ).mp ht]

/-- Set-builder representation of the metric projection onto a UCS union `⋃ s, Ω s` over
`t ∈ nearestPieceIndices Ω x` satisfying `‖x - ucsPieceProj hΩ t x‖ ≤ ‖x - ucsPieceProj hΩ s x‖`
for all `s : Fin n`. -/
theorem metricProjSet_iUnion_eq_setOf_ucsPieceProj {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) (x : H) :
    NormedSpace.metricProjSet (⋃ s, Ω s) x =
      {y | ∃ t ∈ nearestPieceIndices Ω x,
        (∀ s : Fin n, ‖x - ucsPieceProj hΩ t x‖ ≤ ‖x - ucsPieceProj hΩ s x‖) ∧
          ucsPieceProj hΩ t x = y} := by
  rw [metricProjSet_iUnion_eq_image_nearestPieceIndices hΩ x]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun t ↦ ⟨fun ⟨ht, hy⟩ ↦ ?_, fun ⟨ht, _, hy⟩ ↦ ⟨ht, hy⟩⟩
  exact ⟨ht, (mem_nearestPieceIndices_iff_norm_sub_ucsPieceProj_le hΩ).mp ht, hy⟩

/-- For every UCS decomposition `Ω` in a complete real Hilbert space and every `x : H`, the metric
projection set `NormedSpace.metricProjSet (⋃ s, Ω s) x` is nonempty. -/
theorem metricProjSet_iUnion_nonempty {n : ℕ} {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω)
    (x : H) :
    (NormedSpace.metricProjSet (⋃ s, Ω s) x).Nonempty := by
  rw [metricProjSet_iUnion_eq_image_nearestPieceIndices hΩ x]
  exact (nearestPieceIndices_nonempty hΩ.pos Ω x).image _

/-- Every UCS union `⋃ s, Ω s` in a complete real Hilbert space is proximinal. -/
theorem IsUCSDecomposition.isProximinal_iUnion {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) :
    NormedSpace.IsProximinal (⋃ s, Ω s) :=
  (NormedSpace.isProximinal_def _).mpr (metricProjSet_iUnion_nonempty hΩ)

/-- If piece `Ω t` is strictly closer to `x` than every other piece `Ω s` (`s ≠ t`), then the metric
projection onto the full union `⋃ s, Ω s` coincides with the metric projection onto `Ω t`. -/
theorem metricProjSet_iUnion_eq_of_forall_infDist_lt {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} {t : Fin n}
    (ht : ∀ s : Fin n, s ≠ t → Metric.infDist x (Ω t) < Metric.infDist x (Ω s)) :
    NormedSpace.metricProjSet (⋃ s, Ω s) x = NormedSpace.metricProjSet (Ω t) x := by
  rw [metricProjSet_iUnion_eq_image_nearestPieceIndices hΩ x,
    nearestPieceIndices_eq_singleton_iff.mpr ht, Set.image_singleton,
    metricProjSet_piece_eq_singleton hΩ t x]

/-- Because `NormedSpace.metricProjSet (⋃ s, Ω s) x` is always nonempty, it is a subsingleton if
and only if it is a singleton `{y}`. -/
theorem subsingleton_metricProjSet_iUnion_iff {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} :
    (NormedSpace.metricProjSet (⋃ s, Ω s) x).Subsingleton ↔
      ∃ y : H, NormedSpace.metricProjSet (⋃ s, Ω s) x = {y} := by
  refine ⟨fun hsub ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ Set.subsingleton_singleton⟩
  obtain ⟨y, hy⟩ := metricProjSet_iUnion_nonempty hΩ x
  exact ⟨y, Set.eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz ↦ hsub hz hy⟩⟩

/-- The metric projection set `NormedSpace.metricProjSet (⋃ s, Ω s) x` is a singleton if and only
if there exists a unique piece index `t : Fin n` strictly closer to `x` than every other piece
`Ω s` (`s ≠ t`). -/
theorem exists_eq_singleton_metricProjSet_iUnion_iff {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} :
    (∃ y : H, NormedSpace.metricProjSet (⋃ s, Ω s) x = {y}) ↔
      ∃! t : Fin n, ∀ s : Fin n, s ≠ t → Metric.infDist x (Ω t) < Metric.infDist x (Ω s) := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨t, ht, _⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := nearestPieceIndices_nonempty hΩ.pos Ω x
    have hnear_eq : nearestPieceIndices Ω x = {t} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨ht, fun s hs ↦ ?_⟩
      have himg : (fun u ↦ ucsPieceProj hΩ u x) '' nearestPieceIndices Ω x = {y} := by
        rw [← metricProjSet_iUnion_eq_image_nearestPieceIndices hΩ x, hy]
      have hs_eq : ucsPieceProj hΩ s x = y :=
        Set.mem_singleton_iff.mp (himg ▸ Set.mem_image_of_mem _ hs)
      have ht_eq : ucsPieceProj hΩ t x = y :=
        Set.mem_singleton_iff.mp (himg ▸ Set.mem_image_of_mem _ ht)
      exact ucsPieceProj_injective hΩ x (hs_eq.trans ht_eq.symm)
    refine ⟨t, nearestPieceIndices_eq_singleton_iff.mp hnear_eq, fun u hu ↦ ?_⟩
    have hu_mem : u ∈ nearestPieceIndices Ω x :=
      nearestPieceIndices_eq_singleton_iff.mpr hu ▸ Set.mem_singleton u
    rwa [hnear_eq, Set.mem_singleton_iff] at hu_mem
  · refine ⟨ucsPieceProj hΩ t x, ?_⟩
    rw [metricProjSet_iUnion_eq_of_forall_infDist_lt hΩ ht,
      metricProjSet_piece_eq_singleton hΩ t x]

/-- The metric projection set `NormedSpace.metricProjSet (⋃ s, Ω s) x` is a subsingleton if and
only if there exists a unique piece index `t : Fin n` strictly closer to `x` than every other piece
`Ω s` (`s ≠ t`). -/
theorem subsingleton_metricProjSet_iUnion_iff_existsUnique {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {x : H} :
    (NormedSpace.metricProjSet (⋃ s, Ω s) x).Subsingleton ↔
      ∃! t : Fin n, ∀ s : Fin n, s ≠ t → Metric.infDist x (Ω t) < Metric.infDist x (Ω s) :=
  (subsingleton_metricProjSet_iUnion_iff hΩ).trans
    (exists_eq_singleton_metricProjSet_iUnion_iff hΩ)

/-- **Uniform convex-domain piece selection (strengthened form)**: if `Ω` is a UCS decomposition,
`D` is a nonempty convex subset of `H`, and `NormedSpace.metricProjSet (⋃ s, Ω s) x` is a singleton
for every `x ∈ D`, then there exists a unique piece index `s : Fin n` such that throughout `D` the
metric projection onto `⋃ t, Ω t` equals the metric projection onto `Ω s` and `Ω s` is strictly
closer to `x` than every other piece `Ω ℓ` (`ℓ ≠ s`). -/
theorem existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {D : Set H} (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D)
    (hsing : ∀ x ∈ D, ∃ y : H, NormedSpace.metricProjSet (⋃ s, Ω s) x = {y}) :
    ∃! s : Fin n, ∀ x ∈ D,
      NormedSpace.metricProjSet (⋃ t, Ω t) x = NormedSpace.metricProjSet (Ω s) x ∧
        ∀ ℓ : Fin n, ℓ ≠ s → Metric.infDist x (Ω s) < Metric.infDist x (Ω ℓ) := by
  let U : Fin n → Set H := fun ℓ ↦
    {z : H | ∀ k : Fin n, k ≠ ℓ → Metric.infDist z (Ω ℓ) < Metric.infDist z (Ω k)}
  have hU_open : ∀ ℓ : Fin n, IsOpen (U ℓ) := fun ℓ ↦ by
    have heq : U ℓ = ⋂ k : Fin n,
        if k = ℓ then Set.univ else {z : H | Metric.infDist z (Ω ℓ) < Metric.infDist z (Ω k)} := by
      ext z
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k ↦ ?_
      by_cases hk : k = ℓ <;> simp [hk]
    rw [heq]
    refine isOpen_iInter_of_finite fun k ↦ ?_
    split_ifs
    · exact isOpen_univ
    · exact isOpen_lt (continuous_infDist_pt (Ω ℓ)) (continuous_infDist_pt (Ω k))
  have hU_disj : ∀ {ℓ m : Fin n}, ℓ ≠ m → Disjoint (U ℓ) (U m) := fun {ℓ m} hne ↦ by
    rw [Set.disjoint_left]
    intro z hzℓ hzm
    exact lt_asymm (hzℓ m hne.symm) (hzm ℓ hne)
  obtain ⟨x₀, hx₀⟩ := hD_ne
  obtain ⟨s, hs₀, hs_uniq⟩ :=
    (exists_eq_singleton_metricProjSet_iUnion_iff hΩ).mp (hsing x₀ hx₀)
  have hD_sub : ∀ y ∈ D, y ∈ U s := fun y hy ↦ by
    let γ : ℝ → H := fun α ↦ α • x₀ + (1 - α) • y
    have hγ_cont : Continuous γ := by fun_prop
    have hA_open : IsOpen (γ ⁻¹' U s) := (hU_open s).preimage hγ_cont
    let V : Set H := ⋃ ℓ : Fin n, if ℓ = s then ∅ else U ℓ
    have hB_open : IsOpen (γ ⁻¹' V) := by
      refine (isOpen_iUnion fun ℓ ↦ ?_).preimage hγ_cont
      split_ifs
      · exact isOpen_empty
      · exact hU_open ℓ
    have hAB_disj : Disjoint (γ ⁻¹' U s) (γ ⁻¹' V) := by
      refine Disjoint.preimage γ ?_
      rw [Set.disjoint_iUnion_right]
      intro ℓ
      split_ifs with hℓs
      · exact disjoint_empty _
      · exact hU_disj (Ne.symm hℓs)
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ γ ⁻¹' U s ∪ γ ⁻¹' V := fun α hα ↦ by
      have hγα_mem : γ α ∈ D :=
        hD_conv hx₀ hy hα.1 (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)
      obtain ⟨t, ht, -⟩ :=
        (exists_eq_singleton_metricProjSet_iUnion_iff hΩ).mp (hsing (γ α) hγα_mem)
      rcases eq_or_ne t s with rfl | hts
      · exact Or.inl ht
      · have htU : γ α ∈ U t := ht
        refine Or.inr (Set.mem_iUnion.mpr ⟨t, ?_⟩)
        simp only [hts, ↓reduceIte]
        exact htU
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' U s := by
      have hγ1 : γ 1 = x₀ := by simp [γ]
      have hs₀U : x₀ ∈ U s := hs₀
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      change γ 1 ∈ U s
      rwa [hγ1]
    have hsub := isPreconnected_Icc.subset_left_of_subset_union hA_open hB_open hAB_disj hIcc_sub
      ⟨1, h1_mem⟩
    have h0_mem : γ 0 ∈ U s := hsub ⟨le_rfl, zero_le_one⟩
    have hγ0 : γ 0 = y := by simp [γ]
    rwa [hγ0] at h0_mem
  refine ⟨s, fun x hx ↦ ⟨metricProjSet_iUnion_eq_of_forall_infDist_lt hΩ (hD_sub x hx),
    hD_sub x hx⟩, fun t ht ↦ hs_uniq t (ht x₀ hx₀).2⟩

/-- Singleton-projection corollary of uniform convex-domain piece selection: under the same
hypotheses, there exists a unique piece index `s : Fin n` such that
`NormedSpace.metricProjSet (⋃ t, Ω t) x = {ucsPieceProj hΩ s x}` and `Ω s` is strictly closer to `x`
than every other piece throughout `D`. -/
theorem existsUnique_piece_metricProjSet_eq_singleton_and_infDist_lt_of_convex {n : ℕ}
    {Ω : Fin n → Set H} (hΩ : IsUCSDecomposition Ω) {D : Set H} (hD_ne : D.Nonempty)
    (hD_conv : Convex ℝ D)
    (hsing : ∀ x ∈ D, ∃ y : H, NormedSpace.metricProjSet (⋃ s, Ω s) x = {y}) :
    ∃! s : Fin n, ∀ x ∈ D,
      NormedSpace.metricProjSet (⋃ t, Ω t) x = {ucsPieceProj hΩ s x} ∧
        ∀ ℓ : Fin n, ℓ ≠ s → Metric.infDist x (Ω s) < Metric.infDist x (Ω ℓ) := by
  simpa only [metricProjSet_piece_eq_singleton hΩ] using
    existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex hΩ hD_ne hD_conv hsing

/-- **Uniform convex-domain piece selection**: if `Ω` is a UCS decomposition, `D` is a nonempty
convex subset of `H`, and `NormedSpace.metricProjSet (⋃ s, Ω s) x` is a singleton for every `x ∈ D`,
then some single piece `Ω s` contains `NormedSpace.metricProjSet (⋃ t, Ω t) x` for all `x ∈ D`. -/
theorem exists_piece_metricProjSet_subset_of_convex {n : ℕ} {Ω : Fin n → Set H}
    (hΩ : IsUCSDecomposition Ω) {D : Set H} (hD_ne : D.Nonempty) (hD_conv : Convex ℝ D)
    (hsing : ∀ x ∈ D, ∃ y : H, NormedSpace.metricProjSet (⋃ s, Ω s) x = {y}) :
    ∃ s : Fin n, ∀ x ∈ D, NormedSpace.metricProjSet (⋃ t, Ω t) x ⊆ Ω s := by
  obtain ⟨s, hs, -⟩ :=
    existsUnique_piece_metricProjSet_eq_singleton_and_infDist_lt_of_convex hΩ hD_ne hD_conv hsing
  refine ⟨s, fun x hx ↦ ?_⟩
  rw [(hs x hx).1, Set.singleton_subset_iff]
  exact ucsPieceProj_mem hΩ s x

end CompleteSpace

/-! ### Non-uniqueness witness for metric projections onto UCS sets -/

/-- Pairwise disjointness of the pieces of a UCS decomposition does not force uniqueness of the
metric projection: for `Ω : Fin 2 → Set ℝ` with pieces `{-1}` and `{1}`, `Ω` is a UCS decomposition
whose metric projection set at `0 : ℝ` is the two-point set `{-1, 1}` (hence not a subsingleton). -/
theorem exists_isUCSDecomposition_not_subsingleton_metricProjSet :
    ∃ Ω : Fin 2 → Set ℝ,
      IsUCSDecomposition Ω ∧
        NormedSpace.metricProjSet (⋃ s, Ω s) (0 : ℝ) = {(-1 : ℝ), 1} ∧
        ¬ (NormedSpace.metricProjSet (⋃ s, Ω s) (0 : ℝ)).Subsingleton := by
  let Ω : Fin 2 → Set ℝ := fun s ↦ if s = 0 then {(-1 : ℝ)} else {(1 : ℝ)}
  have hΩ : IsUCSDecomposition Ω := by
    refine ⟨by positivity, fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · dsimp only [Ω]
      split_ifs <;> exact ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
    · dsimp only [Ω]
      fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · exact Set.disjoint_singleton.mpr (by norm_num)
      · exact Set.disjoint_singleton.mpr (by norm_num)
      · exact (hst rfl).elim
  have hiUnion : (⋃ s, Ω s) = {(-1 : ℝ), 1} := by
    ext y
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      fin_cases s
      · left; simpa [Ω] using hs
      · right; simpa [Ω] using hs
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [Ω]⟩
      · exact ⟨1, by simp [Ω]⟩
  have hproj : NormedSpace.metricProjSet (⋃ s, Ω s) (0 : ℝ) = {(-1 : ℝ), 1} := by
    ext y
    rw [mem_metricProjSet_iUnion_iff hΩ, hiUnion]
    refine ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, fun z hz ↦ ?_⟩⟩
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num
  refine ⟨Ω, hΩ, hproj, ?_⟩
  rw [hproj]
  intro hsub
  have heq : (-1 : ℝ) = 1 :=
    hsub (Set.mem_insert (-1) {1}) (Set.mem_insert_of_mem (-1) (Set.mem_singleton 1))
  norm_num at heq

end Papers.arxiv_2504_04912
