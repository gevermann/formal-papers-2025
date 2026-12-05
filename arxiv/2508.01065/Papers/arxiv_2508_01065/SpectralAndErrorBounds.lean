module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2508_01065.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Gershgorin Geometry, Spectral Properties, and Error Bounds

This module formalizes the Gershgorin disk geometry of confusion matrices (Section 2.2, lines
235–236, and Figure 1), spectral localization properties (P4)–(P6) from Section 2, the sharp
uniform classification error bound (Section 3, Eq. 9), and the $L^2$ operator norm bounds on `P⁻¹`
for general and symmetric left-stochastic confusion matrices (Section 3, Eqs. 22 and 26) in Patrone
and Kearsley (`arXiv:2508.01065v1`).

## Main declarations

- `Papers.«arxiv-2508.01065».IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.zero_mem_gershgorinColDisc_one_sub_map_ofReal`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal_subset`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.gershgorinColDisc_map_ofReal`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.one_mem_gershgorinColDisc_map_ofReal`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.gershgorinColDisc_map_ofReal_subset`:
  Cotangency at `0` (for `I - P`) and `1` (for `P`) and nesting inside the largest Gershgorin
  disk (Section 2.2, Figure 1).
- `Papers.«arxiv-2508.01065».IsLeftStochastic.eigenvalue_re_pos_of_maxGershgorinRadius_lt_half`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.isUnit_of_maxGershgorinRadius_lt_half`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.eigenvalue_one_sub_norm_le`, and
 `Papers.«arxiv-2508.01065».IsLeftStochastic.one_sub_two_mul_maxGershgorinRadius_le_eigenvalue_norm`
  (properties P4–P6).
- `Papers.«arxiv-2508.01065».IsLeftStochastic.sum_abs_one_sub_col_eq`,
  `Papers.«arxiv-2508.01065».IsLeftStochastic.half_sup'_sum_abs_one_sub_eq_maxGershgorinRadius`,
  `Papers.«arxiv-2508.01065».classificationError_eq_sum_mul_gershgorinColRadius`,
  `Papers.«arxiv-2508.01065».classificationError_le_maxGershgorinRadius`,
  `Papers.«arxiv-2508.01065».exists_prevalence_classificationError_eq_maxGershgorinRadius`:
  Sharp uniform classification error bound `ℰ ≤ (1 / 2) ‖I - P‖_1 = ρ_max` (Eq. 9).
- `Papers.«arxiv-2508.01065».IsLeftStochastic.l2OpNorm_inv_sq_le` and
  `Papers.«arxiv-2508.01065».IsLeftStochastic.l2OpNorm_inv_sq_le_of_isSymm`:
  Matrix $L^2$ operator norm bounds on `P⁻¹` (Eqs. 22 and 26).

## Source correspondence

- `sec:background`, Properties (P4)–(P6) (`Assay_Inequalities_7_02.tex`, lines 219–223):
  `IsLeftStochastic.eigenvalue_re_pos_of_maxGershgorinRadius_lt_half`,
  `IsLeftStochastic.isUnit_of_maxGershgorinRadius_lt_half`,
  `IsLeftStochastic.eigenvalue_one_sub_norm_le`,
  `IsLeftStochastic.one_sub_two_mul_maxGershgorinRadius_le_eigenvalue_norm`.
- Figure 1 caption (`\label{fig:gershgorins}`, lines 225–227) and Section 2.2 (lines 235–236):
  `IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal`,
  `IsLeftStochastic.zero_mem_gershgorinColDisc_one_sub_map_ofReal`,
  `IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal_subset`,
  `IsLeftStochastic.gershgorinColDisc_map_ofReal`,
  `IsLeftStochastic.one_mem_gershgorinColDisc_map_ofReal`,
  `IsLeftStochastic.gershgorinColDisc_map_ofReal_subset`.
- `sec:bounds`, Eq. (9) (`\label{eq:ebound}`, lines 241–245):
  `IsLeftStochastic.half_sup'_sum_abs_one_sub_eq_maxGershgorinRadius`,
  `classificationError_le_maxGershgorinRadius`,
  `exists_prevalence_classificationError_eq_maxGershgorinRadius`.
- Lemma 1 proof, Eq. (22) (`\label{eq:l2bound}`, line 313):
  `IsLeftStochastic.l2OpNorm_inv_sq_le`.
- Corollary 2 proof, Eq. (26) (line 352):
  `IsLeftStochastic.l2OpNorm_inv_sq_le_of_isSymm`.
-/

public section

namespace Papers.arxiv_2508_01065

open Function Matrix MeasureTheory Set

/-! ### Gershgorin Disk Geometry of `I - P` and `P` (Section 2.2 and Figure 1) -/

private lemma offDiagColSum_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (j : ι) :
    (A.map Complex.ofReal).offDiagColSum j = A.offDiagColSum j := by
  simp [Matrix.offDiagColSum_def]

/-- For a left-stochastic matrix `P`, the `j`-th column Gershgorin disk of `(I - P)` in `ℂ` is
centered at `ρ_j = 1 - P_{j,j}` with radius `ρ_j` (Section 2.2, line 236). -/
theorem IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    ((1 - P).map Complex.ofReal).gershgorinColDisc j =
      Metric.closedBall (gershgorinColRadius P j : ℂ) (gershgorinColRadius P j) := by
  rw [Matrix.gershgorinColDisc_eq_closedBall, offDiagColSum_map_ofReal,
    hP.offDiagColSum_one_sub j, gershgorinColRadius_apply]
  simp [Matrix.map_apply]

/-- Every column Gershgorin disk of `I - P` contains `0` on its boundary (cotangent at `0`,
Section 2.2, line 236). -/
theorem IsLeftStochastic.zero_mem_gershgorinColDisc_one_sub_map_ofReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    (0 : ℂ) ∈ ((1 - P).map Complex.ofReal).gershgorinColDisc j := by
  rw [hP.gershgorinColDisc_one_sub_map_ofReal j, Metric.mem_closedBall, dist_zero_left,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.gershgorinColRadius_nonneg j)]

/-- Every column Gershgorin disk of `I - P` lies inside the disk centered at `ρ_max` with radius
`ρ_max` (Section 2.2, line 236). -/
theorem IsLeftStochastic.gershgorinColDisc_one_sub_map_ofReal_subset {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    ((1 - P).map Complex.ofReal).gershgorinColDisc j ⊆
      Metric.closedBall (maxGershgorinRadius P : ℂ) (maxGershgorinRadius P) := by
  intro z hz
  rw [hP.gershgorinColDisc_one_sub_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hle : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  have hcenter : ‖(gershgorinColRadius P j : ℂ) - (maxGershgorinRadius P : ℂ)‖ =
      maxGershgorinRadius P - gershgorinColRadius P j := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  calc
    ‖z - (maxGershgorinRadius P : ℂ)‖
      ≤ ‖z - (gershgorinColRadius P j : ℂ)‖ +
          ‖(gershgorinColRadius P j : ℂ) - (maxGershgorinRadius P : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ gershgorinColRadius P j + (maxGershgorinRadius P - gershgorinColRadius P j) :=
        add_le_add hz hcenter.le
    _ = maxGershgorinRadius P := add_sub_cancel _ _

/-- For a left-stochastic matrix `P`, the `j`-th column Gershgorin disk of `P` in `ℂ` is centered
at `1 - ρ_j = P_{j,j}` with radius `ρ_j` (Section 2.2, Figure 1). -/
theorem IsLeftStochastic.gershgorinColDisc_map_ofReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    (P.map Complex.ofReal).gershgorinColDisc j =
      Metric.closedBall ((1 - gershgorinColRadius P j : ℝ) : ℂ) (gershgorinColRadius P j) := by
  rw [Matrix.gershgorinColDisc_eq_closedBall, offDiagColSum_map_ofReal,
    hP.offDiagColSum_eq j, gershgorinColRadius_apply]
  simp [Matrix.map_apply]

/-- Every column Gershgorin disk of `P` contains `1` on its boundary (cotangent at `(1, 0)`,
Section 2.2, Figure 1). -/
theorem IsLeftStochastic.one_mem_gershgorinColDisc_map_ofReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    (1 : ℂ) ∈ (P.map Complex.ofReal).gershgorinColDisc j := by
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_eq_norm]
  have hdiff : (1 : ℂ) - ((1 - gershgorinColRadius P j : ℝ) : ℂ) =
      (gershgorinColRadius P j : ℂ) := by
    push_cast
    ring
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.gershgorinColRadius_nonneg j)]

/-- Every column Gershgorin disk of `P` lies inside the disk centered at `1 - ρ_max` with radius
`ρ_max` (Section 2.2, Figure 1). -/
theorem IsLeftStochastic.gershgorinColDisc_map_ofReal_subset {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (j : ι) :
    (P.map Complex.ofReal).gershgorinColDisc j ⊆
      Metric.closedBall ((1 - maxGershgorinRadius P : ℝ) : ℂ) (maxGershgorinRadius P) := by
  intro z hz
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hle : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  have hcenter : ‖((1 - gershgorinColRadius P j : ℝ) : ℂ) -
      ((1 - maxGershgorinRadius P : ℝ) : ℂ)‖ =
      maxGershgorinRadius P - gershgorinColRadius P j := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsub : (1 - gershgorinColRadius P j) - (1 - maxGershgorinRadius P) =
        maxGershgorinRadius P - gershgorinColRadius P j := by ring
    rw [hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
  calc
    ‖z - ((1 - maxGershgorinRadius P : ℝ) : ℂ)‖
      ≤ ‖z - ((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ +
          ‖((1 - gershgorinColRadius P j : ℝ) : ℂ) - ((1 - maxGershgorinRadius P : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ gershgorinColRadius P j + (maxGershgorinRadius P - gershgorinColRadius P j) :=
        add_le_add hz hcenter.le
    _ = maxGershgorinRadius P := add_sub_cancel _ _

/-- When `P` is left-stochastic and `ρ_max < 1 / 2`, every column Gershgorin disk of `P`
excludes `0` (Figure 1, Section 2.2). -/
theorem IsLeftStochastic.zero_notMem_gershgorinColDisc_map_ofReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (j : ι) :
    (0 : ℂ) ∉ (P.map Complex.ofReal).gershgorinColDisc j := by
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_zero_left,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hP.gershgorinColRadius_le_one j))]
  have hj : gershgorinColRadius P j < 1 / 2 :=
    (gershgorinColRadius_le_maxGershgorinRadius P j).trans_lt hrho
  linarith

/-! ### Spectral Properties (P4)–(P6) -/

/-- Property (P4), real-part positivity: if `P` is left-stochastic and `ρ_max < 1 / 2`, then
every complex eigenvalue `μ` of `P` satisfies `0 < Re(μ)`. -/
theorem IsLeftStochastic.eigenvalue_re_pos_of_maxGershgorinRadius_lt_half {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (hrho : maxGershgorinRadius P < 1 / 2)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (P.map Complex.ofReal)) μ) :
    0 < μ.re := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.eigenvalue_mem_iUnion_gershgorinColDisc hμ)
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hj
  have hre : (1 - gershgorinColRadius P j) - μ.re ≤ gershgorinColRadius P j := by
    calc
      (1 - gershgorinColRadius P j) - μ.re
        = (((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ).re := by simp
      _ ≤ |(((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ).re| := le_abs_self _
      _ ≤ ‖((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ‖ := Complex.abs_re_le_norm _
      _ = ‖μ - ((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ := norm_sub_rev _ _
      _ ≤ gershgorinColRadius P j := hj
  have hj_lt : gershgorinColRadius P j < 1 / 2 :=
    (gershgorinColRadius_le_maxGershgorinRadius P j).trans_lt hrho
  linarith

/-- Property (P4), invertibility: if `P` is left-stochastic and `ρ_max < 1 / 2`, then `P` is
invertible (`IsUnit P`). -/
theorem IsLeftStochastic.isUnit_of_maxGershgorinRadius_lt_half {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (hrho : maxGershgorinRadius P < 1 / 2) :
    IsUnit P :=
  ((hP.isStrictlyColDiagDominant_iff_maxGershgorinRadius_lt_half).mpr hrho).isUnit

/-- Property (P5): every complex eigenvalue `μ` of `I - P` satisfies `‖μ‖ ≤ 2 * ρ_max`. -/
theorem IsLeftStochastic.eigenvalue_one_sub_norm_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((1 - P).map Complex.ofReal)) μ) :
    ‖μ‖ ≤ 2 * maxGershgorinRadius P := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.eigenvalue_mem_iUnion_gershgorinColDisc hμ)
  rw [hP.gershgorinColDisc_one_sub_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hj
  have hnorm_center : ‖(gershgorinColRadius P j : ℂ)‖ = gershgorinColRadius P j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.gershgorinColRadius_nonneg j)]
  have hj_le : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  calc
    ‖μ‖ = ‖(μ - (gershgorinColRadius P j : ℂ)) + (gershgorinColRadius P j : ℂ)‖ := by ring_nf
    _ ≤ ‖μ - (gershgorinColRadius P j : ℂ)‖ + ‖(gershgorinColRadius P j : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ gershgorinColRadius P j + gershgorinColRadius P j :=
        add_le_add hj hnorm_center.le
    _ ≤ 2 * maxGershgorinRadius P := by linarith

/-- Property (P5) on the spectrum: every element `μ ∈ spectrum ℂ (I - P)` satisfies
`‖μ‖ ≤ 2 * ρ_max`. -/
theorem IsLeftStochastic.spectrum_one_sub_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((1 - P).map Complex.ofReal)) :
    ‖μ‖ ≤ 2 * maxGershgorinRadius P := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.spectrum_subset_iUnion_gershgorinColDisc _ hμ)
  rw [hP.gershgorinColDisc_one_sub_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hj
  have hnorm_center : ‖(gershgorinColRadius P j : ℂ)‖ = gershgorinColRadius P j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.gershgorinColRadius_nonneg j)]
  have hj_le : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  calc
    ‖μ‖ = ‖(μ - (gershgorinColRadius P j : ℂ)) + (gershgorinColRadius P j : ℂ)‖ := by ring_nf
    _ ≤ ‖μ - (gershgorinColRadius P j : ℂ)‖ + ‖(gershgorinColRadius P j : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ gershgorinColRadius P j + gershgorinColRadius P j := add_le_add hj hnorm_center.le
    _ ≤ 2 * maxGershgorinRadius P := by linarith

/-- Property (P5) via `spectralRadius`: the spectral radius of `I - P` as an operator on
`EuclideanSpace ℂ ι` is at most `2 * ρ_max`. -/
theorem IsLeftStochastic.spectralRadius_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    spectralRadius ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) ((1 - P).map Complex.ofReal)) ≤
      ENNReal.ofReal (2 * maxGershgorinRadius P) := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  have hspec :
      spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((1 - P).map Complex.ofReal)) =
        spectrum ℂ ((1 - P).map Complex.ofReal) :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv
      ((1 - P).map Complex.ofReal)
  rw [hspec] at hμ
  calc
    (‖μ‖₊ : ENNReal) = ENNReal.ofReal ‖μ‖ := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (2 * maxGershgorinRadius P) :=
        ENNReal.ofReal_le_ofReal (hP.spectrum_one_sub_norm_le hμ)

/-- Property (P6): every complex eigenvalue `μ` of `P` satisfies `1 - 2 * ρ_max ≤ ‖μ‖`. -/
theorem IsLeftStochastic.one_sub_two_mul_maxGershgorinRadius_le_eigenvalue_norm {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (P.map Complex.ofReal)) μ) :
    1 - 2 * maxGershgorinRadius P ≤ ‖μ‖ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.eigenvalue_mem_iUnion_gershgorinColDisc hμ)
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hj
  have hcenter_nonneg : 0 ≤ 1 - gershgorinColRadius P j :=
    sub_nonneg.mpr (hP.gershgorinColRadius_le_one j)
  have hnorm_center : ‖((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ =
      1 - gershgorinColRadius P j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcenter_nonneg]
  have htri : 1 - gershgorinColRadius P j ≤ gershgorinColRadius P j + ‖μ‖ := by
    calc
      1 - gershgorinColRadius P j
        = ‖((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ := hnorm_center.symm
      _ = ‖(((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ) + μ‖ := by ring_nf
      _ ≤ ‖((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ‖ + ‖μ‖ := norm_add_le _ _
      _ = ‖μ - ((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ + ‖μ‖ := by rw [norm_sub_rev]
      _ ≤ gershgorinColRadius P j + ‖μ‖ := add_le_add hj le_rfl
  have hj_le : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  linarith

/-- Property (P6) on the spectrum: every element `μ ∈ spectrum ℂ P` satisfies
`1 - 2 * ρ_max ≤ ‖μ‖`. -/
theorem IsLeftStochastic.one_sub_two_mul_maxGershgorinRadius_le_spectrum_norm {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) :
    1 - 2 * maxGershgorinRadius P ≤ ‖μ‖ := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Matrix.spectrum_subset_iUnion_gershgorinColDisc _ hμ)
  rw [hP.gershgorinColDisc_map_ofReal j, Metric.mem_closedBall, dist_eq_norm] at hj
  have hcenter_nonneg : 0 ≤ 1 - gershgorinColRadius P j :=
    sub_nonneg.mpr (hP.gershgorinColRadius_le_one j)
  have hnorm_center : ‖((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ =
      1 - gershgorinColRadius P j := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcenter_nonneg]
  have htri : 1 - gershgorinColRadius P j ≤ gershgorinColRadius P j + ‖μ‖ := by
    calc
      1 - gershgorinColRadius P j
        = ‖((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ := hnorm_center.symm
      _ = ‖(((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ) + μ‖ := by ring_nf
      _ ≤ ‖((1 - gershgorinColRadius P j : ℝ) : ℂ) - μ‖ + ‖μ‖ := norm_add_le _ _
      _ = ‖μ - ((1 - gershgorinColRadius P j : ℝ) : ℂ)‖ + ‖μ‖ := by rw [norm_sub_rev]
      _ ≤ gershgorinColRadius P j + ‖μ‖ := add_le_add hj le_rfl
  have hj_le : gershgorinColRadius P j ≤ maxGershgorinRadius P :=
    gershgorinColRadius_le_maxGershgorinRadius P j
  linarith

/-! ### Uniform Classification Error Bound and Sharpness (Section 3, Eq. 9) -/

/-- For a left-stochastic matrix `P`, the `ℓ_1` norm of column `k` of `I - P` equals
`2 * ρ_k = 2 * (1 - P_{k,k})`. -/
theorem IsLeftStochastic.sum_abs_one_sub_col_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (k : ι) :
    ∑ j, |(1 - P) j k| = 2 * gershgorinColRadius P k := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |(1 - P) j k|) (Finset.mem_univ k)]
  have hdiag : |(1 - P) k k| = gershgorinColRadius P k := by
    simp only [Matrix.sub_apply, Matrix.one_apply_eq]
    rw [← gershgorinColRadius_apply]
    exact abs_of_nonneg (hP.gershgorinColRadius_nonneg k)
  have hoff : ∑ j ∈ Finset.univ.erase k, |(1 - P) j k| = gershgorinColRadius P k := by
    rw [gershgorinColRadius_apply, hP.one_sub_diag_eq_offDiagColSum k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [Matrix.one_apply_ne hne, abs_of_nonneg (hP.nonneg j k)]
  rw [hdiag, hoff]
  ring

/-- Matrix 1-norm identity `(1 / 2) ‖I - P‖_1 = ρ_max` for left-stochastic `P` (Eq. 9). -/
theorem IsLeftStochastic.half_sup'_sum_abs_one_sub_eq_maxGershgorinRadius {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ∑ j, |(1 - P) j k|) =
      maxGershgorinRadius P := by
  simp_rw [hP.sum_abs_one_sub_col_eq]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k ↦ 2 * gershgorinColRadius P k) =
      2 * maxGershgorinRadius P := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k _
      exact mul_le_mul_of_nonneg_left (gershgorinColRadius_le_maxGershgorinRadius P k)
        (by positivity)
    · obtain ⟨κ, hκ⟩ := exists_gershgorinColRadius_eq_maxGershgorinRadius P
      rw [← hκ]
      exact Finset.le_sup' (fun k ↦ 2 * gershgorinColRadius P k) (Finset.mem_univ κ)
  rw [hsup]
  ring

/-- Convex-combination identity `ℰ = ∑ k, q_k ρ_k` for the classification error. -/
theorem classificationError_eq_sum_mul_gershgorinColRadius {ι Γ : Type*} [Fintype ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    classificationError μ q p U =
      ∑ k, q k * gershgorinColRadius (confusionMatrix μ p U) k := by
  rw [classificationError_def]
  have hsum_q : (1 : ℝ) = ∑ k, q k := hq.sum_eq_one.symm
  rw [hsum_q, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← confusionMatrix_apply, gershgorinColRadius_apply]
  ring

/-- Uniform classification error upper bound `ℰ ≤ ρ_max` (Section 3, Eq. 9). -/
theorem classificationError_le_maxGershgorinRadius {ι Γ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k))
    {U : ι → Set Γ} (hU : IsMeasurablePartition U) :
    classificationError μ q p U ≤ maxGershgorinRadius (confusionMatrix μ p U) := by
  classical
  have hP : IsLeftStochastic (confusionMatrix μ p U) := confusionMatrix_isLeftStochastic hp hU
  rw [classificationError_eq_sum_mul_gershgorinColRadius hq p U,
    ← hP.half_sup'_sum_abs_one_sub_eq_maxGershgorinRadius]
  calc
    ∑ k, q k * gershgorinColRadius (confusionMatrix μ p U) k
      = ∑ k, q k * ((1 / 2 : ℝ) * ∑ j, |(1 - confusionMatrix μ p U) j k|) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hP.sum_abs_one_sub_col_eq k]
          ring
    _ ≤ ∑ k, q k * ((1 / 2 : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun m ↦ ∑ j, |(1 - confusionMatrix μ p U) j m|)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun m ↦ ∑ j, |(1 - confusionMatrix μ p U) j m|)
                (Finset.mem_univ k)) (by positivity))
            (hq.nonneg k)
    _ = (∑ k, q k) * ((1 / 2 : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun m ↦ ∑ j, |(1 - confusionMatrix μ p U) j m|)) := by
          rw [← Finset.sum_mul]
    _ = (1 / 2 : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun m ↦ ∑ j, |(1 - confusionMatrix μ p U) j m|) := by
          rw [hq.sum_eq_one, one_mul]

/-- Sharpness of the uniform classification error bound: concentrating `q` at the index `κ`
attaining `ρ_max` yields `ℰ = ρ_max` (Section 3, line 245). -/
theorem exists_prevalence_classificationError_eq_maxGershgorinRadius {ι Γ : Type*}
    [Fintype ι] [Nonempty ι] [MeasurableSpace Γ]
    (μ : Measure Γ) (p : ι → Γ → ℝ) (U : ι → Set Γ) :
    ∃ q : ι → ℝ, IsPrevalence q ∧
      classificationError μ q p U = maxGershgorinRadius (confusionMatrix μ p U) := by
  classical
  obtain ⟨κ, hκ⟩ := exists_gershgorinColRadius_eq_maxGershgorinRadius (confusionMatrix μ p U)
  have hq : IsPrevalence (Pi.single κ (1 : ℝ)) := by
    rw [isPrevalence_iff]
    refine ⟨fun k ↦ ?_, by simp⟩
    by_cases hk : k = κ <;> simp [hk]
  refine ⟨Pi.single κ 1, hq, ?_⟩
  rw [classificationError_eq_sum_mul_gershgorinColRadius hq p U]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hκ]

/-- For a left-stochastic matrix `P`, `ρ_max = 0` if and only if `P = 1` (Section 2.2). -/
theorem IsLeftStochastic.maxGershgorinRadius_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) :
    maxGershgorinRadius P = 0 ↔ P = 1 := by
  constructor
  · intro h0
    have hdiag : ∀ k : ι, P k k = 1 := by
      intro k
      have hk0 : gershgorinColRadius P k = 0 :=
        le_antisymm ((gershgorinColRadius_le_maxGershgorinRadius P k).trans_eq h0)
          (hP.gershgorinColRadius_nonneg k)
      rw [gershgorinColRadius_apply] at hk0
      linarith
    have hoff : ∀ j k : ι, j ≠ k → P j k = 0 := by
      intro j k hjk
      have hsum : ∑ i ∈ Finset.univ.erase k, P i k = 0 := by
        rw [← hP.one_sub_diag_eq_offDiagColSum k, hdiag k, sub_self]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hP.nonneg i k).mp hsum j
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [hdiag j]
    · simp [hjk, hoff j k hjk]
  · intro h1
    subst h1
    refine le_antisymm ?_ hP.maxGershgorinRadius_nonneg
    rw [maxGershgorinRadius_le_iff]
    intro j
    simp [gershgorinColRadius_apply]

/-- Zero maximum Gershgorin radius forces zero classification error (Sections 2.2 and 3). -/
theorem classificationError_eq_zero_of_maxGershgorinRadius_eq_zero {ι Γ : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace Γ] {μ : Measure Γ} {q : ι → ℝ} (hq : IsPrevalence q)
    {p : ι → Γ → ℝ} (hp : ∀ k, IsCondPDF μ (p k)) {U : ι → Set Γ}
    (hU : IsMeasurablePartition U) (h0 : maxGershgorinRadius (confusionMatrix μ p U) = 0) :
    classificationError μ q p U = 0 := by
  have hP : IsLeftStochastic (confusionMatrix μ p U) := confusionMatrix_isLeftStochastic hp hU
  rw [classificationError_eq_sum_mul_gershgorinColRadius hq p U]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : gershgorinColRadius (confusionMatrix μ p U) k = 0 :=
    le_antisymm ((gershgorinColRadius_le_maxGershgorinRadius _ k).trans_eq h0)
      (hP.gershgorinColRadius_nonneg k)
  rw [hk0, mul_zero]

/-! ### Matrix $L^2$ Operator Norm Bounds on `P⁻¹` (Section 3, Eqs. 22 and 26) -/

private lemma one_sub_two_mul_maxGershgorinRadius_mul_sum_abs_le {ι : Type*}
    [Fintype ι] [Nonempty ι] {P : Matrix ι ι ℝ}
    (hP : IsLeftStochastic P) (v : ι → ℝ) :
    (1 - 2 * maxGershgorinRadius P) * ∑ i, |v i| ≤ ∑ i, |(P *ᵥ v) i| := by
  classical
  have hrow : ∀ i : ι, P i i * |v i| - ∑ k ∈ Finset.univ.erase i, P i k * |v k| ≤
      |(P *ᵥ v) i| := by
    intro i
    have hexp : (P *ᵥ v) i = P i i * v i + ∑ k ∈ Finset.univ.erase i, P i k * v k := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ (fun k ↦ P i k * v k) (Finset.mem_univ i)]
    have htri : |P i i * v i| ≤ |(P *ᵥ v) i| + |∑ k ∈ Finset.univ.erase i, P i k * v k| := by
      calc
        |P i i * v i| = |(P *ᵥ v) i - ∑ k ∈ Finset.univ.erase i, P i k * v k| := by
              rw [hexp, add_sub_cancel_right]
        _ ≤ |(P *ᵥ v) i| + |∑ k ∈ Finset.univ.erase i, P i k * v k| := abs_sub _ _
    have hdiag_abs : |P i i * v i| = P i i * |v i| := by
      rw [abs_mul, abs_of_nonneg (hP.nonneg i i)]
    have hoff_abs : |∑ k ∈ Finset.univ.erase i, P i k * v k| ≤
        ∑ k ∈ Finset.univ.erase i, P i k * |v k| := by
      calc
        |∑ k ∈ Finset.univ.erase i, P i k * v k|
          ≤ ∑ k ∈ Finset.univ.erase i, |P i k * v k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.univ.erase i, P i k * |v k| := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hP.nonneg i k)]
    linarith
  have hswap : (∑ i : ι, ∑ k ∈ Finset.univ.erase i, P i k * |v k|) =
      ∑ k : ι, (1 - P k k) * |v k| := by
    have hite : ∀ i : ι, (∑ k ∈ Finset.univ.erase i, P i k * |v k|) =
        ∑ k : ι, if k = i then 0 else P i k * |v k| := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ
        (fun k ↦ if k = i then (0 : ℝ) else P i k * |v k|) (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    simp_rw [hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hP.one_sub_diag_eq_offDiagColSum k, Finset.sum_mul,
      ← Finset.add_sum_erase Finset.univ
        (fun i ↦ if k = i then (0 : ℝ) else P i k * |v k|) (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1.symm]
  calc
    (1 - 2 * maxGershgorinRadius P) * ∑ k, |v k|
      = ∑ k, (1 - 2 * maxGershgorinRadius P) * |v k| := Finset.mul_sum _ _ _
    _ ≤ ∑ k, (1 - 2 * gershgorinColRadius P k) * |v k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle := gershgorinColRadius_le_maxGershgorinRadius P k
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = ∑ k, (P k k * |v k| - (1 - P k k) * |v k|) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [gershgorinColRadius_apply]
          ring
    _ = (∑ k, P k k * |v k|) - ∑ k, (1 - P k k) * |v k| := by rw [Finset.sum_sub_distrib]
    _ = ∑ i, (P i i * |v i| - ∑ k ∈ Finset.univ.erase i, P i k * |v k|) := by
          rw [← hswap, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i, |(P *ᵥ v) i| := Finset.sum_le_sum fun i _ ↦ hrow i

private lemma euclideanSpace_norm_le_sum_abs {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) :
    ‖w‖ ≤ ∑ i, |w.ofLp i| := by
  have hsum_nonneg : 0 ≤ ∑ i, |w.ofLp i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg w) hsum_nonneg).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _

private lemma sum_abs_sq_le_card_mul_euclideanSpace_norm_sq {ι : Type*} [Fintype ι]
    (y : EuclideanSpace ℝ ι) :
    (∑ i, |y.ofLp i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |y.ofLp i|))

/-- Matrix $L^2$ operator norm bound for `P⁻¹` when `P` is left-stochastic with `ρ_max < 1 / 2`:
`‖P⁻¹‖_2^2 ≤ c / (1 - 2 ρ_max)^2` where `c = Fintype.card ι` (Section 3, Eq. 22). -/
theorem IsLeftStochastic.l2OpNorm_inv_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P) (hrho : maxGershgorinRadius P < 1 / 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹‖ ^ 2 ≤
      (Fintype.card ι : ℝ) / (1 - 2 * maxGershgorinRadius P) ^ 2 := by
  set δ : ℝ := 1 - 2 * maxGershgorinRadius P
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdet : IsUnit P.det :=
    P.isUnit_iff_isUnit_det.mp (hP.isUnit_of_maxGershgorinRadius_lt_half hrho)
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹
  set C : ℝ := Real.sqrt (Fintype.card ι) / δ
  have hC_nonneg : 0 ≤ C := div_nonneg (Real.sqrt_nonneg _) hδ.le
  have hT_le : ‖T‖ ≤ C := by
    refine T.opNorm_le_bound hC_nonneg fun y ↦ ?_
    have hmul : P *ᵥ (T y).ofLp = y.ofLp := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet,
        Matrix.one_mulVec]
    have hl1 : δ * ∑ i, |(T y).ofLp i| ≤ ∑ i, |y.ofLp i| := by
      simpa [δ, hmul] using one_sub_two_mul_maxGershgorinRadius_mul_sum_abs_le hP (T y).ofLp
    have hsq : (δ * ‖T y‖) ^ 2 ≤ (C * δ * ‖y‖) ^ 2 := by
      have hCδ : C * δ = Real.sqrt (Fintype.card ι) := div_mul_cancel₀ _ hδ.ne'
      rw [hCδ, mul_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        (δ * ‖T y‖) ^ 2
          ≤ (δ * ∑ i, |(T y).ofLp i|) ^ 2 := by
              gcongr
              exact euclideanSpace_norm_le_sum_abs (T y)
        _ ≤ (∑ i, |y.ofLp i|) ^ 2 := by
              gcongr
        _ ≤ (Fintype.card ι : ℝ) * ‖y‖ ^ 2 :=
              sum_abs_sq_le_card_mul_euclideanSpace_norm_sq y
    have hlin : δ * ‖T y‖ ≤ C * δ * ‖y‖ :=
      (sq_le_sq₀ (mul_nonneg hδ.le (norm_nonneg _))
        (mul_nonneg (mul_nonneg hC_nonneg hδ.le) (norm_nonneg _))).mp hsq
    have hlin' : δ * ‖T y‖ ≤ δ * (C * ‖y‖) := by linarith
    exact le_of_mul_le_mul_left hlin' hδ
  have hsq_bound : ‖T‖ ^ 2 ≤ C ^ 2 :=
    (sq_le_sq₀ (norm_nonneg T) hC_nonneg).mpr hT_le
  have hC_sq : C ^ 2 = (Fintype.card ι : ℝ) / δ ^ 2 := by
    dsimp [C]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsq_bound.trans_eq hC_sq

private lemma isHermitian_of_isSymm_real {ι : Type*} {P : Matrix ι ι ℝ} (hsymm : P.IsSymm) :
    P.IsHermitian := by
  ext i j
  exact hsymm.apply i j

private lemma hasEigenvalue_map_ofReal_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {v : ι → ℝ} (hv : v ≠ 0) {r : ℝ} (hr : P *ᵥ v = r • v) :
    Module.End.HasEigenvalue (Matrix.toLin' (P.map Complex.ofReal)) (r : ℂ) := by
  let vC : ι → ℂ := fun i ↦ (v i : ℂ)
  have hvC : vC ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact Complex.ofReal_injective (congr_fun h0 i)
  have hmulC : (P.map Complex.ofReal) *ᵥ vC = (r : ℂ) • vC := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, vC]
    have hi : ∑ j, P i j * v j = r * v i := congr_fun hr i
    calc
      ∑ j, (P i j : ℂ) * (v j : ℂ) = ((∑ j, P i j * v j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((r * v i : ℝ) : ℂ) := by rw [hi]
      _ = (r : ℂ) * (v i : ℂ) := by push_cast; rfl
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hvC⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact hmulC

/-- Sharper matrix $L^2$ operator norm bound for `P⁻¹` when `P` is symmetric and left-stochastic
with `ρ_max < 1 / 2`: `‖P⁻¹‖_2^2 ≤ 1 / (1 - 2 ρ_max)^2` (Section 3, Eq. 26). -/
theorem IsLeftStochastic.l2OpNorm_inv_sq_le_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsLeftStochastic P)
    (hrho : maxGershgorinRadius P < 1 / 2) (hsymm : P.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹‖ ^ 2 ≤
      1 / (1 - 2 * maxGershgorinRadius P) ^ 2 := by
  set δ : ℝ := 1 - 2 * maxGershgorinRadius P
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdet : IsUnit P.det :=
    P.isUnit_iff_isUnit_det.mp (hP.isUnit_of_maxGershgorinRadius_lt_half hrho)
  have hHerm : P.IsHermitian := isHermitian_of_isSymm_real hsymm
  let b := hHerm.eigenvectorBasis
  let ev := hHerm.eigenvalues
  have hev_bound : ∀ j : ι, δ ≤ |ev j| := by
    intro j
    have hv_ne : (⇑(b j) : ι → ℝ) ≠ 0 := by
      intro h0
      have hb0 : b j = 0 := WithLp.ofLp_injective _ h0
      exact b.orthonormal.ne_zero j hb0
    have heig := hasEigenvalue_map_ofReal_of_mulVec hv_ne (hHerm.mulVec_eigenvectorBasis j)
    have hp6 := hP.one_sub_two_mul_maxGershgorinRadius_le_eigenvalue_norm heig
    simpa [δ, Complex.norm_real, Real.norm_eq_abs] using hp6
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹
  have hT_basis : ∀ j : ι, T (b j) = (ev j)⁻¹ • b j := by
    intro j
    have hev_ne : ev j ≠ 0 := abs_pos.mp (hδ.trans_le (hev_bound j))
    have hinv_vec : P⁻¹ *ᵥ (⇑(b j) : ι → ℝ) = (ev j)⁻¹ • (⇑(b j) : ι → ℝ) := by
      calc
        P⁻¹ *ᵥ (⇑(b j) : ι → ℝ)
          = (ev j)⁻¹ • ((ev j) • (P⁻¹ *ᵥ (⇑(b j) : ι → ℝ))) := by
              rw [smul_smul, inv_mul_cancel₀ hev_ne, one_smul]
        _ = (ev j)⁻¹ • (P⁻¹ *ᵥ ((ev j) • (⇑(b j) : ι → ℝ))) := by
              rw [Matrix.mulVec_smul]
        _ = (ev j)⁻¹ • (P⁻¹ *ᵥ (P *ᵥ (⇑(b j) : ι → ℝ))) := by
              rw [hHerm.mulVec_eigenvectorBasis j]
        _ = (ev j)⁻¹ • (⇑(b j) : ι → ℝ) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact hinv_vec
  have hT_le : ‖T‖ ≤ 1 / δ := by
    refine T.opNorm_le_bound (by positivity) fun y ↦ ?_
    have hy_repr : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
    have hTy_repr : T y = ∑ j, (b.repr y j * (ev j)⁻¹) • b j := by
      conv_lhs => rw [hy_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hT_basis j, smul_smul]
    have hTy_norm_sq : ‖T y‖ ^ 2 = ∑ j, (b.repr y j * (ev j)⁻¹) ^ 2 := by
      rw [← b.repr.norm_map (T y), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hTy_repr, map_sum]
      simp [Real.norm_eq_abs, Pi.single_apply, mul_pow, sq_abs]
    have hy_norm_sq : ‖y‖ ^ 2 = ∑ j, (b.repr y j) ^ 2 := by
      rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs]
    have hsq : ‖T y‖ ^ 2 ≤ ((1 / δ) * ‖y‖) ^ 2 := by
      rw [hTy_norm_sq, mul_pow, hy_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hev_sq : δ ^ 2 ≤ (ev j) ^ 2 := by
        simpa [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg _)).mpr (hev_bound j)
      have hterm : (b.repr y j * (ev j)⁻¹) ^ 2 = (b.repr y j) ^ 2 / (ev j) ^ 2 := by
        rw [mul_pow, inv_pow, div_eq_mul_inv]
      rw [hterm]
      calc
        (b.repr y j) ^ 2 / (ev j) ^ 2
          ≤ (b.repr y j) ^ 2 / δ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ) hev_sq
        _ = (1 / δ) ^ 2 * (b.repr y j) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hsq_bound : ‖T‖ ^ 2 ≤ (1 / δ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg T) (by positivity)).mpr hT_le
  exact hsq_bound.trans_eq (by ring)

end Papers.arxiv_2508_01065
