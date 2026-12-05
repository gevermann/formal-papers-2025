module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Intoccia, U. Chirico, G. Pepe, S. Cuomo,
   "Quantum-Enhanced Spectral Solution of the Poisson Equation", arXiv:2506.07743 (v1),
   https://arxiv.org/abs/2506.07743. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07743.DirichletPoisson
public import Papers.arxiv_2506_07743.FourierComplexity
public import Papers.arxiv_2506_07743.QuantumFourier2D

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Hybrid Quantum-Classical Poisson Pipeline and Harmonic Retrieval

This module connects `Papers.«arxiv-2506.07743».DirichletPoisson` and
`Papers.«arxiv-2506.07743».QuantumFourier2D` into the complete hybrid quantum-classical spectral
Poisson pipeline from G. Intoccia, U. Chirico, G. Pepe, and S. Cuomo, *"Quantum-Enhanced Spectral
Solution of the Poisson Equation"* (`arXiv:2506.07743v1`), proved unconditionally in Lean with
standard axioms.

## Main declarations

- **2D spatial grid encoding and state preparation**:
  `gridPoint2D`, `gridPoint2D_mem_rectDomain`, `gridPoint2D_mem_interior_rectDomain`,
  `gridSampleNormSq`, `gridSampleNorm`, `continuousNormalizedGridState`,
  `discreteNormalizedGridState`, `isNormalizedState_discreteNormalizedGridState`,
  `isNormalizedState_qft2D_discreteNormalizedGridState`,
  `sum_bornOutcomeProb_discreteNormalizedGridState_eq_one`, and
  `continuousNormalizedGridState_eq_smul_discreteNormalizedGridState`.
- **Discrete sine grid energy and continuous-norm discrepancy**:
  `sum_sin_sq_grid_eq_half_two_pow`, `gridSampleNormSq_sineMode1`, `gridSampleNormSq_sineMode`,
  `gridSampleNormSq_sineMode_eq_scale_rectL2NormSq`, and
  `erratum_eq6_continuous_l2_norm_counterexample`.
- **Harmonic shift map and exact 2D QFT 4-spike harmonic retrieval**:
  `harmonicShift`, `shiftedHarmonic`, `shiftedHarmonic_eq_two_mul_pred`,
  `qft2D_discreteNormalizedGridState_evenSineMode1`,
  `bornOutcomeProb_discreteNormalizedGridState_evenSineMode1`,
  `bornOutcomeProb_shiftedHarmonic`, and `bornOutcomeProb_shiftedHarmonic_eq_quarter`.
- **End-to-end hybrid solver, ground-truth recovery, and 10-qubit intended-domain witness**:
  `zeroPadGridMatrix`, `quantumSpectralPoissonSolver`,
  `contDiff_quantumSpectralPoissonSolver`, `quantumSpectralPoissonSolver_eq_zero_of_mem_frontier`,
  `isNegDirichletPoissonSolution_quantumSpectralPoissonSolver`,
  `isDirichletPoissonSolution_neg_quantumSpectralPoissonSolver`,
  `isNegDirichletPoissonSolution_quantumSpectralPoissonSolver_of_exact_post`,
  `quantumSpectralPoissonSolver_evenSineMode1_recovery`, and
  `intended_domain_hybrid_pipeline_witness`.

## Source correspondence

All references are to `main.tex` (`arXiv:2506.07743v1`):
- Section 2, spatial grid points and Eq. (6) (`lines 108–149`):
  `gridPoint2D`, `continuousNormalizedGridState`, `gridSampleNormSq`, `gridSampleNorm`,
  `discreteNormalizedGridState`, `erratum_eq6_continuous_l2_norm_counterexample`.
- Section 3, Eq. (19) harmonic shift (`lines 250–272`):
  `harmonicShift`, `shiftedHarmonic`, `qft2D_discreteNormalizedGridState_evenSineMode1`,
  `bornOutcomeProb_discreteNormalizedGridState_evenSineMode1`,
  `bornOutcomeProb_shiftedHarmonic_eq_quarter`.
- Section 2.2, Section 3, and Section 4.2 (`lines 202–243, 272, 440–451`):
  `zeroPadGridMatrix`, `quantumSpectralPoissonSolver`,
  `quantumSpectralPoissonSolver_evenSineMode1_recovery`, `intended_domain_hybrid_pipeline_witness`.

## Formalization notes

- Section 2, Eq. (6) (`lines 121–125`) of `arXiv:2506.07743v1` normalizes the grid amplitude
  vector by the continuous $L^2(\Omega)$ norm $\|f\|_{L^2(\Omega)}$ rather than the discrete
  grid $\ell^2$ norm $\sqrt{\sum_{i,j} f(x_i, y_j)^2}$. Since the discrete grid energy scales by
  the Riemann-sum factor $2^{n+m} / (L_x L_y)$, on $\Omega = [0, 1]^2$ with
  $f(x, y) = \sin(\pi x)\sin(\pi y)$ and any $n, m \ge 1$ (including $10 \le n + m \le 16$), the
  literal Eq. (6) state has squared norm $2^{n+m} \ge 4 \ne 1$, violating quantum state
  normalization and Born probability summation (`erratum_eq6_continuous_l2_norm_counterexample`).
  Normalizing by `gridSampleNorm` repairs both properties unconditionally.
-/

public section

namespace Papers.arxiv_2506_07743

open MeasureTheory Set Laplacian
open scoped BigOperators InnerProductSpace Real Topology ENNReal

/-! ### 1. 2D Spatial Grid Points and Quantum State Preparation -/

/-- Two-dimensional spatial grid point $(x_i, y_j) = (i L_x / 2^n, j L_y / 2^m)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint2D (Lx Ly : ℝ) (n m i j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  point2D (gridCoord Lx n i) (gridCoord Ly m j)

/-- Definitional expansion of `gridPoint2D`. -/
theorem gridPoint2D_def (Lx Ly : ℝ) (n m i j : ℕ) :
    gridPoint2D Lx Ly n m i j = point2D (gridCoord Lx n i) (gridCoord Ly m j) := by rfl

/-- First coordinate of `gridPoint2D`. -/
@[simp, grind =]
theorem gridPoint2D_zero (Lx Ly : ℝ) (n m i j : ℕ) :
    gridPoint2D Lx Ly n m i j 0 = gridCoord Lx n i := by
  rw [gridPoint2D_def, point2D_zero]

/-- Second coordinate of `gridPoint2D`. -/
@[simp, grind =]
theorem gridPoint2D_one (Lx Ly : ℝ) (n m i j : ℕ) :
    gridPoint2D Lx Ly n m i j 1 = gridCoord Ly m j := by
  rw [gridPoint2D_def, point2D_one]

/-- Every grid node with $i \le 2^n$ and $j \le 2^m$ lies in the closed rectangle
$[0, L_x] \times [0, L_y]$ when $L_x, L_y \ge 0$. -/
theorem gridPoint2D_mem_rectDomain {Lx Ly : ℝ} {n m i j : ℕ}
    (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ m) :
    gridPoint2D Lx Ly n m i j ∈ rectDomain Lx Ly := by
  rw [mem_rectDomain_iff, gridPoint2D_zero, gridPoint2D_one]
  exact ⟨gridCoord_mem_Icc hLx hi, gridCoord_mem_Icc hLy hj⟩

/-- Every interior grid node with $0 < i < 2^n$ and $0 < j < 2^m$ lies in the topological
interior $(0, L_x) \times (0, L_y)$ when $L_x, L_y > 0$. -/
theorem gridPoint2D_mem_interior_rectDomain {Lx Ly : ℝ} {n m i j : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hi0 : 0 < i) (hi : i < 2 ^ n)
    (hj0 : 0 < j) (hj : j < 2 ^ m) :
    gridPoint2D Lx Ly n m i j ∈ interior (rectDomain Lx Ly) := by
  rw [interior_rectDomain]
  simp only [Set.mem_ofPred_eq, gridPoint2D_zero, gridPoint2D_one, Set.mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [gridCoord_zero] using gridCoord_strictMono hLx n hi0
  · simpa [gridCoord_two_pow] using gridCoord_strictMono hLx n hi
  · simpa [gridCoord_zero] using gridCoord_strictMono hLy m hj0
  · simpa [gridCoord_two_pow] using gridCoord_strictMono hLy m hj

/-- Discrete squared $\ell^2$ grid norm $\sum_{i=0}^{2^n-1} \sum_{j=0}^{2^m-1} f(x_i, y_j)^2$
over the $2^n \times 2^m$ spatial grid. -/
noncomputable def gridSampleNormSq (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), (f (gridPoint2D Lx Ly n m i.val j.val)) ^ 2

/-- Definitional expansion of `gridSampleNormSq`. -/
theorem gridSampleNormSq_def (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridSampleNormSq Lx Ly n m f =
      ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ m), (f (gridPoint2D Lx Ly n m i.val j.val)) ^ 2 := by
  rfl

/-- Nonnegativity of `gridSampleNormSq`. -/
theorem gridSampleNormSq_nonneg (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ gridSampleNormSq Lx Ly n m f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Discrete $\ell^2$ grid norm $\sqrt{\sum_{i=0}^{2^n-1} \sum_{j=0}^{2^m-1} f(x_i, y_j)^2}$
on the $2^n \times 2^m$ spatial grid. -/
noncomputable def gridSampleNorm (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (gridSampleNormSq Lx Ly n m f)

/-- Definitional expansion of `gridSampleNorm`. -/
theorem gridSampleNorm_def (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridSampleNorm Lx Ly n m f = Real.sqrt (gridSampleNormSq Lx Ly n m f) := by rfl

/-- Nonnegativity of `gridSampleNorm`. -/
theorem gridSampleNorm_nonneg (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ gridSampleNorm Lx Ly n m f :=
  Real.sqrt_nonneg _

/-- Squaring `gridSampleNorm` recovers `gridSampleNormSq`. -/
@[simp]
theorem sq_gridSampleNorm (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (gridSampleNorm Lx Ly n m f) ^ 2 = gridSampleNormSq Lx Ly n m f :=
  Real.sq_sqrt (gridSampleNormSq_nonneg Lx Ly n m f)

/-- Positivity characterization of `gridSampleNormSq`: strictly positive if and only if $f$ is
nonzero at some grid node $(x_i, y_j)$. -/
theorem gridSampleNormSq_pos_iff (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∃ i : Fin (2 ^ n), ∃ j : Fin (2 ^ m), f (gridPoint2D Lx Ly n m i.val j.val) ≠ 0) ↔
      0 < gridSampleNormSq Lx Ly n m f := by
  constructor
  · rintro ⟨i, j, hij⟩
    have hterm : 0 < (f (gridPoint2D Lx Ly n m i.val j.val)) ^ 2 := sq_pos_of_ne_zero hij
    have hrow : 0 < ∑ j' : Fin (2 ^ m), (f (gridPoint2D Lx Ly n m i.val j'.val)) ^ 2 :=
      lt_of_lt_of_le hterm
        (Finset.single_le_sum
          (fun j' _ ↦ sq_nonneg (f (gridPoint2D Lx Ly n m i.val j'.val))) (Finset.mem_univ j))
    rw [gridSampleNormSq_def]
    exact lt_of_lt_of_le hrow
      (Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun (j' : Fin (2 ^ m)) _ ↦
          sq_nonneg (f (gridPoint2D Lx Ly n m i'.val j'.val)))
        (Finset.mem_univ i))
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : gridSampleNormSq Lx Ly n m f = 0 := by
      rw [gridSampleNormSq_def]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [hnone i j]
    linarith

/-- Positivity characterization of `gridSampleNorm`: strictly positive if and only if $f$ is nonzero
at some grid node $(x_i, y_j)$. -/
theorem gridSampleNorm_pos_iff (Lx Ly : ℝ) (n m : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∃ i : Fin (2 ^ n), ∃ j : Fin (2 ^ m), f (gridPoint2D Lx Ly n m i.val j.val) ≠ 0) ↔
      0 < gridSampleNorm Lx Ly n m f := by
  rw [gridSampleNorm_def, Real.sqrt_pos, gridSampleNormSq_pos_iff]

/-- Literal continuous-$L^2(\Omega)$ normalized grid state $(i, j) \mapsto f(x_i, y_j) /
\|f\|_{L^2(\Omega)}$. -/
noncomputable def continuousNormalizedGridState (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : GridStateSpace n m :=
  WithLp.toLp 2
    (fun p ↦ ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / rectL2Norm Lx Ly f : ℝ) : ℂ))

/-- Definitional expansion of `continuousNormalizedGridState`. -/
theorem continuousNormalizedGridState_def (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    continuousNormalizedGridState Lx Ly n m f =
      WithLp.toLp 2
        (fun p ↦ ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / rectL2Norm Lx Ly f : ℝ) : ℂ)) :=
  by rfl

/-- Coordinate evaluation of `continuousNormalizedGridState`. -/
@[simp, grind =]
theorem continuousNormalizedGridState_apply (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    continuousNormalizedGridState Lx Ly n m f p =
      ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / rectL2Norm Lx Ly f : ℝ) : ℂ) := by rfl

/-- Exact squared Hilbert-space norm of `continuousNormalizedGridState`: the ratio of the discrete
grid sample energy to the continuous squared $L^2(\Omega)$ norm. -/
theorem norm_sq_continuousNormalizedGridState (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ‖continuousNormalizedGridState Lx Ly n m f‖ ^ 2 =
      gridSampleNormSq Lx Ly n m f / rectL2NormSq Lx Ly f := by
  rw [norm_sq_gridState, gridSampleNormSq_def]
  have hterm : ∀ (i : Fin (2 ^ n)) (j : Fin (2 ^ m)),
      ‖continuousNormalizedGridState Lx Ly n m f (i, j)‖ ^ 2 =
        (f (gridPoint2D Lx Ly n m i.val j.val)) ^ 2 / rectL2NormSq Lx Ly f := fun i j ↦ by
    rw [continuousNormalizedGridState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      sq_rectL2Norm]
  simp_rw [hterm, ← Finset.sum_div]

/-- Repaired discrete-$\ell^2$ normalized grid quantum state $(i, j) \mapsto f(x_i, y_j) /
\sqrt{\sum_{a,b} f(x_a, y_b)^2}$. -/
noncomputable def discreteNormalizedGridState (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : GridStateSpace n m :=
  WithLp.toLp 2
    (fun p ↦ ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / gridSampleNorm Lx Ly n m f : ℝ) : ℂ))

/-- Definitional expansion of `discreteNormalizedGridState`. -/
theorem discreteNormalizedGridState_def (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discreteNormalizedGridState Lx Ly n m f =
      WithLp.toLp 2
        (fun p ↦
          ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / gridSampleNorm Lx Ly n m f : ℝ) : ℂ)) :=
  by rfl

/-- Coordinate evaluation of `discreteNormalizedGridState`. -/
@[simp, grind =]
theorem discreteNormalizedGridState_apply (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : Fin (2 ^ n) × Fin (2 ^ m)) :
    discreteNormalizedGridState Lx Ly n m f p =
      ((f (gridPoint2D Lx Ly n m p.1.val p.2.val) / gridSampleNorm Lx Ly n m f : ℝ) : ℂ) := by rfl

/-- Squared norm of `discreteNormalizedGridState`: equals $1$ whenever `gridSampleNorm` is nonzero.
-/
theorem norm_sq_discreteNormalizedGridState_of_ne_zero {Lx Ly : ℝ} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : gridSampleNorm Lx Ly n m f ≠ 0) :
    ‖discreteNormalizedGridState Lx Ly n m f‖ ^ 2 = 1 := by
  rw [norm_sq_gridState]
  have hterm : ∀ (i : Fin (2 ^ n)) (j : Fin (2 ^ m)),
      ‖discreteNormalizedGridState Lx Ly n m f (i, j)‖ ^ 2 =
        (f (gridPoint2D Lx Ly n m i.val j.val)) ^ 2 / gridSampleNormSq Lx Ly n m f := fun i j ↦ by
    rw [discreteNormalizedGridState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      sq_gridSampleNorm]
  simp_rw [hterm, ← Finset.sum_div, ← gridSampleNormSq_def]
  have hsq_ne : gridSampleNormSq Lx Ly n m f ≠ 0 := by
    intro h0
    apply hf
    rw [gridSampleNorm_def, h0, Real.sqrt_zero]
  exact div_self hsq_ne

/-- `discreteNormalizedGridState` is a normalized quantum state if and only if `gridSampleNorm` is
strictly positive. -/
theorem isNormalizedState_discreteNormalizedGridState_iff (Lx Ly : ℝ) (n m : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    QuantumInformation.IsNormalizedState (discreteNormalizedGridState Lx Ly n m f) ↔
      0 < gridSampleNorm Lx Ly n m f := by
  rw [QuantumInformation.isNormalizedState_iff]
  constructor
  · intro hnorm
    by_contra hle
    have h0 : gridSampleNorm Lx Ly n m f = 0 :=
      le_antisymm (not_lt.mp hle) (gridSampleNorm_nonneg Lx Ly n m f)
    have hzero : discreteNormalizedGridState Lx Ly n m f = 0 := by
      ext p
      simp [discreteNormalizedGridState_apply, h0]
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  · intro hpos
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    exact norm_sq_discreteNormalizedGridState_of_ne_zero hpos.ne'

/-- Whenever $f$ is nonzero at some spatial grid node $(x_i, y_j)$, `discreteNormalizedGridState`
is a normalized quantum state. -/
theorem isNormalizedState_discreteNormalizedGridState {Lx Ly : ℝ} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∃ i : Fin (2 ^ n), ∃ j : Fin (2 ^ m), f (gridPoint2D Lx Ly n m i.val j.val) ≠ 0) :
    QuantumInformation.IsNormalizedState (discreteNormalizedGridState Lx Ly n m f) :=
  (isNormalizedState_discreteNormalizedGridState_iff Lx Ly n m f).mpr
    ((gridSampleNorm_pos_iff Lx Ly n m f).mp hf)

/-- The 2D Quantum Fourier Transform preserves normalization of `discreteNormalizedGridState`. -/
theorem isNormalizedState_qft2D_discreteNormalizedGridState {Lx Ly : ℝ} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∃ i : Fin (2 ^ n), ∃ j : Fin (2 ^ m), f (gridPoint2D Lx Ly n m i.val j.val) ≠ 0) :
    QuantumInformation.IsNormalizedState (qft2D n m (discreteNormalizedGridState Lx Ly n m f)) :=
  (isNormalizedState_qft2D_iff n m _).mpr (isNormalizedState_discreteNormalizedGridState hf)

/-- Born-rule outcome probabilities of `discreteNormalizedGridState` sum to $1$ whenever $f$ is
nonzero at some grid node. -/
theorem sum_bornOutcomeProb_discreteNormalizedGridState_eq_one {Lx Ly : ℝ} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∃ i : Fin (2 ^ n), ∃ j : Fin (2 ^ m), f (gridPoint2D Lx Ly n m i.val j.val) ≠ 0) :
    ∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m),
      bornOutcomeProb n m (discreteNormalizedGridState Lx Ly n m f) k l = 1 :=
  sum_bornOutcomeProb_eq_one n m (isNormalizedState_discreteNormalizedGridState hf)

/-- Exact scalar proportionality between `continuousNormalizedGridState` and
`discreteNormalizedGridState` when both norms are nonzero. -/
theorem continuousNormalizedGridState_eq_smul_discreteNormalizedGridState {Lx Ly : ℝ} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hL2 : rectL2Norm Lx Ly f ≠ 0) (hdisc : gridSampleNorm Lx Ly n m f ≠ 0) :
    continuousNormalizedGridState Lx Ly n m f =
      ((gridSampleNorm Lx Ly n m f / rectL2Norm Lx Ly f : ℝ) : ℂ) •
        discreteNormalizedGridState Lx Ly n m f := by
  ext p
  simp only [continuousNormalizedGridState_apply, PiLp.smul_apply, smul_eq_mul,
    discreteNormalizedGridState_apply]
  norm_cast
  field_simp [hL2, hdisc]

/-! ### 2. Discrete Sine Grid Energy, Riemann-Sum Scaling, and Continuous-Norm Counterexample -/

private lemma sum_fin_exp_two_pi_I_mul_div {N : ℕ} (hN : 1 ≤ N) (d : ℤ) :
    ∑ w : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (w.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN_ne_nat : N ≠ 0 := by omega
  have hN_ne_real : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne_nat
  have hN_ne_complex : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne_nat
  by_cases hd : (N : ℤ) ∣ d
  · rw [ite_eq_left hd]
    rcases hd with ⟨q, hq⟩
    have hterm : ∀ w : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (w.val : ℂ) / (N : ℂ)) = 1 := by
      intro w
      have hexp :
          2 * Real.pi * Complex.I * (d : ℂ) * (w.val : ℂ) / (N : ℂ) =
            ((q * (w.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hqC : (d : ℂ) = (N : ℂ) * (q : ℂ) := by exact_mod_cast hq
        rw [hqC]
        push_cast
        field_simp [hN_ne_complex]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hterm]
    simp
  · rw [ite_eq_right hd]
    let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
    have hpow : ∀ w : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (w : ℂ) / (N : ℂ)) = r ^ w := by
      intro w
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hr_ne : r ≠ 1 := by
      intro hr1
      have harg :
          2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ) =
            Complex.I * ((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      have hnorm := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * (d : ℝ) / (N : ℝ))
      change ‖Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ)) - 1‖ = _
        at hnorm
      rw [← harg] at hnorm
      have hr_eq : Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) = r := rfl
      rw [hr_eq, hr1, sub_self, norm_zero] at hnorm
      have hsin0 : Real.sin (Real.pi * (d : ℝ) / (N : ℝ)) = 0 := by
        have hmul0 : (2 : ℝ) * Real.sin ((2 * Real.pi * (d : ℝ) / (N : ℝ)) / 2) = 0 :=
          norm_eq_zero.mp hnorm.symm
        rcases mul_eq_zero.mp hmul0 with h20 | hsin
        · norm_num at h20
        · convert hsin using 2
          ring
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
      have hdm : (d : ℝ) = (N : ℝ) * (m : ℝ) := by
        have h1 := congrArg (fun x ↦ x * (N : ℝ) / Real.pi) hm
        field_simp [hN_ne_real, Real.pi_ne_zero] at h1
        linarith
      exact hd ⟨m, by exact_mod_cast hdm⟩
    have hrN : r ^ N = 1 := by
      dsimp only [r]
      rw [← Complex.exp_nat_mul]
      have hexp :
          (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
            (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne_complex]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hsum :
        ∑ w : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (w.val : ℂ) / (N : ℂ)) =
          ∑ w ∈ Finset.range N, r ^ w := by
      rw [Fin.sum_univ_eq_sum_range
        (fun w : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (w : ℂ) / (N : ℂ))) N]
      exact Finset.sum_congr rfl fun w _ ↦ hpow w
    rw [hsum, geom_sum_eq hr_ne, hrN, sub_self, zero_div]

/-- Exact 1D discrete sine squared sum identity: for every non-aliased frequency $1 \le k < 2^n$,
$\sum_{w=0}^{2^n-1} \sin(k \pi w / 2^n)^2 = 2^n / 2$. -/
theorem sum_sin_sq_grid_eq_half_two_pow {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ n) :
    ∑ w : Fin (2 ^ n), Real.sin ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) ^ 2 =
      (2 ^ n : ℝ) / 2 := by
  have hnotdvd : ¬ ((2 ^ n : ℤ) ∣ (k : ℤ)) := by
    rintro ⟨q, hq⟩
    have hq_pos : 0 < q := by nlinarith [show (0 : ℤ) < (k : ℤ) by omega]
    have hq_ge : 1 ≤ q := by omega
    have hk_ge : (2 ^ n : ℤ) ≤ (k : ℤ) := by
      rw [hq]
      exact le_mul_of_one_le_right (by positivity) hq_ge
    have hk_lt : (k : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast hk2
    omega
  have hcos_sum :
      ∑ w : Fin (2 ^ n), Real.cos (2 * ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ))) = 0 := by
    have hre : ∀ w : Fin (2 ^ n),
        Real.cos (2 * ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ))) =
          (Complex.exp (2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (w.val : ℂ) /
            ((2 ^ n : ℕ) : ℂ))).re := by
      intro w
      have hexp :
          2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ) =
            ((2 * ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp
    simp_rw [hre, ← Complex.re_sum]
    have hsum := sum_fin_exp_two_pi_I_mul_div (Nat.one_le_two_pow (n := n)) (k : ℤ)
    have hnotdvd' : ¬ (((2 ^ n : ℕ) : ℤ) ∣ (k : ℤ)) := by push_cast; exact hnotdvd
    rw [ite_eq_right hnotdvd'] at hsum
    push_cast at hsum ⊢
    rw [hsum, Complex.zero_re]
  have hsin_sq : ∀ w : Fin (2 ^ n),
      Real.sin ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) ^ 2 =
        (1 - Real.cos (2 * ((k : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)))) / 2 := fun w ↦ by
    rw [Real.sin_sq_eq_half_sub, sub_div]
  simp_rw [hsin_sq, ← Finset.sum_div, Finset.sum_sub_distrib, hcos_sum, sub_zero]
  simp

/-- Evaluation of a $1$-indexed sine mode `sineMode1` at a spatial grid node `gridPoint2D`. -/
theorem sineMode1_gridPoint2D {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    (n m kx ky i j : ℕ) :
    sineMode1 Lx Ly kx ky (gridPoint2D Lx Ly n m i j) =
      Real.sin ((kx : ℝ) * Real.pi * (i : ℝ) / (2 ^ n : ℝ)) *
        Real.sin ((ky : ℝ) * Real.pi * (j : ℝ) / (2 ^ m : ℝ)) := by
  rw [sineMode1_def, gridPoint2D_zero, gridPoint2D_one, gridCoord_def, gridCoord_def]
  congr 2
  · field_simp [hLx]
  · field_simp [hLy]

/-- Evaluation of a $0$-indexed Dirichlet sine mode `sineMode` at a spatial grid node `gridPoint2D`.
-/
theorem sineMode_gridPoint2D {Lx Ly : ℝ} (hLx : Lx ≠ 0) (hLy : Ly ≠ 0)
    (n m i₀ j₀ i j : ℕ) :
    sineMode Lx Ly i₀ j₀ (gridPoint2D Lx Ly n m i j) =
      Real.sin (((i₀ + 1 : ℕ) : ℝ) * Real.pi * (i : ℝ) / (2 ^ n : ℝ)) *
        Real.sin (((j₀ + 1 : ℕ) : ℝ) * Real.pi * (j : ℝ) / (2 ^ m : ℝ)) := by
  rw [sineMode_eq_sineMode1, sineMode1_gridPoint2D hLx hLy]

/-- Exact discrete squared $\ell^2$ grid norm of any non-aliased $1$-indexed sine mode
`sineMode1 Lx Ly kx ky` with $1 \le k_x < 2^n$ and $1 \le k_y < 2^m$. -/
theorem gridSampleNormSq_sineMode1 {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m kx ky : ℕ} (hkx1 : 1 ≤ kx) (hkx2 : kx < 2 ^ n)
    (hky1 : 1 ≤ ky) (hky2 : ky < 2 ^ m) :
    gridSampleNormSq Lx Ly n m (sineMode1 Lx Ly kx ky) = (2 ^ (n + m) : ℝ) / 4 := by
  rw [gridSampleNormSq_def]
  simp_rw [sineMode1_gridPoint2D hLx.ne' hLy.ne', mul_pow, ← Finset.mul_sum,
    sum_sin_sq_grid_eq_half_two_pow hky1 hky2, ← Finset.sum_mul,
    sum_sin_sq_grid_eq_half_two_pow hkx1 hkx2, pow_add]
  ring

/-- Exact discrete $\ell^2$ grid norm of any non-aliased $1$-indexed sine mode `sineMode1`. -/
theorem gridSampleNorm_sineMode1 {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m kx ky : ℕ} (hkx1 : 1 ≤ kx) (hkx2 : kx < 2 ^ n)
    (hky1 : 1 ≤ ky) (hky2 : ky < 2 ^ m) :
    gridSampleNorm Lx Ly n m (sineMode1 Lx Ly kx ky) = Real.sqrt (2 ^ (n + m) : ℝ) / 2 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [gridSampleNorm_def, gridSampleNormSq_sineMode1 hLx hLy hkx1 hkx2 hky1 hky2,
    Real.sqrt_div (by positivity), hsqrt4]

/-- Exact discrete squared $\ell^2$ grid norm of any non-aliased Dirichlet eigenmode
`sineMode Lx Ly i₀ j₀` with $i_0 + 1 < 2^n$ and $j_0 + 1 < 2^m$. -/
theorem gridSampleNormSq_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m i₀ j₀ : ℕ} (hi₀ : i₀ + 1 < 2 ^ n) (hj₀ : j₀ + 1 < 2 ^ m) :
    gridSampleNormSq Lx Ly n m (sineMode Lx Ly i₀ j₀) = (2 ^ (n + m) : ℝ) / 4 := by
  rw [sineMode_eq_sineMode1]
  exact gridSampleNormSq_sineMode1 hLx hLy (Nat.succ_pos i₀) hi₀ (Nat.succ_pos j₀) hj₀

/-- Exact discrete $\ell^2$ grid norm of any non-aliased Dirichlet eigenmode `sineMode`. -/
theorem gridSampleNorm_sineMode {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m i₀ j₀ : ℕ} (hi₀ : i₀ + 1 < 2 ^ n) (hj₀ : j₀ + 1 < 2 ^ m) :
    gridSampleNorm Lx Ly n m (sineMode Lx Ly i₀ j₀) = Real.sqrt (2 ^ (n + m) : ℝ) / 2 := by
  rw [sineMode_eq_sineMode1]
  exact gridSampleNorm_sineMode1 hLx hLy (Nat.succ_pos i₀) hi₀ (Nat.succ_pos j₀) hj₀

/-- Exact Riemann-sum scaling between `gridSampleNormSq` and `rectL2NormSq` on any non-aliased
Dirichlet eigenmode `sineMode Lx Ly i₀ j₀`: discrete energy equals $2^{n+m} / (L_x L_y)$ times
continuous $L^2(\Omega)$ energy. -/
theorem gridSampleNormSq_sineMode_eq_scale_rectL2NormSq {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m i₀ j₀ : ℕ} (hi₀ : i₀ + 1 < 2 ^ n) (hj₀ : j₀ + 1 < 2 ^ m) :
    gridSampleNormSq Lx Ly n m (sineMode Lx Ly i₀ j₀) =
      ((2 ^ (n + m) : ℝ) / (Lx * Ly)) * rectL2NormSq Lx Ly (sineMode Lx Ly i₀ j₀) := by
  rw [gridSampleNormSq_sineMode hLx hLy hi₀ hj₀, rectL2NormSq_sineMode hLx hLy i₀ j₀]
  field_simp [hLx.ne', hLy.ne']

/-- Every non-aliased $1$-indexed sine mode produces a normalized `discreteNormalizedGridState`. -/
theorem isNormalizedState_discreteNormalizedGridState_sineMode1 {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {n m kx ky : ℕ} (hkx1 : 1 ≤ kx) (hkx2 : kx < 2 ^ n)
    (hky1 : 1 ≤ ky) (hky2 : ky < 2 ^ m) :
    QuantumInformation.IsNormalizedState
      (discreteNormalizedGridState Lx Ly n m (sineMode1 Lx Ly kx ky)) := by
  rw [isNormalizedState_discreteNormalizedGridState_iff,
    gridSampleNorm_sineMode1 hLx hLy hkx1 hkx2 hky1 hky2]
  positivity

/-- Counterexample witnessing the normalization discrepancy in the literal continuous-$L^2$ grid
encoding for every $n, m \ge 1$ on $\Omega = [0, 1]^2$ with $f(x, y) = \sin(\pi x)\sin(\pi y)$:
1. $\|f\|_{L^2([0,1]^2)} = 1 / 2$.
2. `continuousNormalizedGridState 1 1 n m f` has squared norm $2^{n+m} \ge 4 \ne 1$ and is not a
   normalized quantum state.
3. Its Born-rule quantities sum to $2^{n+m} \ge 4 > 1$, failing to form a probability distribution.
4. `discreteNormalizedGridState 1 1 n m f` is normalized (`IsNormalizedState`) and its Born
   probabilities sum to $1$. -/
theorem erratum_eq6_continuous_l2_norm_counterexample {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let f := sineMode 1 1 0 0
    let ψ_cont := continuousNormalizedGridState 1 1 n m f
    let ψ_disc := discreteNormalizedGridState 1 1 n m f
    rectL2Norm 1 1 f = 1 / 2 ∧
      ‖ψ_cont‖ ^ 2 = (2 ^ (n + m) : ℝ) ∧
      (4 : ℝ) ≤ (2 ^ (n + m) : ℝ) ∧
      (2 ^ (n + m) : ℝ) ≠ 1 ∧
      ¬QuantumInformation.IsNormalizedState ψ_cont ∧
      (∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ_cont k l) =
        (2 ^ (n + m) : ℝ) ∧
      QuantumInformation.IsNormalizedState ψ_disc ∧
      (∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ_disc k l) = 1 := by
  intro f ψ_cont ψ_disc
  have hn_lt : 0 + 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hm_lt : 0 + 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  have hL2 : rectL2Norm 1 1 f = 1 / 2 := by
    rw [rectL2Norm_sineMode zero_lt_one zero_lt_one 0 0]
    norm_num
  have hL2_sq : rectL2NormSq 1 1 f = 1 / 4 := by
    rw [rectL2NormSq_sineMode zero_lt_one zero_lt_one 0 0]
    norm_num
  have hdisc_sq : gridSampleNormSq 1 1 n m f = (2 ^ (n + m) : ℝ) / 4 :=
    gridSampleNormSq_sineMode zero_lt_one zero_lt_one hn_lt hm_lt
  have hcont_norm_sq : ‖ψ_cont‖ ^ 2 = (2 ^ (n + m) : ℝ) := by
    dsimp [ψ_cont]
    rw [norm_sq_continuousNormalizedGridState, hdisc_sq, hL2_sq]
    ring
  have h4_le : (4 : ℝ) ≤ (2 ^ (n + m) : ℝ) := by
    have hnat : 4 ≤ 2 ^ (n + m) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hne_one : (2 ^ (n + m) : ℝ) ≠ 1 := by linarith
  have hnot_norm : ¬QuantumInformation.IsNormalizedState ψ_cont := by
    intro hnorm
    rw [QuantumInformation.isNormalizedState_iff] at hnorm
    have hsq : ‖ψ_cont‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    linarith
  have hborn_cont :
      (∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ_cont k l) =
        (2 ^ (n + m) : ℝ) := by
    rw [sum_bornOutcomeProb_eq_norm_sq, hcont_norm_sq]
  have hdisc_norm_pos : 0 < gridSampleNorm 1 1 n m f := by
    rw [gridSampleNorm_def, hdisc_sq]
    positivity
  have hdisc_is_norm : QuantumInformation.IsNormalizedState ψ_disc :=
    (isNormalizedState_discreteNormalizedGridState_iff 1 1 n m f).mpr hdisc_norm_pos
  have hborn_disc :
      (∑ k : Fin (2 ^ n), ∑ l : Fin (2 ^ m), bornOutcomeProb n m ψ_disc k l) = 1 :=
    sum_bornOutcomeProb_eq_one n m hdisc_is_norm
  exact ⟨hL2, hcont_norm_sq, h4_le, hne_one, hnot_norm, hborn_cont, hdisc_is_norm, hborn_disc⟩

/-! ### 3. Harmonic Shift Map and Exact 2D QFT 4-Spike Harmonic Retrieval -/

/-- Harmonic shift offset $\mathrm{shift}(m) = 0$ for $m \le 2$ and $\mathrm{shift}(m) = m - 2$ for
$m > 2$. -/
def harmonicShift (m : ℕ) : ℕ :=
  if m ≤ 2 then 0 else m - 2

/-- Definitional expansion of `harmonicShift`. -/
theorem harmonicShift_def (m : ℕ) : harmonicShift m = if m ≤ 2 then 0 else m - 2 := by rfl

/-- For $m \le 2$, `harmonicShift m = 0`. -/
theorem harmonicShift_of_le_two {m : ℕ} (hm : m ≤ 2) : harmonicShift m = 0 :=
  ite_eq_left hm

/-- For $m > 2$, `harmonicShift m = m - 2`. -/
theorem harmonicShift_of_gt_two {m : ℕ} (hm : 2 < m) : harmonicShift m = m - 2 :=
  ite_eq_right (Nat.not_le_of_gt hm)

/-- Shifted harmonic index $k(m) = m + \mathrm{shift}(m)$. -/
def shiftedHarmonic (m : ℕ) : ℕ :=
  m + harmonicShift m

/-- Definitional expansion of `shiftedHarmonic`. -/
theorem shiftedHarmonic_def (m : ℕ) : shiftedHarmonic m = m + harmonicShift m := by rfl

/-- `shiftedHarmonic 1 = 1`. -/
@[simp]
theorem shiftedHarmonic_one : shiftedHarmonic 1 = 1 := by
  rw [shiftedHarmonic_def, harmonicShift_of_le_two (by decide)]

/-- `shiftedHarmonic 2 = 2`. -/
@[simp]
theorem shiftedHarmonic_two : shiftedHarmonic 2 = 2 := by
  rw [shiftedHarmonic_def, harmonicShift_of_le_two (by decide)]

/-- For every $m \ge 2$, the shifted harmonic index equals the even integer $2 (m - 1)$. -/
theorem shiftedHarmonic_eq_two_mul_pred {m : ℕ} (hm : 2 ≤ m) :
    shiftedHarmonic m = 2 * (m - 1) := by
  rw [shiftedHarmonic_def, harmonicShift_def]
  split_ifs with hle
  · omega
  · omega

private lemma ofReal_sin_eq_sub_exp_div (θ : ℝ) :
    (Real.sin θ : ℂ) =
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
  have hdiff :
      Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.cos_sub_sin_I, Complex.ofReal_sin]
    ring
  rw [hdiff]
  field_simp [Complex.I_ne_zero]

private lemma sum_sin_two_mul_pi_div_two_pow_mul_exp {n r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : 2 * r < 2 ^ n) (k : Fin (2 ^ n)) :
    ∑ w : Fin (2 ^ n),
        (Real.sin (((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) =
      ((2 ^ n : ℂ) / (2 * Complex.I)) *
        (if k.val = 2 ^ n - r then (1 : ℂ) else if k.val = r then (-1 : ℂ) else 0) := by
  have hterm : ∀ w : Fin (2 ^ n),
      (Real.sin (((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) =
        (1 / (2 * Complex.I)) *
          (Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) + (r : ℤ) : ℤ) : ℂ) *
              (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (r : ℤ) : ℤ) : ℂ) *
              (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) := by
    intro w
    rw [ofReal_sin_eq_sub_exp_div]
    have hexp_pos :
        ((((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I)) +
          2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)) =
            2 * Real.pi * Complex.I * (((k.val : ℤ) + (r : ℤ) : ℤ) : ℂ) *
              (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ) := by
      push_cast
      ring
    have hexp_neg :
        (-((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) * Complex.I) +
          2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)) =
            2 * Real.pi * Complex.I * (((k.val : ℤ) - (r : ℤ) : ℤ) : ℂ) *
              (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ) := by
      push_cast
      ring
    calc
      ((Complex.exp
            ((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) * Complex.I) -
          Complex.exp
            (-((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
              Complex.I)) /
          (2 * Complex.I)) *
          Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)))
        = (1 / (2 * Complex.I)) *
            (Complex.exp
                ((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) * Complex.I) *
                Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) -
              Complex.exp
                (-((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
                  Complex.I) *
                Complex.exp
                  (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)))) := by
            ring
      _ = (1 / (2 * Complex.I)) *
            (Complex.exp
                (((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
                    Complex.I +
                  2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) -
              Complex.exp
                ((-((((2 * r : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ) : ℝ) : ℂ) *
                    Complex.I) +
                  2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
      _ = (1 / (2 * Complex.I)) *
            (Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) + (r : ℤ) : ℤ) : ℂ) *
                (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ)) -
              Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (r : ℤ) : ℤ) : ℂ) *
                (w.val : ℂ) / ((2 ^ n : ℕ) : ℂ))) := by
            rw [hexp_pos, hexp_neg]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_fin_exp_two_pi_I_mul_div (Nat.one_le_two_pow (n := n))]
  let N : ℕ := 2 ^ n
  have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hk_lt : k.val < N := k.isLt
  have hr2' : 2 * r < N := hr2
  have hdvd_add : ((N : ℤ) ∣ ((k.val : ℤ) + (r : ℤ))) ↔ k.val = N - r := by
    constructor
    · rintro ⟨q, hq⟩
      have hsum_pos : (0 : ℤ) < (k.val : ℤ) + (r : ℤ) := by omega
      have hsum_lt : (k.val : ℤ) + (r : ℤ) < 2 * (N : ℤ) := by omega
      have hq_pos : 0 < q := by nlinarith
      have hq_lt2 : q < 2 := by nlinarith
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      omega
    · intro hk_eq
      refine ⟨1, ?_⟩
      rw [hk_eq, mul_one]
      omega
  have hdvd_sub : ((N : ℤ) ∣ ((k.val : ℤ) - (r : ℤ))) ↔ k.val = r := by
    constructor
    · rintro ⟨q, hq⟩
      have hdiff_gt : -(N : ℤ) < (k.val : ℤ) - (r : ℤ) := by omega
      have hdiff_lt : (k.val : ℤ) - (r : ℤ) < (N : ℤ) := by omega
      have hq_gt : -1 < q := by nlinarith
      have hq_lt : q < 1 := by nlinarith
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    · intro hk_eq
      refine ⟨0, ?_⟩
      rw [hk_eq]
      simp
  dsimp only [N] at hdvd_add hdvd_sub
  have hcast_pow : ((2 ^ n : ℕ) : ℂ) = (2 ^ n : ℂ) := by push_cast; rfl
  rw [if_congr hdvd_add rfl rfl, if_congr hdvd_sub rfl rfl, hcast_pow]
  have hr_ne : r ≠ 2 ^ n - r := by omega
  by_cases h1 : k.val = 2 ^ n - r
  · simp only [h1, hr_ne.symm, ↓reduceIte, sub_zero, mul_one]
    ring
  · by_cases h2 : k.val = r
    · simp only [h2, hr_ne, ↓reduceIte, zero_sub]
      ring
    · simp only [h1, h2, ↓reduceIte, sub_zero, mul_zero]

/-- Exact closed-form 2D QFT output amplitude on any non-aliased even-harmonic sine mode
`sineMode1 Lx Ly (2 * r₁) (2 * r₂)` ($1 \le r_1$, $2 r_1 < 2^n$, $1 \le r_2$, $2 r_2 < 2^m$):
the output has amplitude $\pm 1 / 2$ exclusively at the four conjugate-mirror frequency bins
$(r_1, r_2)$, $(r_1, 2^m - r_2)$, $(2^n - r_1, r_2)$, and $(2^n - r_1, 2^m - r_2)$. -/
theorem qft2D_discreteNormalizedGridState_evenSineMode1 {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m r₁ r₂ : ℕ} (hr₁1 : 1 ≤ r₁) (hr₁2 : 2 * r₁ < 2 ^ n)
    (hr₂1 : 1 ≤ r₂) (hr₂2 : 2 * r₂ < 2 ^ m)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    qft2D n m (discreteNormalizedGridState Lx Ly n m (sineMode1 Lx Ly (2 * r₁) (2 * r₂)))
        (k, l) =
      -((if k.val = 2 ^ n - r₁ then (1 : ℂ) else if k.val = r₁ then (-1 : ℂ) else 0) *
        (if l.val = 2 ^ m - r₂ then (1 : ℂ) else if l.val = r₂ then (-1 : ℂ) else 0)) / 2 := by
  have hkx1 : 1 ≤ 2 * r₁ := by omega
  have hky1 : 1 ≤ 2 * r₂ := by omega
  have hnorm :
      gridSampleNorm Lx Ly n m (sineMode1 Lx Ly (2 * r₁) (2 * r₂)) =
        Real.sqrt (2 ^ (n + m) : ℝ) / 2 :=
    gridSampleNorm_sineMode1 hLx hLy hkx1 hr₁2 hky1 hr₂2
  rw [qft2D_apply]
  have hterm : ∀ (w : Fin (2 ^ n)) (j : Fin (2 ^ m)),
      discreteNormalizedGridState Lx Ly n m (sineMode1 Lx Ly (2 * r₁) (2 * r₂)) (w, j) *
          Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ))) =
        (2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
          ((Real.sin (((2 * r₁ : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)))) *
          ((Real.sin (((2 * r₂ : ℕ) : ℝ) * Real.pi * (j.val : ℝ) / (2 ^ m : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ)))) := by
    intro w j
    rw [discreteNormalizedGridState_apply, sineMode1_gridPoint2D hLx.ne' hLy.ne', hnorm]
    push_cast
    ring
  let c : ℂ := 2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)
  let A : Fin (2 ^ n) → ℂ := fun w ↦
    (Real.sin (((2 * r₁ : ℕ) : ℝ) * Real.pi * (w.val : ℝ) / (2 ^ n : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ)))
  let B : Fin (2 ^ m) → ℂ := fun j ↦
    (Real.sin (((2 * r₂ : ℕ) : ℝ) * Real.pi * (j.val : ℝ) / (2 ^ m : ℝ)) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ)))
  have hdouble :
      (∑ w : Fin (2 ^ n), ∑ j : Fin (2 ^ m),
          discreteNormalizedGridState Lx Ly n m (sineMode1 Lx Ly (2 * r₁) (2 * r₂)) (w, j) *
            Complex.exp (2 * Real.pi * Complex.I * ((w.val : ℂ) * (k.val : ℂ) / (2 ^ n : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) * (l.val : ℂ) / (2 ^ m : ℂ)))) =
        c * ((∑ w : Fin (2 ^ n), A w) * (∑ j : Fin (2 ^ m), B j)) := by
    calc
      _ = ∑ w : Fin (2 ^ n), ∑ j : Fin (2 ^ m), c * (A w * B j) :=
          Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hterm w j]
            dsimp [c, A, B]
            ring
      _ = ∑ w : Fin (2 ^ n), c * ∑ j : Fin (2 ^ m), A w * B j :=
          Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = c * ∑ w : Fin (2 ^ n), (A w * ∑ j : Fin (2 ^ m), B j) := by
          rw [← Finset.mul_sum]
          refine congrArg (c * ·) (Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm)
      _ = c * ((∑ w : Fin (2 ^ n), A w) * (∑ j : Fin (2 ^ m), B j)) := by
          rw [← Finset.sum_mul]
  change (1 / (Real.sqrt (2 ^ (n + m)) : ℂ)) * _ = _
  rw [hdouble]
  dsimp only [c, A, B]
  rw [sum_sin_two_mul_pi_div_two_pow_mul_exp hr₁1 hr₁2 k,
    sum_sin_two_mul_pi_div_two_pow_mul_exp hr₂1 hr₂2 l]
  have hsqrt_sq :
      (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ) * (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ) =
        (2 ^ (n + m) : ℂ) := by
    have hreal : Real.sqrt (2 ^ (n + m) : ℝ) * Real.sqrt (2 ^ (n + m) : ℝ) = (2 ^ (n + m) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    exact_mod_cast hreal
  have hpow_split : (2 ^ n : ℂ) * (2 ^ m : ℂ) = (2 ^ (n + m) : ℂ) := by
    rw [← pow_add]
  have hconst :
      (1 / (Real.sqrt (2 ^ (n + m)) : ℂ)) * (2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
          ((2 ^ n : ℂ) / (2 * Complex.I)) * ((2 ^ m : ℂ) / (2 * Complex.I)) =
        -(1 / 2 : ℂ) := by
    calc
      (1 / (Real.sqrt (2 ^ (n + m)) : ℂ)) * (2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
          ((2 ^ n : ℂ) / (2 * Complex.I)) * ((2 ^ m : ℂ) / (2 * Complex.I))
        = (2 * ((2 ^ n : ℂ) * (2 ^ m : ℂ))) /
            (((Real.sqrt (2 ^ (n + m) : ℝ) : ℂ) * (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
              (4 * (Complex.I * Complex.I))) := by ring
      _ = (2 * (2 ^ (n + m) : ℂ)) / ((2 ^ (n + m) : ℂ) * (4 * (-1 : ℂ))) := by
            rw [hpow_split, hsqrt_sq, Complex.I_mul_I]
      _ = -(1 / 2 : ℂ) := by
            have hpow_ne : (2 ^ (n + m) : ℂ) ≠ 0 := pow_ne_zero (n + m) (by norm_num)
            field_simp [hpow_ne]
            ring
  calc
    (1 / (Real.sqrt (2 ^ (n + m)) : ℂ)) *
        ((2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
          (((2 ^ n : ℂ) / (2 * Complex.I)) *
            (if k.val = 2 ^ n - r₁ then (1 : ℂ) else if k.val = r₁ then (-1 : ℂ) else 0) *
            (((2 ^ m : ℂ) / (2 * Complex.I)) *
              (if l.val = 2 ^ m - r₂ then (1 : ℂ) else if l.val = r₂ then (-1 : ℂ) else 0))))
      = ((1 / (Real.sqrt (2 ^ (n + m)) : ℂ)) * (2 / (Real.sqrt (2 ^ (n + m) : ℝ) : ℂ)) *
            ((2 ^ n : ℂ) / (2 * Complex.I)) * ((2 ^ m : ℂ) / (2 * Complex.I))) *
          ((if k.val = 2 ^ n - r₁ then (1 : ℂ) else if k.val = r₁ then (-1 : ℂ) else 0) *
            (if l.val = 2 ^ m - r₂ then (1 : ℂ) else if l.val = r₂ then (-1 : ℂ) else 0)) := by
          ring
    _ = -((if k.val = 2 ^ n - r₁ then (1 : ℂ) else if k.val = r₁ then (-1 : ℂ) else 0) *
            (if l.val = 2 ^ m - r₂ then (1 : ℂ) else if l.val = r₂ then (-1 : ℂ) else 0)) / 2 := by
          rw [hconst]
          ring

/-- Exact 4-spike Born-rule measurement distribution for any non-aliased even-harmonic sine mode
`sineMode1 Lx Ly (2 * r₁) (2 * r₂)`: probability $1 / 4$ on each of the four conjugate-mirror
bins $(r_1, r_2)$, $(r_1, 2^m - r_2)$, $(2^n - r_1, r_2)$, $(2^n - r_1, 2^m - r_2)$, and $0$
elsewhere. -/
theorem bornOutcomeProb_discreteNormalizedGridState_evenSineMode1 {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {n m r₁ r₂ : ℕ} (hr₁1 : 1 ≤ r₁) (hr₁2 : 2 * r₁ < 2 ^ n)
    (hr₂1 : 1 ≤ r₂) (hr₂2 : 2 * r₂ < 2 ^ m) (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    bornOutcomeProb n m
        (discreteNormalizedGridState Lx Ly n m (sineMode1 Lx Ly (2 * r₁) (2 * r₂))) k l =
      if (k.val = r₁ ∨ k.val = 2 ^ n - r₁) ∧ (l.val = r₂ ∨ l.val = 2 ^ m - r₂) then
        1 / 4 else 0 := by
  rw [bornOutcomeProb_def,
    qft2D_discreteNormalizedGridState_evenSineMode1 hLx hLy hr₁1 hr₁2 hr₂1 hr₂2 k l]
  have hr1_ne : r₁ ≠ 2 ^ n - r₁ := by omega
  have hr2_ne : r₂ ≠ 2 ^ m - r₂ := by omega
  by_cases hk : k.val = r₁ ∨ k.val = 2 ^ n - r₁
  · by_cases hl : l.val = r₂ ∨ l.val = 2 ^ m - r₂
    · simp only [hk, hl, and_self, ↓reduceIte]
      rcases hk with hkr | hkN <;> rcases hl with hlr | hlM
      · simp [hkr, hlr, hr1_ne, hr2_ne]
        norm_num
      · simp [hkr, hlM, hr1_ne]
        norm_num
      · simp [hkN, hlr, hr2_ne]
        norm_num
      · simp [hkN, hlM]
        norm_num
    · rcases not_or.mp hl with ⟨hl1, hl2⟩
      simp [hl1, hl2]
  · rcases not_or.mp hk with ⟨hk1, hk2⟩
    simp [hk1, hk2]

/-- Exact 4-spike Born-rule measurement distribution for the shifted harmonic source
`sineMode1 Lx Ly (shiftedHarmonic m₁) (shiftedHarmonic m₂)` whenever $m_1, m_2 \ge 2$ and
$2(m_1 - 1) < 2^n$, $2(m_2 - 1) < 2^m$. -/
theorem bornOutcomeProb_shiftedHarmonic {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hbn : 2 * (m₁ - 1) < 2 ^ n)
    (hm₂ : 2 ≤ m₂) (hbm : 2 * (m₂ - 1) < 2 ^ m)
    (k : Fin (2 ^ n)) (l : Fin (2 ^ m)) :
    bornOutcomeProb n m
        (discreteNormalizedGridState Lx Ly n m
          (sineMode1 Lx Ly (shiftedHarmonic m₁) (shiftedHarmonic m₂))) k l =
      if (k.val = m₁ - 1 ∨ k.val = 2 ^ n - (m₁ - 1)) ∧
          (l.val = m₂ - 1 ∨ l.val = 2 ^ m - (m₂ - 1)) then 1 / 4 else 0 := by
  rw [shiftedHarmonic_eq_two_mul_pred hm₁, shiftedHarmonic_eq_two_mul_pred hm₂]
  exact bornOutcomeProb_discreteNormalizedGridState_evenSineMode1 hLx hLy
    (by omega) hbn (by omega) hbm k l

/-- Harmonic retrieval at the target index $(m_1 - 1, m_2 - 1)$: evaluating the shifted sine mode
`sineMode1 Lx Ly (shiftedHarmonic m₁) (shiftedHarmonic m₂)` yields exact Born probability $1 / 4$
at QFT index $(m_1 - 1, m_2 - 1)$. -/
theorem bornOutcomeProb_shiftedHarmonic_eq_quarter {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {n m m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hbn : 2 * (m₁ - 1) < 2 ^ n)
    (hm₂ : 2 ≤ m₂) (hbm : 2 * (m₂ - 1) < 2 ^ m) :
    bornOutcomeProb n m
        (discreteNormalizedGridState Lx Ly n m
          (sineMode1 Lx Ly (shiftedHarmonic m₁) (shiftedHarmonic m₂)))
        ⟨m₁ - 1, by omega⟩ ⟨m₂ - 1, by omega⟩ = 1 / 4 := by
  rw [bornOutcomeProb_shiftedHarmonic hLx hLy hm₁ hbn hm₂ hbm]
  simp

/-! ### 4. End-to-End Hybrid Quantum-Classical Poisson Solver and Ground-Truth Recovery -/

/-- Zero-padding extension of a finite $2^n \times 2^m$ complex matrix to $\mathbb{N} \times
\mathbb{N} \to \mathbb{C}$. -/
noncomputable def zeroPadGridMatrix (n m : ℕ) (A : Fin (2 ^ n) → Fin (2 ^ m) → ℂ)
    (i j : ℕ) : ℂ :=
  if hi : i < 2 ^ n then if hj : j < 2 ^ m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

/-- Definitional expansion of `zeroPadGridMatrix`. -/
theorem zeroPadGridMatrix_def (n m : ℕ) (A : Fin (2 ^ n) → Fin (2 ^ m) → ℂ) (i j : ℕ) :
    zeroPadGridMatrix n m A i j =
      if hi : i < 2 ^ n then if hj : j < 2 ^ m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by rfl

/-- Evaluation of `zeroPadGridMatrix` on an in-range index pair $(i, j)$. -/
@[simp, grind =]
theorem zeroPadGridMatrix_of_lt (n m : ℕ) (A : Fin (2 ^ n) → Fin (2 ^ m) → ℂ)
    {i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ m) :
    zeroPadGridMatrix n m A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [zeroPadGridMatrix_def, dite_eq_left hi, dite_eq_left hj]

/-- Vanishing of `zeroPadGridMatrix` when the row index is out of range. -/
@[simp, grind =]
theorem zeroPadGridMatrix_of_le_left (n m : ℕ) (A : Fin (2 ^ n) → Fin (2 ^ m) → ℂ)
    {i : ℕ} (hi : 2 ^ n ≤ i) (j : ℕ) :
    zeroPadGridMatrix n m A i j = 0 := by
  rw [zeroPadGridMatrix_def, dite_eq_right (Nat.not_lt_of_ge hi)]

/-- Vanishing of `zeroPadGridMatrix` when the column index is out of range. -/
@[simp, grind =]
theorem zeroPadGridMatrix_of_le_right (n m : ℕ) (A : Fin (2 ^ n) → Fin (2 ^ m) → ℂ)
    (i : ℕ) {j : ℕ} (hj : 2 ^ m ≤ j) :
    zeroPadGridMatrix n m A i j = 0 := by
  rw [zeroPadGridMatrix_def]
  split_ifs with hi hjm
  · exact absurd hjm (Nat.not_lt_of_ge hj)
  · rfl
  · rfl

/-- End-to-end hybrid quantum-classical Poisson solver: forms the normalized count matrix
`normalizedCountMatrix n m C` from QFT measurement counts `C`, zero-pads it, applies the classical
post-processing / phase-correction operator `post`, and reconstructs the continuous truncated
Dirichlet sine series on $[0, L_x] \times [0, L_y]$. -/
noncomputable def quantumSpectralPoissonSolver (Lx Ly : ℝ) (n m τx τy : ℕ)
    (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  spectralReconstruction Lx Ly τx τy (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)))

/-- Definitional expansion of `quantumSpectralPoissonSolver`. -/
theorem quantumSpectralPoissonSolver_def (Lx Ly : ℝ) (n m τx τy : ℕ)
    (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) :
    quantumSpectralPoissonSolver Lx Ly n m τx τy post C =
      spectralReconstruction Lx Ly τx τy
        (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C))) := by rfl

/-- Global $C^\infty$ smoothness of `quantumSpectralPoissonSolver`. -/
theorem contDiff_quantumSpectralPoissonSolver {k : WithTop ℕ∞} (Lx Ly : ℝ) (n m τx τy : ℕ)
    (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) :
    ContDiff ℝ k (quantumSpectralPoissonSolver Lx Ly n m τx τy post C) := by
  rw [quantumSpectralPoissonSolver_def]
  exact contDiff_spectralReconstruction Lx Ly τx τy _

/-- Exact homogeneous Dirichlet boundary condition on `frontier (rectDomain Lx Ly)` for
`quantumSpectralPoissonSolver`. -/
theorem quantumSpectralPoissonSolver_eq_zero_of_mem_frontier {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (n m τx τy : ℕ) (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ)
    (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ frontier (rectDomain Lx Ly)) :
    quantumSpectralPoissonSolver Lx Ly n m τx τy post C p = 0 := by
  rw [quantumSpectralPoissonSolver_def]
  exact spectralReconstruction_eq_zero_of_mem_frontier hLx hLy τx τy _ hp

/-- `quantumSpectralPoissonSolver` is an exact strong $C^2(\Omega)$ solution of $-\Delta u = f$
with homogeneous Dirichlet boundary conditions for the post-processed truncated spectral source. -/
theorem isNegDirichletPoissonSolution_quantumSpectralPoissonSolver {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (n m τx τy : ℕ) (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ)
    (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) :
    IsNegDirichletPoissonSolution Lx Ly
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j).re *
          sineMode Lx Ly i j p)
      (quantumSpectralPoissonSolver Lx Ly n m τx τy post C) := by
  rw [quantumSpectralPoissonSolver_def]
  exact isNegDirichletPoissonSolution_spectralReconstruction hLx hLy τx τy _

/-- Negated `quantumSpectralPoissonSolver` is an exact strong $C^2(\Omega)$ solution of
$\Delta(-u) = f$ with homogeneous Dirichlet boundary conditions for the post-processed truncated
spectral source. -/
theorem isDirichletPoissonSolution_neg_quantumSpectralPoissonSolver {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (n m τx τy : ℕ) (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ)
    (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ) :
    IsDirichletPoissonSolution Lx Ly
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j).re *
          sineMode Lx Ly i j p)
      (-quantumSpectralPoissonSolver Lx Ly n m τx τy post C) := by
  rw [quantumSpectralPoissonSolver_def]
  exact isDirichletPoissonSolution_neg_spectralReconstruction hLx hLy τx τy _

/-- Ground-truth truncated PDE recovery: whenever the classical post-processing operator recovers
the continuous Fourier sine coefficients `fourierSineCoeff Lx Ly f i j` for all $i < \tau_x$ and
$j < \tau_y$, `quantumSpectralPoissonSolver` solves $-\Delta u = S_{\tau_x, \tau_y} f$ (and its
negation solves $\Delta(-u) = S_{\tau_x, \tau_y} f$). -/
theorem isNegDirichletPoissonSolution_quantumSpectralPoissonSolver_of_exact_post
    {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (n m τx τy : ℕ)
    (post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ) (C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hpost : ∀ i < τx, ∀ j < τy,
      (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j).re =
        fourierSineCoeff Lx Ly f i j) :
    IsNegDirichletPoissonSolution Lx Ly (partialSineSum Lx Ly τx τy f)
        (quantumSpectralPoissonSolver Lx Ly n m τx τy post C) ∧
      IsDirichletPoissonSolution Lx Ly (partialSineSum Lx Ly τx τy f)
        (-quantumSpectralPoissonSolver Lx Ly n m τx τy post C) := by
  have hsrc :
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j).re *
          sineMode Lx Ly i j p) =
        partialSineSum Lx Ly τx τy f := by
    ext p
    rw [partialSineSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hpost i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
  have hneg := isNegDirichletPoissonSolution_quantumSpectralPoissonSolver
    hLx hLy n m τx τy post C
  rw [hsrc] at hneg
  exact ⟨hneg, isDirichletPoissonSolution_neg_iff.mpr hneg⟩

private lemma sum_four_spike_counts {n m r₁ r₂ K : ℕ}
    (hr₁1 : 1 ≤ r₁) (hr₁2 : 2 * r₁ < 2 ^ n)
    (hr₂1 : 1 ≤ r₂) (hr₂2 : 2 * r₂ < 2 ^ m) :
    ∑ p : Fin (2 ^ n) × Fin (2 ^ m),
      (if (p.1.val = r₁ ∨ p.1.val = 2 ^ n - r₁) ∧ (p.2.val = r₂ ∨ p.2.val = 2 ^ m - r₂)
        then K else 0) = 4 * K := by
  let k₁ : Fin (2 ^ n) := ⟨r₁, by omega⟩
  let k₂ : Fin (2 ^ n) := ⟨2 ^ n - r₁, by omega⟩
  let l₁ : Fin (2 ^ m) := ⟨r₂, by omega⟩
  let l₂ : Fin (2 ^ m) := ⟨2 ^ m - r₂, by omega⟩
  have hk_ne : k₁ ≠ k₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [k₁, k₂] at hv
    omega
  have hl_ne : l₁ ≠ l₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [l₁, l₂] at hv
    omega
  let S : ℕ := ∑ l : Fin (2 ^ m), if l.val = r₂ ∨ l.val = 2 ^ m - r₂ then K else 0
  have hS : S = 2 * K := by
    have hsplit : ∀ l : Fin (2 ^ m),
        (if l.val = r₂ ∨ l.val = 2 ^ m - r₂ then K else 0) =
          (if l = l₁ then K else 0) + (if l = l₂ then K else 0) := fun l ↦ by
      by_cases h1 : l = l₁
      · subst h1
        have h12 : l₁ ≠ l₂ := hl_ne
        have hval : l₁.val = r₂ := rfl
        simp [h12, hval]
      · by_cases h2 : l = l₂
        · subst h2
          have hval : l₂.val = 2 ^ m - r₂ := rfl
          simp [h1, hval]
        · have hnv1 : l.val ≠ r₂ := fun h ↦ h1 (Fin.ext h)
          have hnv2 : l.val ≠ 2 ^ m - r₂ := fun h ↦ h2 (Fin.ext h)
          simp [h1, h2, hnv1, hnv2]
    dsimp only [S]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [Fintype.sum_prod_type]
  have hrow : ∀ k : Fin (2 ^ n),
      (∑ l : Fin (2 ^ m),
        if (k.val = r₁ ∨ k.val = 2 ^ n - r₁) ∧ (l.val = r₂ ∨ l.val = 2 ^ m - r₂) then K else 0) =
        (if k = k₁ then S else 0) + (if k = k₂ then S else 0) := by
    intro k
    by_cases h1 : k = k₁
    · subst h1
      have h12 : k₁ ≠ k₂ := hk_ne
      have hval : k₁.val = r₁ := rfl
      simp [h12, hval, S]
    · by_cases h2 : k = k₂
      · subst h2
        have hval : k₂.val = 2 ^ n - r₁ := rfl
        simp [h1, hval, S]
      · have hnv1 : k.val ≠ r₁ := fun h ↦ h1 (Fin.ext h)
        have hnv2 : k.val ≠ 2 ^ n - r₁ := fun h ↦ h2 (Fin.ext h)
        simp [h1, h2, hnv1, hnv2]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hS]
  ring

/-- Exact ground-truth recovery for any non-aliased even-harmonic sine source
$f = \mathrm{sineMode1}\,L_x\,L_y\,(2 r_1)\,(2 r_2)$: from the exact 4-spike measurement counts
`C` with $K \ge 1$ counts at each conjugate-mirror peak, `normalizedCountMatrix` equals $1 / 2$ at
$(r_1, r_2)$, and `quantumSpectralPoissonSolver` recovers the exact closed-form Dirichlet Poisson
solution solving $-\Delta u = f$ and $\Delta(-u) = f$. -/
theorem quantumSpectralPoissonSolver_evenSineMode1_recovery {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {n m r₁ r₂ τx τy K : ℕ}
    (hr₁1 : 1 ≤ r₁) (hr₁2 : 2 * r₁ < 2 ^ n)
    (hr₂1 : 1 ≤ r₂) (hr₂2 : 2 * r₂ < 2 ^ m)
    (hτx : 2 * r₁ - 1 < τx) (hτy : 2 * r₂ - 1 < τy) (hK : 1 ≤ K) :
    let C : Fin (2 ^ n) × Fin (2 ^ m) → ℕ :=
      fun p ↦ if (p.1.val = r₁ ∨ p.1.val = 2 ^ n - r₁) ∧
        (p.2.val = r₂ ∨ p.2.val = 2 ^ m - r₂) then K else 0
    let post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ :=
      fun A i j ↦ if i = 2 * r₁ - 1 ∧ j = 2 * r₂ - 1 then 2 * A r₁ r₂ else 0
    let u := quantumSpectralPoissonSolver Lx Ly n m τx τy post C
    let f := sineMode1 Lx Ly (2 * r₁) (2 * r₂)
    (∑ p : Fin (2 ^ n) × Fin (2 ^ m), C p = 4 * K) ∧
      normalizedCountMatrix n m C ⟨r₁, by omega⟩ ⟨r₂, by omega⟩ = (1 / 2 : ℂ) ∧
      (∀ p, u p = (1 / eigenvalue2D Lx Ly (2 * r₁ - 1) (2 * r₂ - 1)) * f p) ∧
      IsNegDirichletPoissonSolution Lx Ly f u ∧
      IsDirichletPoissonSolution Lx Ly f (-u) := by
  intro C post u f
  have hsumC : ∑ p : Fin (2 ^ n) × Fin (2 ^ m), C p = 4 * K :=
    sum_four_spike_counts hr₁1 hr₁2 hr₂1 hr₂2
  have hnormC : normalizedCountMatrix n m C ⟨r₁, by omega⟩ ⟨r₂, by omega⟩ = (1 / 2 : ℂ) := by
    rw [normalizedCountMatrix_def]
    have hsumR : (∑ p : Fin (2 ^ n) × Fin (2 ^ m), (C p : ℝ)) = 4 * (K : ℝ) := by
      exact_mod_cast hsumC
    have hC_peak : C (⟨r₁, by omega⟩, ⟨r₂, by omega⟩) = K := by simp [C]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have hreal : Real.sqrt (K : ℝ) / Real.sqrt (4 * (K : ℝ)) = 1 / 2 := by
      rw [Real.sqrt_mul (by positivity), hsqrt4]
      field_simp [hsqrtK_pos.ne']
    rw [hC_peak, hsumR, hreal]
    norm_num
  have hpost_peak :
      post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) (2 * r₁ - 1) (2 * r₂ - 1) = 1 := by
    dsimp [post]
    simp only [and_self, ↓reduceIte]
    rw [zeroPadGridMatrix_of_lt n m (normalizedCountMatrix n m C) (by omega) (by omega), hnormC]
    norm_num
  have hmode_eq : sineMode Lx Ly (2 * r₁ - 1) (2 * r₂ - 1) = f := by
    rw [sineMode_eq_sineMode1, show 2 * r₁ - 1 + 1 = 2 * r₁ by omega,
      show 2 * r₂ - 1 + 1 = 2 * r₂ by omega]
  have hu_eq : ∀ p, u p = (1 / eigenvalue2D Lx Ly (2 * r₁ - 1) (2 * r₂ - 1)) * f p := by
    intro p
    dsimp [u]
    rw [quantumSpectralPoissonSolver_def, spectralReconstruction_def]
    rw [Finset.sum_eq_single (2 * r₁ - 1), Finset.sum_eq_single (2 * r₂ - 1)]
    · rw [hpost_peak, Complex.one_re, hmode_eq, one_div]
    · intro j _ hj
      have h0 : post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) (2 * r₁ - 1) j = 0 := by
        simp [post, hj]
      simp [h0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hτy) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j = 0 := by
        simp [post, hi]
      simp [h0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hτx) hmem
  have hf_sum :
      (fun p ↦ ∑ i ∈ Finset.range τx, ∑ j ∈ Finset.range τy,
        (post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j).re *
          sineMode Lx Ly i j p) = f := by
    ext p
    rw [Finset.sum_eq_single (2 * r₁ - 1), Finset.sum_eq_single (2 * r₂ - 1)]
    · rw [hpost_peak, Complex.one_re, one_mul, hmode_eq]
    · intro j _ hj
      have h0 : post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) (2 * r₁ - 1) j = 0 := by
        simp [post, hj]
      simp [h0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hτy) hmem
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : post (zeroPadGridMatrix n m (normalizedCountMatrix n m C)) i j = 0 := by
        simp [post, hi]
      simp [h0]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hτx) hmem
  have hneg_sol := isNegDirichletPoissonSolution_quantumSpectralPoissonSolver
    hLx hLy n m τx τy post C
  rw [hf_sum] at hneg_sol
  exact ⟨hsumC, hnormC, hu_eq, hneg_sol, isDirichletPoissonSolution_neg_iff.mpr hneg_sol⟩

/-- Joint intended-domain non-vacuity theorem instantiating the entire hybrid pipeline on
$\Omega = [0, 1]^2$ in the $10$-qubit regime ($n = m = 5$, $32 \times 32$ grid) with the
non-degenerate shifted harmonic source $(m_1, m_2) = (2, 2)$ ($\mathrm{shiftedHarmonic}\,2 = 2$,
$f(x, y) = \sin(2\pi x)\sin(2\pi y)$), $1024$ exact Born measurement shots, and truncation cutoffs
$(\tau_x, \tau_y) = (9, 9)$, simultaneously verifying:
1. Discrete state normalization (`IsNormalizedState ψ`).
2. QFT unitarity (`IsNormalizedState (qft2D 5 5 ψ)`, `‖qft2D 5 5 ψ‖ = 1`) and Born `PMF` with
   `bornOutcomeProb = 1 / 4` at `(1, 1)` matching `empiricalShotProb` for `1024` shots.
3. Exact homogeneous Dirichlet boundary vanishing and strong PDE satisfaction
   (`IsNegDirichletPoissonSolution 1 1 f u` and `IsDirichletPoissonSolution 1 1 f (-u)`), with
   non-trivial evaluation at $(1/4, 1/4) \in \mathrm{int}([0,1]^2)$.
4. Strict quantum-versus-classical gate/operation-count separation
   `qft2DGateCount 5 5 < fft2DRowColCost 5 5 < directDFT2DFullCost 5 5`. -/
theorem intended_domain_hybrid_pipeline_witness :
    let f := sineMode1 1 1 (shiftedHarmonic 2) (shiftedHarmonic 2)
    let ψ := discreteNormalizedGridState 1 1 5 5 f
    let C : Fin (2 ^ 5) × Fin (2 ^ 5) → ℕ :=
      fun p ↦ if (p.1.val = 1 ∨ p.1.val = 31) ∧ (p.2.val = 1 ∨ p.2.val = 31) then 256 else 0
    let post : (ℕ → ℕ → ℂ) → ℕ → ℕ → ℂ :=
      fun A i j ↦ if i = 1 ∧ j = 1 then 2 * A 1 1 else 0
    let u := quantumSpectralPoissonSolver 1 1 5 5 9 9 post C
    shiftedHarmonic 2 = 2 ∧
      f = sineMode 1 1 1 1 ∧
      QuantumInformation.IsNormalizedState ψ ∧
      QuantumInformation.IsNormalizedState (qft2D 5 5 ψ) ∧
      ‖qft2D 5 5 ψ‖ = 1 ∧
      bornOutcomeProb 5 5 ψ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 4 ∧
      (∀ hψ : QuantumInformation.IsNormalizedState ψ,
        bornOutcomePMF 5 5 hψ (⟨1, by decide⟩, ⟨1, by decide⟩) = ENNReal.ofReal (1 / 4)) ∧
      (∑ p : Fin (2 ^ 5) × Fin (2 ^ 5), C p = 1024) ∧
      (∀ k l, empiricalShotProb 5 5 C 1024 k l = bornOutcomeProb 5 5 ψ k l) ∧
      (∀ p ∈ frontier (rectDomain 1 1), u p = 0) ∧
      IsNegDirichletPoissonSolution 1 1 f u ∧
      IsDirichletPoissonSolution 1 1 f (-u) ∧
      point2D (1 / 4) (1 / 4) ∈ interior (rectDomain 1 1) ∧
      f (point2D (1 / 4) (1 / 4)) = 1 ∧
      -(Δ u) (point2D (1 / 4) (1 / 4)) = 1 ∧
      u (point2D (1 / 4) (1 / 4)) = 1 / (8 * Real.pi ^ 2) ∧
      qft2DGateCount 5 5 < fft2DRowColCost 5 5 ∧
      fft2DRowColCost 5 5 < directDFT2DFullCost 5 5 := by
  intro f ψ C post u
  have hsh2 : shiftedHarmonic 2 = 2 := shiftedHarmonic_two
  have hf_eq : f = sineMode 1 1 1 1 := by
    dsimp [f]
    rw [hsh2, sineMode_eq_sineMode1]
  have hf_even : f = sineMode1 1 1 (2 * 1) (2 * 1) := by
    dsimp [f]
    rw [hsh2]
  have hnorm_ψ : QuantumInformation.IsNormalizedState ψ := by
    dsimp [ψ]
    rw [hf_even]
    exact isNormalizedState_discreteNormalizedGridState_sineMode1
      zero_lt_one zero_lt_one (by decide) (by decide) (by decide) (by decide)
  have hnorm_qft : QuantumInformation.IsNormalizedState (qft2D 5 5 ψ) :=
    (isNormalizedState_qft2D_iff 5 5 ψ).mpr hnorm_ψ
  have hnorm_val : ‖qft2D 5 5 ψ‖ = 1 :=
    (QuantumInformation.isNormalizedState_iff _).mp hnorm_qft
  have hborn11 : bornOutcomeProb 5 5 ψ ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 / 4 :=
    bornOutcomeProb_shiftedHarmonic_eq_quarter zero_lt_one zero_lt_one
      (by decide) (by decide) (by decide) (by decide)
  have hpmf11 : ∀ hψ : QuantumInformation.IsNormalizedState ψ,
      bornOutcomePMF 5 5 hψ (⟨1, by decide⟩, ⟨1, by decide⟩) = ENNReal.ofReal (1 / 4) := by
    intro hψ
    rw [bornOutcomePMF_apply, hborn11]
  have hrec := quantumSpectralPoissonSolver_evenSineMode1_recovery
    (Lx := 1) (Ly := 1) (n := 5) (m := 5) (r₁ := 1) (r₂ := 1) (τx := 9) (τy := 9) (K := 256)
    zero_lt_one zero_lt_one (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hC_eq :
      (fun p : Fin (2 ^ 5) × Fin (2 ^ 5) ↦
        if (p.1.val = 1 ∨ p.1.val = 2 ^ 5 - 1) ∧ (p.2.val = 1 ∨ p.2.val = 2 ^ 5 - 1)
          then 256 else 0) = C := rfl
  have hsumC : ∑ p : Fin (2 ^ 5) × Fin (2 ^ 5), C p = 1024 := by
    have h := hrec.1
    rw [hC_eq] at h
    omega
  have hemp_eq : ∀ k l, empiricalShotProb 5 5 C 1024 k l = bornOutcomeProb 5 5 ψ k l := by
    intro k l
    dsimp [ψ]
    rw [hf_even, bornOutcomeProb_discreteNormalizedGridState_evenSineMode1
      zero_lt_one zero_lt_one (by decide) (by decide) (by decide) (by decide) k l,
      empiricalShotProb_def]
    dsimp [C]
    norm_num [show (2 ^ 5 - 1 : ℕ) = 31 by decide]
    split_ifs <;> norm_num
  have hneg_sol : IsNegDirichletPoissonSolution 1 1 f u := by
    have h := hrec.2.2.2.1
    change IsNegDirichletPoissonSolution 1 1 (sineMode1 1 1 (2 * 1) (2 * 1)) u at h
    rwa [← hf_even] at h
  have hneg_parts := (isNegDirichletPoissonSolution_def 1 1 f u).mp hneg_sol
  have hpos_sol : IsDirichletPoissonSolution 1 1 f (-u) :=
    isDirichletPoissonSolution_neg_iff.mpr hneg_sol
  have hint : point2D (1 / 4) (1 / 4) ∈ interior (rectDomain 1 1) := by
    rw [interior_rectDomain]
    simp only [Set.mem_ofPred_eq, point2D_zero, point2D_one, Set.mem_Ioo]
    norm_num
  have hf_mid : f (point2D (1 / 4) (1 / 4)) = 1 := by
    rw [hf_eq, sineMode_def]
    simp only [point2D_zero, point2D_one, Nat.cast_one]
    rw [show Real.pi * (1 + 1) * (1 / 4) / 1 = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
  have hlap_mid : -(Δ u) (point2D (1 / 4) (1 / 4)) = 1 := by
    rw [hneg_parts.2.1 _ hint, hf_mid]
  have hu_mid : u (point2D (1 / 4) (1 / 4)) = 1 / (8 * Real.pi ^ 2) := by
    have hu_eq := hrec.2.2.1 (point2D (1 / 4) (1 / 4))
    change u (point2D (1 / 4) (1 / 4)) =
      (1 / eigenvalue2D 1 1 (2 * 1 - 1) (2 * 1 - 1)) *
        sineMode1 1 1 (2 * 1) (2 * 1) (point2D (1 / 4) (1 / 4)) at hu_eq
    rw [← hf_even] at hu_eq
    rw [hu_eq, hf_mid, mul_one, eigenvalue2D_def, eigenvalueX_def, eigenvalueY_def]
    norm_num
    ring
  have hgate1 : qft2DGateCount 5 5 < fft2DRowColCost 5 5 := by
    rw [qft2DGateCount_eq, fft2DRowColCost_def]
    norm_num
  have hgate2 : fft2DRowColCost 5 5 < directDFT2DFullCost 5 5 := by
    rw [fft2DRowColCost_def, directDFT2DFullCost_def]
    norm_num
  exact ⟨hsh2, hf_eq, hnorm_ψ, hnorm_qft, hnorm_val, hborn11, hpmf11, hsumC, hemp_eq,
    hneg_parts.2.2, hneg_sol, hpos_sol, hint, hf_mid, hlap_mid, hu_mid, hgate1, hgate2⟩

end Papers.arxiv_2506_07743
