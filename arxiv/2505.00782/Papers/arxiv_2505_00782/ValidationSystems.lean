module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max M. Chumley, Firas A. Khasawneh,
   "Dynamical System Parameter Path Optimization using Persistent Homology", arXiv:2505.00782,
   https://arxiv.org/abs/2505.00782v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2505_00782.AdjointSensitivity
public import Papers.arxiv_2505_00782.PersistenceOptimization

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Validation Dynamical Systems: Rössler, Magnetic Pendulum, and Lorenz

This module formalizes the three benchmark nonlinear dynamical systems, steady-state trajectory
window sampling, and Z-score state-space normalization of Section 4 and Section 5
(`Sections/conclusion.tex`) of Max M. Chumley
and Firas A. Khasawneh, *Dynamical System Parameter Path Optimization using Persistent Homology*
(`arXiv:2505.00782v1`), under standard Lean axioms.

## Main declarations

- **Steady-state trajectory window sampling & Z-score normalization**: `steadySampleGrid`,
  `steadySampleCloud`, `strictMono_steadySampleGrid`, `steadySampleGrid_mem_Icc`, concrete
  sampling grids `rosslerSampleGrid`, `magPendulumSampleGrid`, `lorenzValSampleGrid`,
  `cloudCoordMean`, `cloudCoordStd`, `zScoreNormalizeCloud`,
  `coordMean_zScoreNormalizeCloud_eq_zero`, `zScoreDistortionCloud`, and
  `zScoreNormalizeCloud_alters_dist_witness`.
- **Rössler system**: `rosslerField`, `rosslerDefaultC`, `rosslerInitState`,
  `rosslerChaosInitParams`, `rosslerPeriodicInitParams`, `rosslerConvergedFP`,
  `contDiff_rosslerField`, `rosslerField_eq_zero_iff`, `exists_rossler_equilibrium_iff`,
  `exists_rossler_equilibrium_convergedFP`, `rosslerDivergence`, `rosslerDivergence_neg_of_lt`,
  `rosslerStateJacobian`, `trace_rosslerStateJacobian`, `rosslerParamJacobian`,
  `hasFDerivAt_rosslerField_state`, and `hasFDerivAt_rosslerField_params`.
- **Base-excited magnetic pendulum**: `MagneticPendulumParams`,
  `MagneticPendulumParams.IsPhysical`, `measuredMagneticPendulumParams`,
  `measuredMagneticPendulumParams_isPhysical`, `magPendulumInitParams`, `magPendulumConvergedFP`,
  `magEffectiveInertia`, `magBaseAccel`, `magRadius`, `minDist_le_magRadius`, `magRadius_pos`,
  `magRadius_zero`, `abs_magArcsinArg_lt_one`, `magAngle`, `cos_magAngle`, `sin_magAngle`,
  `magDipoleA`, `magDipoleB`, `magRadialForce`, `magTangentialForce`, `magTorque`,
  `magViscousTorque`, `magPendulumField`, `contDiff_magRadius`, `contDiff_magAngle`,
  `contDiff_magTorque`, `contDiff_magPendulumField`, `magTorque_zero`, and
  `magPendulumField_zero_of_unforced`.
- **Lorenz system**: `lorenzField`, `lorenzDefaultBeta`, `lorenzInitState`, `lorenzInitParams`,
  `lorenzConvergedPeriodic`, `contDiff_lorenzField`, `lorenzRotInvolution`, `lorenzField_rotSymm`,
  `lorenzDivergence`, `lorenzDivergence_neg`, `lorenzStateJacobian`, `trace_lorenzStateJacobian`,
  `lorenzParamJacobian`, `hasFDerivAt_lorenzField_state`, `hasFDerivAt_lorenzField_params`,
  `lorenzField_zero`, `lorenzField_eq_zero_iff_nonneg`, `lorenz_butterfly_equilibria`,
  `lorenzLyapunov`, `hasDerivAt_lorenzLyapunov`, and `exists_compact_absorbing_lorenzLyapunov`.

## Source correspondence

- `Sections/validation.tex`, lines 56, 186, 209; `Sections/conclusion.tex`, line 3:
  `steadySampleGrid`, `steadySampleCloud`, `rosslerSampleGrid`, `magPendulumSampleGrid`,
  `lorenzValSampleGrid`, `zScoreNormalizeCloud`, `coordMean_zScoreNormalizeCloud_eq_zero`,
  `zScoreNormalizeCloud_alters_dist_witness`.
- `Sections/validation.tex`, §4.1 (Eq. (9), lines 46–160): `rosslerField`, `rosslerDefaultC`,
  `rosslerInitState`, `rosslerChaosInitParams`, `rosslerPeriodicInitParams`, `rosslerConvergedFP`,
  `contDiff_rosslerField`, `rosslerField_eq_zero_iff`, `exists_rossler_equilibrium_convergedFP`,
  `rosslerDivergence`, `rosslerStateJacobian`, `rosslerParamJacobian`,
  `hasFDerivAt_rosslerField_state`, `hasFDerivAt_rosslerField_params`.
- `Sections/validation.tex`, §4.2 (Eqs. (10)–(15), lines 162–206): `MagneticPendulumParams`,
  `measuredMagneticPendulumParams`, `magPendulumInitParams`, `magPendulumConvergedFP`,
  `magEffectiveInertia`, `magBaseAccel`, `magRadius`, `magAngle`, `magRadialForce`,
  `magTangentialForce`, `magTorque`, `magViscousTorque`, `magPendulumField`,
  `minDist_le_magRadius`, `abs_magArcsinArg_lt_one`, `cos_magAngle`, `sin_magAngle`,
  `contDiff_magPendulumField`, `magPendulumField_zero_of_unforced`.
- `Sections/methods.tex`, line 130; `Sections/validation.tex`, §4.3 (lines 207–261);
  `Sections/conclusion.tex`, line 3: `lorenzField`, `lorenzDefaultBeta`, `lorenzInitState`,
  `lorenzInitParams`, `lorenzConvergedPeriodic`, `contDiff_lorenzField`, `lorenzField_rotSymm`,
  `lorenzDivergence`, `lorenzStateJacobian`, `lorenzParamJacobian`,
  `hasFDerivAt_lorenzField_state`, `hasFDerivAt_lorenzField_params`,
  `lorenzField_eq_zero_iff_nonneg`, `lorenzLyapunov`, `exists_compact_absorbing_lorenzLyapunov`.

## Formalization Notes

None in the validation system equations of Sections 4–5. (In `Sections/validation.tex` line 168,
$\mu_0 = 1.257 \times 10^{-6}$ N/A$^2$ is referred to in prose as "permittivity of free space"
rather than magnetic permeability of free space; the numerical constant in the formula is
$\mu_0 = 1.257 \times 10^{-6}$.)
-/

@[expose] public section

open Real Set
open scoped ContDiff

namespace Papers.arxiv_2505_00782

/-! ### 1. Steady-State Trajectory Window Sampling and Z-Score Normalization -/

section SamplingAndNormalization

/-- Uniform steady-state sample time grid on `[t₀, t_f]` dropping the first `nSkip` transient steps
and retaining `M` samples spaced by `Δt`. -/
def steadySampleGrid (t₀ Δt : ℝ) (nSkip M : ℕ) (k : Fin M) : ℝ :=
  t₀ + ((nSkip + k.1 : ℕ) : ℝ) * Δt

lemma steadySampleGrid_def (t₀ Δt : ℝ) (nSkip M : ℕ) (k : Fin M) :
    steadySampleGrid t₀ Δt nSkip M k = t₀ + ((nSkip + k.1 : ℕ) : ℝ) * Δt := rfl

@[simp, grind =]
lemma steadySampleGrid_apply (t₀ Δt : ℝ) (nSkip M : ℕ) (k : Fin M) :
    steadySampleGrid t₀ Δt nSkip M k = t₀ + ((nSkip + k.1 : ℕ) : ℝ) * Δt := rfl

/-- Steady-state trajectory point cloud sampled along `x : P → ℝ → E` at times
`steadySampleGrid t₀ Δt nSkip M`. -/
def steadySampleCloud {P E : Type*} (x : P → ℝ → E) (t₀ Δt : ℝ) (nSkip M : ℕ) (μ : P) :
    Fin M → E :=
  trajectorySampleMap x (steadySampleGrid t₀ Δt nSkip M) μ

@[simp, grind =]
lemma steadySampleCloud_apply {P E : Type*} (x : P → ℝ → E) (t₀ Δt : ℝ) (nSkip M : ℕ) (μ : P)
    (k : Fin M) :
    steadySampleCloud x t₀ Δt nSkip M μ k = x μ (steadySampleGrid t₀ Δt nSkip M k) := rfl

/-- When `0 < Δt`, `steadySampleGrid t₀ Δt nSkip M` is strictly monotone in the sample index. -/
theorem strictMono_steadySampleGrid (t₀ : ℝ) {Δt : ℝ} (hΔ : 0 < Δt) (nSkip M : ℕ) :
    StrictMono (steadySampleGrid t₀ Δt nSkip M) := by
  intro i j hij
  simp only [steadySampleGrid_apply, add_lt_add_iff_left]
  refine mul_lt_mul_of_pos_right ?_ hΔ
  exact_mod_cast Nat.add_lt_add_left hij nSkip

/-- All sample times lie in `[t₀, t_f]` whenever `0 ≤ Δt`, `0 < M`, and
`(nSkip + M - 1) * Δt ≤ t_f - t₀`. -/
theorem steadySampleGrid_mem_Icc {t₀ t_f Δt : ℝ} (hΔ : 0 ≤ Δt) (nSkip : ℕ) {M : ℕ} (_hM : 0 < M)
    (htf : ((nSkip + M - 1 : ℕ) : ℝ) * Δt ≤ t_f - t₀) (k : Fin M) :
    steadySampleGrid t₀ Δt nSkip M k ∈ Icc t₀ t_f := by
  have hk_le : nSkip + k.1 ≤ nSkip + M - 1 := by omega
  have hcast : ((nSkip + k.1 : ℕ) : ℝ) ≤ ((nSkip + M - 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
  refine ⟨?_, ?_⟩
  · simp only [steadySampleGrid_apply, le_add_iff_nonneg_right]
    exact mul_nonneg (Nat.cast_nonneg _) hΔ
  · simp only [steadySampleGrid_apply]
    have hmul : ((nSkip + k.1 : ℕ) : ℝ) * Δt ≤ ((nSkip + M - 1 : ℕ) : ℝ) * Δt :=
      mul_le_mul_of_nonneg_right hcast hΔ
    linarith

/-- Rössler steady-state sampling grid (`t₀ = 0, Δt = 0.04, nSkip = 4501, M = 500, t_f = 200`). -/
noncomputable def rosslerSampleGrid : Fin 500 → ℝ :=
  steadySampleGrid 0 (1 / 25) 4501 500

/-- Magnetic pendulum steady-state sampling grid (`t₀ = 0, Δt = 0.03, nSkip = 2834, M = 500,
t_f = 100`). -/
noncomputable def magPendulumSampleGrid : Fin 500 → ℝ :=
  steadySampleGrid 0 (3 / 100) 2834 500

/-- Lorenz steady-state sampling grid (`t₀ = 0, Δt = 0.01, nSkip = 501, M = 500, t_f = 10`). -/
noncomputable def lorenzValSampleGrid : Fin 500 → ℝ :=
  steadySampleGrid 0 (1 / 100) 501 500

/-- All Rössler steady-state sample times lie in `[0, 200]`. -/
theorem rosslerSampleGrid_mem_Icc (k : Fin 500) :
    rosslerSampleGrid k ∈ Icc (0 : ℝ) 200 :=
  steadySampleGrid_mem_Icc (by norm_num) 4501 (by decide) (by norm_num) k

/-- All magnetic pendulum steady-state sample times lie in `[0, 100]`. -/
theorem magPendulumSampleGrid_mem_Icc (k : Fin 500) :
    magPendulumSampleGrid k ∈ Icc (0 : ℝ) 100 :=
  steadySampleGrid_mem_Icc (by norm_num) 2834 (by decide) (by norm_num) k

/-- All Lorenz steady-state sample times lie in `[0, 10]`. -/
theorem lorenzValSampleGrid_mem_Icc (k : Fin 500) :
    lorenzValSampleGrid k ∈ Icc (0 : ℝ) 10 :=
  steadySampleGrid_mem_Icc (by norm_num) 501 (by decide) (by norm_num) k

/-- Empirical mean of coordinate `j` over a point cloud `X : PointCloud M n`. -/
noncomputable def cloudCoordMean {M n : ℕ} (X : PointCloud M n) (j : Fin n) : ℝ :=
  (∑ k : Fin M, X k j) / (M : ℝ)

/-- Empirical standard deviation of coordinate `j` over a point cloud `X : PointCloud M n`. -/
noncomputable def cloudCoordStd {M n : ℕ} (X : PointCloud M n) (j : Fin n) : ℝ :=
  Real.sqrt ((∑ k : Fin M, (X k j - cloudCoordMean X j) ^ 2) / (M : ℝ))

/-- Coordinatewise Z-score standardization of a point cloud `X : PointCloud M n`. -/
noncomputable def zScoreNormalizeCloud {M n : ℕ} (X : PointCloud M n) : PointCloud M n :=
  fun k ↦ WithLp.toLp 2 (fun j ↦ (X k j - cloudCoordMean X j) / cloudCoordStd X j)

@[simp, grind =]
lemma zScoreNormalizeCloud_apply {M n : ℕ} (X : PointCloud M n) (k : Fin M) (j : Fin n) :
    zScoreNormalizeCloud X k j = (X k j - cloudCoordMean X j) / cloudCoordStd X j := rfl

/-- Every coordinate of `zScoreNormalizeCloud X` has zero empirical mean. -/
theorem coordMean_zScoreNormalizeCloud_eq_zero {M n : ℕ} (hM : 0 < M) (X : PointCloud M n)
    (j : Fin n) :
    cloudCoordMean (zScoreNormalizeCloud X) j = 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_zero : ∑ k : Fin M, (X k j - cloudCoordMean X j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, cloudCoordMean, mul_div_cancel₀ _ hM_ne, sub_self]
  rw [cloudCoordMean]
  simp only [zScoreNormalizeCloud_apply, ← Finset.sum_div, hsum_zero, zero_div]

/-- Planar 2-point cloud `(0, 0), (2, 4)` illustrating metric distortion under Z-scoring. -/
noncomputable def zScoreDistortionCloud : PointCloud 2 2 :=
  ![!₂[(0 : ℝ), 0], !₂[(2 : ℝ), 4]]

/-- Concrete witness: Z-score normalization alters pairwise Euclidean distances (`dist² = 20` vs
`dist² = 8`), explaining why persistence is computed in the unmodified state space. -/
theorem zScoreNormalizeCloud_alters_dist_witness :
    dist (zScoreDistortionCloud 0) (zScoreDistortionCloud 1) ^ 2 = 20 ∧
      dist (zScoreNormalizeCloud zScoreDistortionCloud 0)
        (zScoreNormalizeCloud zScoreDistortionCloud 1) ^ 2 = 8 ∧
      dist (zScoreNormalizeCloud zScoreDistortionCloud 0)
        (zScoreNormalizeCloud zScoreDistortionCloud 1) ≠
        dist (zScoreDistortionCloud 0) (zScoreDistortionCloud 1) := by
  have hmean0 : cloudCoordMean zScoreDistortionCloud 0 = 1 := by
    simp [cloudCoordMean, zScoreDistortionCloud, Fin.sum_univ_two]
  have hmean1 : cloudCoordMean zScoreDistortionCloud 1 = 2 := by
    simp [cloudCoordMean, zScoreDistortionCloud, Fin.sum_univ_two]
    norm_num
  have hstd0 : cloudCoordStd zScoreDistortionCloud 0 = 1 := by
    rw [cloudCoordStd, Fin.sum_univ_two, hmean0]
    simp only [zScoreDistortionCloud, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply,
      Nat.cast_ofNat]
    norm_num
  have hstd1 : cloudCoordStd zScoreDistortionCloud 1 = 2 := by
    rw [cloudCoordStd, Fin.sum_univ_two, hmean1]
    simp only [zScoreDistortionCloud, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, Nat.cast_ofNat]
    have h4 : (((0 : ℝ) - 2) ^ 2 + (4 - 2) ^ 2) / 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hd_orig : dist (zScoreDistortionCloud 0) (zScoreDistortionCloud 1) ^ 2 = 20 := by
    simp [zScoreDistortionCloud, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
    norm_num
  have hd_norm : dist (zScoreNormalizeCloud zScoreDistortionCloud 0)
      (zScoreNormalizeCloud zScoreDistortionCloud 1) ^ 2 = 8 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      zScoreNormalizeCloud_apply, zScoreNormalizeCloud_apply,
      zScoreNormalizeCloud_apply, zScoreNormalizeCloud_apply,
      hmean0, hmean1, hstd0, hstd1]
    simp only [zScoreDistortionCloud, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
    norm_num
  refine ⟨hd_orig, hd_norm, fun heq ↦ ?_⟩
  have hsq := congrArg (· ^ 2) heq
  linarith

end SamplingAndNormalization

/-! ### 2. Rössler System (§4.1, Eq. (9)) -/

section RosslerSystem

/-- Rössler vector field `f(a, b, c, x) = (-x₁ - x₂, x₀ + a x₁, b + x₂ (x₀ - c))` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rosslerField (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-x 1 - x 2, x 0 + a * x 1, b + x 2 * (x 0 - c)]

@[simp, grind =]
lemma rosslerField_apply_zero (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rosslerField a b c x 0 = -x 1 - x 2 := rfl

@[simp, grind =]
lemma rosslerField_apply_one (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rosslerField a b c x 1 = x 0 + a * x 1 := rfl

@[simp, grind =]
lemma rosslerField_apply_two (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rosslerField a b c x 2 = b + x 2 * (x 0 - c) := rfl

/-- Fixed parameter `c = 5.7` used across the Rössler validation experiments. -/
noncomputable def rosslerDefaultC : ℝ := 57 / 10

/-- Initial state `(-0.4, 0.6, 1)` used in the Rössler validation experiments. -/
noncomputable def rosslerInitState : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(2 / 5 : ℝ), 3 / 5, 1]

/-- Chaos-to-periodic starting parameter `(a, b) = (0.2, 0.2)` for the Rössler system. -/
noncomputable def rosslerChaosInitParams : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 5 : ℝ), 1 / 5]

lemma rosslerChaosInitParams_def : rosslerChaosInitParams = !₂[(1 / 5 : ℝ), 1 / 5] := rfl

/-- Periodic-to-fixed-point starting parameter `(a, b) = (0.1, 0.2)` for the Rössler system. -/
noncomputable def rosslerPeriodicInitParams : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 10 : ℝ), 1 / 5]

lemma rosslerPeriodicInitParams_def : rosslerPeriodicInitParams = !₂[(1 / 10 : ℝ), 1 / 5] := rfl

/-- Converged fixed-point parameter `(a, b) = (-0.0664, 0.3136)` for the Rössler system. -/
noncomputable def rosslerConvergedFP : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(664 / 10000 : ℝ), 3136 / 10000]

lemma rosslerConvergedFP_def :
    rosslerConvergedFP = !₂[-(664 / 10000 : ℝ), 3136 / 10000] := rfl

private lemma contDiff_proj_euclidean {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).contDiff

/-- The Rössler vector field is jointly $C^\infty$ in parameters `(a, b, c)` and state `x`. -/
theorem contDiff_rosslerField :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      rosslerField p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      rosslerField p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![-p.2 1 - p.2 2, p.2 0 + p.1.1 * p.2 1, p.1.2.1 + p.2 2 * (p.2 0 - p.1.2.2)] := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have ha : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.1) :=
    contDiff_fst.fst
  have hb : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.2.1) :=
    contDiff_fst.snd.fst
  have hc : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.2.2) :=
    contDiff_fst.snd.snd
  have hx0 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 0) :=
    (contDiff_proj_euclidean 0).comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 1) :=
    (contDiff_proj_euclidean 1).comp contDiff_snd
  have hx2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 2) :=
    (contDiff_proj_euclidean 2).comp contDiff_snd
  fin_cases i
  · exact hx1.neg.sub hx2
  · exact hx0.add (ha.mul hx1)
  · exact hb.add (hx2.mul (hx0.sub hc))

/-- Exact equilibrium characterization for the Rössler system:
`rosslerField a b c x = 0` iff `x₀ = -a x₁`, `x₂ = -x₁`, and `a x₁² + c x₁ + b = 0`. -/
theorem rosslerField_eq_zero_iff (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rosslerField a b c x = 0 ↔
      x 0 = -a * x 1 ∧ x 2 = -x 1 ∧ a * (x 1) ^ 2 + c * x 1 + b = 0 := by
  constructor
  · intro h
    have h0 : -x 1 - x 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 : x 0 + a * x 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have h2 : b + x 2 * (x 0 - c) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    have hx2 : x 2 = -x 1 := by linarith
    have hx0 : x 0 = -a * x 1 := by linarith
    refine ⟨hx0, hx2, ?_⟩
    rw [hx0, hx2] at h2
    linarith
  · rintro ⟨hx0, hx2, hquad⟩
    ext i
    fin_cases i
    · simp [hx2]
    · simp [hx0]
    · simp [hx0, hx2]; linarith

/-- Existence of a real Rössler equilibrium iff the discriminant `c ^ 2 - 4 * a * b ≥ 0` (for
`a ≠ 0`). -/
theorem exists_rossler_equilibrium_iff {a b c : ℝ} (ha : a ≠ 0) :
    (∃ x : EuclideanSpace ℝ (Fin 3), rosslerField a b c x = 0) ↔ 0 ≤ c ^ 2 - 4 * a * b := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨_, _, hq⟩ := (rosslerField_eq_zero_iff a b c x).mp hx
    have hdisc : (2 * a * x 1 + c) ^ 2 = c ^ 2 - 4 * a * b := by
      linear_combination 4 * a * hq
    linarith [sq_nonneg (2 * a * x 1 + c)]
  · intro hdisc
    set s : ℝ := Real.sqrt (c ^ 2 - 4 * a * b)
    set y : ℝ := (-c + s) / (2 * a)
    refine ⟨!₂[-a * y, y, -y], (rosslerField_eq_zero_iff a b c _).mpr ⟨rfl, rfl, ?_⟩⟩
    have hsq : s ^ 2 = c ^ 2 - 4 * a * b := Real.sq_sqrt hdisc
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    have hy : 2 * a * y + c = s := by
      simp only [y]
      field_simp [h2a]
      ring
    have hquad : a * y ^ 2 + c * y + b = ((2 * a * y + c) ^ 2 - (c ^ 2 - 4 * a * b)) / (4 * a) := by
      field_simp [ha]
      ring
    change a * y ^ 2 + c * y + b = 0
    rw [hquad, hy, hsq, sub_self, zero_div]

/-- The converged Rössler fixed-point parameter `(a, b) = (-0.0664, 0.3136)` with `c = 5.7`
admits a genuine equilibrium in $\mathbb{R}^3$. -/
theorem exists_rossler_equilibrium_convergedFP :
    ∃ x : EuclideanSpace ℝ (Fin 3),
      rosslerField (rosslerConvergedFP 0) (rosslerConvergedFP 1) rosslerDefaultC x = 0 := by
  rw [exists_rossler_equilibrium_iff]
  · simp [rosslerConvergedFP, rosslerDefaultC]
    norm_num
  · simp [rosslerConvergedFP]

/-- Phase-space divergence `tr(∂f / ∂x) = a + x₀ - c` of the Rössler vector field. -/
def rosslerDivergence (a c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a + x 0 - c

/-- Rössler phase-space volume contracts (`rosslerDivergence a c x < 0`) whenever `x 0 < c - a`. -/
theorem rosslerDivergence_neg_of_lt {a c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 < c - a) :
    rosslerDivergence a c x < 0 := by
  unfold rosslerDivergence
  linarith

/-- Explicit state Jacobian matrix of the Rössler system at `(a, c, x)`. -/
def rosslerStateJacobian (a c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, -1; 1, a, 0; x 2, 0, x 0 - c]

/-- The trace of `rosslerStateJacobian a c x` equals `rosslerDivergence a c x`. -/
theorem trace_rosslerStateJacobian (a c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (rosslerStateJacobian a c x) = rosslerDivergence a c x := by
  simp [Matrix.trace, Matrix.diag, rosslerStateJacobian, rosslerDivergence, Fin.sum_univ_three]
  ring

/-- Explicit parameter Jacobian matrix `∂f / ∂(a, b)` of the Rössler system at `x`. -/
def rosslerParamJacobian (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, 0; x 1, 0; 0, 1]

/-- Exact Fréchet derivative of the Rössler vector field with respect to state `x`. -/
theorem hasFDerivAt_rosslerField_state (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (rosslerField a b c) (euclideanMatrixCLM (rosslerStateJacobian a c x)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -y 1 - y 2)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) -
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    hp1.neg.sub hp2
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 + a * y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
        a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    hp0.add (hp1.const_mul a)
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ b + y 2 * (y 0 - c))
      ((x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
        (x 0 - c) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x := by
    have hadd := (hasFDerivAt_const (𝕜 := ℝ) b x).add
      (hp2.mul (hp0.sub (hasFDerivAt_const (𝕜 := ℝ) c x)))
    refine hadd.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ rosslerField a b c y i)
      (ContinuousLinearMap.pi
        ![-(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) -
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2,
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
            a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1,
          (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
            (x 0 - c) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hfull := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine hfull.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [euclideanMatrixCLM_apply, rosslerStateJacobian, dotProduct, Fin.sum_univ_three];
    ring

/-- Exact Fréchet derivative of the Rössler vector field with respect to parameters
`μ = (a, b) : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_rosslerField_params (c : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ rosslerField (ν 0) (ν 1) c x)
      (euclideanMatrixCLM (rosslerParamJacobian x)) μ := by
  have hp0 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hd0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -x 1 - x 2) 0 μ :=
    hasFDerivAt_const (𝕜 := ℝ) (-x 1 - x 2) μ
  have hd1 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ x 0 + ν 0 * x 1)
      ((x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) μ := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (x 0) μ).add
      (hp0.mul (hasFDerivAt_const (𝕜 := ℝ) (x 1) μ))
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hd2 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 1 + x 2 * (x 0 - c))
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) μ := by
    have h := hp1.add (hasFDerivAt_const (𝕜 := ℝ) (x 2 * (x 0 - c)) μ)
    refine h.congr_fderiv ?_
    ext v
    simp
  have hpi : HasFDerivAt
      (fun ν : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 3 ↦ rosslerField (ν 0) (ν 1) c x i)
      (ContinuousLinearMap.pi
        ![0, (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0,
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1]) μ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hfull := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp μ hpi
  refine hfull.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [euclideanMatrixCLM_apply, rosslerParamJacobian, dotProduct, Fin.sum_univ_two]

end RosslerSystem

/-! ### 3. Base-Excited Magnetic Pendulum (§4.2, Eqs. (10)–(15)) -/

section MagneticPendulum

/-- Physical parameter record for the base-excited magnetic pendulum. -/
@[ext]
structure MagneticPendulumParams where
  /-- Total pendulum mass $M$. -/
  M : ℝ
  /-- Pendulum length $l$. -/
  l : ℝ
  /-- Gravitational acceleration $g$. -/
  g : ℝ
  /-- Hinge-to-center-of-mass distance $r_{\mathrm{cm}}$. -/
  r_cm : ℝ
  /-- Moment of inertia about center of mass $I_{\mathrm{cm}}$. -/
  I_cm : ℝ
  /-- Viscous damping coefficient $\mu_v$. -/
  μ_v : ℝ
  /-- Magnetic dipole moment $m$. -/
  m : ℝ
  /-- Magnetic constant $\mu_0$. -/
  μ_0 : ℝ
  /-- Minimum separation $d$ between pendulum tip and base magnet at $\theta = 0$. -/
  d : ℝ

/-- Physical admissibility of magnetic pendulum parameters: positive masses, lengths, inertia,
dipole strength, magnetic constant, and minimum separation, with nonnegative viscous damping. -/
def MagneticPendulumParams.IsPhysical (p : MagneticPendulumParams) : Prop :=
  0 < p.M ∧ 0 < p.l ∧ 0 < p.g ∧ 0 < p.r_cm ∧ 0 < p.I_cm ∧
    0 ≤ p.μ_v ∧ 0 < p.m ∧ 0 < p.μ_0 ∧ 0 < p.d

@[simp, grind =]
lemma MagneticPendulumParams.isPhysical_iff (p : MagneticPendulumParams) :
    p.IsPhysical ↔
      0 < p.M ∧ 0 < p.l ∧ 0 < p.g ∧ 0 < p.r_cm ∧ 0 < p.I_cm ∧
        0 ≤ p.μ_v ∧ 0 < p.m ∧ 0 < p.μ_0 ∧ 0 < p.d := Iff.rfl

/-- Experimental magnetic pendulum physical parameters measured in Myers et al. (2020). -/
noncomputable def measuredMagneticPendulumParams : MagneticPendulumParams where
  M := 1038 / 10000
  l := 208 / 1000
  g := 981 / 100
  r_cm := 18775 / 100000
  I_cm := 1919 / 100000000
  μ_v := 3 / 1000
  m := 12 / 10
  μ_0 := 1257 / 1000000000
  d := 32 / 1000

/-- The experimental magnetic pendulum parameters satisfy `IsPhysical`. -/
theorem measuredMagneticPendulumParams_isPhysical : measuredMagneticPendulumParams.IsPhysical := by
  rw [MagneticPendulumParams.isPhysical_iff]
  dsimp [measuredMagneticPendulumParams]
  norm_num

/-- Initial magnetic pendulum base-excitation parameter pair `(A, ω) = (0.04, 7.5)` corresponding
to amplitude `4` cm (`0.04` m) and angular frequency `7.5` rad/s. -/
noncomputable def magPendulumInitParams : EuclideanSpace ℝ (Fin 2) :=
  !₂[4 / 100, 15 / 2]

lemma magPendulumInitParams_def : magPendulumInitParams = !₂[4 / 100, 15 / 2] := rfl

/-- Converged fixed-point magnetic pendulum base-excitation parameter pair
`(A, ω) = (0.0057, 6.55)` corresponding to amplitude `0.57` cm (`0.0057` m) and angular frequency
`6.55` rad/s. -/
noncomputable def magPendulumConvergedFP : EuclideanSpace ℝ (Fin 2) :=
  !₂[57 / 10000, 655 / 100]

lemma magPendulumConvergedFP_def : magPendulumConvergedFP = !₂[57 / 10000, 655 / 100] := rfl

/-- Effective moment of inertia $M r_{\mathrm{cm}}^2 + I_{\mathrm{cm}}$ about the pendulum
hinge. -/
def magEffectiveInertia (p : MagneticPendulumParams) : ℝ :=
  p.M * p.r_cm ^ 2 + p.I_cm

lemma magEffectiveInertia_pos {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    0 < magEffectiveInertia p := by
  unfold magEffectiveInertia
  have h1 : 0 ≤ p.M * p.r_cm ^ 2 := mul_nonneg hp.1.le (sq_nonneg _)
  linarith [hp.2.2.2.2.1]

/-- Harmonic horizontal base acceleration $\ddot{x}_{\mathrm{base}}(t) = -A \omega^2 \sin(\omega
t)$. -/
noncomputable def magBaseAccel (A ω₀ t : ℝ) : ℝ :=
  -A * ω₀ ^ 2 * Real.sin (ω₀ * t)

/-- Polar radial separation $r(\theta) = \sqrt{l^2 + (d + l)^2 - 2 l (l + d) \cos\theta}$ from
the base magnet to the pendulum tip. -/
noncomputable def magRadius (p : MagneticPendulumParams) (θ : ℝ) : ℝ :=
  Real.sqrt (p.l ^ 2 + (p.d + p.l) ^ 2 - 2 * p.l * (p.l + p.d) * Real.cos θ)

lemma magRadius_def (p : MagneticPendulumParams) (θ : ℝ) :
    magRadius p θ =
      Real.sqrt (p.l ^ 2 + (p.d + p.l) ^ 2 - 2 * p.l * (p.l + p.d) * Real.cos θ) := rfl

/-- Exact squared-radius identity rewriting the law-of-cosines radicand as
$d^2 + 2 l (l + d) (1 - \cos\theta)$. -/
theorem magRadius_radicand_eq (p : MagneticPendulumParams) (θ : ℝ) :
    p.l ^ 2 + (p.d + p.l) ^ 2 - 2 * p.l * (p.l + p.d) * Real.cos θ =
      p.d ^ 2 + 2 * p.l * (p.l + p.d) * (1 - Real.cos θ) := by
  ring

/-- Minimum-distance bound `p.d ≤ magRadius p θ` for all angles `θ : ℝ` when `p.IsPhysical`. -/
theorem minDist_le_magRadius {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    p.d ≤ magRadius p θ := by
  rw [magRadius_def, magRadius_radicand_eq]
  have h1m : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hl : 0 < p.l := hp.2.1
  have hd : 0 < p.d := hp.2.2.2.2.2.2.2.2
  have hge : p.d ^ 2 ≤ p.d ^ 2 + 2 * p.l * (p.l + p.d) * (1 - Real.cos θ) := by
    have hterm : 0 ≤ 2 * p.l * (p.l + p.d) * (1 - Real.cos θ) := by positivity
    linarith
  calc p.d = Real.sqrt (p.d ^ 2) := (Real.sqrt_sq hd.le).symm
    _ ≤ Real.sqrt (p.d ^ 2 + 2 * p.l * (p.l + p.d) * (1 - Real.cos θ)) := Real.sqrt_le_sqrt hge

/-- Strict positivity `0 < magRadius p θ` for every `θ : ℝ` under `p.IsPhysical`, guaranteeing that
dipole denominators `r` and `r ^ 4` never vanish. -/
theorem magRadius_pos {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    0 < magRadius p θ :=
  lt_of_lt_of_le hp.2.2.2.2.2.2.2.2 (minDist_le_magRadius hp θ)

/-- At `θ = 0`, `magRadius p 0 = p.d`, confirming `p.d` as the minimum separation. -/
theorem magRadius_zero {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    magRadius p 0 = p.d := by
  rw [magRadius_def, magRadius_radicand_eq, Real.cos_zero, sub_self, mul_zero, add_zero]
  exact Real.sqrt_sq hp.2.2.2.2.2.2.2.2.le

/-- Squared radius equality `(magRadius p θ) ^ 2 = p.d ^ 2 + 2 * p.l * (p.l + p.d) * (1 - cos θ)`
for physical parameters. -/
theorem magRadius_sq {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    (magRadius p θ) ^ 2 = p.d ^ 2 + 2 * p.l * (p.l + p.d) * (1 - Real.cos θ) := by
  rw [magRadius_def, magRadius_radicand_eq, Real.sq_sqrt]
  have hl : 0 < p.l := hp.2.1
  have hd : 0 < p.d := hp.2.2.2.2.2.2.2.2
  have h1m : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  have hcoef : 0 ≤ 2 * p.l * (p.l + p.d) := by positivity
  exact add_nonneg (sq_nonneg _) (mul_nonneg hcoef h1m)

/-- Pythagorean vertical-leg identity `(magRadius p θ) ^ 2 - (p.l * sin θ) ^ 2 =
(p.l + p.d - p.l * cos θ) ^ 2`. -/
theorem magRadius_sq_sub_horiz_sq {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    (magRadius p θ) ^ 2 - (p.l * Real.sin θ) ^ 2 = (p.l + p.d - p.l * Real.cos θ) ^ 2 := by
  rw [magRadius_sq hp θ]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination -p.l ^ 2 * htrig

/-- Strict vertical gap `p.d ≤ p.l + p.d - p.l * cos θ`, so the vertical dipole separation is
always strictly positive under `p.IsPhysical`. -/
theorem minDist_le_magVerticalGap {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    p.d ≤ p.l + p.d - p.l * Real.cos θ := by
  have hl : 0 < p.l := hp.2.1
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith

/-- Strict arcsin domain guard: `|(p.l / magRadius p θ) * sin θ| < 1` for every `θ : ℝ` when
`p.IsPhysical`, so `arcsin` never hits its `±1` branch cuts. -/
theorem abs_magArcsinArg_lt_one {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    |(p.l / magRadius p θ) * Real.sin θ| < 1 := by
  have hr : 0 < magRadius p θ := magRadius_pos hp θ
  have hd : 0 < p.d := hp.2.2.2.2.2.2.2.2
  have hv : p.d ≤ p.l + p.d - p.l * Real.cos θ := minDist_le_magVerticalGap hp θ
  have hdiff : (magRadius p θ) ^ 2 - (p.l * Real.sin θ) ^ 2 > 0 := by
    rw [magRadius_sq_sub_horiz_sq hp θ]
    exact sq_pos_of_pos (lt_of_lt_of_le hd hv)
  have hlt_sq : (p.l * Real.sin θ) ^ 2 < (magRadius p θ) ^ 2 := sub_pos.mp hdiff
  have hlt_abs : |p.l * Real.sin θ| < magRadius p θ := by
    rw [← abs_of_pos hr]
    exact sq_lt_sq.mp hlt_sq
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos hr, div_lt_one hr]
  exact hlt_abs

/-- Polar angle $\phi(\theta) = \frac{\pi}{2} - \arcsin\left(\frac{l}{r(\theta)}
\sin\theta\right)$ of the pendulum tip relative to the base magnet. -/
noncomputable def magAngle (p : MagneticPendulumParams) (θ : ℝ) : ℝ :=
  Real.pi / 2 - Real.arcsin ((p.l / magRadius p θ) * Real.sin θ)

lemma magAngle_def (p : MagneticPendulumParams) (θ : ℝ) :
    magAngle p θ = Real.pi / 2 - Real.arcsin ((p.l / magRadius p θ) * Real.sin θ) := rfl

/-- Exact horizontal polar identity `cos (magAngle p θ) = p.l * sin θ / magRadius p θ`. -/
theorem cos_magAngle {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    Real.cos (magAngle p θ) = p.l * Real.sin θ / magRadius p θ := by
  have habs := (abs_magArcsinArg_lt_one hp θ).le
  rw [abs_le] at habs
  rw [magAngle_def, Real.cos_pi_div_two_sub, Real.sin_arcsin habs.1 habs.2, div_mul_eq_mul_div]

/-- Exact vertical polar identity `sin (magAngle p θ) = (p.l + p.d - p.l * cos θ) / magRadius p θ`.
-/
theorem sin_magAngle {p : MagneticPendulumParams} (hp : p.IsPhysical) (θ : ℝ) :
    Real.sin (magAngle p θ) = (p.l + p.d - p.l * Real.cos θ) / magRadius p θ := by
  have hr : 0 < magRadius p θ := magRadius_pos hp θ
  have hd : 0 < p.d := hp.2.2.2.2.2.2.2.2
  have hv : 0 < p.l + p.d - p.l * Real.cos θ :=
    lt_of_lt_of_le hd (minDist_le_magVerticalGap hp θ)
  rw [magAngle_def, Real.sin_pi_div_two_sub, Real.cos_arcsin]
  have h1 : 1 - ((p.l / magRadius p θ) * Real.sin θ) ^ 2 =
      ((p.l + p.d - p.l * Real.cos θ) / magRadius p θ) ^ 2 := by
    have hr_ne : magRadius p θ ≠ 0 := hr.ne'
    have hid := magRadius_sq_sub_horiz_sq hp θ
    field_simp [hr_ne]
    linarith
  rw [h1, Real.sqrt_sq (div_nonneg hv.le hr.le)]

/-- Fixed base dipole orientation $a = \frac{3\pi}{2}$. -/
noncomputable def magDipoleA : ℝ := 3 * Real.pi / 2

/-- Pendulum tip dipole orientation $b(\theta) = \frac{\pi}{2} - \theta$. -/
noncomputable def magDipoleB (θ : ℝ) : ℝ := Real.pi / 2 - θ

/-- Radial magnetic dipole interaction force $F_r(\theta)$ between the base and tip magnets. -/
noncomputable def magRadialForce (p : MagneticPendulumParams) (θ : ℝ) : ℝ :=
  let φ := magAngle p θ
  let r := magRadius p θ
  (3 * p.μ_0 * p.m ^ 2 / (4 * Real.pi * r ^ 4)) *
    (2 * Real.cos (φ - magDipoleA) * Real.cos (φ - magDipoleB θ) -
      Real.sin (φ - magDipoleA) * Real.sin (φ - magDipoleB θ))

/-- Tangential magnetic dipole interaction force $F_\phi(\theta)$ between the base and tip
magnets. -/
noncomputable def magTangentialForce (p : MagneticPendulumParams) (θ : ℝ) : ℝ :=
  let φ := magAngle p θ
  let r := magRadius p θ
  (3 * p.μ_0 * p.m ^ 2 / (4 * Real.pi * r ^ 4)) *
    Real.sin (2 * φ - magDipoleA - magDipoleB θ)

/-- Magnetic interaction torque $\tau_m(\theta)$ about the pendulum hinge. -/
noncomputable def magTorque (p : MagneticPendulumParams) (θ : ℝ) : ℝ :=
  p.l * (magRadialForce p θ * Real.cos (magAngle p θ - θ) -
    magTangentialForce p θ * Real.sin (magAngle p θ - θ))

/-- Viscous damping torque $\tau_v(\dot{\theta}) = \mu_v \dot{\theta}$. -/
def magViscousTorque (p : MagneticPendulumParams) (θ_dot : ℝ) : ℝ :=
  p.μ_v * θ_dot

/-- First-order state-space ODE vector field for the base-excited magnetic pendulum with state
`x = (θ, θ_dot)` and excitation parameters `μ = (A, ω)`. -/
noncomputable def magPendulumField (p : MagneticPendulumParams)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ := x 0
  let θ_dot := x 1
  let A := μ 0
  let ω₀ := μ 1
  let θ_ddot :=
    (-p.M * p.g * p.r_cm * Real.sin θ - magViscousTorque p θ_dot - magTorque p θ -
      p.M * p.r_cm * magBaseAccel A ω₀ t * Real.cos θ) / magEffectiveInertia p
  !₂[θ_dot, θ_ddot]

@[simp, grind =]
lemma magPendulumField_apply_zero (p : MagneticPendulumParams) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    magPendulumField p x t μ 0 = x 1 := by
  rfl

@[simp, grind =]
lemma magPendulumField_apply_one (p : MagneticPendulumParams) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    magPendulumField p x t μ 1 =
      (-p.M * p.g * p.r_cm * Real.sin (x 0) - magViscousTorque p (x 1) - magTorque p (x 0) -
        p.M * p.r_cm * magBaseAccel (μ 0) (μ 1) t * Real.cos (x 0)) /
        magEffectiveInertia p := by
  rfl

/-- Under `p.IsPhysical`, `magRadius p` is $C^\infty$ globally on $\mathbb{R}$. -/
theorem contDiff_magRadius {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    ContDiff ℝ ∞ (magRadius p) := by
  have hrad : ContDiff ℝ ∞
      (fun θ : ℝ ↦ p.l ^ 2 + (p.d + p.l) ^ 2 - 2 * p.l * (p.l + p.d) * Real.cos θ) :=
    contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)
  refine hrad.sqrt fun θ ↦ ?_
  have hr_pos : 0 < magRadius p θ := magRadius_pos hp θ
  have hr_sq := magRadius_sq hp θ
  rw [magRadius_radicand_eq, ← hr_sq]
  exact pow_ne_zero 2 hr_pos.ne'

/-- Under `p.IsPhysical`, `magAngle p` is $C^\infty$ globally on $\mathbb{R}$. -/
theorem contDiff_magAngle {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    ContDiff ℝ ∞ (magAngle p) := by
  have harg : ContDiff ℝ ∞ (fun θ : ℝ ↦ (p.l / magRadius p θ) * Real.sin θ) :=
    (contDiff_const.div (contDiff_magRadius hp) fun θ ↦ (magRadius_pos hp θ).ne').mul
      Real.contDiff_sin
  have harcsin : ContDiff ℝ ∞ (Real.arcsin ∘ fun θ : ℝ ↦ (p.l / magRadius p θ) * Real.sin θ) := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    have habs := abs_magArcsinArg_lt_one hp θ
    have hlt := abs_lt.mp habs
    have harcsin_at : ContDiffAt ℝ ∞ Real.arcsin ((p.l / magRadius p θ) * Real.sin θ) :=
      Real.contDiffAt_arcsin hlt.1.ne' hlt.2.ne
    exact harcsin_at.comp θ harg.contDiffAt
  exact contDiff_const.sub harcsin

/-- Under `p.IsPhysical`, `magTorque p` is $C^\infty$ globally on $\mathbb{R}$. -/
theorem contDiff_magTorque {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    ContDiff ℝ ∞ (magTorque p) := by
  have hr : ContDiff ℝ ∞ (magRadius p) := contDiff_magRadius hp
  have hφ : ContDiff ℝ ∞ (magAngle p) := contDiff_magAngle hp
  have hpref : ContDiff ℝ ∞ (fun θ : ℝ ↦ 3 * p.μ_0 * p.m ^ 2 / (4 * Real.pi * magRadius p θ ^ 4)) :=
    contDiff_const.div (contDiff_const.mul (hr.pow 4)) fun θ ↦
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (pow_ne_zero 4 (magRadius_pos hp θ).ne')
  have hφA : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.cos (magAngle p θ - magDipoleA)) :=
    Real.contDiff_cos.comp (hφ.sub contDiff_const)
  have hφB : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.cos (magAngle p θ - magDipoleB θ)) :=
    Real.contDiff_cos.comp (hφ.sub (contDiff_const.sub contDiff_id))
  have hsφA : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.sin (magAngle p θ - magDipoleA)) :=
    Real.contDiff_sin.comp (hφ.sub contDiff_const)
  have hsφB : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.sin (magAngle p θ - magDipoleB θ)) :=
    Real.contDiff_sin.comp (hφ.sub (contDiff_const.sub contDiff_id))
  have hFr : ContDiff ℝ ∞ (magRadialForce p) :=
    hpref.mul (((contDiff_const.mul hφA).mul hφB).sub (hsφA.mul hsφB))
  have hFφ : ContDiff ℝ ∞ (magTangentialForce p) :=
    hpref.mul (Real.contDiff_sin.comp (((contDiff_const.mul hφ).sub contDiff_const).sub
      (contDiff_const.sub contDiff_id)))
  have hdiff : ContDiff ℝ ∞ (fun θ : ℝ ↦ magAngle p θ - θ) := hφ.sub contDiff_id
  exact contDiff_const.mul ((hFr.mul (Real.contDiff_cos.comp hdiff)).sub
    (hFφ.mul (Real.contDiff_sin.comp hdiff)))

/-- Under `p.IsPhysical`, `magPendulumField p` is jointly $C^\infty$ in `(x, t, μ)`. -/
theorem contDiff_magPendulumField {p : MagneticPendulumParams} (hp : p.IsPhysical) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      magPendulumField p q.1 q.2.1 q.2.2) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      magPendulumField p q.1 q.2.1 q.2.2) =
      fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![q.1 1,
          (-p.M * p.g * p.r_cm * Real.sin (q.1 0) - p.μ_v * q.1 1 - magTorque p (q.1 0) -
            p.M * p.r_cm * (-q.2.2 0 * q.2.2 1 ^ 2 * Real.sin (q.2.2 1 * q.2.1)) *
              Real.cos (q.1 0)) / magEffectiveInertia p] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have hx0 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      q.1 0) := (contDiff_proj_euclidean 0).comp contDiff_fst
  have hx1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      q.1 1) := (contDiff_proj_euclidean 1).comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      q.2.1) := contDiff_snd.fst
  have hA : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      q.2.2 0) := (contDiff_proj_euclidean 0).comp contDiff_snd.snd
  have hω₀ : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
      q.2.2 1) := (contDiff_proj_euclidean 1).comp contDiff_snd.snd
  fin_cases i
  · exact hx1
  · have htau : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
        magTorque p (q.1 0)) := (contDiff_magTorque hp).comp hx0
    have hbase : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
        -q.2.2 0 * q.2.2 1 ^ 2 * Real.sin (q.2.2 1 * q.2.1)) :=
      (hA.neg.mul (hω₀.pow 2)).mul (Real.contDiff_sin.comp (hω₀.mul ht))
    have hnum : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) ↦
        -p.M * p.g * p.r_cm * Real.sin (q.1 0) - p.μ_v * q.1 1 - magTorque p (q.1 0) -
          p.M * p.r_cm * (-q.2.2 0 * q.2.2 1 ^ 2 * Real.sin (q.2.2 1 * q.2.1)) *
            Real.cos (q.1 0)) :=
      (((contDiff_const.mul (Real.contDiff_sin.comp hx0)).sub (contDiff_const.mul hx1)).sub
        htau).sub ((contDiff_const.mul hbase).mul (Real.contDiff_cos.comp hx0))
    exact hnum.div_const (magEffectiveInertia p)

/-- At vertical angle `θ = 0`, the polar angle is `π / 2`, the tangential magnetic force vanishes,
and the radial magnetic torque vanishes (`magTorque p 0 = 0`). -/
@[simp]
theorem magTorque_zero (p : MagneticPendulumParams) :
    magTorque p 0 = 0 := by
  have hφ0 : magAngle p 0 = Real.pi / 2 := by
    simp [magAngle_def]
  have hFt0 : magTangentialForce p 0 = 0 := by
    simp only [magTangentialForce, hφ0, magDipoleA, magDipoleB, sub_zero]
    have harg : 2 * (Real.pi / 2) - 3 * Real.pi / 2 - Real.pi / 2 = -Real.pi := by ring
    rw [harg, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  simp [magTorque, hφ0, hFt0]

/-- Unforced vertical equilibrium: whenever base excitation vanishes (`μ 0 = 0` or `μ 1 = 0`),
the downward vertical state `(θ, θ_dot) = (0, 0)` is an exact equilibrium of `magPendulumField p`.
-/
theorem magPendulumField_zero_of_unforced (p : MagneticPendulumParams)
    (t : ℝ) {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ 0 = 0 ∨ μ 1 = 0) :
    magPendulumField p 0 t μ = 0 := by
  have hbase : magBaseAccel (μ 0) (μ 1) t = 0 := by
    rcases hμ with hA | hω₀
    · simp [magBaseAccel, hA]
    · simp [magBaseAccel, hω₀]
  ext i
  fin_cases i
  · simp
  · simp [magPendulumField_apply_one, magViscousTorque, hbase]

end MagneticPendulum

/-! ### 4. Lorenz System (§3, §4.3, and §5) -/

section LorenzSystem

/-- Lorenz vector field `f(σ, ρ, β, x) = (σ(x₁ - x₀), x₀(ρ - x₂) - x₁, x₀ x₁ - β x₂)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def lorenzField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

@[simp, grind =]
lemma lorenzField_apply_zero (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 0 = σ * (x 1 - x 0) := rfl

@[simp, grind =]
lemma lorenzField_apply_one (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 1 = x 0 * (ρ - x 2) - x 1 := rfl

@[simp, grind =]
lemma lorenzField_apply_two (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x 2 = x 0 * x 1 - β * x 2 := rfl

/-- Standard Prandtl–Lorenz geometric parameter `β = 8 / 3`. -/
noncomputable def lorenzDefaultBeta : ℝ := 8 / 3

/-- Initial state `(1, 1, 1)` used in the Lorenz validation experiments. -/
noncomputable def lorenzInitState : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 : ℝ), 1, 1]

/-- Initial Lorenz parameter pair `(σ, ρ) = (20, 190)` in the chaotic regime. -/
noncomputable def lorenzInitParams : EuclideanSpace ℝ (Fin 2) :=
  !₂[(20 : ℝ), 190]

lemma lorenzInitParams_def : lorenzInitParams = !₂[(20 : ℝ), 190] := rfl

/-- Converged periodic Lorenz parameter pair `(σ, ρ) = (6.776, 175.996)`. -/
noncomputable def lorenzConvergedPeriodic : EuclideanSpace ℝ (Fin 2) :=
  !₂[(6776 / 1000 : ℝ), 175996 / 1000]

lemma lorenzConvergedPeriodic_def :
    lorenzConvergedPeriodic = !₂[(6776 / 1000 : ℝ), 175996 / 1000] := rfl

/-- The Lorenz vector field is jointly $C^\infty$ in `(σ, ρ, β, x)`. -/
theorem contDiff_lorenzField :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      lorenzField p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have heq : (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦
      lorenzField p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![p.1.1 * (p.2 1 - p.2 0), p.2 0 * (p.1.2.1 - p.2 2) - p.2 1,
          p.2 0 * p.2 1 - p.1.2.2 * p.2 2] := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have hσ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.1) :=
    contDiff_fst.fst
  have hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.2.1) :=
    contDiff_fst.snd.fst
  have hβ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.1.2.2) :=
    contDiff_fst.snd.snd
  have hx0 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 0) :=
    (contDiff_proj_euclidean 0).comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 1) :=
    (contDiff_proj_euclidean 1).comp contDiff_snd
  have hx2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) ↦ p.2 2) :=
    (contDiff_proj_euclidean 2).comp contDiff_snd
  fin_cases i
  · exact hσ.mul (hx1.sub hx0)
  · exact (hx0.mul (hρ.sub hx2)).sub hx1
  · exact (hx0.mul hx1).sub (hβ.mul hx2)

/-- Linear involution `R(x₀, x₁, x₂) = (-x₀, -x₁, x₂)` generating the Lorenz $\mathbb{Z}_2$
rotational symmetry around the $z$-axis. -/
noncomputable def lorenzRotInvolution (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-x 0, -x 1, x 2]

/-- The Lorenz vector field is equivariant under the $z$-axis half-turn `lorenzRotInvolution`. -/
theorem lorenzField_rotSymm (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β (lorenzRotInvolution x) = lorenzRotInvolution (lorenzField σ ρ β x) := by
  ext i
  fin_cases i <;> simp [lorenzRotInvolution] <;> ring

/-- Constant phase-space divergence `-(σ + 1 + β)` of the Lorenz vector field. -/
def lorenzDivergence (σ β : ℝ) : ℝ := -(σ + 1 + β)

/-- For `0 < σ` and `0 < β`, the Lorenz divergence is strictly negative everywhere. -/
theorem lorenzDivergence_neg {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    lorenzDivergence σ β < 0 := by
  unfold lorenzDivergence
  linarith

/-- Explicit state Jacobian matrix `∂f / ∂x` of the Lorenz system at `(σ, ρ, β, x)`. -/
def lorenzStateJacobian (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-σ, σ, 0; ρ - x 2, -1, -x 0; x 1, x 0, -β]

/-- The trace of `lorenzStateJacobian σ ρ β x` equals `lorenzDivergence σ β`. -/
theorem trace_lorenzStateJacobian (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (lorenzStateJacobian σ ρ β x) = lorenzDivergence σ β := by
  simp [Matrix.trace, Matrix.diag, lorenzStateJacobian, lorenzDivergence, Fin.sum_univ_three]
  ring

/-- Explicit parameter Jacobian matrix `∂f / ∂(σ, ρ)` of the Lorenz system at `x`. -/
def lorenzParamJacobian (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![x 1 - x 0, 0; 0, x 0; 0, 0]

/-- Exact Fréchet derivative of the Lorenz vector field with respect to state `x`. -/
theorem hasFDerivAt_lorenzField_state (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (lorenzField σ ρ β) (euclideanMatrixCLM (lorenzStateJacobian σ ρ β x)) x := by
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ σ * (y 1 - y 0))
      (σ • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 -
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)) x :=
    (hp1.sub hp0).const_mul σ
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * (ρ - y 2) - y 1)
      ((ρ - x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 -
        (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 -
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x := by
    have h := (hp0.mul ((hasFDerivAt_const (𝕜 := ℝ) ρ x).sub hp2)).sub hp1
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 * y 1 - β * y 2)
      ((x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
        (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 -
        β • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x := by
    have h := (hp0.mul hp1).sub (hp2.const_mul β)
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    ring
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ lorenzField σ ρ β y i)
      (ContinuousLinearMap.pi
        ![σ • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 -
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0),
          (ρ - x 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 -
            (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 -
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1,
          (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
            (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 -
            β • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hfull := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine hfull.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [euclideanMatrixCLM_apply, lorenzStateJacobian, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Exact Fréchet derivative of the Lorenz vector field with respect to parameters
`μ = (σ, ρ) : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_lorenzField_params (β : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ lorenzField (ν 0) (ν 1) β x)
      (euclideanMatrixCLM (lorenzParamJacobian x)) μ := by
  have hp0 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hd0 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ ν 0 * (x 1 - x 0))
      ((x 1 - x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) μ := by
    have h := hp0.mul (hasFDerivAt_const (𝕜 := ℝ) (x 1 - x 0) μ)
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hd1 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin 2) ↦ x 0 * (ν 1 - x 2) - x 1)
      ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) μ := by
    have h := ((hp1.sub (hasFDerivAt_const (𝕜 := ℝ) (x 2) μ)).const_mul (x 0)).sub
      (hasFDerivAt_const (𝕜 := ℝ) (x 1) μ)
    refine h.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hd2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1 - β * x 2) 0 μ :=
    hasFDerivAt_const (𝕜 := ℝ) (x 0 * x 1 - β * x 2) μ
  have hpi : HasFDerivAt
      (fun ν : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 3 ↦ lorenzField (ν 0) (ν 1) β x i)
      (ContinuousLinearMap.pi
        ![(x 1 - x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0,
          (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1,
          0]) μ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hfull := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp μ hpi
  refine hfull.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [euclideanMatrixCLM_apply, lorenzParamJacobian, dotProduct, Fin.sum_univ_two]

/-- Origin `0` is always an equilibrium of the Lorenz vector field. -/
@[simp]
theorem lorenzField_zero (σ ρ β : ℝ) : lorenzField σ ρ β 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Exact characterization of all Lorenz equilibria when `σ ≠ 0` and `0 < β`: `x = 0` or, when
`1 < ρ`, `x = (±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)`. -/
theorem lorenzField_eq_zero_iff_nonneg {σ ρ β : ℝ} (hσ : σ ≠ 0) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x = 0 ↔
      x = 0 ∨ (1 < ρ ∧ x 2 = ρ - 1 ∧ x 1 = x 0 ∧ x 0 ^ 2 = β * (ρ - 1)) := by
  constructor
  · intro h
    have h0 : σ * (x 1 - x 0) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 : x 0 * (ρ - x 2) - x 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    have h2 : x 0 * x 1 - β * x 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    have hx10 : x 1 = x 0 := by
      rcases mul_eq_zero.mp h0 with hσ0 | hdiff
      · exact absurd hσ0 hσ
      · linarith
    rw [hx10] at h1 h2
    have hfact : x 0 * (ρ - 1 - x 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfact with hx0 | hz
    · left
      have hx1z : x 1 = 0 := by rw [hx10, hx0]
      have hx2z : x 2 = 0 := by
        have hbz : β * x 2 = 0 := by
          rw [hx0, zero_mul, zero_sub, neg_eq_zero] at h2
          exact h2
        exact (mul_eq_zero.mp hbz).resolve_left hβ.ne'
      ext i
      fin_cases i <;> simp [hx0, hx1z, hx2z]
    · have hx2_eq : x 2 = ρ - 1 := by linarith
      have hx0_sq : x 0 ^ 2 = β * (ρ - 1) := by
        rw [hx2_eq] at h2
        linarith
      by_cases hρ : ρ = 1
      · left
        have hx0z : x 0 = 0 := sq_eq_zero_iff.mp (by rw [hx0_sq, hρ]; ring)
        have hx1z : x 1 = 0 := by rw [hx10, hx0z]
        have hx2z : x 2 = 0 := by rw [hx2_eq, hρ, sub_self]
        ext i
        fin_cases i <;> simp [hx0z, hx1z, hx2z]
      · right
        have hnn : 0 ≤ β * (ρ - 1) := hx0_sq ▸ sq_nonneg (x 0)
        have hge : 1 ≤ ρ := by nlinarith
        have hgt : 1 < ρ := lt_of_le_of_ne hge (Ne.symm hρ)
        exact ⟨hgt, hx2_eq, hx10, hx0_sq⟩
  · rintro (rfl | ⟨_, hx2, hx1, hx0_sq⟩)
    · exact lorenzField_zero σ ρ β
    · ext i
      fin_cases i
      · simp [hx1]
      · simp [hx1, hx2]
      · simp [hx1, hx2]; linarith

/-- Explicit symmetric butterfly wing equilibria `(±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)` for `1 < ρ`
and `0 < β`. -/
theorem lorenz_butterfly_equilibria {σ ρ β : ℝ} (hρ : 1 < ρ) (hβ : 0 < β) :
    let c := Real.sqrt (β * (ρ - 1))
    lorenzField σ ρ β !₂[c, c, ρ - 1] = 0 ∧ lorenzField σ ρ β !₂[-c, -c, ρ - 1] = 0 := by
  intro c
  have hsq : c ^ 2 = β * (ρ - 1) := Real.sq_sqrt (mul_nonneg hβ.le (by linarith))
  constructor <;> ext i <;> fin_cases i <;> simp [c] <;> nlinarith

/-- Global Lyapunov trapping function `V(x) = ρ x₀² + σ x₁² + σ (x₂ - 2 ρ)²` for the Lorenz
system. -/
def lorenzLyapunov (σ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ * (x 0) ^ 2 + σ * (x 1) ^ 2 + σ * (x 2 - 2 * ρ) ^ 2

/-- Along any Lorenz solution `dx/dt = lorenzField σ ρ β (x t)`, the derivative of
`lorenzLyapunov σ ρ (x t)` equals `-2 σ (ρ x₀² + x₁² + β (x₂ - ρ)² - β ρ²)`. -/
theorem hasDerivAt_lorenzLyapunov {σ ρ β : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f t : ℝ}
    (hx : IsParamODESolutionOn (fun s _ _ ↦ lorenzField σ ρ β s) (0 : ℝ) x t₀ t_f)
    (ht : t ∈ Icc t₀ t_f) :
    HasDerivAt (fun τ ↦ lorenzLyapunov σ ρ (x τ))
      (-2 * σ * (ρ * (x t 0) ^ 2 + (x t 1) ^ 2 + β * (x t 2 - ρ) ^ 2 - β * ρ ^ 2)) t := by
  have hd : HasDerivAt x (lorenzField σ ρ β (x t)) t := hx.hasDerivAt ht
  have hd0 : HasDerivAt (fun τ ↦ x τ 0) (σ * (x t 1 - x t 0)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivAt t hd
  have hd1 : HasDerivAt (fun τ ↦ x τ 1) (x t 0 * (ρ - x t 2) - x t 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivAt t hd
  have hd2 : HasDerivAt (fun τ ↦ x τ 2) (x t 0 * x t 1 - β * x t 2) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivAt t hd
  have hL : HasDerivAt (fun τ ↦ lorenzLyapunov σ ρ (x τ))
      (ρ * (2 * x t 0 ^ (2 - 1) * (σ * (x t 1 - x t 0))) +
        σ * (2 * x t 1 ^ (2 - 1) * (x t 0 * (ρ - x t 2) - x t 1)) +
        σ * (2 * (x t 2 - 2 * ρ) ^ (2 - 1) * (x t 0 * x t 1 - β * x t 2))) t :=
    ((hd0.pow 2).const_mul ρ).add ((hd1.pow 2).const_mul σ) |>.add
      (((hd2.sub_const (2 * ρ)).pow 2).const_mul σ)
  convert hL using 1
  ring

/-- **Global Lorenz Trapping Ellipsoid Theorem**: for every positive parameter triple
`0 < σ, 0 < ρ, 0 < β`, there exists a Lyapunov level `R > 0` such that along every Lorenz
trajectory, `lorenzLyapunov` is strictly decreasing whenever `R ≤ lorenzLyapunov σ ρ (x t)`. -/
theorem exists_compact_absorbing_lorenzLyapunov {σ ρ β : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hβ : 0 < β) :
    ∃ R > 0, ∀ {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ t_f t : ℝ},
      IsParamODESolutionOn (fun s _ _ ↦ lorenzField σ ρ β s) (0 : ℝ) x t₀ t_f →
      t ∈ Icc t₀ t_f →
      R ≤ lorenzLyapunov σ ρ (x t) →
        ∃ dV : ℝ, HasDerivAt (fun τ ↦ lorenzLyapunov σ ρ (x τ)) dV t ∧ dV < 0 := by
  let c : ℝ := min 1 (min (1 / σ) (β / (2 * σ)))
  have hc : 0 < c := lt_min zero_lt_one (lt_min (one_div_pos.mpr hσ)
    (div_pos hβ (mul_pos two_pos hσ)))
  let C0 : ℝ := β * ρ ^ 2 + β * ρ ^ 2 + 1
  have hC0 : 0 < C0 := by positivity
  refine ⟨C0 / c, div_pos hC0 hc, fun {x} {t₀} {t_f} {t} hx ht hge ↦ ?_⟩
  refine ⟨-2 * σ * (ρ * (x t 0) ^ 2 + (x t 1) ^ 2 + β * (x t 2 - ρ) ^ 2 - β * ρ ^ 2),
    hasDerivAt_lorenzLyapunov hx ht, ?_⟩
  have hsq2 : (x t 2 - 2 * ρ) ^ 2 ≤ 2 * (x t 2 - ρ) ^ 2 + 2 * ρ ^ 2 := by
    nlinarith [sq_nonneg (x t 2)]
  have h0 : c * (ρ * (x t 0) ^ 2) ≤ ρ * (x t 0) ^ 2 :=
    mul_le_of_le_one_left (mul_nonneg hρ.le (sq_nonneg _)) (min_le_left _ _)
  have h1 : c * (σ * (x t 1) ^ 2) ≤ (x t 1) ^ 2 := by
    have hcσ : c ≤ 1 / σ := (min_le_right _ _).trans (min_le_left _ _)
    have hc_mul : c * σ ≤ 1 := (mul_le_mul_of_nonneg_right hcσ hσ.le).trans_eq
      (one_div_mul_cancel hσ.ne')
    calc c * (σ * (x t 1) ^ 2) = (c * σ) * (x t 1) ^ 2 := by ring
      _ ≤ 1 * (x t 1) ^ 2 := mul_le_mul_of_nonneg_right hc_mul (sq_nonneg _)
      _ = (x t 1) ^ 2 := one_mul _
  have h2 : c * (σ * (x t 2 - 2 * ρ) ^ 2) ≤ β * (x t 2 - ρ) ^ 2 + β * ρ ^ 2 := by
    have hcβ : c ≤ β / (2 * σ) := (min_le_right _ _).trans (min_le_right _ _)
    have hcs2 : 2 * c * σ ≤ β := by
      have hmul := mul_le_mul_of_nonneg_right hcβ (mul_nonneg two_pos.le hσ.le)
      have hsimp : β / (2 * σ) * (2 * σ) = β := by field_simp [hσ.ne']
      linarith
    calc c * (σ * (x t 2 - 2 * ρ) ^ 2)
        ≤ c * (σ * (2 * (x t 2 - ρ) ^ 2 + 2 * ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq2 hσ.le) hc.le
      _ = (2 * c * σ) * (x t 2 - ρ) ^ 2 + (2 * c * σ) * ρ ^ 2 := by ring
      _ ≤ β * (x t 2 - ρ) ^ 2 + β * ρ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hcs2 (sq_nonneg _))
  have hlyap : c * lorenzLyapunov σ ρ (x t) ≤
      ρ * (x t 0) ^ 2 + (x t 1) ^ 2 + β * (x t 2 - ρ) ^ 2 + β * ρ ^ 2 := by
    unfold lorenzLyapunov
    linarith [mul_add c (ρ * (x t 0) ^ 2 + σ * (x t 1) ^ 2) (σ * (x t 2 - 2 * ρ) ^ 2),
      mul_add c (ρ * (x t 0) ^ 2) (σ * (x t 1) ^ 2)]
  have hC0_le : C0 ≤ c * lorenzLyapunov σ ρ (x t) := by
    have := mul_le_mul_of_nonneg_left hge hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hpos : 0 < ρ * (x t 0) ^ 2 + (x t 1) ^ 2 + β * (x t 2 - ρ) ^ 2 - β * ρ ^ 2 := by
    dsimp [C0] at hC0_le
    linarith
  nlinarith

end LorenzSystem

end Papers.arxiv_2505_00782
