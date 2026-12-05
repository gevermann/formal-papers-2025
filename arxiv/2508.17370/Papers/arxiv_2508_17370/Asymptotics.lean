module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2508_17370.Manifolds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Three-Component Linear Grad System: Small-`ε` Asymptotics and Slow-Manifold Attraction

This module formalizes the Section 3 small-Knudsen (`ε → 0⁺`) asymptotics, hydrodynamic matrix
and trajectory convergence to Euler and Navier--Stokes, and generic exponential attraction to the
two-dimensional slow manifold (`arXiv:2508.17370`, lines 240--278):

1. **Small-`ε` asymptotics of `lambdaDiff`**: exact algebraic identity `lambdaDiff_add_inv_mul_eq`,
   global bounds `lambdaDiff_add_inv_bounds`, asymptotic orders `lambdaDiff_add_inv_isBigO` and
   `lambdaDiff_add_inv_isBigO_one` (`λ_3 = -1/ε + O(1)`), and higher-order asymptotic bound
   `lambdaDiff_order_one_bound` (`λ_3 = -1/ε + (4/3) k^2 ε + O(ε^3)`).
2. **Small-`ε` asymptotics of slow closures and Chapman--Enskog stress**: lower bound
   `slowDenom_gt`, global bounds `slowClosureB_abs_le` and `slowClosureA_abs_le`, repaired
   small-`ε` expansions around `-(4/3) ε` and `-(4/3) ε^2`
   (`slowClosureA_sub_neg_four_thirds_bound`, `slowClosureB_sub_neg_four_thirds_bound`,
   `slowClosureA_isBigO`, `slowClosureB_isBigO`), and the `O(ε^3)` Chapman--Enskog stress
   expansion `slowClosure_stress_chapmanEnskog_isBigO`.
3. **Convergence to Euler (`O(ε)`) and Navier--Stokes (`O(ε^2)`)**: entrywise and operator-norm
   bounds on `slowHydroMatrix ε k - eulerMatrix k` and
   `slowHydroMatrix ε k - navierStokesMatrix ε k`, the general Duhamel matrix-exponential
   perturbation inequality `norm_exp_smul_sub_le`, trajectory error rates
   `slowHydro_euler_trajectory_isBigO` and `slowHydro_navierStokes_trajectory_isBigO`, and
   `slowHydro_tendsto_euler_trajectory`.
4. **Generic exponential attraction to `slowManifold` (`t → ∞`)**: exact fast-mode norm formula
   `norm_fastProj_gradFreq_eq`, uniform exponential decay `norm_fastProj_gradFreqFlow_le` and
   `tendsto_fastProj_gradFreq_atTop`, slow-mode exponential lower bound
   `exists_pos_mul_exp_le_norm_slowProj`, and relative convergence
   `tendsto_norm_fastProj_div_slowProj_atTop`.

## Main declarations

* `Papers.arxiv_2508_17370.lambdaDiff_add_inv_mul_eq`,
  `Papers.arxiv_2508_17370.lambdaDiff_add_inv_bounds`,
  `Papers.arxiv_2508_17370.lambdaDiff_add_inv_isBigO`,
  `Papers.arxiv_2508_17370.lambdaDiff_add_inv_isBigO_one`,
  `Papers.arxiv_2508_17370.lambdaDiff_order_one_bound`,
  `Papers.arxiv_2508_17370.lambdaDiff_order_one_isBigO`
* `Papers.arxiv_2508_17370.slowDenom_gt`, `Papers.arxiv_2508_17370.slowClosureB_abs_le`,
  `Papers.arxiv_2508_17370.slowClosureA_abs_le`,
  `Papers.arxiv_2508_17370.slowClosureB_sub_neg_four_thirds_bound`,
  `Papers.arxiv_2508_17370.slowClosureB_isBigO`,
  `Papers.arxiv_2508_17370.slowClosureB_isBigO_cube`,
  `Papers.arxiv_2508_17370.slowClosureA_sub_neg_four_thirds_bound`,
  `Papers.arxiv_2508_17370.slowClosureA_isBigO`,
  `Papers.arxiv_2508_17370.slowClosureA_isBigO_sq`,
  `Papers.arxiv_2508_17370.slowClosure_stress_chapmanEnskog_isBigO`
* `Papers.arxiv_2508_17370.slowHydroMatrix_sub_eulerMatrix_bound_pos`,
  `Papers.arxiv_2508_17370.slowHydroMatrix_sub_eulerMatrix_bound`,
  `Papers.arxiv_2508_17370.slowHydroMatrix_sub_eulerMatrix_isBigO`,
  `Papers.arxiv_2508_17370.slowHydroMatrix_sub_navierStokesMatrix_bound_pos`,
  `Papers.arxiv_2508_17370.slowHydroMatrix_sub_navierStokesMatrix_bound`,
  `Papers.arxiv_2508_17370.slowHydroMatrix_sub_navierStokesMatrix_isBigO`,
  `Papers.arxiv_2508_17370.norm_exp_matrix_le`, `Papers.arxiv_2508_17370.norm_exp_smul_sub_le`,
  `Papers.arxiv_2508_17370.ode_eq_exp_mulVec`,
  `Papers.arxiv_2508_17370.isSlowHydroODESolution_eq_exp_mulVec`,
  `Papers.arxiv_2508_17370.isEulerFreqODESolution_eq_exp_mulVec`,
  `Papers.arxiv_2508_17370.isNavierStokesFreqODESolution_eq_exp_mulVec`,
  `Papers.arxiv_2508_17370.slowHydro_euler_trajectory_isBigO`,
  `Papers.arxiv_2508_17370.slowHydro_tendsto_euler_trajectory`,
  `Papers.arxiv_2508_17370.slowHydro_navierStokes_trajectory_isBigO`
* `Papers.arxiv_2508_17370.fastProj_gradFreq_eq`,
  `Papers.arxiv_2508_17370.norm_fastProj_gradFreq_eq`,
  `Papers.arxiv_2508_17370.norm_fastProj_gradFreqFlow_le`,
  `Papers.arxiv_2508_17370.tendsto_fastProj_gradFreq_atTop`,
  `Papers.arxiv_2508_17370.exists_pos_mul_exp_le_norm_slowProj`,
  `Papers.arxiv_2508_17370.exists_nonneg_norm_fastProj_div_slowProj_le`,
  `Papers.arxiv_2508_17370.tendsto_norm_fastProj_div_slowProj_atTop`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - Section 3, lines 240--243 (`\lambda_3 = -1/\varepsilon + O(1)`):
    `lambdaDiff_add_inv_mul_eq`, `lambdaDiff_add_inv_bounds`, `lambdaDiff_add_inv_isBigO`,
    `lambdaDiff_add_inv_isBigO_one`, `lambdaDiff_order_one_bound`
  - Section 3, lines 244--254 (small-`ε` closure & Chapman--Enskog stress):
    `slowClosureA_sub_neg_four_thirds_bound`, `slowClosureB_sub_neg_four_thirds_bound`,
    `slowClosureA_isBigO`, `slowClosureB_isBigO`, `slowClosure_stress_chapmanEnskog_isBigO`
  - Section 3, lines 255--276 (Euler & Navier--Stokes convergence):
    `slowHydroMatrix_sub_eulerMatrix_isBigO`, `slowHydroMatrix_sub_navierStokesMatrix_isBigO`,
    `slowHydro_euler_trajectory_isBigO`, `slowHydro_tendsto_euler_trajectory`,
    `slowHydro_navierStokes_trajectory_isBigO`
  - Section 3, line 278 (generic exponential attraction to `slowManifold`):
    `norm_fastProj_gradFreqFlow_le`, `tendsto_fastProj_gradFreq_atTop`,
    `exists_pos_mul_exp_le_norm_slowProj`, `tendsto_norm_fastProj_div_slowProj_atTop`

## Formalization Notes

* Lines 247--248 omit the `-(4 / 3)` prefactors in `A = -(4 / 3) ε + O(ε^2)` and
  `B = -(4 / 3) ε^2 + O(ε^3)`; `slowClosureA_sub_neg_four_thirds_bound` and
  `slowClosureB_sub_neg_four_thirds_bound` prove the exact `-(4 / 3)` leading terms.
* Line 272 omits `k ^ 2` in the `(2, 2)` entry of the Navier--Stokes matrix;
  `slowHydroMatrix_sub_navierStokesMatrix_isBigO` compares against `navierStokesMatrix` with exact
  `(2, 2)` entry `-(4 / 3) * ε * k ^ 2`.
-/

@[expose] public section
noncomputable section

open Matrix Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2508_17370

/-! ### 1. Exact Small-`ε` Asymptotics of `lambdaDiff` -/

section LambdaDiffAsymptotics

private lemma lambdaDiff_neg_le_inv {ε : ℝ} (hε : 0 < ε) (k : ℝ) : -ε⁻¹ ≤ lambdaDiff ε k := by
  by_cases hk : k = 0
  · subst hk
    rw [lambdaDiff_zero]
  · exact (neg_inv_lt_lambdaDiff hε hk).le

private lemma lambdaDiff_sq_gt {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    25 / (81 * ε ^ 2) < lambdaDiff ε k ^ 2 := by
  have hlt := lambdaDiff_lt_neg_five_ninths hε k
  have hlt' : lambdaDiff ε k < -(5 / (9 * ε)) := by rwa [← neg_div]
  have h1 : 5 / (9 * ε) < -lambdaDiff ε k := by linarith
  have hpos : 0 < 5 / (9 * ε) := by positivity
  have h2 : (5 / (9 * ε)) ^ 2 < (-lambdaDiff ε k) ^ 2 := by nlinarith
  have h3 : (5 / (9 * ε)) ^ 2 = 25 / (81 * ε ^ 2) := by ring
  simpa only [h3, neg_sq] using h2

/-- Exact polynomial identity `(lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (lambdaDiff ε k + ε⁻¹) =
4 * k ^ 2 / (3 * ε)` for `0 < ε` and any `k : ℝ`. -/
theorem lambdaDiff_add_inv_mul_eq {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    (lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (lambdaDiff ε k + ε⁻¹) = 4 * k ^ 2 / (3 * ε) := by
  have hr := eval_gradCharPoly_lambdaDiff hε k
  rw [eval_gradCharPoly] at hr
  have hmul : 3 * ε * (lambdaDiff ε k ^ 3 + ε⁻¹ * lambdaDiff ε k ^ 2 +
      3 * k ^ 2 * lambdaDiff ε k + 5 / 3 * k ^ 2 * ε⁻¹) = 0 := by
    rw [hr, mul_zero]
  have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hmain : 3 * ε * ((lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (lambdaDiff ε k + ε⁻¹)) =
      4 * k ^ 2 := by
    linear_combination hmul + 4 * k ^ 2 * hε_inv
  rw [eq_div_iff (by positivity : 3 * ε ≠ 0)]
  linarith

/-- Global small-`ε` two-sided bounds
`0 ≤ lambdaDiff ε k + ε⁻¹ ≤ (108 / 25) * k ^ 2 * ε` for all `0 < ε` and `k : ℝ`. -/
theorem lambdaDiff_add_inv_bounds {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    0 ≤ lambdaDiff ε k + ε⁻¹ ∧ lambdaDiff ε k + ε⁻¹ ≤ (108 / 25 : ℝ) * k ^ 2 * ε := by
  have hlow : 0 ≤ lambdaDiff ε k + ε⁻¹ := by linarith [lambdaDiff_neg_le_inv hε k]
  refine ⟨hlow, ?_⟩
  have hsq : 25 / (81 * ε ^ 2) < lambdaDiff ε k ^ 2 := lambdaDiff_sq_gt hε k
  have hden_lb : 25 / (81 * ε ^ 2) < lambdaDiff ε k ^ 2 + 3 * k ^ 2 := by
    linarith [sq_nonneg k]
  have hden_pos : 0 < lambdaDiff ε k ^ 2 + 3 * k ^ 2 :=
    lt_trans (by positivity) hden_lb
  have hid := lambdaDiff_add_inv_mul_eq hε k
  have heq : lambdaDiff ε k + ε⁻¹ =
      (4 * k ^ 2 / (3 * ε)) / (lambdaDiff ε k ^ 2 + 3 * k ^ 2) := by
    rw [eq_div_iff hden_pos.ne']
    linarith
  rw [heq]
  have hdiv : (4 * k ^ 2 / (3 * ε)) / (lambdaDiff ε k ^ 2 + 3 * k ^ 2) ≤
      (4 * k ^ 2 / (3 * ε)) / (25 / (81 * ε ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb.le
  have hrhs : (4 * k ^ 2 / (3 * ε)) / (25 / (81 * ε ^ 2)) = (108 / 25 : ℝ) * k ^ 2 * ε := by
    field_simp [hε.ne']
    ring
  exact hdiv.trans_eq hrhs

/-- `lambdaDiff ε k + ε⁻¹ = O(ε)` as `ε → 0⁺` for any fixed wave number `k : ℝ`. -/
theorem lambdaDiff_add_inv_isBigO (k : ℝ) :
    (fun ε ↦ lambdaDiff ε k + ε⁻¹) =O[𝓝[>] 0] (fun ε ↦ ε) := by
  refine Asymptotics.IsBigO.of_bound ((108 / 25 : ℝ) * k ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hb := lambdaDiff_add_inv_bounds hε k
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb.1, abs_of_pos hε]
  linarith [hb.2]

/-- `lambdaDiff ε k + ε⁻¹ = O(1)` as `ε → 0⁺` for any fixed wave number `k : ℝ`. -/
theorem lambdaDiff_add_inv_isBigO_one (k : ℝ) :
    (fun ε ↦ lambdaDiff ε k + ε⁻¹) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
  have h0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    continuous_id.continuousWithinAt
  exact (lambdaDiff_add_inv_isBigO k).trans_tendsto_nhds ℝ h0

/-- Explicit second-term small-`ε` error bound:
`|lambdaDiff ε k - (-ε⁻¹ + (4 / 3) * k ^ 2 * ε)| ≤ (31428 / 625) * k ^ 4 * ε ^ 3`
for all `0 < ε` and `k : ℝ`. -/
theorem lambdaDiff_order_one_bound {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |lambdaDiff ε k - (-ε⁻¹ + (4 / 3 : ℝ) * k ^ 2 * ε)| ≤
      (31428 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
  set δ := lambdaDiff ε k + ε⁻¹
  have hb := lambdaDiff_add_inv_bounds hε k
  have hδ0 : 0 ≤ δ := hb.1
  have hδ_ub : δ ≤ (108 / 25 : ℝ) * k ^ 2 * ε := hb.2
  have hεδ_nonneg : 0 ≤ ε * δ := mul_nonneg hε.le hδ0
  have hεδ_lt : ε * δ < 4 / 9 := by
    have hlt := lambdaDiff_lt_neg_five_ninths hε k
    have hmul : ε * lambdaDiff ε k < ε * (-5 / (9 * ε)) := mul_lt_mul_of_pos_left hlt hε
    have h1 : ε * (-5 / (9 * ε)) = -5 / 9 := by field_simp [hε.ne']
    have h2 : ε * δ = ε * lambdaDiff ε k + 1 := by
      dsimp only [δ]
      rw [mul_add, mul_inv_cancel₀ hε.ne']
    linarith
  have hden_lb : 25 / (81 * ε ^ 2) < lambdaDiff ε k ^ 2 + 3 * k ^ 2 := by
    linarith [lambdaDiff_sq_gt hε k, sq_nonneg k]
  have hden_pos : 0 < lambdaDiff ε k ^ 2 + 3 * k ^ 2 := lt_trans (by positivity) hden_lb
  have hprod_eq : (lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (δ - 4 / 3 * k ^ 2 * ε) =
      (4 / 3 : ℝ) * k ^ 2 * (δ * (2 - ε * δ) - 3 * k ^ 2 * ε) := by
    have hmul := lambdaDiff_add_inv_mul_eq hε k
    have hlam : lambdaDiff ε k = δ - ε⁻¹ := by dsimp only [δ]; ring
    have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    have hsq : ε * lambdaDiff ε k ^ 2 = ε * δ ^ 2 - 2 * δ + ε⁻¹ := by
      rw [hlam]
      calc
        ε * (δ - ε⁻¹) ^ 2 = ε * δ ^ 2 - 2 * (ε * ε⁻¹) * δ + (ε * ε⁻¹) * ε⁻¹ := by ring
        _ = ε * δ ^ 2 - 2 * δ + ε⁻¹ := by rw [hε_inv]; ring
    calc
      (lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (δ - 4 / 3 * k ^ 2 * ε)
          = (lambdaDiff ε k ^ 2 + 3 * k ^ 2) * δ -
              4 / 3 * k ^ 2 * (ε * lambdaDiff ε k ^ 2) - 4 * k ^ 4 * ε := by ring
      _ = 4 * k ^ 2 / (3 * ε) - 4 / 3 * k ^ 2 * (ε * δ ^ 2 - 2 * δ + ε⁻¹) -
            4 * k ^ 4 * ε := by rw [hmul, hsq]
      _ = (4 / 3 : ℝ) * k ^ 2 * (δ * (2 - ε * δ) - 3 * k ^ 2 * ε) := by ring
  have hdiff_eq : lambdaDiff ε k - (-ε⁻¹ + (4 / 3 : ℝ) * k ^ 2 * ε) =
      δ - 4 / 3 * k ^ 2 * ε := by
    dsimp only [δ]
    ring
  have hinner_abs : |δ * (2 - ε * δ) - 3 * k ^ 2 * ε| ≤ (291 / 25 : ℝ) * k ^ 2 * ε := by
    have h1 : 0 ≤ δ * (2 - ε * δ) := mul_nonneg hδ0 (by linarith)
    have h2 : δ * (2 - ε * δ) ≤ 2 * δ := by nlinarith
    have h3 : |δ * (2 - ε * δ)| ≤ 2 * δ := by rwa [abs_of_nonneg h1]
    have h4 : |3 * k ^ 2 * ε| = 3 * k ^ 2 * ε := abs_of_nonneg (by positivity)
    calc
      |δ * (2 - ε * δ) - 3 * k ^ 2 * ε|
          ≤ |δ * (2 - ε * δ)| + |3 * k ^ 2 * ε| := abs_sub _ _
      _ ≤ 2 * δ + 3 * k ^ 2 * ε := by linarith [h3, h4]
      _ ≤ 2 * ((108 / 25 : ℝ) * k ^ 2 * ε) + 3 * k ^ 2 * ε := by linarith [hδ_ub]
      _ = (291 / 25 : ℝ) * k ^ 2 * ε := by ring
  have hnum_abs : |(lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (δ - 4 / 3 * k ^ 2 * ε)| ≤
      (388 / 25 : ℝ) * k ^ 4 * ε := by
    rw [hprod_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 / 3 : ℝ) * k ^ 2)]
    calc
      (4 / 3 : ℝ) * k ^ 2 * |δ * (2 - ε * δ) - 3 * k ^ 2 * ε|
          ≤ (4 / 3 : ℝ) * k ^ 2 * ((291 / 25 : ℝ) * k ^ 2 * ε) :=
            mul_le_mul_of_nonneg_left hinner_abs (by positivity)
      _ = (388 / 25 : ℝ) * k ^ 4 * ε := by ring
  rw [hdiff_eq]
  have habs_div : |δ - 4 / 3 * k ^ 2 * ε| =
      |(lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (δ - 4 / 3 * k ^ 2 * ε)| /
        (lambdaDiff ε k ^ 2 + 3 * k ^ 2) := by
    rw [abs_mul, abs_of_pos hden_pos, mul_div_cancel_left₀ _ hden_pos.ne']
  rw [habs_div]
  calc
    |(lambdaDiff ε k ^ 2 + 3 * k ^ 2) * (δ - 4 / 3 * k ^ 2 * ε)| /
        (lambdaDiff ε k ^ 2 + 3 * k ^ 2)
        ≤ ((388 / 25 : ℝ) * k ^ 4 * ε) / (25 / (81 * ε ^ 2)) :=
          div_le_div₀ (by positivity) hnum_abs (by positivity) hden_lb.le
    _ = (31428 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
        field_simp [hε.ne']
        ring

/-- `lambdaDiff ε k - (-ε⁻¹ + (4 / 3) * k ^ 2 * ε) = O(ε ^ 3)` as `ε → 0⁺` for any `k : ℝ`. -/
theorem lambdaDiff_order_one_isBigO (k : ℝ) :
    (fun ε ↦ lambdaDiff ε k - (-ε⁻¹ + (4 / 3 : ℝ) * k ^ 2 * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  refine Asymptotics.IsBigO.of_bound ((31428 / 625 : ℝ) * k ^ 4) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε 3)]
  exact lambdaDiff_order_one_bound hε k

end LambdaDiffAsymptotics

/-! ### 2. Small-`ε` Asymptotics of `slowClosureA`, `slowClosureB`, and Stress -/

section SlowClosureAsymptotics

private lemma three_lambdaDiff_sq_add_five_k_sq_gt {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    25 / (27 * ε ^ 2) < 3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2 := by
  have hsq := lambdaDiff_sq_gt hε k
  have hmul : 25 / (27 * ε ^ 2) = 3 * (25 / (81 * ε ^ 2)) := by ring
  linarith [sq_nonneg k]

/-- Global lower bound `25 / 27 < slowDenom ε k` for all `0 < ε` and `k : ℝ`. -/
theorem slowDenom_gt {ε : ℝ} (hε : 0 < ε) (k : ℝ) : (25 / 27 : ℝ) < slowDenom ε k := by
  rw [slowDenom_eq hε k]
  have h1 := three_lambdaDiff_sq_add_five_k_sq_gt hε k
  have h2 := mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hε)
  have h3 : ε ^ 2 * (25 / (27 * ε ^ 2)) = 25 / 27 := by
    field_simp [hε.ne']
  linarith

/-- Global upper bound `|slowClosureB ε k| ≤ (108 / 25) * ε ^ 2` for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureB_abs_le {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |slowClosureB ε k| ≤ (108 / 25 : ℝ) * ε ^ 2 := by
  have hden := three_lambdaDiff_sq_add_five_k_sq_gt hε k
  have hden_pos : 0 < 3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2 := lt_trans (by positivity) hden
  rw [slowClosureB_eq hε k, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hden_pos]
  calc
    4 / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2) ≤ 4 / (25 / (27 * ε ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden.le
    _ = (108 / 25 : ℝ) * ε ^ 2 := by
      field_simp [hε.ne']
      ring

/-- Global upper bound `|slowClosureA ε k| ≤ (108 / 25) * ε` for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureA_abs_le {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |slowClosureA ε k| ≤ (108 / 25 : ℝ) * ε := by
  rw [slowClosureA_eq_neg_lambdaDiff_mul_slowClosureB hε k, abs_mul, abs_neg]
  have hlam_abs : |lambdaDiff ε k| ≤ ε⁻¹ := by
    rw [abs_of_neg (lambdaDiff_neg hε k)]
    linarith [lambdaDiff_neg_le_inv hε k]
  calc
    |lambdaDiff ε k| * |slowClosureB ε k| ≤ ε⁻¹ * ((108 / 25 : ℝ) * ε ^ 2) :=
      mul_le_mul hlam_abs (slowClosureB_abs_le hε k) (abs_nonneg _) (by positivity)
    _ = (108 / 25 : ℝ) * ε := by
      field_simp [hε.ne']

/-- Explicit small-`ε` error bound for `slowClosureB`:
`|slowClosureB ε k - (-(4 / 3) * ε ^ 2)| ≤ (27828 / 625) * k ^ 2 * ε ^ 4`
for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureB_sub_neg_four_thirds_bound {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)| ≤ (27828 / 625 : ℝ) * k ^ 2 * ε ^ 4 := by
  set D := 3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2
  set δ := lambdaDiff ε k + ε⁻¹
  have hD_lb : 25 / (27 * ε ^ 2) < D := three_lambdaDiff_sq_add_five_k_sq_gt hε k
  have hD_pos : 0 < D := lt_trans (by positivity) hD_lb
  have hb := lambdaDiff_add_inv_bounds hε k
  have hδ0 : 0 ≤ δ := hb.1
  have hδ_ub : δ ≤ (108 / 25 : ℝ) * k ^ 2 * ε := hb.2
  have hεδ_nonneg : 0 ≤ ε * δ := mul_nonneg hε.le hδ0
  have hεδ_lt : ε * δ < 4 / 9 := by
    have hlt := lambdaDiff_lt_neg_five_ninths hε k
    have hmul : ε * lambdaDiff ε k < ε * (-5 / (9 * ε)) := mul_lt_mul_of_pos_left hlt hε
    have h1 : ε * (-5 / (9 * ε)) = -5 / 9 := by field_simp [hε.ne']
    have h2 : ε * δ = ε * lambdaDiff ε k + 1 := by
      dsimp only [δ]
      rw [mul_add, mul_inv_cancel₀ hε.ne']
    linarith
  have hnum_eq : ε ^ 2 * D - 3 = 3 * ε * δ * (ε * δ - 2) + 5 * k ^ 2 * ε ^ 2 := by
    have hlam : lambdaDiff ε k = -ε⁻¹ + δ := by dsimp only [δ]; ring
    have hε_inv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    calc
      ε ^ 2 * D - 3
          = 3 * (ε * (-ε⁻¹ + δ)) ^ 2 + 5 * k ^ 2 * ε ^ 2 - 3 := by
            dsimp only [D]; rw [hlam]; ring
      _ = 3 * (-1 + ε * δ) ^ 2 + 5 * k ^ 2 * ε ^ 2 - 3 := by
            rw [mul_add, mul_neg, hε_inv]
      _ = 3 * ε * δ * (ε * δ - 2) + 5 * k ^ 2 * ε ^ 2 := by ring
  have hnum_abs : |ε ^ 2 * D - 3| ≤ (773 / 25 : ℝ) * k ^ 2 * ε ^ 2 := by
    rw [hnum_eq]
    have h1 : |ε * δ - 2| ≤ 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h2 : |3 * ε * δ * (ε * δ - 2)| ≤ 6 * ε * δ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * ε * δ)]
      calc
        3 * ε * δ * |ε * δ - 2| ≤ 3 * ε * δ * 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * ε * δ := by ring
    have h3 : |5 * k ^ 2 * ε ^ 2| = 5 * k ^ 2 * ε ^ 2 := abs_of_nonneg (by positivity)
    calc
      |3 * ε * δ * (ε * δ - 2) + 5 * k ^ 2 * ε ^ 2|
          ≤ |3 * ε * δ * (ε * δ - 2)| + |5 * k ^ 2 * ε ^ 2| := abs_add_le _ _
      _ ≤ 6 * ε * δ + 5 * k ^ 2 * ε ^ 2 := by linarith [h2, h3]
      _ ≤ 6 * ε * ((108 / 25 : ℝ) * k ^ 2 * ε) + 5 * k ^ 2 * ε ^ 2 := by
          gcongr
      _ = (773 / 25 : ℝ) * k ^ 2 * ε ^ 2 := by ring
  have hdiff_eq : slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2) =
      (4 / 3 : ℝ) * (ε ^ 2 * D - 3) / D := by
    rw [slowClosureB_eq hε k]
    change -4 / D - (-(4 / 3 : ℝ) * ε ^ 2) = (4 / 3 : ℝ) * (ε ^ 2 * D - 3) / D
    field_simp [hD_pos.ne']
    ring
  rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_of_pos hD_pos]
  calc
    (4 / 3 : ℝ) * |ε ^ 2 * D - 3| / D
        ≤ ((4 / 3 : ℝ) * ((773 / 25 : ℝ) * k ^ 2 * ε ^ 2)) / (25 / (27 * ε ^ 2)) := by
          gcongr
    _ = (27828 / 625 : ℝ) * k ^ 2 * ε ^ 4 := by
        field_simp [hε.ne']
        ring

/-- `slowClosureB ε k - (-(4 / 3) * ε ^ 2) = O(ε ^ 4)` as `ε → 0⁺` for any `k : ℝ`. -/
theorem slowClosureB_isBigO (k : ℝ) :
    (fun ε ↦ slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 4) := by
  refine Asymptotics.IsBigO.of_bound ((27828 / 625 : ℝ) * k ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε 4)]
  exact slowClosureB_sub_neg_four_thirds_bound hε k

/-- `slowClosureB ε k - (-(4 / 3) * ε ^ 2) = O(ε ^ 3)` as `ε → 0⁺` for any `k : ℝ`. -/
theorem slowClosureB_isBigO_cube (k : ℝ) :
    (fun ε ↦ slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  refine (slowClosureB_isBigO k).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 4),
    abs_of_pos (pow_pos hε.1 3), one_mul]
  calc
    ε ^ 4 = ε ^ 3 * ε := by ring
    _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε.2.le (pow_nonneg hε.1.le 3)
    _ = ε ^ 3 := mul_one _

/-- Explicit small-`ε` error bound for `slowClosureA`:
`|slowClosureA ε k - (-(4 / 3) * ε)| ≤ (39492 / 625) * k ^ 2 * ε ^ 3`
for all `0 < ε` and `k : ℝ`. -/
theorem slowClosureA_sub_neg_four_thirds_bound {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    |slowClosureA ε k - (-(4 / 3 : ℝ) * ε)| ≤ (39492 / 625 : ℝ) * k ^ 2 * ε ^ 3 := by
  set δ := lambdaDiff ε k + ε⁻¹
  have hb := lambdaDiff_add_inv_bounds hε k
  have hdiff_eq : slowClosureA ε k - (-(4 / 3 : ℝ) * ε) =
      ε⁻¹ * (slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)) - δ * slowClosureB ε k := by
    rw [slowClosureA_eq_neg_lambdaDiff_mul_slowClosureB hε k]
    have hlam : -lambdaDiff ε k = ε⁻¹ - δ := by dsimp only [δ]; ring
    rw [hlam]
    field_simp [hε.ne']
    ring
  rw [hdiff_eq]
  have hB_err := slowClosureB_sub_neg_four_thirds_bound hε k
  have hB_abs := slowClosureB_abs_le hε k
  calc
    |ε⁻¹ * (slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)) - δ * slowClosureB ε k|
        ≤ |ε⁻¹ * (slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2))| + |δ * slowClosureB ε k| :=
          abs_sub _ _
    _ = ε⁻¹ * |slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)| + |δ| * |slowClosureB ε k| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    _ ≤ ε⁻¹ * ((27828 / 625 : ℝ) * k ^ 2 * ε ^ 4) +
          ((108 / 25 : ℝ) * k ^ 2 * ε) * ((108 / 25 : ℝ) * ε ^ 2) := by
          rw [abs_of_nonneg hb.1]
          gcongr
          exact hb.2
    _ = (39492 / 625 : ℝ) * k ^ 2 * ε ^ 3 := by
          field_simp [hε.ne']
          ring

/-- `slowClosureA ε k - (-(4 / 3) * ε) = O(ε ^ 3)` as `ε → 0⁺` for any `k : ℝ`. -/
theorem slowClosureA_isBigO (k : ℝ) :
    (fun ε ↦ slowClosureA ε k - (-(4 / 3 : ℝ) * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) := by
  refine Asymptotics.IsBigO.of_bound ((39492 / 625 : ℝ) * k ^ 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε 3)]
  exact slowClosureA_sub_neg_four_thirds_bound hε k

/-- `slowClosureA ε k - (-(4 / 3) * ε) = O(ε ^ 2)` as `ε → 0⁺` for any `k : ℝ`. -/
theorem slowClosureA_isBigO_sq (k : ℝ) :
    (fun ε ↦ slowClosureA ε k - (-(4 / 3 : ℝ) * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  refine (slowClosureA_isBigO k).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 3),
    abs_of_pos (pow_pos hε.1 2), one_mul]
  calc
    ε ^ 3 = ε ^ 2 * ε := by ring
    _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε.2.le (pow_nonneg hε.1.le 2)
    _ = ε ^ 2 := mul_one _

/-- Small-`ε` Chapman--Enskog stress asymptotics on the slow manifold: for fixed `k : ℝ` and
`pHat uHat : ℂ`, the exact slow-manifold stress deviates from
`-(4 / 3) * ε * Complex.I * k * uHat + (4 / 3) * ε ^ 2 * k ^ 2 * pHat` by `O(ε ^ 3)` as
`ε → 0⁺`. -/
theorem slowClosure_stress_chapmanEnskog_isBigO (k : ℝ) (pHat uHat : ℂ) :
    (fun ε ↦
      (Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * uHat -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * pHat) -
      (-(4 / 3 : ℂ) * (ε : ℂ) * Complex.I * (k : ℂ) * uHat +
        (4 / 3 : ℂ) * (ε : ℂ) ^ 2 * (k : ℂ) ^ 2 * pHat)) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 3) := by
  refine Asymptotics.IsBigO.of_bound
    ((39492 / 625 : ℝ) * k ^ 2 * ‖Complex.I * (k : ℂ) * uHat‖ +
      (27828 / 625 : ℝ) * k ^ 2 * ‖(k : ℂ) ^ 2 * pHat‖) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hid : (Complex.I * (k : ℂ) * (slowClosureA ε k : ℂ) * uHat -
        (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ) * pHat) -
      (-(4 / 3 : ℂ) * (ε : ℂ) * Complex.I * (k : ℂ) * uHat +
        (4 / 3 : ℂ) * (ε : ℂ) ^ 2 * (k : ℂ) ^ 2 * pHat) =
      Complex.I * (k : ℂ) * uHat * ((slowClosureA ε k - (-(4 / 3 : ℝ) * ε) : ℝ) : ℂ) -
        (k : ℂ) ^ 2 * pHat * ((slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hid, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 3)]
  have hA := slowClosureA_sub_neg_four_thirds_bound hε.1 k
  have hB := slowClosureB_sub_neg_four_thirds_bound hε.1 k
  have hε4 : ε ^ 4 ≤ ε ^ 3 := by
    calc
      ε ^ 4 = ε ^ 3 * ε := by ring
      _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε.2.le (pow_nonneg hε.1.le 3)
      _ = ε ^ 3 := mul_one _
  calc
    ‖Complex.I * (k : ℂ) * uHat * ((slowClosureA ε k - (-(4 / 3 : ℝ) * ε) : ℝ) : ℂ) -
        (k : ℂ) ^ 2 * pHat * ((slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2) : ℝ) : ℂ)‖
        ≤ ‖Complex.I * (k : ℂ) * uHat * ((slowClosureA ε k - (-(4 / 3 : ℝ) * ε) : ℝ) : ℂ)‖ +
            ‖(k : ℂ) ^ 2 * pHat * ((slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2) : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
    _ = ‖Complex.I * (k : ℂ) * uHat‖ * |slowClosureA ε k - (-(4 / 3 : ℝ) * ε)| +
          ‖(k : ℂ) ^ 2 * pHat‖ * |slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)| := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖Complex.I * (k : ℂ) * uHat‖ * ((39492 / 625 : ℝ) * k ^ 2 * ε ^ 3) +
          ‖(k : ℂ) ^ 2 * pHat‖ * ((27828 / 625 : ℝ) * k ^ 2 * ε ^ 4) := by
          gcongr
    _ ≤ ‖Complex.I * (k : ℂ) * uHat‖ * ((39492 / 625 : ℝ) * k ^ 2 * ε ^ 3) +
          ‖(k : ℂ) ^ 2 * pHat‖ * ((27828 / 625 : ℝ) * k ^ 2 * ε ^ 3) := by
          gcongr
    _ = ((39492 / 625 : ℝ) * k ^ 2 * ‖Complex.I * (k : ℂ) * uHat‖ +
          (27828 / 625 : ℝ) * k ^ 2 * ‖(k : ℂ) ^ 2 * pHat‖) * ε ^ 3 := by ring

end SlowClosureAsymptotics

/-! ### 3. Convergence of Slow Hydrodynamics to Euler and Navier--Stokes -/

section HydrodynamicConvergence

/-- Global entrywise bound on `slowHydroMatrix ε k - eulerMatrix k` for all `0 < ε` and
`k : ℝ`. -/
theorem slowHydroMatrix_sub_eulerMatrix_bound_pos {ε : ℝ} (hε : 0 < ε) (k : ℝ) (i j : Fin 2) :
    ‖(slowHydroMatrix ε k - eulerMatrix k) i j‖ ≤
      (108 / 25 : ℝ) * (|k| ^ 3 * ε ^ 2 + k ^ 2 * ε) := by
  have hA := slowClosureA_abs_le hε k
  have hB := slowClosureB_abs_le hε k
  have hnonneg : 0 ≤ (108 / 25 : ℝ) * (|k| ^ 3 * ε ^ 2 + k ^ 2 * ε) := by positivity
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, slowHydroMatrix_apply, eulerMatrix_apply,
      Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · simpa only [sub_zero, norm_zero] using hnonneg
  · simpa only [sub_self, norm_zero] using hnonneg
  · have hid : -(Complex.I * (k : ℂ) * (1 - (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ))) -
        -(Complex.I * (k : ℂ)) = Complex.I * (k : ℂ) ^ 3 * (slowClosureB ε k : ℂ) := by ring
    rw [hid, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      |k| ^ 3 * |slowClosureB ε k| ≤ |k| ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg (abs_nonneg k) 3)
      _ ≤ (108 / 25 : ℝ) * (|k| ^ 3 * ε ^ 2 + k ^ 2 * ε) := by
        linarith [show 0 ≤ (108 / 25 : ℝ) * k ^ 2 * ε by positivity]
  · rw [sub_zero, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      k ^ 2 * |slowClosureA ε k| ≤ k ^ 2 * ((108 / 25 : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hA (sq_nonneg k)
      _ ≤ (108 / 25 : ℝ) * (|k| ^ 3 * ε ^ 2 + k ^ 2 * ε) := by
        linarith [show 0 ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 by positivity]

/-- Explicit `O(ε)` entrywise bound on `slowHydroMatrix ε k - eulerMatrix k` for `0 < ε ≤ 1`. -/
theorem slowHydroMatrix_sub_eulerMatrix_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℝ)
    (i j : Fin 2) :
    ‖(slowHydroMatrix ε k - eulerMatrix k) i j‖ ≤
      (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε := by
  have hpos := slowHydroMatrix_sub_eulerMatrix_bound_pos hε k i j
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  calc
    ‖(slowHydroMatrix ε k - eulerMatrix k) i j‖
        ≤ (108 / 25 : ℝ) * (|k| ^ 3 * ε ^ 2 + k ^ 2 * ε) := hpos
    _ ≤ (108 / 25 : ℝ) * (|k| ^ 3 * ε + k ^ 2 * ε) := by
        gcongr
    _ = (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε := by ring

/-- Global entrywise bound on `slowHydroMatrix ε k - navierStokesMatrix ε k` for all `0 < ε` and
`k : ℝ`. -/
theorem slowHydroMatrix_sub_navierStokesMatrix_bound_pos {ε : ℝ} (hε : 0 < ε) (k : ℝ)
    (i j : Fin 2) :
    ‖(slowHydroMatrix ε k - navierStokesMatrix ε k) i j‖ ≤
      (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
  have hB := slowClosureB_abs_le hε k
  have hA := slowClosureA_sub_neg_four_thirds_bound hε k
  have hnonneg : 0 ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
    positivity
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, slowHydroMatrix_apply, navierStokesMatrix_apply,
      Fin.zero_eta, Fin.isValue, Fin.mk_one]
  · simpa only [sub_zero, norm_zero] using hnonneg
  · simpa only [sub_self, norm_zero] using hnonneg
  · have hid : -(Complex.I * (k : ℂ) * (1 - (k : ℂ) ^ 2 * (slowClosureB ε k : ℂ))) -
        -(Complex.I * (k : ℂ)) = Complex.I * (k : ℂ) ^ 3 * (slowClosureB ε k : ℂ) := by ring
    rw [hid, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    calc
      |k| ^ 3 * |slowClosureB ε k| ≤ |k| ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hB (pow_nonneg (abs_nonneg k) 3)
      _ ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
        linarith [show 0 ≤ (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 by positivity]
  · have hid : (k : ℂ) ^ 2 * (slowClosureA ε k : ℂ) -
        -((4 / 3 : ℂ) * (ε : ℂ) * (k : ℂ) ^ 2) =
        (k : ℂ) ^ 2 * ((slowClosureA ε k - (-(4 / 3 : ℝ) * ε) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      k ^ 2 * |slowClosureA ε k - (-(4 / 3 : ℝ) * ε)|
          ≤ k ^ 2 * ((39492 / 625 : ℝ) * k ^ 2 * ε ^ 3) :=
            mul_le_mul_of_nonneg_left hA (sq_nonneg k)
      _ ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 := by
        linarith [show 0 ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 by positivity]

/-- Explicit `O(ε ^ 2)` entrywise bound on `slowHydroMatrix ε k - navierStokesMatrix ε k` for
`0 < ε ≤ 1`. -/
theorem slowHydroMatrix_sub_navierStokesMatrix_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℝ)
    (i j : Fin 2) :
    ‖(slowHydroMatrix ε k - navierStokesMatrix ε k) i j‖ ≤
      ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2 := by
  have hpos := slowHydroMatrix_sub_navierStokesMatrix_bound_pos hε k i j
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by
    calc
      ε ^ 3 = ε ^ 2 * ε := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  calc
    ‖(slowHydroMatrix ε k - navierStokesMatrix ε k) i j‖
        ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 3 := hpos
    _ ≤ (108 / 25 : ℝ) * |k| ^ 3 * ε ^ 2 + (39492 / 625 : ℝ) * k ^ 4 * ε ^ 2 := by
        gcongr
    _ = ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2 := by ring

section MatrixL2OpNorm

open scoped Matrix.Norms.L2Operator

private lemma norm_one_matrix_le {n : ℕ} : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro _
  simp

private lemma l2_opNorm_le_of_entry_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) : ‖A‖ ≤ (n : ℝ) * C := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
  rw [Matrix.cstar_norm_def]
  change ‖T‖ ≤ (n : ℝ) * C
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin n, ‖(T x).ofLp i‖ ^ 2 ≤ C ^ 2 * (n : ℝ) * ‖x‖ ^ 2 := fun i ↦ by
    have hsum1 : ‖(T x).ofLp i‖ ≤ C * ∑ j : Fin n, ‖x.ofLp j‖ := by
      dsimp only [T]
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      calc
        ‖∑ j : Fin n, A i j * x.ofLp j‖
            ≤ ∑ j : Fin n, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖A i j‖ * ‖x.ofLp j‖ := by simp only [norm_mul]
        _ ≤ ∑ j : Fin n, C * ‖x.ofLp j‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
        _ = C * ∑ j : Fin n, ‖x.ofLp j‖ := by rw [← Finset.mul_sum]
    have hcs : (∑ j : Fin n, ‖x.ofLp j‖) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, PiLp.norm_sq_eq_of_L2] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x.ofLp j‖))
    calc
      ‖(T x).ofLp i‖ ^ 2
          ≤ (C * ∑ j : Fin n, ‖x.ofLp j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum1 2
      _ = C ^ 2 * (∑ j : Fin n, ‖x.ofLp j‖) ^ 2 := by ring
      _ ≤ C ^ 2 * ((n : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = C ^ 2 * (n : ℝ) * ‖x‖ ^ 2 := by ring
  calc
    ∑ i : Fin n, ‖(T x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (C ^ 2 * (n : ℝ) * ‖x‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * (C ^ 2 * (n : ℝ) * ‖x‖ ^ 2) := by simp
    _ = ((n : ℝ) * C * ‖x‖) ^ 2 := by ring

private lemma l2_opNorm_mulVec_pi_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖A *ᵥ v‖ ≤ Real.sqrt n * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h1 : ‖(A *ᵥ v) i‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ :=
    PiLp.norm_apply_le (p := 2) (β := fun _ : Fin n ↦ ℂ) (WithLp.toLp 2 (A *ᵥ v)) i
  have h2 : ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖A‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ :=
    Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ Real.sqrt n * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      ∑ j : Fin n, ‖v j‖ ^ 2
          ≤ ∑ _j : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg (v j)) (norm_le_pi_norm v j) 2
      _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
  exact h1.trans (h2.trans (by
    rw [mul_comm (Real.sqrt n), mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (norm_nonneg A)))

/-- Operator-norm bound `‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖` for any `n × n` complex matrix
under `Matrix.Norms.L2Operator`. -/
theorem norm_exp_matrix_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ : ℝ) • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hnsum : Summable fun k : ℕ ↦ ‖((k.factorial : ℝ)⁻¹ : ℝ) • A ^ k‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have htsum_eq : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℝ) • A ^ k :=
    hsum.tsum_eq.symm
  have hreal_exp : Real.exp ‖A‖ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    rfl
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℝ)⁻¹ : ℝ) • A ^ k‖ ≤ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k :=
    fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
        cases k with
        | zero => simpa only [pow_zero] using norm_one_matrix_le
        | succ m => exact norm_pow_le' A (Nat.succ_pos m)
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hreal_sum : Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ‖A‖ ^ k := by
    simpa only [smul_eq_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖ :
        Summable fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • ‖A‖ ^ k)
  rw [htsum_eq, hreal_exp]
  exact (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hterm hreal_sum)

private lemma ofReal_hasDerivAt' (t : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

/-- General Duhamel matrix-exponential perturbation inequality under `Matrix.Norms.L2Operator`:
for any `A B : Matrix (Fin n) (Fin n) ℂ` and `t ≥ 0`,
`‖NormedSpace.exp (t • A) - NormedSpace.exp (t • B)‖ ≤
t * ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖)`. -/
theorem norm_exp_smul_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • A) - NormedSpace.exp (t • B)‖ ≤
      t * ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖) := by
  let g : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s ↦ NormedSpace.exp ((t - s) • A) * NormedSpace.exp (s • B)
  let g' : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun s ↦ NormedSpace.exp ((t - s) • A) * (B - A) * NormedSpace.exp (s • B)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have hleft_c : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • A))
        (NormedSpace.exp (((t - s : ℝ) : ℂ) • A) * A) ((t - s : ℝ) : ℂ) :=
      hasDerivAt_exp_smul_const (𝕂 := ℂ) A ((t - s : ℝ) : ℂ)
    have hsub_c : HasDerivAt (fun r : ℝ ↦ ((t - r : ℝ) : ℂ)) (-1 : ℂ) s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ t - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul, mul_one,
        Complex.ofReal_neg, Complex.ofReal_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsub
    have hleft : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((t - r) • A))
        (-(NormedSpace.exp ((t - s) • A) * A)) s := by
      have hc := hleft_c.scomp s hsub_c
      simpa only [Function.comp_def, Complex.coe_smul, smul_neg, neg_smul, one_smul] using hc
    have hright_c : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • B))
        (B * NormedSpace.exp ((s : ℂ) • B)) (s : ℂ) :=
      hasDerivAt_exp_smul_const' (𝕂 := ℂ) B (s : ℂ)
    have hright : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B))
        (B * NormedSpace.exp (s • B)) s := by
      simpa only [Function.comp_def, Complex.coe_smul, one_smul] using
        hright_c.scomp s (ofReal_hasDerivAt' s)
    refine (hleft.mul hright).congr_deriv ?_
    dsimp only [g']
    noncomm_ring
  have hbound : ∀ s ∈ Set.Ico 0 t,
      ‖g' s‖ ≤ ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖) := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    have h1 : ‖NormedSpace.exp ((t - s) • A)‖ ≤ Real.exp ((t - s) * max ‖A‖ ‖B‖) := by
      calc
        ‖NormedSpace.exp ((t - s) • A)‖ ≤ Real.exp ‖(t - s) • A‖ := norm_exp_matrix_le _
        _ = Real.exp ((t - s) * ‖A‖) := by
            rw [norm_smul, Real.norm_of_nonneg hts]
        _ ≤ Real.exp ((t - s) * max ‖A‖ ‖B‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hts)
    have h2 : ‖NormedSpace.exp (s • B)‖ ≤ Real.exp (s * max ‖A‖ ‖B‖) := by
      calc
        ‖NormedSpace.exp (s • B)‖ ≤ Real.exp ‖s • B‖ := norm_exp_matrix_le _
        _ = Real.exp (s * ‖B‖) := by
            rw [norm_smul, Real.norm_of_nonneg hs0]
        _ ≤ Real.exp (s * max ‖A‖ ‖B‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
    have hmul : ‖g' s‖ ≤
        ‖NormedSpace.exp ((t - s) • A)‖ * ‖B - A‖ * ‖NormedSpace.exp (s • B)‖ := by
      dsimp only [g']
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    refine hmul.trans ?_
    calc
      ‖NormedSpace.exp ((t - s) • A)‖ * ‖B - A‖ * ‖NormedSpace.exp (s • B)‖
          ≤ Real.exp ((t - s) * max ‖A‖ ‖B‖) * ‖B - A‖ * Real.exp (s * max ‖A‖ ‖B‖) := by
            gcongr
      _ = ‖A - B‖ * (Real.exp ((t - s) * max ‖A‖ ‖B‖) * Real.exp (s * max ‖A‖ ‖B‖)) := by
            rw [norm_sub_rev]; ring
      _ = ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖) := by
            rw [← Real.exp_add]
            congr 2
            ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound t (Set.right_mem_Icc.mpr ht)
  have hg0 : g 0 = NormedSpace.exp (t • A) := by
    simp only [g, sub_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have hgt : g t = NormedSpace.exp (t • B) := by
    simp only [g, sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [hg0, hgt, norm_sub_rev, sub_zero] at hmvt
  calc
    ‖NormedSpace.exp (t • A) - NormedSpace.exp (t • B)‖
        ≤ ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖) * t := hmvt
    _ = t * ‖A - B‖ * Real.exp (t * max ‖A‖ ‖B‖) := by ring

/-- `slowHydroMatrix ε k - eulerMatrix k = O(ε)` as `ε → 0⁺` in operator norm. -/
theorem slowHydroMatrix_sub_eulerMatrix_isBigO (k : ℝ) :
    (fun ε ↦ slowHydroMatrix ε k - eulerMatrix k) =O[𝓝[>] 0] (fun ε ↦ ε) := by
  refine Asymptotics.IsBigO.of_bound (2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2))) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  rw [Real.norm_eq_abs, abs_of_pos hε0]
  have hmat := l2_opNorm_le_of_entry_le (A := slowHydroMatrix ε k - eulerMatrix k)
    (by positivity : 0 ≤ (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε)
    (slowHydroMatrix_sub_eulerMatrix_bound hε0 hε.2.le k)
  simpa only [Nat.cast_ofNat, mul_assoc] using hmat

/-- `slowHydroMatrix ε k - navierStokesMatrix ε k = O(ε ^ 2)` as `ε → 0⁺` in operator norm. -/
theorem slowHydroMatrix_sub_navierStokesMatrix_isBigO (k : ℝ) :
    (fun ε ↦ slowHydroMatrix ε k - navierStokesMatrix ε k) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  refine Asymptotics.IsBigO.of_bound
    (2 * ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε0)]
  have hmat := l2_opNorm_le_of_entry_le (A := slowHydroMatrix ε k - navierStokesMatrix ε k)
    (by positivity : 0 ≤ ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2)
    (slowHydroMatrix_sub_navierStokesMatrix_bound hε0 hε.2.le k)
  simpa only [Nat.cast_ofNat, mul_assoc] using hmat

private lemma slowHydroMatrix_norm_le_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (k : ℝ) :
    ‖slowHydroMatrix ε k‖ ≤ ‖eulerMatrix k‖ + 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) := by
  have hε0 : 0 < ε := hε.1
  have hsub : ‖slowHydroMatrix ε k - eulerMatrix k‖ ≤
      2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) := by
    have h1 := l2_opNorm_le_of_entry_le (A := slowHydroMatrix ε k - eulerMatrix k)
      (by positivity : 0 ≤ (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε)
      (slowHydroMatrix_sub_eulerMatrix_bound hε0 hε.2.le k)
    have hmul : (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε ≤
        (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hε.2.le (by positivity)
    linarith
  calc
    ‖slowHydroMatrix ε k‖ = ‖eulerMatrix k + (slowHydroMatrix ε k - eulerMatrix k)‖ := by
      congr 1; abel
    _ ≤ ‖eulerMatrix k‖ + ‖slowHydroMatrix ε k - eulerMatrix k‖ := norm_add_le _ _
    _ ≤ ‖eulerMatrix k‖ + 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) := by linarith

private lemma navierStokesMatrix_norm_le_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) (k : ℝ) :
    ‖navierStokesMatrix ε k‖ ≤ ‖eulerMatrix k‖ + 2 * ((4 / 3 : ℝ) * k ^ 2) := by
  have hε0 : 0 < ε := hε.1
  have hnonneg : 0 ≤ (4 / 3 : ℝ) * k ^ 2 := by positivity
  have hentry : ∀ i j : Fin 2, ‖(navierStokesMatrix ε k - eulerMatrix k) i j‖ ≤
      (4 / 3 : ℝ) * k ^ 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, navierStokesMatrix_apply, eulerMatrix_apply,
        Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · simpa only [sub_zero, norm_zero] using hnonneg
    · simpa only [sub_self, norm_zero] using hnonneg
    · simpa only [sub_self, norm_zero] using hnonneg
    · rw [sub_zero, norm_neg, norm_mul, norm_mul]
      have h43 : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by norm_num
      rw [h43, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc
        4 / 3 * ε * k ^ 2 = (4 / 3 : ℝ) * k ^ 2 * ε := by ring
        _ ≤ (4 / 3 : ℝ) * k ^ 2 * 1 := mul_le_mul_of_nonneg_left hε.2.le (by positivity)
        _ = (4 / 3 : ℝ) * k ^ 2 := mul_one _
  have hsub := l2_opNorm_le_of_entry_le (A := navierStokesMatrix ε k - eulerMatrix k)
    hnonneg hentry
  calc
    ‖navierStokesMatrix ε k‖ = ‖eulerMatrix k + (navierStokesMatrix ε k - eulerMatrix k)‖ := by
      congr 1; abel
    _ ≤ ‖eulerMatrix k‖ + ‖navierStokesMatrix ε k - eulerMatrix k‖ := norm_add_le _ _
    _ ≤ ‖eulerMatrix k‖ + 2 * ((4 / 3 : ℝ) * k ^ 2) := by
      have hsub' : ‖navierStokesMatrix ε k - eulerMatrix k‖ ≤ 2 * ((4 / 3 : ℝ) * k ^ 2) := by
        simpa only [Nat.cast_ofNat] using hsub
      linarith

/-- Solution representation `w t = NormedSpace.exp (t • M) *ᵥ w 0` for any constant-coefficient
linear ODE `w'(t) = M *ᵥ w(t)`. -/
theorem ode_eq_exp_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {w : ℝ → Fin n → ℂ}
    (hw : ∀ t : ℝ, HasDerivAt w (M *ᵥ w t) t) (t : ℝ) :
    w t = NormedSpace.exp (t • M) *ᵥ w 0 := by
  let mulVecCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ A *ᵥ v
            map_add' := fun u v ↦ Matrix.mulVec_add A u v
            map_smul' := fun r v ↦ by
              ext i
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_left_comm] }
        map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by
          ext v i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.real_smul, mul_assoc] }
  let z : ℝ → Fin n → ℂ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ w s
  have hderiv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have hE_c : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • (-M)))
        (NormedSpace.exp ((s : ℂ) • (-M)) * (-M)) (s : ℂ) :=
      hasDerivAt_exp_smul_const (-M) (s : ℂ)
    have hE : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • M))
        (NormedSpace.exp ((-s) • M) * (-M)) s := by
      simpa only [Function.comp_def, Complex.coe_smul, smul_neg, neg_smul, one_smul] using
        hE_c.scomp s (ofReal_hasDerivAt' s)
    refine ((mulVecCLM.hasFDerivAt.comp_hasDerivAt s hE).clm_apply (hw s)).congr_deriv ?_
    change (NormedSpace.exp ((-s) • M) * (-M)) *ᵥ w s +
        NormedSpace.exp ((-s) • M) *ᵥ (M *ᵥ w s) = 0
    rw [Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  have hz0 : z 0 = w 0 := by
    simp only [z, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hz0] at hconst
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    have hcomm : Commute (t • M) ((-t) • M) := ((Commute.refl M).smul_left t).smul_right (-t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    w t = (NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M)) *ᵥ w t := by
          rw [hexp_inv, Matrix.one_mulVec]
    _ = NormedSpace.exp (t • M) *ᵥ z t := by rw [← Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (t • M) *ᵥ w 0 := by rw [hconst]

/-- `O(ε)` trajectory convergence of the reduced `2 × 2` slow hydrodynamic flow to the Euler flow
on finite time `t ≥ 0`. -/
theorem slowHydro_euler_trajectory_isBigO (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (w₀ : Fin 2 → ℂ) :
    (fun ε ↦ NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
        NormedSpace.exp (t • eulerMatrix k) *ᵥ w₀) =O[𝓝[>] 0] (fun ε ↦ ε) := by
  let M : ℝ := ‖eulerMatrix k‖ + 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2))
  let C : ℝ := Real.sqrt 2 *
      (t * (2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2))) * Real.exp (t * M)) * ‖w₀‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hmat : ‖slowHydroMatrix ε k - eulerMatrix k‖ ≤
      2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) * ε := by
    simpa only [Nat.cast_ofNat, mul_assoc] using
      l2_opNorm_le_of_entry_le (A := slowHydroMatrix ε k - eulerMatrix k)
        (by positivity : 0 ≤ (108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2) * ε)
        (slowHydroMatrix_sub_eulerMatrix_bound hε0 hε.2.le k)
  have hmax : max ‖slowHydroMatrix ε k‖ ‖eulerMatrix k‖ ≤ M :=
    max_le (slowHydroMatrix_norm_le_Ioo hε k)
      (by
        dsimp only [M]
        linarith [show 0 ≤ 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) by positivity])
  have hexp := norm_exp_smul_sub_le (slowHydroMatrix ε k) (eulerMatrix k) ht
  have hvec : ‖NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
      NormedSpace.exp (t • eulerMatrix k) *ᵥ w₀‖ ≤
      Real.sqrt 2 * ‖NormedSpace.exp (t • slowHydroMatrix ε k) -
        NormedSpace.exp (t • eulerMatrix k)‖ * ‖w₀‖ := by
    rw [← Matrix.sub_mulVec]
    simpa only [Nat.cast_ofNat] using l2_opNorm_mulVec_pi_le _ w₀
  rw [Real.norm_eq_abs, abs_of_pos hε0]
  calc
    ‖NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
        NormedSpace.exp (t • eulerMatrix k) *ᵥ w₀‖
        ≤ Real.sqrt 2 * (t * ‖slowHydroMatrix ε k - eulerMatrix k‖ *
            Real.exp (t * max ‖slowHydroMatrix ε k‖ ‖eulerMatrix k‖)) * ‖w₀‖ := by
          refine hvec.trans ?_
          gcongr
    _ ≤ Real.sqrt 2 * (t * (2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) * ε) *
          Real.exp (t * M)) * ‖w₀‖ := by
          gcongr
    _ = C * ε := by dsimp only [C]; ring

/-- `O(ε ^ 2)` trajectory convergence of the reduced `2 × 2` slow hydrodynamic flow to the
Navier--Stokes flow on finite time `t ≥ 0`. -/
theorem slowHydro_navierStokes_trajectory_isBigO (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (w₀ : Fin 2 → ℂ) :
    (fun ε ↦ NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
        NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w₀) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  let M : ℝ := ‖eulerMatrix k‖ + 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) +
      2 * ((4 / 3 : ℝ) * k ^ 2)
  let C : ℝ := Real.sqrt 2 * (t * (2 * ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4)) *
      Real.exp (t * M)) * ‖w₀‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  have hε0 : 0 < ε := hε.1
  have hmat : ‖slowHydroMatrix ε k - navierStokesMatrix ε k‖ ≤
      2 * ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2 := by
    simpa only [Nat.cast_ofNat, mul_assoc] using
      l2_opNorm_le_of_entry_le (A := slowHydroMatrix ε k - navierStokesMatrix ε k)
        (by positivity : 0 ≤ ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2)
        (slowHydroMatrix_sub_navierStokesMatrix_bound hε0 hε.2.le k)
  have hmax : max ‖slowHydroMatrix ε k‖ ‖navierStokesMatrix ε k‖ ≤ M := by
    refine max_le ?_ ?_
    · exact (slowHydroMatrix_norm_le_Ioo hε k).trans
        (by dsimp only [M]; linarith [show 0 ≤ 2 * ((4 / 3 : ℝ) * k ^ 2) by positivity])
    · exact (navierStokesMatrix_norm_le_Ioo hε k).trans
        (by
          dsimp only [M]
          linarith [show 0 ≤ 2 * ((108 / 25 : ℝ) * (|k| ^ 3 + k ^ 2)) by positivity])
  have hexp := norm_exp_smul_sub_le (slowHydroMatrix ε k) (navierStokesMatrix ε k) ht
  have hvec : ‖NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
      NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w₀‖ ≤
      Real.sqrt 2 * ‖NormedSpace.exp (t • slowHydroMatrix ε k) -
        NormedSpace.exp (t • navierStokesMatrix ε k)‖ * ‖w₀‖ := by
    rw [← Matrix.sub_mulVec]
    simpa only [Nat.cast_ofNat] using l2_opNorm_mulVec_pi_le _ w₀
  rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hε0)]
  calc
    ‖NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
        NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w₀‖
        ≤ Real.sqrt 2 * (t * ‖slowHydroMatrix ε k - navierStokesMatrix ε k‖ *
            Real.exp (t * max ‖slowHydroMatrix ε k‖ ‖navierStokesMatrix ε k‖)) * ‖w₀‖ := by
          refine hvec.trans ?_
          gcongr
    _ ≤ Real.sqrt 2 * (t * (2 * ((108 / 25 : ℝ) * |k| ^ 3 + (39492 / 625 : ℝ) * k ^ 4) * ε ^ 2) *
          Real.exp (t * M)) * ‖w₀‖ := by
          gcongr
    _ = C * ε ^ 2 := by dsimp only [C]; ring

end MatrixL2OpNorm

/-- Solution representation `w t = NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w 0` for any
`IsSlowHydroODESolution ε k w`. -/
theorem isSlowHydroODESolution_eq_exp_mulVec (ε k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw : IsSlowHydroODESolution ε k w) (t : ℝ) :
    w t = NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w 0 :=
  ode_eq_exp_mulVec (slowHydroMatrix ε k) ((isSlowHydroODESolution_def ε k w).mp hw) t

/-- Solution representation `w t = NormedSpace.exp (t • eulerMatrix k) *ᵥ w 0` for any
`IsEulerFreqODESolution k w`. -/
theorem isEulerFreqODESolution_eq_exp_mulVec (k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw : IsEulerFreqODESolution k w) (t : ℝ) :
    w t = NormedSpace.exp (t • eulerMatrix k) *ᵥ w 0 :=
  ode_eq_exp_mulVec (eulerMatrix k) ((isEulerFreqODESolution_def k w).mp hw) t

/-- Solution representation `w t = NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w 0` for any
`IsNavierStokesFreqODESolution ε k w`. -/
theorem isNavierStokesFreqODESolution_eq_exp_mulVec (ε k : ℝ) {w : ℝ → Fin 2 → ℂ}
    (hw : IsNavierStokesFreqODESolution ε k w) (t : ℝ) :
    w t = NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w 0 :=
  ode_eq_exp_mulVec (navierStokesMatrix ε k) ((isNavierStokesFreqODESolution_def ε k w).mp hw) t

/-- Pointwise convergence of the reduced `2 × 2` slow hydrodynamic trajectory to the Euler
trajectory as `ε → 0⁺` for any fixed `k : ℝ`, `t ≥ 0`, and initial state `w₀`. -/
theorem slowHydro_tendsto_euler_trajectory (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (w₀ : Fin 2 → ℂ) :
    Filter.Tendsto (fun ε ↦ NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀) (𝓝[>] 0)
      (nhds (NormedSpace.exp (t • eulerMatrix k) *ᵥ w₀)) :=
  tendsto_sub_nhds_zero_iff.mp
    ((slowHydro_euler_trajectory_isBigO k ht w₀).trans_tendsto continuous_id.continuousWithinAt)

end HydrodynamicConvergence

/-! ### 4. Generic Exponential Convergence to `slowManifold` as `t → ∞` -/

section SlowManifoldAttraction

/-- Exact time evolution of the fast spectral projection along any `IsGradFreqODESolution ε k y`
for `0 < ε` and `k ≠ 0`. -/
theorem fastProj_gradFreq_eq {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) {y : ℝ → Fin 3 → ℂ}
    (hy : IsGradFreqODESolution ε k y) (t : ℝ) :
    fastProj ε k (y t) = Complex.exp ((t : ℂ) * (lambdaDiff ε k : ℂ)) • fastProj ε k (y 0) := by
  rw [isGradFreqODESolution_eq_exp_mulVec ε k hy t,
    fastProj_exp_smul_gradMatrix_mulVec hε hk t (y 0),
    fastProj_def, Matrix.mulVec_smul, exp_smul_gradMatrix_mulVec_eigVec hε hk t 2, gradMode_two,
    smul_smul, smul_smul, mul_comm]

/-- Exact norm identity
`‖fastProj ε k (y t)‖ = Real.exp (t * lambdaDiff ε k) * ‖fastProj ε k (y 0)‖`
for any `IsGradFreqODESolution ε k y` when `0 < ε` and `k ≠ 0`. -/
theorem norm_fastProj_gradFreq_eq {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) {y : ℝ → Fin 3 → ℂ}
    (hy : IsGradFreqODESolution ε k y) (t : ℝ) :
    ‖fastProj ε k (y t)‖ = Real.exp (t * lambdaDiff ε k) * ‖fastProj ε k (y 0)‖ := by
  rw [fastProj_gradFreq_eq hε hk hy t, norm_smul, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Uniform exponential decay estimate
`‖fastProj ε k (y t)‖ ≤ Real.exp (-(5 / (9 * ε)) * t) * ‖fastProj ε k (y 0)‖`
for `0 < ε`, `k ≠ 0`, `IsGradFreqODESolution ε k y`, and `t ≥ 0`. -/
theorem norm_fastProj_gradFreqFlow_le {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) {y : ℝ → Fin 3 → ℂ}
    (hy : IsGradFreqODESolution ε k y) {t : ℝ} (ht : 0 ≤ t) :
    ‖fastProj ε k (y t)‖ ≤ Real.exp (-(5 / (9 * ε)) * t) * ‖fastProj ε k (y 0)‖ := by
  rw [norm_fastProj_gradFreq_eq hε hk hy t]
  have hlt : lambdaDiff ε k < -(5 / (9 * ε)) := by
    rw [← neg_div]
    exact lambdaDiff_lt_neg_five_ninths hε k
  have hmul : t * lambdaDiff ε k ≤ -(5 / (9 * ε)) * t := by
    have h1 : t * lambdaDiff ε k ≤ t * (-(5 / (9 * ε))) := mul_le_mul_of_nonneg_left hlt.le ht
    linarith
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmul) (norm_nonneg _)

/-- Every `IsGradFreqODESolution ε k y` converges exponentially to `slowManifold ε k` in the sense
that `fastProj ε k (y t) → 0` as `t → ∞`. -/
theorem tendsto_fastProj_gradFreq_atTop {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) {y : ℝ → Fin 3 → ℂ}
    (hy : IsGradFreqODESolution ε k y) :
    Filter.Tendsto (fun t ↦ fastProj ε k (y t)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hneg : -(5 / (9 * ε)) < 0 := neg_lt_zero.mpr (by positivity)
  have hrate : Filter.Tendsto (fun t : ℝ ↦ -(5 / (9 * ε)) * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(5 / (9 * ε)) * t) * ‖fastProj ε k (y 0)‖)
      Filter.atTop (nhds (0 * ‖fastProj ε k (y 0)‖)) :=
    (Real.tendsto_exp_atBot.comp hrate).mul_const _
  rw [zero_mul] at hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_fastProj_gradFreqFlow_le hε hk hy ht

private lemma norm_inv_eigMatrix_pos {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0) :
    open scoped Matrix.Norms.L2Operator in 0 < ‖(eigMatrix ε k)⁻¹‖ := by
  open scoped Matrix.Norms.L2Operator in
  by_contra hle
  push Not at hle
  have h0 : (eigMatrix ε k)⁻¹ = 0 := norm_le_zero_iff.mp hle
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_eigMatrix hε hk)
  have hmul := Matrix.mul_nonsing_inv (eigMatrix ε k) hdet
  rw [h0, Matrix.mul_zero] at hmul
  exact one_ne_zero hmul.symm

/-- Lower exponential bound on `‖slowProj ε k (y t)‖`: whenever `slowProj ε k (y 0) ≠ 0`, there
exists `c > 0` such that `c * Real.exp (t * (lambdaAc ε k).re) ≤ ‖slowProj ε k (y t)‖` for all
`t ≥ 0`. -/
theorem exists_pos_mul_exp_le_norm_slowProj {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : slowProj ε k (y 0) ≠ 0) :
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t → c * Real.exp (t * (lambdaAc ε k).re) ≤ ‖slowProj ε k (y t)‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm_inv_pos : 0 < ‖(eigMatrix ε k)⁻¹‖ := norm_inv_eigMatrix_pos hε hk
  have hcoord_ne : modeCoord ε k (y 0) 0 ≠ 0 ∨ modeCoord ε k (y 0) 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hy0
    rw [slowProj_def, hboth.1, hboth.2, zero_smul, zero_smul, add_zero]
  let m0 : ℝ := max ‖modeCoord ε k (y 0) 0‖ ‖modeCoord ε k (y 0) 1‖
  have hm0_pos : 0 < m0 := by
    rcases hcoord_ne with h0 | h1
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h0) (le_max_left _ _)
    · exact lt_of_lt_of_le (norm_pos_iff.mpr h1) (le_max_right _ _)
  let invNorm : ℝ := Real.sqrt 3 * ‖(eigMatrix ε k)⁻¹‖
  have hinvNorm_pos : 0 < invNorm := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hnorm_inv_pos
  refine ⟨m0 / invNorm, div_pos hm0_pos hinvNorm_pos, fun t _ ↦ ?_⟩
  have hslow : slowProj ε k (y t) =
      (modeCoord ε k (y 0) 0 * Complex.exp ((t : ℂ) * lambdaAc ε k)) • eigVec ε k 0 +
      (modeCoord ε k (y 0) 1 * Complex.exp ((t : ℂ) * lambdaAcConj ε k)) • eigVec ε k 1 := by
    rw [isGradFreqODESolution_eq_exp_mulVec ε k hy t, slowProj_exp_smul_gradMatrix_mulVec hε hk t,
      slowProj_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      exp_smul_gradMatrix_mulVec_eigVec hε hk t 0, exp_smul_gradMatrix_mulVec_eigVec hε hk t 1,
      gradMode_zero, gradMode_one, smul_smul, smul_smul]
  have hmc : modeCoord ε k (slowProj ε k (y t)) =
      (modeCoord ε k (y 0) 0 * Complex.exp ((t : ℂ) * lambdaAc ε k)) • Pi.single 0 1 +
      (modeCoord ε k (y 0) 1 * Complex.exp ((t : ℂ) * lambdaAcConj ε k)) • Pi.single 1 1 := by
    rw [hslow, modeCoord_add, modeCoord_smul, modeCoord_smul, modeCoord_eigVec hε hk 0,
      modeCoord_eigVec hε hk 1]
  have hmc0 : ‖modeCoord ε k (slowProj ε k (y t)) 0‖ =
      ‖modeCoord ε k (y 0) 0‖ * Real.exp (t * (lambdaAc ε k).re) := by
    have h0 := congrFun hmc 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      Fin.reduceEq, mul_one, mul_zero, add_zero] at h0
    rw [h0, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hmc1 : ‖modeCoord ε k (slowProj ε k (y t)) 1‖ =
      ‖modeCoord ε k (y 0) 1‖ * Real.exp (t * (lambdaAc ε k).re) := by
    have h1 := congrFun hmc 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.reduceEq,
      ↓reduceIte, mul_zero, mul_one, zero_add] at h1
    rw [h1, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, lambdaAcConj_re, ← lambdaAc_re]
  have hlb_mc : m0 * Real.exp (t * (lambdaAc ε k).re) ≤ ‖modeCoord ε k (slowProj ε k (y t))‖ := by
    rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le]
    refine max_le ?_ ?_
    · rw [← hmc0]; exact norm_le_pi_norm _ 0
    · rw [← hmc1]; exact norm_le_pi_norm _ 1
  have hub_mc : ‖modeCoord ε k (slowProj ε k (y t))‖ ≤ invNorm * ‖slowProj ε k (y t)‖ := by
    rw [modeCoord_def]
    simpa only [invNorm, Nat.cast_ofNat] using l2_opNorm_mulVec_pi_le (eigMatrix ε k)⁻¹ _
  have htot : m0 * Real.exp (t * (lambdaAc ε k).re) ≤ invNorm * ‖slowProj ε k (y t)‖ :=
    hlb_mc.trans hub_mc
  calc
    m0 / invNorm * Real.exp (t * (lambdaAc ε k).re)
        = (m0 * Real.exp (t * (lambdaAc ε k).re)) / invNorm := by ring
    _ ≤ (invNorm * ‖slowProj ε k (y t)‖) / invNorm :=
        div_le_div_of_nonneg_right htot hinvNorm_pos.le
    _ = ‖slowProj ε k (y t)‖ := by
        rw [mul_div_cancel_left₀ _ hinvNorm_pos.ne']

/-- Explicit exponential rate bound `‖fastProj ε k (y t)‖ / ‖slowProj ε k (y t)‖ ≤
C * Real.exp (-(1 / (3 * ε)) * t)` whenever `slowProj ε k (y 0) ≠ 0`. -/
theorem exists_nonneg_norm_fastProj_div_slowProj_le {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : slowProj ε k (y 0) ≠ 0) :
    ∃ C ≥ 0, ∀ t : ℝ, 0 ≤ t →
      ‖fastProj ε k (y t)‖ / ‖slowProj ε k (y t)‖ ≤ C * Real.exp (-(1 / (3 * ε)) * t) := by
  obtain ⟨c, hc, hslow⟩ := exists_pos_mul_exp_le_norm_slowProj hε hk hy hy0
  refine ⟨‖fastProj ε k (y 0)‖ / c, div_nonneg (norm_nonneg _) hc.le, fun t ht ↦ ?_⟩
  have hfast : ‖fastProj ε k (y t)‖ = Real.exp (t * lambdaDiff ε k) * ‖fastProj ε k (y 0)‖ :=
    norm_fastProj_gradFreq_eq hε hk hy t
  have hslow_t : c * Real.exp (t * (lambdaAc ε k).re) ≤ ‖slowProj ε k (y t)‖ := hslow t ht
  have hslow_pos : 0 < c * Real.exp (t * (lambdaAc ε k).re) := mul_pos hc (Real.exp_pos _)
  have hdiff_gap : lambdaDiff ε k - (lambdaAc ε k).re < -(1 / (3 * ε)) := by
    have h1 := lambdaDiff_lt_neg_five_ninths hε k
    have h2 := neg_two_ninths_lt_lambdaAc_re hε k
    have hid : -(1 / (3 * ε)) = -5 / (9 * ε) - (-2 / (9 * ε)) := by
      field_simp [hε.ne']
      ring
    linarith
  have hexp_le : Real.exp (t * (lambdaDiff ε k - (lambdaAc ε k).re)) ≤
      Real.exp (-(1 / (3 * ε)) * t) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hdiff_gap.le ht
    linarith
  rw [hfast]
  calc
    Real.exp (t * lambdaDiff ε k) * ‖fastProj ε k (y 0)‖ / ‖slowProj ε k (y t)‖
        ≤ Real.exp (t * lambdaDiff ε k) * ‖fastProj ε k (y 0)‖ /
            (c * Real.exp (t * (lambdaAc ε k).re)) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            hslow_pos hslow_t
    _ = (‖fastProj ε k (y 0)‖ / c) * Real.exp (t * (lambdaDiff ε k - (lambdaAc ε k).re)) := by
          rw [mul_sub, Real.exp_sub]
          ring
    _ ≤ (‖fastProj ε k (y 0)‖ / c) * Real.exp (-(1 / (3 * ε)) * t) :=
          mul_le_mul_of_nonneg_left hexp_le (div_nonneg (norm_nonneg _) hc.le)

/-- Relative exponential dominance of the slow component over the fast component: whenever
`slowProj ε k (y 0) ≠ 0`, `‖fastProj ε k (y t)‖ / ‖slowProj ε k (y t)‖ → 0` as `t → ∞`. -/
theorem tendsto_norm_fastProj_div_slowProj_atTop {ε k : ℝ} (hε : 0 < ε) (hk : k ≠ 0)
    {y : ℝ → Fin 3 → ℂ} (hy : IsGradFreqODESolution ε k y) (hy0 : slowProj ε k (y 0) ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖fastProj ε k (y t)‖ / ‖slowProj ε k (y t)‖) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hrate⟩ := exists_nonneg_norm_fastProj_div_slowProj_le hε hk hy hy0
  have hneg : -(1 / (3 * ε)) < 0 := neg_lt_zero.mpr (by positivity)
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -(1 / (3 * ε)) * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp : Filter.Tendsto (fun t : ℝ ↦ C * Real.exp (-(1 / (3 * ε)) * t))
      Filter.atTop (nhds (C * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  rw [mul_zero] at hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun t ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hrate t ht

end SlowManifoldAttraction

end Papers.arxiv_2508_17370

end
