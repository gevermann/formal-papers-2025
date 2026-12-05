module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Georgiou, Daniel Jungen, Luise
   Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos,
   "Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To
   Do or Not To Do?", arXiv:2503.03625, https://arxiv.org/abs/2503.03625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.ConsensusBased.Benchmarks
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_03625.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Benchmark Functions, Case-Study Setups, and Discrete Minimax Subset Problems

This module formalizes all test-function benchmarks, GKLS instance specifications, the 13
case-study experimental setups, and the discrete minimax subset analysis comparing solver
choice against initial-dataset choice from `main_arXiv.tex`.

## Main declarations

- `Papers.arxiv_2503_03625.mullerBrownPotential`, `mullerBrownDomain`: the 2D Müller-Brown
  potential (`\eqref{eq:muller-brown}`, `tab:mb`), smoothness, compactness-based existence of
  an outer minimizer, and verified separation of its three local/global minima.
- `Papers.arxiv_2503_03625.sixHumpCamelback`, `camelbackDomain`: the 2D Six-Hump Camelback
  benchmark (`\eqref{eq:six_humb_camelback}`), central symmetry, smoothness, minimizer
  existence and symmetry, and verified evaluation at the symmetric global minimizers.
- `Papers.arxiv_2503_03625.ackley3D`, `ackley3DDomain`: the 3D Ackley benchmark
  (`\eqref{eq:3d_ackley}`), bridged directly to `Optimization.ackleyStandard` to deduce
  continuity, symmetry, nonnegativity, unique global minimum at `0`, non-convexity, and
  non-differentiability at `0`.
- `Papers.arxiv_2503_03625.hartmann4D`, `hartmann4DDomain`: the 4D Hartmann benchmark
  (`\eqref{eq:4d_hartmann}`), smoothness, global range bounds `[-8.4, 0]`, and existence of an
  outer minimizer.
- `Papers.arxiv_2503_03625.GKLSInstanceSpec`, `gkls2DSpec`, `gkls3DSpec`, `gkls4DSpec`,
  `KappaScheduleSpec`, `CaseStudySetup`, `allCaseStudySetups`: the 2D/3D/4D GKLS instance
  parameters (`sec:gkls`) and all 13 rows of `tab:testcase-setup-table`.
- `Papers.arxiv_2503_03625.datasetSubsetFamily`, `subsetEmpiricalProb`,
  `solverMinimaxValue`, `datasetMinimaxValue`: discrete max-min subset formulations
  (`sec:likelihood_of_success`), general max-min `≤` min-max inequalities, existence of
  worst-case optimal solvers and subsets, and baseline subset count `\binom{56}{28}`.

## Source correspondence

Compiled source `main_arXiv.tex` (`arXiv:2503.03625`):
- `\label{sec:muller_brown_potential}` (`\eqref{eq:muller-brown}`, `\ref{tab:mb}`):
  `mullerBrownPotential`, `mbA`--`mbW2`, `mullerBrownDomain`.
- `\label{sec:likelihood_of_success}` (Comparing the Importance of the Initial Dataset with
  that of the Solver): `datasetSubsetFamily`, `subsetEmpiricalProb`, `solverMinimaxValue`,
  `datasetMinimaxValue`.
- `\label{sec:six_hump_camelback}` (`\eqref{eq:six_humb_camelback}`): `sixHumpCamelback`,
  `camelbackDomain`.
- `\label{sec:3d_ackley}` (`\eqref{eq:3d_ackley}`): `ackley3D`, `ackley3DDomain`.
- `\label{sec:4d_hartmann}` (`\eqref{eq:4d_hartmann}`): `hartmann4D`, `hartmann4Alpha`,
  `hartmann4A`, `hartmann4P`, `hartmann4DDomain`.
- `\label{sec:gkls}` and `\label{sec:set-up-details}` (`\ref{tab:testcase-setup-table}`):
  `GKLSInstanceSpec`, `gkls2DSpec`, `gkls3DSpec`, `gkls4DSpec`, `CaseStudySetup`,
  `allCaseStudySetups`.
-/

public section

open Finset Matrix Real Set
open scoped Topology

namespace Papers.arxiv_2503_03625

/-! ### Private Exponential & Smoothness Helpers -/

private lemma contDiff_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

private lemma exp_le_taylor5 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 * 6 / 600 := by
  have h := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma taylor7_le_exp {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_le_of_le_neg {y t c : ℝ} (ht : 0 ≤ t) (hy : y ≤ -t)
    (hc : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720)⁻¹ ≤ c) :
    Real.exp y ≤ c := by
  have hpos : 0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 := by
    positivity
  calc
    Real.exp y ≤ Real.exp (-t) := Real.exp_le_exp.mpr hy
    _ = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720)⁻¹ :=
      inv_anti₀ hpos (taylor7_le_exp ht)
    _ ≤ c := hc

private lemma ge_exp_of_le_pos {y t c : ℝ} (ht : 0 ≤ t) (hy : t ≤ y)
    (hc : c ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720) :
    c ≤ Real.exp y :=
  le_trans hc (le_trans (taylor7_le_exp ht) (Real.exp_le_exp.mpr hy))

private lemma exp_le_of_le_unit {y t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ≤ t)
    (hc : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 * 6 / 600 ≤ c) :
    Real.exp y ≤ c :=
  le_trans (Real.exp_le_exp.mpr hy) (le_trans (exp_le_taylor5 ht0 ht1) hc)

private lemma ge_exp_of_le_neg_unit {y t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : -t ≤ y)
    (hc : c ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 * 6 / 600)⁻¹) :
    c ≤ Real.exp y := by
  calc
    c ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 * 6 / 600)⁻¹ := hc
    _ ≤ (Real.exp t)⁻¹ := inv_anti₀ (Real.exp_pos t) (exp_le_taylor5 ht0 ht1)
    _ = Real.exp (-t) := (Real.exp_neg t).symm
    _ ≤ Real.exp y := Real.exp_le_exp.mpr hy

/-! ### 1. Müller-Brown Potential -/

/-- Amplitude coefficients $A_i$ of the Müller-Brown potential (`tab:mb`). -/
def mbA : Fin 4 → ℝ := ![-200, -100, -170, 15]

/-- Quadratic $x_1$-coefficients $a_i$ of the Müller-Brown potential (`tab:mb`). -/
def mba : Fin 4 → ℝ := ![-1, -1, -6.5, 0.7]

/-- Cross-term coefficients $b_i$ of the Müller-Brown potential (`tab:mb`). -/
def mbb : Fin 4 → ℝ := ![0, 0, 11, 0.6]

/-- Quadratic $x_2$-coefficients $c_i$ of the Müller-Brown potential (`tab:mb`). -/
def mbc : Fin 4 → ℝ := ![-10, -10, -6.5, 0.7]

/-- First center coordinates $w^1_{0i}$ of the Müller-Brown potential (`tab:mb`). -/
def mbW1 : Fin 4 → ℝ := ![1, 0, -0.5, -1]

/-- Second center coordinates $w^2_{0i}$ of the Müller-Brown potential (`tab:mb`). -/
def mbW2 : Fin 4 → ℝ := ![0, 0.5, 1.5, 1]

/-- Unfolding lemma for `mbA`. -/
lemma mbA_def : mbA = ![-200, -100, -170, 15] := by rfl

/-- Unfolding lemma for `mba`. -/
lemma mba_def : mba = ![-1, -1, -6.5, 0.7] := by rfl

/-- Unfolding lemma for `mbb`. -/
lemma mbb_def : mbb = ![0, 0, 11, 0.6] := by rfl

/-- Unfolding lemma for `mbc`. -/
lemma mbc_def : mbc = ![-10, -10, -6.5, 0.7] := by rfl

/-- Unfolding lemma for `mbW1`. -/
lemma mbW1_def : mbW1 = ![1, 0, -0.5, -1] := by rfl

/-- Unfolding lemma for `mbW2`. -/
lemma mbW2_def : mbW2 = ![0, 0.5, 1.5, 1] := by rfl

/-- The 2D Müller-Brown potential (`\eqref{eq:muller-brown}`):
$U(\boldsymbol{x}) = \sum_{i=1}^4 A_i \exp(a_i (x_1 - w^1_{0i})^2 +
b_i (x_1 - w^1_{0i})(x_2 - w^2_{0i}) + c_i (x_2 - w^2_{0i})^2)$. -/
noncomputable def mullerBrownPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 4,
    mbA i *
      Real.exp
        (mba i * (x 0 - mbW1 i) ^ 2 +
          mbb i * (x 0 - mbW1 i) * (x 1 - mbW2 i) +
          mbc i * (x 1 - mbW2 i) ^ 2)

/-- Unfolding lemma for `mullerBrownPotential`. -/
lemma mullerBrownPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    mullerBrownPotential x =
      ∑ i : Fin 4,
        mbA i *
          Real.exp
            (mba i * (x 0 - mbW1 i) ^ 2 +
              mbb i * (x 0 - mbW1 i) * (x 1 - mbW2 i) +
              mbc i * (x 1 - mbW2 i) ^ 2) := by
  rfl

/-- Lower box bound `(-1.5, -0.5)` for the Müller-Brown domain. -/
def mullerBrownLower : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1.5, -0.5]

/-- Unfolding lemma for `mullerBrownLower`. -/
lemma mullerBrownLower_def :
    mullerBrownLower = WithLp.toLp 2 ![-1.5, -0.5] := by
  rfl

/-- Upper box bound `(1, 2)` for the Müller-Brown domain. -/
def mullerBrownUpper : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

/-- Unfolding lemma for `mullerBrownUpper`. -/
lemma mullerBrownUpper_def :
    mullerBrownUpper = WithLp.toLp 2 ![1, 2] := by
  rfl

/-- Search box $[-1.5, 1] \times [-0.5, 2]$ for the Müller-Brown potential
(`sec:muller_brown_potential`). -/
def mullerBrownDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxDomain mullerBrownLower mullerBrownUpper

/-- Unfolding lemma for `mullerBrownDomain`. -/
lemma mullerBrownDomain_def :
    mullerBrownDomain = boxDomain mullerBrownLower mullerBrownUpper := by
  rfl

/-- Global minimum location `(-0.5582, 1.4417)` of the Müller-Brown potential. -/
def mbGlobalMinPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-0.5582, 1.4417]

/-- Unfolding lemma for `mbGlobalMinPt`. -/
lemma mbGlobalMinPt_def :
    mbGlobalMinPt = WithLp.toLp 2 ![-0.5582, 1.4417] := by
  rfl

/-- First local minimum location `(0.6235, 0.0280)` of the Müller-Brown potential. -/
def mbLocalMinPt1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.6235, 0.0280]

/-- Second local minimum location `(-0.0500, 0.4667)` of the Müller-Brown potential. -/
def mbLocalMinPt2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-0.0500, 0.4667]

/-- `mullerBrownPotential` is smooth (`C^∞`) on `ℝ^2`. -/
theorem contDiff_mullerBrownPotential :
    ContDiff ℝ (⊤ : ℕ∞) mullerBrownPotential := by
  unfold mullerBrownPotential
  refine ContDiff.sum fun i _ ↦ ?_
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - mbW1 i) :=
    (contDiff_coord 0).sub contDiff_const
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 - mbW2 i) :=
    (contDiff_coord 1).sub contDiff_const
  refine contDiff_const.mul (ContDiff.exp ?_)
  exact ((contDiff_const.mul (hx0.pow 2)).add ((contDiff_const.mul hx0).mul hx1)).add
    (contDiff_const.mul (hx1.pow 2))

/-- `mullerBrownPotential` is continuous on `ℝ^2`. -/
theorem continuous_mullerBrownPotential : Continuous mullerBrownPotential :=
  contDiff_mullerBrownPotential.continuous

/-- The global minimum point `mbGlobalMinPt` lies in `mullerBrownDomain`. -/
theorem mbGlobalMinPt_mem_domain : mbGlobalMinPt ∈ mullerBrownDomain := by
  intro i
  fin_cases i <;> simp [mbGlobalMinPt, mullerBrownLower, mullerBrownUpper] <;> norm_num

/-- The first local minimum point `mbLocalMinPt1` lies in `mullerBrownDomain`. -/
theorem mbLocalMinPt1_mem_domain : mbLocalMinPt1 ∈ mullerBrownDomain := by
  intro i
  fin_cases i <;> simp [mbLocalMinPt1, mullerBrownLower, mullerBrownUpper] <;> norm_num

/-- The second local minimum point `mbLocalMinPt2` lies in `mullerBrownDomain`. -/
theorem mbLocalMinPt2_mem_domain : mbLocalMinPt2 ∈ mullerBrownDomain := by
  intro i
  fin_cases i <;> simp [mbLocalMinPt2, mullerBrownLower, mullerBrownUpper] <;> norm_num

/-- Existence of a global outer minimizer of `mullerBrownPotential` on `mullerBrownDomain`. -/
theorem exists_isOuterMinimizer_mullerBrown :
    ∃ xStar, IsOuterMinimizer mullerBrownPotential mullerBrownLower mullerBrownUpper xStar := by
  have hne : (boxDomain mullerBrownLower mullerBrownUpper).Nonempty :=
    ⟨mbGlobalMinPt, mbGlobalMinPt_mem_domain⟩
  exact (isCompact_boxDomain mullerBrownLower mullerBrownUpper).exists_isMinOn hne
    continuous_mullerBrownPotential.continuousOn

/-- Verified upper bound `mullerBrownPotential mbGlobalMinPt < -146` (true value `≈ -146.70`). -/
theorem mullerBrownPotential_globalMinPt_lt :
    mullerBrownPotential mbGlobalMinPt < -146 := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA, mba, mbb, mbc, mbW1, mbW2, mbGlobalMinPt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 : 0 < Real.exp (-1 * (-0.5582 - 1) ^ 2 + 0 * (-0.5582 - 1) * (1.4417 - 0) +
      -10 * (1.4417 - 0) ^ 2) := Real.exp_pos _
  have h1 : 0 < Real.exp (-1 * (-0.5582 - 0) ^ 2 + 0 * (-0.5582 - 0) * (1.4417 - 0.5) +
      -10 * (1.4417 - 0.5) ^ 2) := Real.exp_pos _
  have h2 :
      0.9932 ≤ Real.exp (-6.5 * (-0.5582 - -0.5) ^ 2 +
        11 * (-0.5582 - -0.5) * (1.4417 - 1.5) + -6.5 * (1.4417 - 1.5) ^ 2) :=
    ge_exp_of_le_neg_unit (t := 0.0068) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 :
      Real.exp (0.7 * (-0.5582 - -1) ^ 2 + 0.6 * (-0.5582 - -1) * (1.4417 - 1) +
        0.7 * (1.4417 - 1) ^ 2) ≤ 1.48 :=
    exp_le_of_le_unit (t := 0.3905) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Verified upper bound `mullerBrownPotential mbLocalMinPt1 < -107` (true value `≈ -108.17`). -/
theorem mullerBrownPotential_localMinPt1_lt :
    mullerBrownPotential mbLocalMinPt1 < -107 := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA, mba, mbb, mbc, mbW1, mbW2, mbLocalMinPt1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 :
      0.86 ≤ Real.exp (-1 * (0.6235 - 1) ^ 2 + 0 * (0.6235 - 1) * (0.0280 - 0) +
        -10 * (0.0280 - 0) ^ 2) :=
    ge_exp_of_le_neg_unit (t := 0.15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 :
      0.07 ≤ Real.exp (-1 * (0.6235 - 0) ^ 2 + 0 * (0.6235 - 0) * (0.0280 - 0.5) +
        -10 * (0.0280 - 0.5) ^ 2) := by
    have hbase : Real.exp (2.62 / 3 : ℝ) ≤ 2.4 :=
      exp_le_of_le_unit (t := 2.62 / 3) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have hpow : Real.exp (2.62 : ℝ) ≤ 2.4 ^ 3 := by
      have hsplit : Real.exp (2.62 : ℝ) = Real.exp (2.62 / 3 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsplit]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hbase 3
    have hinv : (2.4 ^ 3 : ℝ)⁻¹ ≤ Real.exp (-2.62 : ℝ) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hpow
    have hle : Real.exp (-2.62 : ℝ) ≤
        Real.exp (-1 * (0.6235 - 0) ^ 2 + 0 * (0.6235 - 0) * (0.0280 - 0.5) +
          -10 * (0.0280 - 0.5) ^ 2) := Real.exp_le_exp.mpr (by norm_num)
    linarith [(by norm_num : (0.07 : ℝ) ≤ (2.4 ^ 3 : ℝ)⁻¹)]
  have h2 : 0 < Real.exp (-6.5 * (0.6235 - -0.5) ^ 2 +
      11 * (0.6235 - -0.5) * (0.0280 - 1.5) + -6.5 * (0.0280 - 1.5) ^ 2) :=
    Real.exp_pos _
  have h3 :
      Real.exp (0.7 * (0.6235 - -1) ^ 2 + 0.6 * (0.6235 - -1) * (0.0280 - 1) +
        0.7 * (0.0280 - 1) ^ 2) ≤ 4.77 := by
    have hbase : Real.exp (0.78 : ℝ) ≤ 2.183 :=
      exp_le_of_le_unit (t := 0.78) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have hsq : Real.exp (1.56 : ℝ) ≤ 2.183 ^ 2 := by
      have hsplit : Real.exp (1.56 : ℝ) = Real.exp (0.78 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsplit]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hbase 2
    have hle : Real.exp (0.7 * (0.6235 - -1) ^ 2 + 0.6 * (0.6235 - -1) * (0.0280 - 1) +
        0.7 * (0.0280 - 1) ^ 2) ≤ Real.exp (1.56 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith [(by norm_num : (2.183 : ℝ) ^ 2 ≤ 4.77)]
  linarith

/-- Verified lower bound `-109 < mullerBrownPotential mbLocalMinPt1` (true value `≈ -108.17`). -/
theorem mullerBrownPotential_localMinPt1_gt :
    -109 < mullerBrownPotential mbLocalMinPt1 := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA, mba, mbb, mbc, mbW1, mbW2, mbLocalMinPt1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 :
      Real.exp (-1 * (0.6235 - 1) ^ 2 + 0 * (0.6235 - 1) * (0.0280 - 0) +
        -10 * (0.0280 - 0) ^ 2) ≤ 0.862 :=
    exp_le_of_le_neg (t := 0.149) (by norm_num) (by norm_num) (by norm_num)
  have h1 :
      Real.exp (-1 * (0.6235 - 0) ^ 2 + 0 * (0.6235 - 0) * (0.0280 - 0.5) +
        -10 * (0.0280 - 0.5) ^ 2) ≤ 0.075 :=
    exp_le_of_le_neg (t := 2.61) (by norm_num) (by norm_num) (by norm_num)
  have h2 :
      Real.exp (-6.5 * (0.6235 - -0.5) ^ 2 + 11 * (0.6235 - -0.5) * (0.0280 - 1.5) +
        -6.5 * (0.0280 - 1.5) ^ 2) ≤ 0.001 :=
    exp_le_of_le_neg (t := 40) (by norm_num) (by norm_num) (by norm_num)
  have h3 :
      4.74 ≤ Real.exp (0.7 * (0.6235 - -1) ^ 2 + 0.6 * (0.6235 - -1) * (0.0280 - 1) +
        0.7 * (0.0280 - 1) ^ 2) :=
    ge_exp_of_le_pos (t := 1.559) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Verified lower bound `-82 < mullerBrownPotential mbLocalMinPt2` (true value `≈ -80.77`). -/
theorem mullerBrownPotential_localMinPt2_gt :
    -82 < mullerBrownPotential mbLocalMinPt2 := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA, mba, mbb, mbc, mbW1, mbW2, mbLocalMinPt2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 :
      Real.exp (-1 * (-0.0500 - 1) ^ 2 + 0 * (-0.0500 - 1) * (0.4667 - 0) +
        -10 * (0.4667 - 0) ^ 2) ≤ 0.04 :=
    exp_le_of_le_neg (t := 3.28) (by norm_num) (by norm_num) (by norm_num)
  have h1 :
      Real.exp (-1 * (-0.0500 - 0) ^ 2 + 0 * (-0.0500 - 0) * (0.4667 - 0.5) +
        -10 * (0.4667 - 0.5) ^ 2) ≤ 0.99 :=
    exp_le_of_le_neg (t := 0.013) (by norm_num) (by norm_num) (by norm_num)
  have h2 :
      Real.exp (-6.5 * (-0.0500 - -0.5) ^ 2 + 11 * (-0.0500 - -0.5) * (0.4667 - 1.5) +
        -6.5 * (0.4667 - 1.5) ^ 2) ≤ 0.001 :=
    exp_le_of_le_neg (t := 13) (by norm_num) (by norm_num) (by norm_num)
  have h3 :
      1.69 ≤ Real.exp (0.7 * (-0.0500 - -1) ^ 2 + 0.6 * (-0.0500 - -1) * (0.4667 - 1) +
        0.7 * (0.4667 - 1) ^ 2) :=
    ge_exp_of_le_pos (t := 0.526) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Strict value separation between the global minimum and first local minimum of the
Müller-Brown potential. -/
theorem mullerBrownPotential_globalMinPt_lt_localMinPt1 :
    mullerBrownPotential mbGlobalMinPt < mullerBrownPotential mbLocalMinPt1 :=
  lt_trans mullerBrownPotential_globalMinPt_lt
    (lt_trans (by norm_num) mullerBrownPotential_localMinPt1_gt)

/-- Strict value separation between the first and second local minima of the Müller-Brown
potential. -/
theorem mullerBrownPotential_localMinPt1_lt_localMinPt2 :
    mullerBrownPotential mbLocalMinPt1 < mullerBrownPotential mbLocalMinPt2 :=
  lt_trans mullerBrownPotential_localMinPt1_lt
    (lt_trans (by norm_num) mullerBrownPotential_localMinPt2_gt)

/-! ### 2. Six-Hump Camelback Benchmark -/

/-- The 2D Six-Hump Camelback benchmark (`\eqref{eq:six_humb_camelback}`):
$f(x_1, x_2) = (4 - 2.1 x_1^2 + x_1^4 / 3) x_1^2 + x_1 x_2 + (-4 + 4 x_2^2) x_2^2$. -/
noncomputable def sixHumpCamelback (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 - 2.1 * (x 0) ^ 2 + (x 0) ^ 4 / 3) * (x 0) ^ 2 +
    x 0 * x 1 +
    (-4 + 4 * (x 1) ^ 2) * (x 1) ^ 2

/-- Unfolding lemma for `sixHumpCamelback`. -/
lemma sixHumpCamelback_def (x : EuclideanSpace ℝ (Fin 2)) :
    sixHumpCamelback x =
      (4 - 2.1 * (x 0) ^ 2 + (x 0) ^ 4 / 3) * (x 0) ^ 2 +
        x 0 * x 1 +
        (-4 + 4 * (x 1) ^ 2) * (x 1) ^ 2 := by
  rfl

/-- Lower box bound `(-3, -2)` for the Six-Hump Camelback domain. -/
def camelbackLower : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-3, -2]

/-- Upper box bound `(3, 2)` for the Six-Hump Camelback domain. -/
def camelbackUpper : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![3, 2]

/-- Search box $[-3, 3] \times [-2, 2]$ for the Six-Hump Camelback benchmark
(`\eqref{eq:six_humb_camelback}`). -/
def camelbackDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  boxDomain camelbackLower camelbackUpper

/-- Unfolding lemma for `camelbackDomain`. -/
lemma camelbackDomain_def :
    camelbackDomain = boxDomain camelbackLower camelbackUpper := by
  rfl

/-- First reported global minimizer `(0.0898, -0.7126)` of `sixHumpCamelback`. -/
def camelbackGlobalMinPt1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0.0898, -0.7126]

/-- Second symmetric global minimizer `(-0.0898, 0.7126)` of `sixHumpCamelback`. -/
def camelbackGlobalMinPt2 : EuclideanSpace ℝ (Fin 2) :=
  -camelbackGlobalMinPt1

/-- Exact central symmetry `sixHumpCamelback (-x) = sixHumpCamelback x`. -/
@[simp]
theorem sixHumpCamelback_neg (x : EuclideanSpace ℝ (Fin 2)) :
    sixHumpCamelback (-x) = sixHumpCamelback x := by
  simp only [sixHumpCamelback_def, PiLp.neg_apply]
  ring

/-- `sixHumpCamelback 0 = 0`. -/
@[simp]
theorem sixHumpCamelback_zero : sixHumpCamelback 0 = 0 := by
  simp [sixHumpCamelback_def]

/-- `sixHumpCamelback` is smooth (`C^∞`) on `ℝ^2`. -/
theorem contDiff_sixHumpCamelback : ContDiff ℝ (⊤ : ℕ∞) sixHumpCamelback := by
  unfold sixHumpCamelback
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    contDiff_coord 0
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    contDiff_coord 1
  refine ((((contDiff_const.sub (contDiff_const.mul (hx0.pow 2))).add
    ((hx0.pow 4).div_const 3)).mul (hx0.pow 2)).add (hx0.mul hx1)).add
    ((contDiff_const.add (contDiff_const.mul (hx1.pow 2))).mul (hx1.pow 2))

/-- `sixHumpCamelback` is continuous on `ℝ^2`. -/
theorem continuous_sixHumpCamelback : Continuous sixHumpCamelback :=
  contDiff_sixHumpCamelback.continuous

/-- `camelbackDomain` is centrally symmetric (`x ∈ camelbackDomain → -x ∈ camelbackDomain`). -/
theorem neg_mem_camelbackDomain {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ camelbackDomain) :
    -x ∈ camelbackDomain := by
  intro i
  have hi := hx i
  fin_cases i <;>
    simp [camelbackLower, camelbackUpper] at hi ⊢ <;>
    constructor <;> linarith

/-- `camelbackGlobalMinPt1` lies in `camelbackDomain`. -/
theorem camelbackGlobalMinPt1_mem_domain : camelbackGlobalMinPt1 ∈ camelbackDomain := by
  intro i
  fin_cases i <;> simp [camelbackGlobalMinPt1, camelbackLower, camelbackUpper] <;> norm_num

/-- `camelbackGlobalMinPt2` lies in `camelbackDomain`. -/
theorem camelbackGlobalMinPt2_mem_domain : camelbackGlobalMinPt2 ∈ camelbackDomain :=
  neg_mem_camelbackDomain camelbackGlobalMinPt1_mem_domain

/-- Both symmetric global minimizers achieve the same objective value. -/
theorem sixHumpCamelback_globalMinPts_eq :
    sixHumpCamelback camelbackGlobalMinPt1 = sixHumpCamelback camelbackGlobalMinPt2 := by
  rw [camelbackGlobalMinPt2, sixHumpCamelback_neg]

/-- Exact rational evaluation confirming `-1.0317 < f(x^*) < -1.0316` at
`camelbackGlobalMinPt1` (`sec:six_hump_camelback`). -/
theorem sixHumpCamelback_globalMinPt1_bounds :
    -1.0317 < sixHumpCamelback camelbackGlobalMinPt1 ∧
      sixHumpCamelback camelbackGlobalMinPt1 < -1.0316 := by
  simp only [sixHumpCamelback_def, camelbackGlobalMinPt1, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  constructor <;> norm_num

/-- Existence of a global outer minimizer of `sixHumpCamelback` on `camelbackDomain`. -/
theorem exists_isOuterMinimizer_sixHumpCamelback :
    ∃ xStar, IsOuterMinimizer sixHumpCamelback camelbackLower camelbackUpper xStar := by
  have hne : (boxDomain camelbackLower camelbackUpper).Nonempty :=
    ⟨camelbackGlobalMinPt1, camelbackGlobalMinPt1_mem_domain⟩
  exact (isCompact_boxDomain camelbackLower camelbackUpper).exists_isMinOn hne
    continuous_sixHumpCamelback.continuousOn

/-- Global outer minimizers of `sixHumpCamelback` on `camelbackDomain` occur in centrally
symmetric pairs `{x, -x}`. -/
theorem isOuterMinimizer_sixHumpCamelback_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsOuterMinimizer sixHumpCamelback camelbackLower camelbackUpper x) :
    IsOuterMinimizer sixHumpCamelback camelbackLower camelbackUpper (-x) := by
  refine ⟨neg_mem_camelbackDomain hx.1, fun y hy ↦ ?_⟩
  rw [sixHumpCamelback_neg]
  exact hx.2 hy

/-! ### 3. 3D Ackley Benchmark -/

/-- The 3D Ackley benchmark (`\eqref{eq:3d_ackley}`):
$f(\boldsymbol{x}) = -20 \exp(-0.2 \sqrt{\frac{1}{3} \sum_{i=1}^3 x_i^2})
- \exp(\frac{1}{3} \sum_{i=1}^3 \cos(2\pi x_i)) + 20 + e$. -/
noncomputable def ackley3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt ((1 / 3 : ℝ) * ∑ i : Fin 3, (x i) ^ 2)) -
    Real.exp ((1 / 3 : ℝ) * ∑ i : Fin 3, Real.cos (2 * Real.pi * x i)) +
    20 + Real.exp 1

/-- Unfolding lemma for `ackley3D`. -/
lemma ackley3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    ackley3D x =
      -20 * Real.exp (-0.2 * Real.sqrt ((1 / 3 : ℝ) * ∑ i : Fin 3, (x i) ^ 2)) -
        Real.exp ((1 / 3 : ℝ) * ∑ i : Fin 3, Real.cos (2 * Real.pi * x i)) +
        20 + Real.exp 1 := by
  rfl

/-- Lower box bound `(-5, -5, -5)` for the 3D Ackley domain. -/
def ackley3DLower : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-5, -5, -5]

/-- Upper box bound `(5, 5, 5)` for the 3D Ackley domain. -/
def ackley3DUpper : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![5, 5, 5]

/-- Search box $[-5, 5]^3$ for the 3D Ackley benchmark (`\eqref{eq:3d_ackley}`). -/
def ackley3DDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  boxDomain ackley3DLower ackley3DUpper

/-- Unfolding lemma for `ackley3DDomain`. -/
lemma ackley3DDomain_def :
    ackley3DDomain = boxDomain ackley3DLower ackley3DUpper := by
  rfl

/-- Exact equality bridging `ackley3D` to the canonical `Optimization.ackleyStandard` on `ℝ^3`. -/
theorem ackley3D_eq_ackleyStandard (x : EuclideanSpace ℝ (Fin 3)) :
    ackley3D x = Optimization.ackleyStandard x := by
  rw [ackley3D_def, Optimization.ackleyStandard_def]
  have h1 : (1 / 3 : ℝ) * ∑ i : Fin 3, (x i) ^ 2 = (∑ i : Fin 3, x i ^ 2) / (3 : ℕ) := by
    push_cast
    ring
  have h2 : (1 / 3 : ℝ) * ∑ i : Fin 3, Real.cos (2 * Real.pi * x i) =
      (∑ i : Fin 3, Real.cos (2 * Real.pi * x i)) / (3 : ℕ) := by
    push_cast
    ring
  rw [h1, h2]

private lemma ackley3D_fun_eq : ackley3D = Optimization.ackleyStandard :=
  funext ackley3D_eq_ackleyStandard

/-- `ackley3D` is continuous on `ℝ^3`. -/
theorem continuous_ackley3D : Continuous ackley3D := by
  rw [ackley3D_fun_eq]
  exact Optimization.continuous_ackleyStandard

/-- Exact central symmetry `ackley3D (-x) = ackley3D x`. -/
@[simp]
theorem ackley3D_neg (x : EuclideanSpace ℝ (Fin 3)) : ackley3D (-x) = ackley3D x := by
  rw [ackley3D_eq_ackleyStandard, ackley3D_eq_ackleyStandard]
  exact Optimization.ackleyStandard_neg x

/-- `ackley3D 0 = 0`. -/
@[simp]
theorem ackley3D_zero : ackley3D 0 = 0 := by
  rw [ackley3D_eq_ackleyStandard]
  exact Optimization.ackleyStandard_zero

/-- Nonnegativity `0 ≤ ackley3D x` on all of `ℝ^3`. -/
theorem ackley3D_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ ackley3D x := by
  rw [ackley3D_eq_ackleyStandard]
  exact Optimization.ackleyStandard_nonneg x

/-- `ackley3D x = 0` if and only if `x = 0`. -/
theorem ackley3D_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)} : ackley3D x = 0 ↔ x = 0 := by
  rw [ackley3D_eq_ackleyStandard]
  exact Optimization.ackleyStandard_eq_zero_iff

/-- The origin `0` belongs to `ackley3DDomain`. -/
theorem zero_mem_ackley3DDomain : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ackley3DDomain := by
  intro i
  fin_cases i <;> simp [ackley3DLower, ackley3DUpper]

/-- The origin `0` is a global outer minimizer of `ackley3D` on `ackley3DDomain`. -/
theorem isOuterMinimizer_ackley3D_zero :
    IsOuterMinimizer ackley3D ackley3DLower ackley3DUpper 0 := by
  refine ⟨zero_mem_ackley3DDomain, fun x _ ↦ ?_⟩
  rw [ackley3D_zero]
  exact ackley3D_nonneg x

/-- The origin `0` is the unique global outer minimizer of `ackley3D` on `ackley3DDomain`. -/
theorem isOuterMinimizer_ackley3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    IsOuterMinimizer ackley3D ackley3DLower ackley3DUpper x ↔ x = 0 := by
  constructor
  · intro hx
    have hle : ackley3D x ≤ 0 := by
      simpa [ackley3D_zero] using hx.2 zero_mem_ackley3DDomain
    exact ackley3D_eq_zero_iff.mp (le_antisymm hle (ackley3D_nonneg x))
  · rintro rfl
    exact isOuterMinimizer_ackley3D_zero

/-- `ackley3D` is not convex on `ℝ^3`. -/
theorem not_convexOn_ackley3D : ¬ ConvexOn ℝ Set.univ ackley3D := by
  rw [ackley3D_fun_eq]
  exact Optimization.not_convexOn_ackleyStandard

/-- `ackley3D` is not differentiable at the global minimizer `0`. -/
theorem not_differentiableAt_ackley3D_zero : ¬ DifferentiableAt ℝ ackley3D 0 := by
  rw [ackley3D_fun_eq]
  exact Optimization.not_differentiableAt_ackleyStandard_zero

/-! ### 4. 4D Hartmann Benchmark -/

/-- Outer weight vector $\boldsymbol{\alpha}$ of the 4D Hartmann benchmark (`sec:4d_hartmann`). -/
def hartmann4Alpha : Fin 4 → ℝ := ![1.0, 1.2, 3.0, 3.2]

/-- Matrix $\boldsymbol{A}$ of the 4D Hartmann benchmark (`sec:4d_hartmann`). -/
def hartmann4A : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![10, 3, 17, 3.5],
      ![0.05, 10, 17, 0.1],
      ![3, 3.5, 1.7, 10],
      ![17, 8, 0.05, 10]]

/-- Center matrix $\boldsymbol{P}$ of the 4D Hartmann benchmark (`sec:4d_hartmann`). -/
def hartmann4P : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0.1312, 0.1696, 0.5569, 0.0124],
      ![0.2329, 0.4135, 0.8307, 0.3736],
      ![0.2348, 0.1451, 0.3522, 0.2883],
      ![0.4047, 0.8828, 0.8732, 0.5743]]

/-- Unfolding lemma for `hartmann4Alpha`. -/
lemma hartmann4Alpha_def : hartmann4Alpha = ![1.0, 1.2, 3.0, 3.2] := by rfl

/-- Unfolding lemma for `hartmann4A`. -/
lemma hartmann4A_def :
    hartmann4A =
      Matrix.of
        ![![10, 3, 17, 3.5],
          ![0.05, 10, 17, 0.1],
          ![3, 3.5, 1.7, 10],
          ![17, 8, 0.05, 10]] := by
  rfl

/-- Unfolding lemma for `hartmann4P`. -/
lemma hartmann4P_def :
    hartmann4P =
      Matrix.of
        ![![0.1312, 0.1696, 0.5569, 0.0124],
          ![0.2329, 0.4135, 0.8307, 0.3736],
          ![0.2348, 0.1451, 0.3522, 0.2883],
          ![0.4047, 0.8828, 0.8732, 0.5743]] := by
  rfl

/-- The 4D Hartmann benchmark (`\eqref{eq:4d_hartmann}`):
$f(\boldsymbol{x}) = -\sum_{i=1}^4 \alpha_i \exp(-\sum_{j=1}^4 A_{ij} (x_j - P_{ij})^2)$. -/
noncomputable def hartmann4D (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -∑ i : Fin 4,
    hartmann4Alpha i *
      Real.exp (-∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2)

/-- Unfolding lemma for `hartmann4D`. -/
lemma hartmann4D_def (x : EuclideanSpace ℝ (Fin 4)) :
    hartmann4D x =
      -∑ i : Fin 4,
        hartmann4Alpha i *
          Real.exp (-∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2) := by
  rfl

/-- Lower box bound `(0, 0, 0, 0)` for the 4D Hartmann domain. -/
def hartmann4DLower : EuclideanSpace ℝ (Fin 4) := 0

/-- Unfolding lemma for `hartmann4DLower`. -/
lemma hartmann4DLower_def : hartmann4DLower = 0 := by
  rfl

/-- Upper box bound `(1, 1, 1, 1)` for the 4D Hartmann domain. -/
def hartmann4DUpper : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1, 1, 1]

/-- Unfolding lemma for `hartmann4DUpper`. -/
lemma hartmann4DUpper_def :
    hartmann4DUpper = WithLp.toLp 2 ![1, 1, 1, 1] := by
  rfl

/-- Search hypercube $[0, 1]^4$ for the 4D Hartmann benchmark (`\eqref{eq:4d_hartmann}`). -/
def hartmann4DDomain : Set (EuclideanSpace ℝ (Fin 4)) :=
  boxDomain hartmann4DLower hartmann4DUpper

/-- Unfolding lemma for `hartmann4DDomain`. -/
lemma hartmann4DDomain_def :
    hartmann4DDomain = boxDomain hartmann4DLower hartmann4DUpper := by
  rfl

/-- `hartmann4D` is smooth (`C^∞`) on `ℝ^4`. -/
theorem contDiff_hartmann4D : ContDiff ℝ (⊤ : ℕ∞) hartmann4D := by
  unfold hartmann4D
  refine ContDiff.neg (ContDiff.sum fun i _ ↦ ?_)
  refine contDiff_const.mul (ContDiff.exp (ContDiff.neg (ContDiff.sum fun j _ ↦ ?_)))
  exact contDiff_const.mul (((contDiff_coord j).sub contDiff_const).pow 2)

/-- `hartmann4D` is continuous on `ℝ^4`. -/
theorem continuous_hartmann4D : Continuous hartmann4D :=
  contDiff_hartmann4D.continuous

private lemma hartmann4Alpha_nonneg (i : Fin 4) : 0 ≤ hartmann4Alpha i := by
  fin_cases i <;> simp [hartmann4Alpha] <;> norm_num

private lemma hartmann4A_nonneg (i j : Fin 4) : 0 ≤ hartmann4A i j := by
  fin_cases i <;> fin_cases j <;> simp [hartmann4A] <;> norm_num

/-- Every value of `hartmann4D` is nonpositive. -/
theorem hartmann4D_le_zero (x : EuclideanSpace ℝ (Fin 4)) : hartmann4D x ≤ 0 := by
  rw [hartmann4D_def, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hartmann4Alpha_nonneg i) (Real.exp_nonneg _)

/-- Global lower bound `-8.4 ≤ hartmann4D x` on all of `ℝ^4`. -/
theorem hartmann4D_ge (x : EuclideanSpace ℝ (Fin 4)) : -8.4 ≤ hartmann4D x := by
  rw [hartmann4D_def]
  have hsum :
      ∑ i : Fin 4,
          hartmann4Alpha i *
            Real.exp (-∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2) ≤
        ∑ i : Fin 4, hartmann4Alpha i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp_nonpos :
        -∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2 ≤ 0 := by
      rw [neg_nonpos]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hartmann4A_nonneg i j) (sq_nonneg _)
    have hexp_le :
        Real.exp (-∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr hexp_nonpos
    calc
      hartmann4Alpha i *
          Real.exp (-∑ j : Fin 4, hartmann4A i j * (x j - hartmann4P i j) ^ 2) ≤
        hartmann4Alpha i * 1 := mul_le_mul_of_nonneg_left hexp_le (hartmann4Alpha_nonneg i)
      _ = hartmann4Alpha i := mul_one _
  have halpha : ∑ i : Fin 4, hartmann4Alpha i = 8.4 := by
    rw [Fin.sum_univ_four]
    simp only [hartmann4Alpha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith

/-- Existence of a global outer minimizer of `hartmann4D` on `hartmann4DDomain`. -/
theorem exists_isOuterMinimizer_hartmann4D :
    ∃ xStar, IsOuterMinimizer hartmann4D hartmann4DLower hartmann4DUpper xStar := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ boxDomain hartmann4DLower hartmann4DUpper := by
    intro i
    fin_cases i <;> simp [hartmann4DLower, hartmann4DUpper]
  exact (isCompact_boxDomain hartmann4DLower hartmann4DUpper).exists_isMinOn ⟨0, h0⟩
    continuous_hartmann4D.continuousOn

/-! ### 5. GKLS Instance Specifications and Case-Study Setup Table -/

/-- Lower corner `(-1, ..., -1)` of the GKLS hypercube $[-1, 1]^d$. -/
def gklsLower (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))

/-- Upper corner `(1, ..., 1)` of the GKLS hypercube $[-1, 1]^d$. -/
def gklsUpper (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Search hypercube $[-1, 1]^d$ for $d$-dimensional GKLS test functions (`sec:gkls`). -/
def gklsDomain (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  boxDomain (gklsLower d) (gklsUpper d)

/-- Unfolding lemma for `gklsDomain`. -/
lemma gklsDomain_def (d : ℕ) : gklsDomain d = boxDomain (gklsLower d) (gklsUpper d) := by rfl

/-- Parameter specification for a $d$-dimensional GKLS benchmark instance (`sec:gkls`). -/
structure GKLSInstanceSpec (d : ℕ) : Type where
  /-- Distance $d$ from the global minimizer to the vertex of the underlying quadratic bowl. -/
  distToVertex : ℝ
  /-- Radius $r$ of the attraction region of the global minimizer. -/
  attractionRadius : ℝ
  /-- Number of local minima $h$. -/
  numLocalMinima : ℕ
  /-- Generator random seed $s$. -/
  seed : ℕ
  /-- Known global minimum objective value $f^*$. -/
  globalMinVal : ℝ
  /-- Reported global minimizer location $\boldsymbol{x}^* \in [-1, 1]^d$. -/
  claimedGlobalMinimizer : EuclideanSpace ℝ (Fin d)

/-- 2D GKLS instance parameters (`sec:gkls`): $d = 0.90$, $r = 0.40$, $h = 10$, $s = 12$. -/
def gkls2DSpec : GKLSInstanceSpec 2 where
  distToVertex := 0.90
  attractionRadius := 0.40
  numLocalMinima := 10
  seed := 12
  globalMinVal := -1.0
  claimedGlobalMinimizer := WithLp.toLp 2 ![-0.7270, 0.1728]

/-- 3D GKLS instance parameters (`sec:gkls`): $d = 0.66$, $r = 0.30$, $h = 10$, $s = 12$. -/
def gkls3DSpec : GKLSInstanceSpec 3 where
  distToVertex := 0.66
  attractionRadius := 0.30
  numLocalMinima := 10
  seed := 12
  globalMinVal := -1.0
  claimedGlobalMinimizer := WithLp.toLp 2 ![-0.4713, 0.0908, 0.3609]

/-- 4D GKLS instance parameters (`sec:gkls`): $d = 0.66$, $r = 0.20$, $h = 10$, $s = 12$. -/
def gkls4DSpec : GKLSInstanceSpec 4 where
  distToVertex := 0.66
  attractionRadius := 0.20
  numLocalMinima := 10
  seed := 12
  globalMinVal := -1.0
  claimedGlobalMinimizer := WithLp.toLp 2 ![-0.4278, 0.0678, 0.2233, -0.7765]

/-- The 2D GKLS claimed global minimizer lies inside $[-1, 1]^2$. -/
theorem gkls2DSpec_mem_domain : gkls2DSpec.claimedGlobalMinimizer ∈ gklsDomain 2 := by
  intro i
  fin_cases i <;> simp [gkls2DSpec, gklsLower, gklsUpper] <;> norm_num

/-- The 3D GKLS claimed global minimizer lies inside $[-1, 1]^3$. -/
theorem gkls3DSpec_mem_domain : gkls3DSpec.claimedGlobalMinimizer ∈ gklsDomain 3 := by
  intro i
  fin_cases i <;> simp [gkls3DSpec, gklsLower, gklsUpper] <;> norm_num

/-- The 4D GKLS claimed global minimizer lies inside $[-1, 1]^4$. -/
theorem gkls4DSpec_mem_domain : gkls4DSpec.claimedGlobalMinimizer ∈ gklsDomain 4 := by
  intro i
  fin_cases i <;> simp [gkls4DSpec, gklsLower, gklsUpper] <;> norm_num

/-- Exploration parameter schedule specification for LCB (`tab:testcase-setup-table`). -/
inductive KappaScheduleSpec : Type
  | constant (κ : ℝ)
  | srinivas
  | kandasamy

/-- Experimental setup row from `tab:testcase-setup-table` (`sec:set-up-details`). -/
structure CaseStudySetup : Type where
  /-- Search space dimension $D$. -/
  dim : ℕ
  /-- Number of initial dataset points $N$. -/
  numInit : ℕ
  /-- Exploration weight or dynamic schedule $\kappa$. -/
  kappa : KappaScheduleSpec
  /-- Number of independent initial datasets (experiments). -/
  numExperiments : ℕ
  /-- Number of stochastic inner-solver runs per experiment. -/
  runsPerExp : ℕ
  /-- Termination criterion tolerances $(\varepsilon_{x,1}, \varepsilon_{x,2},
  \varepsilon_{f,r}, \varepsilon_{f,a})$. -/
  tolerances : TerminationTolerances

private def tolMullerBrown : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.05
  εfr := 0.01
  εfa := 0.5
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

private def tolCamelback : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.05
  εfr := 0.02
  εfa := 0.05
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

private def tolGKLS3D : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.05
  εfr := 0.01
  εfa := 0.02
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

private def tolHartmann4D : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.02
  εfr := 0.02
  εfa := 0.01
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

private def tolGKLS4D : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.02
  εfr := 0.005
  εfa := 0.01
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

/-- All 13 case-study configurations from `tab:testcase-setup-table`: 7 Müller-Brown
configurations followed by 2D Camelback, 2D GKLS, 3D Ackley, 3D GKLS, 4D Hartmann, and
4D GKLS. -/
def allCaseStudySetups : List CaseStudySetup :=
  [ { dim := 2, numInit := 3, kappa := .constant 2, numExperiments := 56, runsPerExp := 31,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 3, kappa := .constant 3, numExperiments := 25, runsPerExp := 31,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 10, kappa := .constant 2, numExperiments := 31, runsPerExp := 31,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 20, kappa := .constant 2, numExperiments := 41, runsPerExp := 31,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 20, kappa := .constant 0.5, numExperiments := 16, runsPerExp := 31,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 3, kappa := .srinivas, numExperiments := 21, runsPerExp := 21,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 3, kappa := .kandasamy, numExperiments := 51, runsPerExp := 21,
      tolerances := tolMullerBrown },
    { dim := 2, numInit := 3, kappa := .constant 2, numExperiments := 41, runsPerExp := 31,
      tolerances := tolCamelback },
    { dim := 2, numInit := 3, kappa := .constant 3, numExperiments := 25, runsPerExp := 25,
      tolerances := tolCamelback },
    { dim := 3, numInit := 4, kappa := .constant 2, numExperiments := 31, runsPerExp := 15,
      tolerances := tolCamelback },
    { dim := 3, numInit := 4, kappa := .constant 3, numExperiments := 25, runsPerExp := 25,
      tolerances := tolGKLS3D },
    { dim := 4, numInit := 5, kappa := .constant 2, numExperiments := 30, runsPerExp := 16,
      tolerances := tolHartmann4D },
    { dim := 4, numInit := 5, kappa := .constant 3, numExperiments := 25, runsPerExp := 25,
      tolerances := tolGKLS4D } ]

/-- There are exactly 13 case-study setups recorded in `tab:testcase-setup-table`. -/
theorem allCaseStudySetups_length : allCaseStudySetups.length = 13 := by rfl

/-! ### 6. Discrete Minimax Subset Problems -/

/-- Family of all `k`-element subsets of a finite dataset index type `I`
(`sec:likelihood_of_success`). -/
def datasetSubsetFamily (I : Type*) [Fintype I] (k : ℕ) : Finset (Finset I) :=
  Finset.univ.powersetCard k

/-- Unfolding lemma for `datasetSubsetFamily`. -/
lemma datasetSubsetFamily_def (I : Type*) [Fintype I] (k : ℕ) :
    datasetSubsetFamily I k = Finset.univ.powersetCard k := by
  rfl

/-- Cardinality of `datasetSubsetFamily I k` equals `(Fintype.card I).choose k`. -/
theorem card_datasetSubsetFamily (I : Type*) [Fintype I] (k : ℕ) :
    (datasetSubsetFamily I k).card = (Fintype.card I).choose k := by
  simp [datasetSubsetFamily, Finset.card_powersetCard]

/-- `datasetSubsetFamily I k` is nonempty whenever `k ≤ Fintype.card I`. -/
theorem nonempty_datasetSubsetFamily {I : Type*} [Fintype I] {k : ℕ}
    (hk : k ≤ Fintype.card I) : (datasetSubsetFamily I k).Nonempty := by
  rw [← Finset.card_pos, card_datasetSubsetFamily]
  exact Nat.choose_pos hk

/-- Empirical convergence probability $\hat{p}^s_{ds} = \frac{1}{|ds|} \sum_{d \in ds} p(s, d)$
of solver `s` averaged over a dataset subset `ds` (`sec:likelihood_of_success`). -/
noncomputable def subsetEmpiricalProb {S I : Type*} (p : S → I → ℝ) (s : S)
    (ds : Finset I) : ℝ :=
  (∑ d ∈ ds, p s d) / (ds.card : ℝ)

/-- Unfolding lemma for `subsetEmpiricalProb`. -/
lemma subsetEmpiricalProb_def {S I : Type*} (p : S → I → ℝ) (s : S) (ds : Finset I) :
    subsetEmpiricalProb p s ds = (∑ d ∈ ds, p s d) / (ds.card : ℝ) := by
  rfl

/-- Whenever per-dataset probabilities lie in `[0, 1]` and `ds` is nonempty, the subset
empirical probability lies in `[0, 1]`. -/
theorem subsetEmpiricalProb_mem_Icc {S I : Type*} {p : S → I → ℝ}
    (hp : ∀ s d, p s d ∈ Set.Icc (0 : ℝ) 1) (s : S) {ds : Finset I} (hds : ds.Nonempty) :
    subsetEmpiricalProb p s ds ∈ Set.Icc (0 : ℝ) 1 := by
  rw [subsetEmpiricalProb_def, Set.mem_Icc]
  have hcard : (0 : ℝ) < (ds.card : ℝ) := Nat.cast_pos.mpr hds.card_pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun d _ ↦ (hp s d).1) hcard.le
  · rw [div_le_one hcard]
    calc
      ∑ d ∈ ds, p s d ≤ ∑ _d ∈ ds, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ (hp s d).2
      _ = (ds.card : ℝ) := by simp

/-- Discrete max-min value $\max_s \min_{ds} \hat{p}^s_{ds}$ when choosing a solver `s`
against a worst-case `k`-subset of datasets (`sec:likelihood_of_success`). -/
noncomputable def solverMinimaxValue {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s ↦
    (datasetSubsetFamily I k).inf' (nonempty_datasetSubsetFamily hk) fun ds ↦
      subsetEmpiricalProb p s ds

/-- Unfolding lemma for `solverMinimaxValue`. -/
lemma solverMinimaxValue_def {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    solverMinimaxValue hk p =
      Finset.univ.sup' Finset.univ_nonempty fun s ↦
        (datasetSubsetFamily I k).inf' (nonempty_datasetSubsetFamily hk) fun ds ↦
          subsetEmpiricalProb p s ds := by
  rfl

/-- Discrete max-min value $\max_{ds} \min_s \hat{p}^s_{ds}$ when choosing a `k`-subset of
datasets `ds` against a worst-case solver (`sec:likelihood_of_success`). -/
noncomputable def datasetMinimaxValue {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) : ℝ :=
  (datasetSubsetFamily I k).sup' (nonempty_datasetSubsetFamily hk) fun ds ↦
    Finset.univ.inf' Finset.univ_nonempty fun s ↦
      subsetEmpiricalProb p s ds

/-- Unfolding lemma for `datasetMinimaxValue`. -/
lemma datasetMinimaxValue_def {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    datasetMinimaxValue hk p =
      (datasetSubsetFamily I k).sup' (nonempty_datasetSubsetFamily hk) fun ds ↦
        Finset.univ.inf' Finset.univ_nonempty fun s ↦
          subsetEmpiricalProb p s ds := by
  rfl

/-- Max-min inequality for solver selection:
$\max_s \min_{ds} \hat{p}^s_{ds} \le \min_{ds} \max_s \hat{p}^s_{ds}$. -/
theorem solverMinimaxValue_le_min_max {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    solverMinimaxValue hk p ≤
      (datasetSubsetFamily I k).inf' (nonempty_datasetSubsetFamily hk) fun ds ↦
        Finset.univ.sup' Finset.univ_nonempty fun s ↦ subsetEmpiricalProb p s ds := by
  rw [solverMinimaxValue_def]
  refine Finset.sup'_le _ _ fun s _ ↦ ?_
  refine Finset.le_inf' _ _ fun ds hds ↦ ?_
  exact le_trans (Finset.inf'_le _ hds) (Finset.le_sup' (fun s' ↦ subsetEmpiricalProb p s' ds)
    (Finset.mem_univ s))

/-- Max-min inequality for dataset-subset selection:
$\max_{ds} \min_s \hat{p}^s_{ds} \le \min_s \max_{ds} \hat{p}^s_{ds}$. -/
theorem datasetMinimaxValue_le_min_max {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    datasetMinimaxValue hk p ≤
      Finset.univ.inf' Finset.univ_nonempty fun s ↦
        (datasetSubsetFamily I k).sup' (nonempty_datasetSubsetFamily hk) fun ds ↦
          subsetEmpiricalProb p s ds := by
  rw [datasetMinimaxValue_def]
  refine Finset.sup'_le _ _ fun ds hds ↦ ?_
  refine Finset.le_inf' _ _ fun s _ ↦ ?_
  exact le_trans (Finset.inf'_le (fun s' ↦ subsetEmpiricalProb p s' ds) (Finset.mem_univ s))
    (Finset.le_sup' (fun ds' ↦ subsetEmpiricalProb p s ds') hds)

/-- Existence of a minimax-optimal solver `sStar` guaranteeing convergence probability at least
`solverMinimaxValue hk p` uniformly over all `k`-subsets of datasets
(`sec:likelihood_of_success`). -/
theorem exists_optimal_solver_guarantee {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    ∃ sStar : S, ∀ ds ∈ datasetSubsetFamily I k,
      solverMinimaxValue hk p ≤ subsetEmpiricalProb p sStar ds := by
  obtain ⟨sStar, _, hsStar⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s : S ↦ (datasetSubsetFamily I k).inf' (nonempty_datasetSubsetFamily hk) fun ds ↦
        subsetEmpiricalProb p s ds)
  refine ⟨sStar, fun ds hds ↦ ?_⟩
  rw [solverMinimaxValue_def, hsStar]
  exact Finset.inf'_le _ hds

/-- Existence of a minimax-optimal `k`-subset `dsStar` guaranteeing convergence probability at
least `datasetMinimaxValue hk p` uniformly over all solvers (`sec:likelihood_of_success`). -/
theorem exists_optimal_subset_guarantee {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]
    {k : ℕ} (hk : k ≤ Fintype.card I) (p : S → I → ℝ) :
    ∃ dsStar ∈ datasetSubsetFamily I k, ∀ s : S,
      datasetMinimaxValue hk p ≤ subsetEmpiricalProb p s dsStar := by
  obtain ⟨dsStar, hdsStar, hEq⟩ :=
    Finset.exists_mem_eq_sup' (nonempty_datasetSubsetFamily hk)
      (fun ds : Finset I ↦ Finset.univ.inf' Finset.univ_nonempty fun s : S ↦
        subsetEmpiricalProb p s ds)
  refine ⟨dsStar, hdsStar, fun s ↦ ?_⟩
  rw [datasetMinimaxValue_def, hEq]
  exact Finset.inf'_le (fun s' ↦ subsetEmpiricalProb p s' dsStar) (Finset.mem_univ s)

/-- The baseline Müller-Brown minimax test over half-sized subsets of the 56 initial datasets
has cardinality $\binom{56}{28}$ (`sec:likelihood_of_success`). -/
theorem card_baseline_half_subsets :
    (datasetSubsetFamily (Fin 56) 28).card = (56).choose 28 := by
  simpa using card_datasetSubsetFamily (Fin 56) 28

end Papers.arxiv_2503_03625
