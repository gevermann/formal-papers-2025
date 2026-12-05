module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José M. Ramón, Juan Ruiz-Álvarez, and
Dionisio F. Yáñez, "Non-linear Partition of Unity method", arXiv:2501.09381 (v1),
https://arxiv.org/abs/2501.09381. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Papers.arxiv_2501_09381.HolderRBFBound

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wendland & Matérn Radial Kernels and $C^0$ Fractional Sobolev Error Bound

This module formalizes Definition 1 (`\eqref{formacuadratica}`), the compactly supported Wendland
and globally supported Matérn radial basis function families (`\eqref{wendlandfunctions}`,
`\eqref{maternfunctions}`), strict positive definiteness of $\phi_{M_0}, \phi_{M_2}, \phi_{M_4}$,
and Case $k = 0$ of Proposition 2.2 (`\label{propmatern}`) from Section 2 of José M. Ramón,
Juan Ruiz-Álvarez, and Dionisio F. Yáñez, "Non-linear Partition of Unity method"
(`arXiv:2501.09381v1`). Cases $k = 2, 4$ of Proposition 2.2 are proved in
`Papers.«arxiv-2501.09381».MaternRegularity`.

## Main declarations

* `Papers.«arxiv-2501.09381».IsPositiveDefiniteOnRn`,
  `IsStrictlyPositiveDefiniteOnRn`, `isStrictlyPositiveDefiniteOnRn_iff`: Definition 1
  (`\eqref{formacuadratica}`) — positive definite and strictly positive definite functions on
  $\mathbb{R}^n$.
* `Papers.«arxiv-2501.09381».wendlandW0Profile`, `wendlandW0`, `wendlandW2Profile`, `wendlandW2`,
  `wendlandW4Profile`, `wendlandW4`, `wendlandW2Profile_eq_twenty_mul_wendlandPhi31`,
  `wendlandW0_nonneg`, `wendlandW2_nonneg`, `wendlandW4_nonneg`,
  `wendlandW0_eq_zero_of_one_le_norm`, `wendlandW2_eq_zero_of_one_le_norm`,
  `wendlandW4_eq_zero_of_one_le_norm`, `wendlandW0_pos_of_norm_lt_one`,
  `wendlandW2_pos_of_norm_lt_one`, `wendlandW4_pos_of_norm_lt_one`, `continuous_wendlandW0`,
  `continuous_wendlandW2`, `continuous_wendlandW4`: compactly supported Wendland functions
  $\phi_{W_0}, \phi_{W_2}, \phi_{W_4}$ (`\eqref{wendlandfunctions}`).
* `Papers.«arxiv-2501.09381».maternM0Profile`, `maternM0`, `maternM2Profile`, `maternM2`,
  `maternM4Profile`, `maternM4`, `isStrictlyPosDefKernel_maternM0`,
  `isStrictlyPosDefKernel_maternM2`, `isStrictlyPosDefKernel_maternM4`, `memHolderC2k_maternM0`,
  `maternM0_sub_eq_maternKernel`, `maternM2_sub_eq_maternKernel`,
  `maternM4_sub_eq_three_mul_maternKernel`, `exists_maternC0_sobolev_interp_error`:
  Matérn functions $\phi_{M_0}, \phi_{M_2}, \phi_{M_4}$ (`\eqref{maternfunctions}`), strict
  positive definiteness via Gaussian scale mixtures, and Proposition 2.2 (`\label{propmatern}`)
  for $k = 0$ on `RealFracSobolev`.

## Source correspondence

* `yanezetal.tex` (`arXiv:2501.09381v1`), Section 2
  (`\label{rbfinterpolation}`), lines 172–240:
  - Lines 172–179 (Definition 1, `\eqref{formacuadratica}`): `IsPositiveDefiniteOnRn`,
    `IsStrictlyPositiveDefiniteOnRn`, `isStrictlyPositiveDefiniteOnRn_iff`.
  - Lines 183–195 (`\eqref{wendlandfunctions}`): `wendlandW0Profile`, `wendlandW0`,
    `wendlandW2Profile`, `wendlandW2`, `wendlandW4Profile`, `wendlandW4`.
  - Lines 197–204 (`\eqref{maternfunctions}`): `maternM0Profile`, `maternM0`, `maternM2Profile`,
    `maternM2`, `maternM4Profile`, `maternM4`.
  - Lines 234–240 (`\label{propmatern}`, Proposition 2.2, $k = 0$):
    `exists_maternC0_sobolev_interp_error`.
-/

@[expose] public section

open Set Function Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2501_09381

/-! ### 1. Positive Definite and Strictly Positive Definite Functions on $\mathbb{R}^n$ -/

/-- **Definition 1 (Positive Definite Function on $\mathbb{R}^n$)**:
a continuous function $\Phi : \mathbb{R}^n \to \mathbb{R}$ is positive definite on $\mathbb{R}^n$
if $\sum_{j=1}^N \sum_{i=1}^N c_j c_i \Phi(\mathbf{x}_j - \mathbf{x}_i) \ge 0$ for every $N \ge 1$,
every $N$ pairwise distinct points $\{\mathbf{x}_i\}_{i=1}^N \subset \mathbb{R}^n$, and every
$\mathbf{c} \in \mathbb{R}^N$. -/
def IsPositiveDefiniteOnRn {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous Φ ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)), Function.Injective x →
      ∀ c : Fin (N + 1) → ℝ, 0 ≤ ∑ j, ∑ i, c j * c i * Φ (x j - x i)

/-- **Definition 1 (Strictly Positive Definite Function on $\mathbb{R}^n$)**:
a continuous function $\Phi : \mathbb{R}^n \to \mathbb{R}$ is strictly positive definite on
$\mathbb{R}^n$ if it is symmetric ($\Phi(-\mathbf{z}) = \Phi(\mathbf{z})$) and
$\sum_{j=1}^N \sum_{i=1}^N c_j c_i \Phi(\mathbf{x}_j - \mathbf{x}_i) > 0$ for every $N \ge 1$,
every $N$ pairwise distinct points $\{\mathbf{x}_i\}_{i=1}^N \subset \mathbb{R}^n$, and every
nonzero $\mathbf{c} \in \mathbb{R}^N$. -/
def IsStrictlyPositiveDefiniteOnRn {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous Φ ∧ (∀ z, Φ (-z) = Φ z) ∧
    ∀ (N : ℕ) (x : Fin (N + 1) → EuclideanSpace ℝ (Fin n)), Function.Injective x →
      ∀ c : Fin (N + 1) → ℝ, c ≠ 0 → 0 < ∑ j, ∑ i, c j * c i * Φ (x j - x i)

/-- Equivalence between `IsStrictlyPositiveDefiniteOnRn Φ` and continuity plus
`Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v))`. -/
theorem isStrictlyPositiveDefiniteOnRn_iff {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrictlyPositiveDefiniteOnRn Φ ↔
      Continuous Φ ∧ Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)) := by
  rw [IsStrictlyPositiveDefiniteOnRn, Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun ⟨hc, hsym, hpos⟩ ↦ ⟨hc, fun u v ↦ ?_, hpos⟩,
    fun ⟨hc, hsym, hpos⟩ ↦ ⟨hc, fun z ↦ ?_, hpos⟩⟩
  · simpa [neg_sub] using (hsym (u - v)).symm
  · simpa using hsym (-z) 0

/-- Every strictly positive definite function on $\mathbb{R}^n$ is positive definite on
$\mathbb{R}^n$. -/
theorem IsStrictlyPositiveDefiniteOnRn.isPositiveDefiniteOnRn {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : IsStrictlyPositiveDefiniteOnRn Φ) :
    IsPositiveDefiniteOnRn Φ := by
  refine ⟨hΦ.1, fun N x hx c ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp
  · exact (hΦ.2.2 N x hx c hc).le

/-! ### 2. Compactly Supported Wendland Functions -/

/-- Univariate Wendland $C^0$ profile $\phi_{W_0}(r) = (1 - r)_+^2$. -/
def wendlandW0Profile (r : ℝ) : ℝ :=
  Wendland.wendlandTruncPow 2 r

/-- Definitional unfolding of `wendlandW0Profile`. -/
theorem wendlandW0Profile_def (r : ℝ) : wendlandW0Profile r = max (1 - r) 0 ^ 2 :=
  Wendland.wendlandTruncPow_def 2 r

/-- Radial Wendland $C^0$ function $\Phi_{W_0}(\mathbf{x}) = (1 - \|\mathbf{x}\|_2)_+^2$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def wendlandW0 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wendlandW0Profile ‖z‖

/-- Definitional unfolding of `wendlandW0`. -/
theorem wendlandW0_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    wendlandW0 z = max (1 - ‖z‖) 0 ^ 2 :=
  wendlandW0Profile_def ‖z‖

/-- Univariate Wendland $C^2$ profile $\phi_{W_2}(r) = (1 - r)_+^4 (4 r + 1)$. -/
def wendlandW2Profile (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 4 * (4 * r + 1)

/-- Definitional unfolding of `wendlandW2Profile`. -/
theorem wendlandW2Profile_def (r : ℝ) :
    wendlandW2Profile r = max (1 - r) 0 ^ 4 * (4 * r + 1) := rfl

/-- Exact scaling relation `wendlandW2Profile r = 20 * Wendland.wendlandPhi31 r`. -/
theorem wendlandW2Profile_eq_twenty_mul_wendlandPhi31 (r : ℝ) :
    wendlandW2Profile r = 20 * Wendland.wendlandPhi31 r := by
  rw [wendlandW2Profile_def, Wendland.wendlandPhi31_eq]; ring

/-- Radial Wendland $C^2$ function $\Phi_{W_2}(\mathbf{x}) = (1 - \|\mathbf{x}\|_2)_+^4
(4\|\mathbf{x}\|_2 + 1)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def wendlandW2 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wendlandW2Profile ‖z‖

/-- Definitional unfolding of `wendlandW2`. -/
theorem wendlandW2_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    wendlandW2 z = max (1 - ‖z‖) 0 ^ 4 * (4 * ‖z‖ + 1) := rfl

/-- Univariate Wendland $C^4$ profile $\phi_{W_4}(r) = (1 - r)_+^6 (35 r^2 + 18 r + 3)$. -/
def wendlandW4Profile (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 6 * (35 * r ^ 2 + 18 * r + 3)

/-- Definitional unfolding of `wendlandW4Profile`. -/
theorem wendlandW4Profile_def (r : ℝ) :
    wendlandW4Profile r = max (1 - r) 0 ^ 6 * (35 * r ^ 2 + 18 * r + 3) := rfl

/-- Radial Wendland $C^4$ function $\Phi_{W_4}(\mathbf{x}) = (1 - \|\mathbf{x}\|_2)_+^6
(35\|\mathbf{x}\|_2^2 + 18\|\mathbf{x}\|_2 + 3)$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def wendlandW4 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wendlandW4Profile ‖z‖

/-- Definitional unfolding of `wendlandW4`. -/
theorem wendlandW4_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    wendlandW4 z = max (1 - ‖z‖) 0 ^ 6 * (35 * ‖z‖ ^ 2 + 18 * ‖z‖ + 3) := rfl

/-- Nonnegativity of `wendlandW0` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem wendlandW0_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ wendlandW0 z := by
  rw [wendlandW0_def]; positivity

/-- Nonnegativity of `wendlandW2` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem wendlandW2_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ wendlandW2 z := by
  rw [wendlandW2_def]; positivity

/-- Nonnegativity of `wendlandW4` everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem wendlandW4_nonneg {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ wendlandW4 z := by
  rw [wendlandW4_def]; positivity

/-- Compact support bound: `wendlandW0 z = 0` for all `‖z‖ ≥ 1`. -/
theorem wendlandW0_eq_zero_of_one_le_norm {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : 1 ≤ ‖z‖) :
    wendlandW0 z = 0 := by
  rw [wendlandW0_def, max_eq_right (sub_nonpos.mpr hz)]; norm_num

/-- Compact support bound: `wendlandW2 z = 0` for all `‖z‖ ≥ 1`. -/
theorem wendlandW2_eq_zero_of_one_le_norm {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : 1 ≤ ‖z‖) :
    wendlandW2 z = 0 := by
  rw [wendlandW2_def, max_eq_right (sub_nonpos.mpr hz)]; norm_num

/-- Compact support bound: `wendlandW4 z = 0` for all `‖z‖ ≥ 1`. -/
theorem wendlandW4_eq_zero_of_one_le_norm {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : 1 ≤ ‖z‖) :
    wendlandW4 z = 0 := by
  rw [wendlandW4_def, max_eq_right (sub_nonpos.mpr hz)]; norm_num

/-- Strict positivity of `wendlandW0` on the open unit ball `‖z‖ < 1`. -/
theorem wendlandW0_pos_of_norm_lt_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    0 < wendlandW0 z := by
  rw [wendlandW0_def, max_eq_left (sub_nonneg.mpr hz.le)]; positivity

/-- Strict positivity of `wendlandW2` on the open unit ball `‖z‖ < 1`. -/
theorem wendlandW2_pos_of_norm_lt_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    0 < wendlandW2 z := by
  rw [wendlandW2_def, max_eq_left (sub_nonneg.mpr hz.le)]; positivity

/-- Strict positivity of `wendlandW4` on the open unit ball `‖z‖ < 1`. -/
theorem wendlandW4_pos_of_norm_lt_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    0 < wendlandW4 z := by
  rw [wendlandW4_def, max_eq_left (sub_nonneg.mpr hz.le)]; positivity

/-- Continuity ($C^0$) of `wendlandW0` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_wendlandW0 {n : ℕ} : Continuous (wendlandW0 (n := n)) := by
  rw [show (wendlandW0 (n := n)) = fun z ↦ max (1 - ‖z‖) 0 ^ 2 from
    funext wendlandW0_def]
  fun_prop

/-- Continuity ($C^0$) of `wendlandW2` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_wendlandW2 {n : ℕ} : Continuous (wendlandW2 (n := n)) := by
  unfold wendlandW2 wendlandW2Profile; fun_prop

/-- Continuity ($C^0$) of `wendlandW4` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_wendlandW4 {n : ℕ} : Continuous (wendlandW4 (n := n)) := by
  unfold wendlandW4 wendlandW4Profile; fun_prop

/-! ### 3. Matérn Functions, Strict Positive Definiteness, and Proposition 2.2 ($k = 0$) -/

/-- Univariate Matérn $C^0$ profile $\phi_{M_0}(r) = e^{-r}$. -/
noncomputable def maternM0Profile (r : ℝ) : ℝ :=
  RadialBasis.maternC0Profile 1 r

/-- Definitional unfolding of `maternM0Profile`. -/
theorem maternM0Profile_def (r : ℝ) : maternM0Profile r = Real.exp (-r) := by
  simp [maternM0Profile, RadialBasis.maternC0Profile_def]

/-- Radial Matérn $C^0$ function $\Phi_{M_0}(\mathbf{x}) = e^{-\|\mathbf{x}\|_2}$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def maternM0 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  maternM0Profile ‖z‖

/-- Definitional unfolding of `maternM0`. -/
theorem maternM0_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    maternM0 z = Real.exp (-‖z‖) :=
  maternM0Profile_def ‖z‖

/-- Univariate Matérn $C^2$ profile $\phi_{M_2}(r) = (1 + r) e^{-r}$. -/
noncomputable def maternM2Profile (r : ℝ) : ℝ :=
  RadialBasis.maternC2Profile 1 r

/-- Definitional unfolding of `maternM2Profile`. -/
theorem maternM2Profile_def (r : ℝ) : maternM2Profile r = (1 + r) * Real.exp (-r) := by
  simp [maternM2Profile, RadialBasis.maternC2Profile_def]

/-- Radial Matérn $C^2$ function $\Phi_{M_2}(\mathbf{x}) = (1 + \|\mathbf{x}\|_2)
e^{-\|\mathbf{x}\|_2}$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def maternM2 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  maternM2Profile ‖z‖

/-- Definitional unfolding of `maternM2`. -/
theorem maternM2_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    maternM2 z = (1 + ‖z‖) * Real.exp (-‖z‖) :=
  maternM2Profile_def ‖z‖

/-- Univariate Matérn $C^4$ profile $\phi_{M_4}(r) = (3 + 3 r + r^2) e^{-r}$. -/
noncomputable def maternM4Profile (r : ℝ) : ℝ :=
  (3 + 3 * r + r ^ 2) * Real.exp (-r)

/-- Definitional unfolding of `maternM4Profile`. -/
theorem maternM4Profile_def (r : ℝ) :
    maternM4Profile r = (3 + 3 * r + r ^ 2) * Real.exp (-r) := rfl

/-- Radial Matérn $C^4$ function $\Phi_{M_4}(\mathbf{x}) = (3 + 3\|\mathbf{x}\|_2 +
\|\mathbf{x}\|_2^2) e^{-\|\mathbf{x}\|_2}$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def maternM4 {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  maternM4Profile ‖z‖

/-- Definitional unfolding of `maternM4`. -/
theorem maternM4_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    maternM4 z = (3 + 3 * ‖z‖ + ‖z‖ ^ 2) * Real.exp (-‖z‖) := rfl

/-- Exact identification of `maternM0 (u - v)` with `Real.maternKernel (1 / 2) 1 u v`. -/
theorem maternM0_sub_eq_maternKernel {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    maternM0 (u - v) = Real.maternKernel (1 / 2) 1 u v := by
  rw [maternM0_def, Real.maternKernel_def, Real.maternCorrelation_one_half zero_lt_one,
    neg_one_mul]

/-- Exact identification of `maternM2 (u - v)` with `Real.maternKernel (3 / 2) 1 u v`. -/
theorem maternM2_sub_eq_maternKernel {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    maternM2 (u - v) = Real.maternKernel (3 / 2) 1 u v := by
  rw [maternM2_def, Real.maternKernel_def, Real.maternCorrelation_three_halves zero_lt_one,
    one_mul, neg_one_mul]

/-- Exact identification of `maternM4 (u - v)` with `3 * Real.maternKernel (5 / 2) 1 u v`. -/
theorem maternM4_sub_eq_three_mul_maternKernel {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    maternM4 (u - v) = 3 * Real.maternKernel (5 / 2) 1 u v := by
  rw [maternM4_def, Real.maternKernel_def]
  by_cases huv : u - v = 0
  · simp [huv, Real.maternCorrelation_zero]
  · have hr : 0 < ‖u - v‖ := norm_pos_iff.mpr huv
    set r := ‖u - v‖
    rw [Real.maternCorrelation_of_ne_zero (5 / 2) 1 huv, one_mul]
    have hgamma : Real.Gamma (5 / 2) = (3 / 4) * Real.sqrt Real.pi := by
      have h1 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
        have hg := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
        rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hg
        exact hg
      have h2 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
        have hg := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
        rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hg
        exact hg
      rw [h1, h2, Real.Gamma_one_half_eq]; ring
    have hbessel : Real.besselK (5 / 2) r =
        Real.sqrt (Real.pi / (2 * r)) * Real.exp (-r) * (1 + 3 / r + 3 / r ^ 2) := by
      have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hr
      have h52 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
      have h12 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      rw [h52, h12, Real.besselK_three_halves hr, Real.besselK_one_half hr] at hrec
      have hsub : Real.besselK (5 / 2) r =
          Real.sqrt (Real.pi / (2 * r)) * Real.exp (-r) +
            2 * (3 / 2) / r * (Real.sqrt (Real.pi / (2 * r)) * Real.exp (-r) * (1 + 1 / r)) := by
        linarith
      rw [hsub]; field_simp [hr.ne']; ring
    have htwo : (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      have hsplit : (2 : ℝ) ^ (-(3 / 2 : ℝ)) =
          ((2 : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      rw [show (1 : ℝ) - 5 / 2 = -(3 / 2 : ℝ) by norm_num, hsplit,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hrpow : r ^ (5 / 2 : ℝ) = r ^ 2 * Real.sqrt r := by
      have hsplit : r ^ (5 / 2 : ℝ) = r ^ ((2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
      rw [hsplit, Real.rpow_add hr, Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hsqrt_quot : Real.sqrt (Real.pi / (2 * r)) =
        Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt r) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hgamma, hbessel, htwo, hrpow, hsqrt_quot]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi_ne, h2_ne, hr_ne, hr.ne']
    nlinarith [hsq2]

/-- Strict positive definiteness of `(u, v) ↦ maternM0 (u - v)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDefKernel_maternM0 {n : ℕ} :
    Matrix.IsStrictlyPosDefKernel (fun u v : EuclideanSpace ℝ (Fin n) ↦ maternM0 (u - v)) := by
  have heq : (fun u v : EuclideanSpace ℝ (Fin n) ↦ maternM0 (u - v)) =
      RadialBasis.maternC0Kernel 1 := by
    ext u v; simp [maternM0_def, RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
  rw [heq]; exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel zero_lt_one

/-- Strict positive definiteness of `(u, v) ↦ maternM2 (u - v)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDefKernel_maternM2 {n : ℕ} :
    Matrix.IsStrictlyPosDefKernel (fun u v : EuclideanSpace ℝ (Fin n) ↦ maternM2 (u - v)) := by
  have heq : (fun u v : EuclideanSpace ℝ (Fin n) ↦ maternM2 (u - v)) =
      RadialBasis.maternC2Kernel 1 := by
    ext u v; simp [maternM2_def, RadialBasis.maternC2Kernel_def, RadialBasis.maternC2Profile_def]
  rw [heq]; exact RadialBasis.isStrictlyPosDefKernel_maternC2Kernel zero_lt_one

private lemma integrableOn_Ioi_sq_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1 / 2)).mpr (by norm_num)
  refine (hgauss.const_mul 2).mono'
    (((continuous_pow 2).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) =
      Real.exp (-(t ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_le : (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (t ^ 2 / 2)
    have h2 : t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by linarith [sq_nonneg t]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t ^ 2 / 2))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  calc t ^ 2 * Real.exp (-t ^ 2)
      = 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 2 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr
    _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

private lemma integrableOn_Ioi_pow_four_mul_exp_neg_sq :
    IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2)) (Ioi 0) := by
  have hgauss : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1 / 2)).mpr (by norm_num)
  refine (hgauss.const_mul 16).mono'
    (((continuous_pow 4).mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  have ht4_nn : 0 ≤ t ^ 4 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg ht4_nn (Real.exp_pos _).le)]
  have hexp : Real.exp (-t ^ 2) =
      Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hmul_le : (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (t ^ 2 / 4)
    have h2 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [sq_nonneg t]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t ^ 2 / 4))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  calc t ^ 4 * Real.exp (-t ^ 2)
      = 16 * ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) *
          ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
        rw [hexp]; ring
    _ ≤ 16 * 1 * 1 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by gcongr
    _ = 16 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by ring

private lemma integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi (0 : ℝ), t ^ 4 * Real.exp (-t ^ 2 - a ^ 2 / t ^ 2) =
      (Real.sqrt Real.pi / 8) * (3 + 6 * a + 4 * a ^ 2) * Real.exp (-2 * a) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 - a ^ 2 / t ^ 2)
  have hE_le : ∀ t : ℝ, E t ≤ Real.exp (-t ^ 2) := fun t ↦
    Real.exp_le_exp.mpr (by linarith [show 0 ≤ a ^ 2 / t ^ 2 by positivity])
  have hE_le_one : ∀ t : ℝ, E t ≤ 1 := fun t ↦
    (hE_le t).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hE_contOn : ContinuousOn E (Ioi 0) := fun t ht ↦
    (Real.continuous_exp.continuousAt.comp (((continuousAt_id.pow 2).neg).sub
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ne_of_gt ht))))).continuousWithinAt
  have hgauss1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1)).mpr one_pos
  have hE_int : IntegrableOn E (Ioi 0) :=
    hgauss1.mono' (hE_contOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hE_le t)
  have hsq_int : IntegrableOn (fun t : ℝ ↦ t ^ 2 * E t) (Ioi 0) :=
    integrableOn_Ioi_sq_mul_exp_neg_sq.mono'
      (((continuousOn_pow 2).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (sq_nonneg t))
  have h4_int : IntegrableOn (fun t : ℝ ↦ t ^ 4 * E t) (Ioi 0) :=
    integrableOn_Ioi_pow_four_mul_exp_neg_sq.mono'
      (((continuousOn_pow 4).mul hE_contOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hE_le t) (by positivity))
  let g : ℝ → ℝ := fun t ↦ t ^ 3 * E t
  let g' : ℝ → ℝ := fun t ↦ (3 * t ^ 2 - 2 * t ^ 4 + 2 * a ^ 2) * E t
  have hg_zero : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have hc3 : Tendsto (fun t : ℝ ↦ t ^ 3) (𝓝[≥] 0) (𝓝 0) := by
      simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ 3) ?_ hc3
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht 3) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (pow_nonneg ht 3) (hE_le_one t)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 16 / t)
      ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le 3) (Real.exp_pos _).le)]
    have h4_le : t ^ 4 * Real.exp (-t ^ 2) ≤ 16 := by
      have hexp : Real.exp (-t ^ 2) =
          Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hmul_le : (t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4)) ≤ 1 := by
        have h1 := Real.add_one_le_exp (t ^ 2 / 4)
        have h2 : t ^ 2 / 4 ≤ Real.exp (t ^ 2 / 4) := by linarith [sq_nonneg t]
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t ^ 2 / 4))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      have he3 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
      calc t ^ 4 * Real.exp (-t ^ 2)
          = 16 * ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) *
              ((t ^ 2 / 4) * Real.exp (-(t ^ 2 / 4))) * Real.exp (-(t ^ 2 / 2)) := by
            rw [hexp]; ring
        _ ≤ 16 * 1 * 1 * 1 := by gcongr
        _ = 16 := by ring
    calc t ^ 3 * E t ≤ t ^ 3 * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left (hE_le t) (pow_nonneg ht.le 3)
      _ = (t ^ 4 * Real.exp (-t ^ 2)) / t := by field_simp [ht.ne']
      _ ≤ 16 / t := by gcongr
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t :=
      (hasDerivAt_pow 3 t).congr_deriv (by norm_num)
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - a ^ 2 / s ^ 2) (-2 * t + 2 * a ^ 2 / t ^ 3) t :=
      (hpow2.fun_neg.fun_sub ((hasDerivAt_const t (a ^ 2)).div hpow2
        (pow_ne_zero 2 ht0))).congr_deriv (by field_simp [ht0]; ring)
    have hexp : HasDerivAt E ((-2 * t + 2 * a ^ 2 / t ^ 3) * E t) t := by
      simpa only [E, mul_comm] using harg.exp
    exact (hpow3.fun_mul hexp).congr_deriv
      (by dsimp only [g']; field_simp [ht0]; ring)
  have hg'_eq : g' = fun t ↦
      (3 * (t ^ 2 * E t) + 2 * a ^ 2 * E t) - 2 * (t ^ 4 * E t) := by
    ext t; simp only [g']; ring
  have h12_int : IntegrableOn (fun t : ℝ ↦ 3 * (t ^ 2 * E t) + 2 * a ^ 2 * E t) (Ioi 0) :=
    (hsq_int.const_mul 3).add (hE_int.const_mul (2 * a ^ 2))
  have hftc : ∫ t in Ioi (0 : ℝ), g' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hg_zero hg_deriv
      (hg'_eq ▸ h12_int.sub (h4_int.const_mul 2)) hg_top]
    simp [g]
  have hlin : ∫ t in Ioi (0 : ℝ), g' t =
      3 * (∫ t in Ioi (0 : ℝ), t ^ 2 * E t) + (2 * a ^ 2) * (∫ t in Ioi (0 : ℝ), E t) -
        2 * (∫ t in Ioi (0 : ℝ), t ^ 4 * E t) := by
    rw [hg'_eq, integral_sub h12_int (h4_int.const_mul 2),
      integral_add (hsq_int.const_mul 3) (hE_int.const_mul (2 * a ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hlin, MeasureTheory.integral_Ioi_sq_mul_exp_neg_sq_sub_div_sq ha,
    MeasureTheory.integral_Ioi_exp_neg_sq_sub_div_sq ha] at hftc
  change 3 * (Real.sqrt Real.pi / 4 * (1 + 2 * a) * Real.exp (-2 * a)) +
      2 * a ^ 2 * (Real.sqrt Real.pi / 2 * Real.exp (-2 * a)) -
      2 * ∫ t in Ioi (0 : ℝ), t ^ 4 * E t = 0 at hftc
  change ∫ t in Ioi (0 : ℝ), t ^ 4 * E t = _
  linarith

/-- Strict positive definiteness of `(u, v) ↦ maternM4 (u - v)` on `EuclideanSpace ℝ (Fin n)`
via Gaussian scale-mixture subordination. -/
theorem isStrictlyPosDefKernel_maternM4 {n : ℕ} :
    Matrix.IsStrictlyPosDefKernel (fun u v : EuclideanSpace ℝ (Fin n) ↦ maternM4 (u - v)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun u v ↦ by simp [maternM4_def, norm_sub_rev], fun N x hx w hw ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ t ^ 4 * Real.exp (-t ^ 2)
  let α : ℝ := 8 / Real.sqrt Real.pi
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    w j * w k * (φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k))
  have hrep : ∀ u v : EuclideanSpace ℝ (Fin n),
      maternM4 (u - v) =
        α * ∫ t in Ioi (0 : ℝ), φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) u v := by
    intro u v
    have hsub := integral_Ioi_pow_four_mul_exp_neg_sq_sub_div_sq
      (a := ‖u - v‖ / 2) (by positivity)
    have heq_fn : (fun t : ℝ ↦ φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) u v) =
        fun t : ℝ ↦ t ^ 4 * Real.exp (-t ^ 2 - (‖u - v‖ / 2) ^ 2 / t ^ 2) := by
      ext t
      simp only [φ, RadialBasis.gaussianKernel_def, ← Real.exp_add, mul_assoc]
      congr 2; ring
    rw [heq_fn, hsub, maternM4_def]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [α]
    field_simp [hpi_ne]
    ring
  have hφ_cont : ContinuousOn φ (Ioi 0) :=
    ((continuous_pow 4).mul (by fun_prop)).continuousOn
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_cont : ContinuousOn
        (fun t : ℝ ↦ RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k)) (Ioi 0) :=
      fun t ht ↦ by
      rw [show (fun s : ℝ ↦ RadialBasis.gaussianKernel (1 / (4 * s ^ 2)) (x j) (x k)) =
        fun s : ℝ ↦ Real.exp (-(1 / (4 * s ^ 2)) * ‖x j - x k‖ ^ 2) by
        ext s; rw [RadialBasis.gaussianKernel_def]]
      exact (Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero four_ne_zero (pow_ne_zero 2 (ne_of_gt ht)))).neg).mul
          continuousAt_const)).continuousWithinAt
    refine (integrableOn_Ioi_pow_four_mul_exp_neg_sq.const_mul |w j * w k|).mono'
      ((continuousOn_const.mul (hφ_cont.mul hgk_cont)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hφt : 0 ≤ φ t := mul_nonneg (by positivity) (Real.exp_pos _).le
    have hgk_le : RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k) ≤ 1 := by
      rw [RadialBasis.gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr
        (by linarith [show 0 ≤ (1 / (4 * t ^ 2)) * ‖x j - x k‖ ^ 2 by positivity])
    have hgk_nn : 0 ≤ RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k) := by
      rw [RadialBasis.gaussianKernel_def]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, show |g j k t| =
        |w j * w k| * (φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k)) by
      simp only [g, abs_mul, abs_of_nonneg hφt, abs_of_nonneg hgk_nn]]
    calc |w j * w k| * (φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k))
        ≤ |w j * w k| * (φ t * 1) := by gcongr
      _ = |w j * w k| * φ t := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, w j * w k * maternM4 (x j - x k)) = α * ∫ t in Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, w j * w k * maternM4 (x j - x k)
        = ∑ j, ∑ k, α * ∫ t in Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrep (x j) (x k), show g j k = fun t ↦ (w j * w k) *
              (φ t * RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k)) from rfl,
              integral_const_mul]; ring
      _ = α * ∑ j, ∑ k, ∫ t in Ioi (0 : ℝ), g j k t := by simp_rw [← Finset.mul_sum]
      _ = α * ∑ j, ∫ t in Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = α * ∫ t in Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]
  have hα : 0 < α := by dsimp only [α]; positivity
  refine mul_pos hα ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
        (V := EuclideanSpace ℝ (Fin n)) (t := 1 / (4 * t ^ 2))
        (by positivity))).2 N x hx w hw
    rw [show F t = φ t * ∑ j, ∑ k, w j * w k *
        RadialBasis.gaussianKernel (1 / (4 * t ^ 2)) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (mul_pos (by positivity) (Real.exp_pos _)) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- `maternM0` belongs to the Lipschitz-Hölder class `MemHolderC2k 0 1` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem memHolderC2k_maternM0 {n : ℕ} : MemHolderC2k 0 1 (maternM0 (n := n)) := by
  refine ⟨1, 1, zero_le_one, zero_le_one, zero_lt_one, ?_, fun z _ ↦ ?_⟩
  · simp only [mul_zero, Nat.cast_zero, contDiff_zero]
    rw [show (maternM0 (n := n)) = fun z ↦ Real.exp (-‖z‖) from funext maternM0_def]
    fun_prop
  · simp only [Nat.mul_zero, Real.rpow_one, one_mul]
    have hnorm : ‖iteratedFDeriv ℝ 0 (maternM0 (n := n)) z -
        iteratedFDeriv ℝ 0 (maternM0 (n := n)) 0‖ = |maternM0 z - maternM0 (n := n) 0| := by
      have hle1 : ‖iteratedFDeriv ℝ 0 (maternM0 (n := n)) z -
          iteratedFDeriv ℝ 0 (maternM0 (n := n)) 0‖ ≤ |maternM0 z - maternM0 (n := n) 0| := by
        rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
        intro _; simp
      have hle2 : |maternM0 z - maternM0 (n := n) 0| ≤
          ‖iteratedFDeriv ℝ 0 (maternM0 (n := n)) z -
            iteratedFDeriv ℝ 0 (maternM0 (n := n)) 0‖ := by
        simpa [Real.norm_eq_abs] using
          (iteratedFDeriv ℝ 0 (maternM0 (n := n)) z -
            iteratedFDeriv ℝ 0 (maternM0 (n := n)) 0).le_opNorm 0
      exact le_antisymm hle1 hle2
    rw [hnorm, maternM0_def, maternM0_def, norm_zero, neg_zero, Real.exp_zero, abs_sub_comm]
    have hle1 : Real.exp (-‖z‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg z])
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [Real.add_one_le_exp (-‖z‖)]

/-- Shared proof of Proposition 2.2 for any Matérn kernel
`Φ (u - v) = c * Real.maternKernel ν 1 u v` in `MemHolderC2k k 1 Φ`. -/
theorem exists_matern_sobolev_interp_error_of_eq_mul_maternKernel {n k : ℕ} [NeZero n]
    {R θ ν c : ℝ} (hν : 0 < ν) (hc : 0 < c)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ_spd : Matrix.IsStrictlyPosDefKernel (fun u v ↦ Φ (u - v)))
    (hΦ_eq : ∀ u v : EuclideanSpace ℝ (Fin n), Φ (u - v) = c * Real.maternKernel ν 1 u v)
    (hΦ_mem : MemHolderC2k k 1 Φ) :
    let ha : (0 : ℝ) < 1 := zero_lt_one
    let H := Real.MaternRKHS (EuclideanSpace ℝ (Fin n)) hν ha
    let _ : RKHS ℝ H (EuclideanSpace ℝ (Fin n)) ℝ := Real.MaternRKHS.instRKHS
    ∃ h₀ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ f (y : Ω),
          let u : H := (Real.maternRKHSToSobolevCLE hν ha).symm f
          |u y.1 - RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1| ≤
            C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + 1 / 2) *
              ‖f‖ := by
  intro ha H _
  let HΩ := (Real.posSemidef_maternKernel hν ha (E := EuclideanSpace ℝ (Fin n))).submatrix
    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
  let _ : RKHS ℝ HΩ.KolmogorovSpace Ω ℝ := HΩ.rkhs
  have hκ_eq : ∀ a b : Ω,
      RKHS.kernel HΩ.KolmogorovSpace a b 1 = (c⁻¹ * Φ (a.1 - b.1)) := fun a b ↦ by
    rw [HΩ.rkhs_kernel_one a b]
    change Real.maternKernel ν 1 a.1 b.1 = c⁻¹ * Φ (a.1 - b.1)
    rw [hΦ_eq a.1 b.1, inv_mul_cancel_left₀ hc.ne']
  have hΦc_spd : Matrix.IsStrictlyPosDefKernel
      (fun u v : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ * Φ (u - v)) := by
    rw [Matrix.isStrictlyPosDefKernel_iff] at hΦ_spd ⊢
    refine ⟨fun u v ↦ by rw [hΦ_spd.1 u v], fun N pts hpts coeff hcoeff ↦ ?_⟩
    have hpull : (∑ j, ∑ l, coeff j * coeff l * (c⁻¹ * Φ (pts j - pts l))) =
        c⁻¹ * ∑ j, ∑ l, coeff j * coeff l * Φ (pts j - pts l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; exact mul_pos (inv_pos.mpr hc) (hΦ_spd.2 N pts hpts coeff hcoeff)
  have hΦc_mem : MemHolderC2k k 1 (fun z : EuclideanSpace ℝ (Fin n) ↦ c⁻¹ * Φ z) :=
    hΦ_mem.const_mul (inv_nonneg.mpr hc.le)
  obtain ⟨h₀, hh₀, C_Φ, hC_Φ, herr⟩ := exists_rbfInterp_error_of_memHolderC2k k hΩ hbdd
    hΦc_spd hκ_eq hΦc_mem
  let C_sob : ℝ := Real.maternNormUpperConst (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ν 1
  have hC_sob_pos : 0 < C_sob :=
    Real.maternNormUpperConst_pos (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) hν ha
  refine ⟨h₀, hh₀, C_Φ * C_sob, mul_pos hC_Φ hC_sob_pos, ?_⟩
  intro ι _ _ _ x hx hh f y
  dsimp only
  set u : H := (Real.maternRKHSToSobolevCLE hν ha).symm f
  let V_sub : Submodule ℝ H :=
    (Submodule.span ℝ (Set.range fun z : Ω ↦ Real.maternKerElem hν ha z.1)).topologicalClosure
  let φ : Ω → V_sub := fun z ↦
    ⟨Real.maternKerElem hν ha z.1,
      subset_closure (Submodule.subset_span ⟨z, rfl⟩)⟩
  have hinner : ∀ a b : Ω, ⟪φ a, φ b⟫_ℝ = Real.maternKernel ν 1 a.1 b.1 := fun a b ↦ by
    change ⟪Real.maternKerElem hν ha a.1, Real.maternKerElem hν ha b.1⟫_ℝ = _
    rw [Real.inner_maternKerElem_left, Real.maternKerElem_apply, Real.maternKernel_def]
  have hdense : (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have horth_span : ∀ g ∈ Submodule.span ℝ (Set.range fun z : Ω ↦ Real.maternKerElem hν ha z.1),
        ⟪g, (w : H)⟫_ℝ = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨z, rfl⟩
        have h0 : ⟪φ z, w⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range.mpr ⟨z, rfl⟩)) hw
        exact h0
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
      | smul d _ _ ih => rw [real_inner_smul_left, ih, mul_zero]
    have hclosed_orth : IsClosed {g : H | ⟪g, (w : H)⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hw_self : ⟪(w : H), (w : H)⟫_ℝ = 0 :=
      hclosed_orth.closure_subset_iff.mpr horth_span w.2
    exact Subtype.ext (inner_self_eq_zero.mp hw_self)
  let E_sub := HΩ.kolmogorovEquiv φ hinner hdense
  let v : V_sub := ⟨V_sub.starProjection u, Submodule.starProjection_apply_mem V_sub u⟩
  let uΩ : HΩ.KolmogorovSpace := E_sub.symm v
  have huΩ_apply : ∀ z : Ω, uΩ z = u z.1 := fun z ↦ by
    rw [HΩ.rkhs_apply, ← E_sub.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      HΩ.kolmogorovEquiv_apply φ hinner hdense z, real_inner_comm]
    change ⟪V_sub.starProjection u, Real.maternKerElem hν ha z.1⟫_ℝ = u z.1
    have horth : ⟪u - V_sub.starProjection u, Real.maternKerElem hν ha z.1⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (subset_closure (Submodule.subset_span (Set.mem_range.mpr ⟨z, rfl⟩)))
        (V_sub.sub_starProjection_mem_orthogonal u)
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [← horth, real_inner_comm, Real.inner_maternKerElem_left]
  have hinterp_eq :
      RKHS.kernelInterpolant HΩ.KolmogorovSpace x (fun j ↦ uΩ (x j)) y =
        RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1 := by
    rw [RKHS.kernelInterpolant_apply_eq_dotProduct, RKHS.kernelInterpolant_apply_eq_dotProduct]
    have hcol_eq : RKHS.collocationMatrix HΩ.KolmogorovSpace x =
        RKHS.collocationMatrix H (fun j ↦ (x j).1) := by
      ext i j
      rw [RKHS.collocationMatrix_apply, RKHS.collocationMatrix_apply, HΩ.rkhs_kernel_one]
      change Real.maternKernel ν 1 (x i).1 (x j).1 = RKHS.kernel H (x i).1 (x j).1 1
      rw [Real.kernel_maternRKHS_one, Real.maternKernel_def]
    have hvec_eq : (fun j ↦ RKHS.kernel HΩ.KolmogorovSpace y (x j) 1) =
        fun j ↦ RKHS.kernel H y.1 (x j).1 1 := funext fun j ↦ by
      rw [HΩ.rkhs_kernel_one]
      change Real.maternKernel ν 1 y.1 (x j).1 = RKHS.kernel H y.1 (x j).1 1
      rw [Real.kernel_maternRKHS_one, Real.maternKernel_def]
    have hval_eq : (fun j ↦ uΩ (x j)) = fun j ↦ u (x j).1 := funext fun j ↦ huΩ_apply (x j)
    rw [hcol_eq, hvec_eq, hval_eq]
  have hnorm_uΩ : ‖uΩ‖ ≤ ‖u‖ :=
    (LinearIsometryEquiv.norm_map E_sub.symm v).trans_le
      (Submodule.norm_starProjection_apply_le V_sub u)
  have hnorm_u : ‖u‖ ≤ C_sob * ‖f‖ := by
    rw [← Real.maternRKHSToSobolevCLE_symm_apply (hν := hν) (ha := ha) f]
    exact Real.norm_le_maternNormUpperConst_mul_norm_toSobolev u
  have hbound := herr x hx hh uΩ y
  rw [huΩ_apply y, hinterp_eq] at hbound
  calc |u y.1 - RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1|
      ≤ C_Φ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + 1 / 2) * ‖uΩ‖ :=
        hbound
    _ ≤ C_Φ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + 1 / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_left hnorm_uΩ
          (mul_nonneg hC_Φ.le (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _))
    _ ≤ C_Φ * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + 1 / 2) *
          (C_sob * ‖f‖) :=
        mul_le_mul_of_nonneg_left hnorm_u
          (mul_nonneg hC_Φ.le (Real.rpow_nonneg (Metric.fillDistance_nonneg _ _) _))
    _ = C_Φ * C_sob * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((k : ℝ) + 1 / 2) *
          ‖f‖ := by ring

/-- **Proposition 2.2 (Case $k = 0$)**: on any bounded domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) satisfying `Metric.HasInteriorConeCondition R θ Ω`,
for every `f : RealFracSobolev (EuclideanSpace ℝ (Fin n)) (1 / 2 + n / 2)`,
its Matérn-$C^0$ ($\phi_{M_0}$) native-space interpolant satisfies
$|f_{\text{rep}}(\mathbf{x}) - \mathcal{I}_{M_0}(f_{\text{rep}})(\mathbf{x})| \le C h^{1/2} \|f\|$
for all $\mathbf{x} \in \Omega$ and sufficiently small fill distance $h \le h_0$. -/
theorem exists_maternC0_sobolev_interp_error {n : ℕ} [NeZero n] {R θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Metric.HasInteriorConeCondition R θ Ω)
    (hbdd : Bornology.IsBounded Ω) :
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := zero_lt_one
    let H := Real.MaternRKHS (EuclideanSpace ℝ (Fin n)) hν ha
    let _ : RKHS ℝ H (EuclideanSpace ℝ (Fin n)) ℝ := Real.MaternRKHS.instRKHS
    ∃ h₀ > 0, ∃ C > 0,
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (x : ι → Ω),
        Function.Injective x →
        Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω ≤ h₀ →
        ∀ f (y : Ω),
          let u : H := (Real.maternRKHSToSobolevCLE hν ha).symm f
          |u y.1 - RKHS.kernelInterpolant H (fun j ↦ (x j).1) (fun j ↦ u (x j).1) y.1| ≤
            C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ω) ^ ((1 : ℝ) / 2) *
              ‖f‖ := by
  intro hν ha H _
  simpa only [Nat.cast_zero, zero_add] using
    exists_matern_sobolev_interp_error_of_eq_mul_maternKernel (k := 0) hν zero_lt_one hΩ hbdd
      isStrictlyPosDefKernel_maternM0
      (fun u v ↦ by rw [maternM0_sub_eq_maternKernel, one_mul])
      memHolderC2k_maternM0

end Papers.arxiv_2501_09381
