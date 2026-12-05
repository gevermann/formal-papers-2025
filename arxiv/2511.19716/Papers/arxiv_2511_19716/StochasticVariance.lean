module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Moments.SecondMomentMatrix

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Preconditioned SGD Updates, Weighted Variance, and Stochastic Recurrence Bounds

This module formalizes the stochastic and algebraic foundations for preconditioned stochastic
gradient descent (PSGD) in the geometry induced by a symmetric positive-definite preconditioner
$M \succ 0$:

1. **Preconditioned SGD update (`psgdStep`, `IsPSGDSequence`)**: one-step update
   $w_{k+1} = w_k - \alpha_k M^{-1} g_k$, recovery of vanilla SGD at $M = I$, and exact step-length
   duality $\|w_{k+1} - w_k\|_M = |\alpha_k|\,\|g_k\|_{M^{-1}}$.
2. **Weighted gradient variance and trace-covariance identities (`weightedVariance`)**: variance
   $\mathbb{V}_\mu[X, \|\cdot\|_W] = \mathbb{E}[\|X\|_W^2] - \|\mathbb{E}[X]\|_W^2$, centering
   identity $\mathbb{E}[\|X - \mathbb{E}[X]\|_W^2]$, nonnegativity, affine second-moment transfer,
   and exact trace-covariance formulas $\mathrm{tr}(W\,\mathrm{Cov}(X))$ and
   $\mathrm{tr}(M^{-1}\Sigma)$.
3. **Linear and harmonic scalar recurrences**: finite-horizon and infinite-horizon contraction
   bounds for fixed stepsizes ($x_{j+1} \le (1-\rho) x_j + b$, with convergence to $b/\rho$) and
   harmonic stepsizes ($x_{j+1} \le (1 - a/(\gamma+j)) x_j + b/(\gamma+j)^2$, yielding
   $x_k \le \nu / (\gamma + k)$).
4. **Conditional second-moment Markov inequality and finite-horizon union bounds**: conditional
   overshoot probability bound $\mathbb{P}(Y > \Delta \mid \mathcal{F}) \le
   \mathbb{E}[Y^2 \mid \mathcal{F}] / \Delta^2$, complementary containment lower bound
   $\mathbb{P}(Y \le \Delta \mid \mathcal{F}) \ge 1 - \mathbb{E}[Y^2 \mid \mathcal{F}] / \Delta^2$,
   and finite-horizon union bounds over $\mathrm{Icc}\,1\,n$.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `psgdStep`, `psgdStep_def`, `psgdStep_zero_lr`, `psgdStep_zero_grad`, `psgdStep_one`,
  `psgdStep_sub_self`, `weightedNorm_psgdStep_sub`, `IsPSGDSequence`, `isPSGDSequence_def`,
  `isPSGDSequence_iff`.
- `weightedVariance`, `weightedVariance_def`, `weightedVariance_zero`,
  `second_moment_eq_weightedVariance_add_sq`, `weightedVariance_eq_integral_sub_mean`,
  `weightedVariance_nonneg`, `weightedVariance_eq_trace_mul_covMatrix_map`,
  `weightedVariance_eq_trace_mul_crossCovMatrix`,
  `weightedVariance_inv_eq_trace_mul_crossCovMatrix`,
  `weightedVariance_inv_eq_trace_mul_covMatrix_map`, `second_moment_le_of_weightedVariance_le`.
- `linear_recurrence_le`, `linear_recurrence_nat_le`, `tendsto_linear_recurrence_bound`,
  `harmonic_recurrence_le`, `harmonic_recurrence_nat_le`.
- `condExp_indicator_gt_le_div_sq`, `condExp_indicator_le_ge_one_sub_div_sq`,
  `measureReal_biUnion_Icc_le_sum`, `measureReal_compl_biInter_Icc_le_sum`.
- `weightedVariance_inv_stdGaussian_fin_two`, `linear_recurrence_equality_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{alg:PSGD}` (lines 159–161, 478, 1295, 1430): `psgdStep`, `psgdStep_one`,
  `weightedNorm_psgdStep_sub`, `IsPSGDSequence`.
- `\label{var2}`, `\label{assumption:66}`, `\label{eq:9}` (lines 258–288, 1271–1274):
  `weightedVariance`, `second_moment_eq_weightedVariance_add_sq`,
  `weightedVariance_eq_integral_sub_mean`, `weightedVariance_nonneg`,
  `weightedVariance_eq_trace_mul_crossCovMatrix`,
  `weightedVariance_inv_eq_trace_mul_crossCovMatrix`,
  `weightedVariance_inv_eq_trace_mul_covMatrix_map`, `second_moment_le_of_weightedVariance_le`.
- `\label{1stmainthm}`, `\label{2ndmainthm}`, `\label{thm:3rdmainthm}`, `\label{thm:4thmainthm}`,
  `\label{thm:1}`, `\label{thm:2}` (lines 1357–1371, 1394–1413, 1495–1506, 1650–1681):
  `linear_recurrence_le`, `linear_recurrence_nat_le`, `tendsto_linear_recurrence_bound`,
  `harmonic_recurrence_le`, `harmonic_recurrence_nat_le`.
- `\label{lem:onestep}`, `\label{eq:ETc-fixed}` (lines 436–444, 482–487, 1418–1443, 1509–1517,
  1683–1687): `condExp_indicator_gt_le_div_sq`, `condExp_indicator_le_ge_one_sub_div_sq`,
  `measureReal_biUnion_Icc_le_sum`, `measureReal_compl_biInter_Icc_le_sum`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Preconditioned SGD Update and Step-Length Duality -/

section PSGDStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step of preconditioned stochastic gradient descent $w - \alpha M^{-1} g$ on
`EuclideanSpace ℝ ι` with preconditioner matrix $M$ and learning rate $\alpha$. -/
noncomputable def psgdStep (M : Matrix ι ι ℝ) (α : ℝ) (w g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  w - α • M⁻¹.toEuclideanLin g

/-- Unfolded definition of `psgdStep`. -/
theorem psgdStep_def (M : Matrix ι ι ℝ) (α : ℝ) (w g : EuclideanSpace ℝ ι) :
    psgdStep M α w g = w - α • M⁻¹.toEuclideanLin g := by rfl

@[simp, grind =]
theorem psgdStep_zero_lr (M : Matrix ι ι ℝ) (w g : EuclideanSpace ℝ ι) :
    psgdStep M 0 w g = w := by
  simp [psgdStep_def]

@[simp, grind =]
theorem psgdStep_zero_grad (M : Matrix ι ι ℝ) (α : ℝ) (w : EuclideanSpace ℝ ι) :
    psgdStep M α w 0 = w := by
  simp [psgdStep_def]

/-- When the preconditioner is the identity matrix $M = 1$, `psgdStep` recovers the standard
unpreconditioned SGD step $w - \alpha g$. -/
@[simp, grind =]
theorem psgdStep_one (α : ℝ) (w g : EuclideanSpace ℝ ι) :
    psgdStep (1 : Matrix ι ι ℝ) α w g = w - α • g := by
  simp [psgdStep_def, Matrix.toEuclideanLin]

/-- Displacement of a preconditioned SGD step from the current iterate:
$\mathrm{psgdStep}(M, \alpha, w, g) - w = -(\alpha \cdot M^{-1} g)$. -/
theorem psgdStep_sub_self (M : Matrix ι ι ℝ) (α : ℝ) (w g : EuclideanSpace ℝ ι) :
    psgdStep M α w g - w = -(α • M⁻¹.toEuclideanLin g) := by
  rw [psgdStep_def, sub_sub_cancel_left]

/-- For a positive-definite preconditioner $M$, the $M$-weighted step length of `psgdStep` equals
$|\alpha|$ times the $M^{-1}$-weighted norm of the stochastic gradient $g$. -/
theorem weightedNorm_psgdStep_sub {M : Matrix ι ι ℝ} (hM : M.PosDef) (α : ℝ)
    (w g : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm M (psgdStep M α w g - w) = |α| * Matrix.weightedNorm M⁻¹ g := by
  rw [psgdStep_sub_self, Matrix.weightedNorm_neg, Matrix.weightedNorm_smul,
    Matrix.weightedNorm_toEuclideanLin_inv_eq hM]

/-- Predicate asserting that an iterate sequence $(w_k)_{k \ge 1}$ is generated by preconditioned
SGD updates $w_{k+1} = w_k - \alpha_k M^{-1} g_k$ for all $k \ge 1$. -/
def IsPSGDSequence (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w g : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ k : ℕ, 1 ≤ k → w (k + 1) = psgdStep M (α k) (w k) (g k)

/-- Unfolded definition of `IsPSGDSequence`. -/
theorem isPSGDSequence_def (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w g : ℕ → EuclideanSpace ℝ ι) :
    IsPSGDSequence M α w g =
      (∀ k : ℕ, 1 ≤ k → w (k + 1) = psgdStep M (α k) (w k) (g k)) := by rfl

@[grind =]
theorem isPSGDSequence_iff {M : Matrix ι ι ℝ} {α : ℕ → ℝ} {w g : ℕ → EuclideanSpace ℝ ι} :
    IsPSGDSequence M α w g ↔
      ∀ k : ℕ, 1 ≤ k → w (k + 1) = psgdStep M (α k) (w k) (g k) := by rfl

end PSGDStep

/-! ### Section 2: Weighted Variance and Trace-Covariance Identities -/

section WeightedVariance

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Variance of a Euclidean-valued random vector $X$ measured in the quadratic seminorm induced by
$W$: $\mathbb{V}_\mu[X, \|\cdot\|_W] := \int \|X(\omega)\|_W^2\,d\mu - \|\int X\,d\mu\|_W^2$. -/
noncomputable def weightedVariance (μ : Measure Ω) (W : Matrix ι ι ℝ)
    (X : Ω → EuclideanSpace ℝ ι) : ℝ :=
  (∫ ω, Matrix.weightedNorm W (X ω) ^ 2 ∂μ) - Matrix.weightedNorm W (∫ ω, X ω ∂μ) ^ 2

/-- Unfolded definition of `weightedVariance`. -/
theorem weightedVariance_def (μ : Measure Ω) (W : Matrix ι ι ℝ) (X : Ω → EuclideanSpace ℝ ι) :
    weightedVariance μ W X =
      (∫ ω, Matrix.weightedNorm W (X ω) ^ 2 ∂μ) - Matrix.weightedNorm W (∫ ω, X ω ∂μ) ^ 2 := by
  rfl

@[simp, grind =]
theorem weightedVariance_zero (μ : Measure Ω) (W : Matrix ι ι ℝ) :
    weightedVariance μ W 0 = 0 := by
  simp [weightedVariance_def]

/-- Parallel-axis decomposition of the $W$-weighted second moment into `weightedVariance` plus the
squared $W$-weighted norm of the expectation. -/
theorem second_moment_eq_weightedVariance_add_sq (μ : Measure Ω) (W : Matrix ι ι ℝ)
    (X : Ω → EuclideanSpace ℝ ι) :
    ∫ ω, Matrix.weightedNorm W (X ω) ^ 2 ∂μ =
      weightedVariance μ W X + Matrix.weightedNorm W (∫ ω, X ω ∂μ) ^ 2 := by
  rw [weightedVariance_def, sub_add_cancel]

/-- Affine second-moment bound from first-moment norm growth and affine `weightedVariance` control:
if $\|\mathbb{E}[X]\|_W \le \mu_G G$ and $\mathbb{V}_\mu[X, \|\cdot\|_W] \le K + K_V G^2$, then
$\mathbb{E}[\|X\|_W^2] \le (K_V + \mu_G^2) G^2 + K$. -/
theorem second_moment_le_of_weightedVariance_le {μ : Measure Ω} {W : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} {μ_G G K K_V : ℝ}
    (hmean : Matrix.weightedNorm W (∫ ω, X ω ∂μ) ≤ μ_G * G)
    (hvar : weightedVariance μ W X ≤ K + K_V * G ^ 2) :
    ∫ ω, Matrix.weightedNorm W (X ω) ^ 2 ∂μ ≤ (K_V + μ_G ^ 2) * G ^ 2 + K := by
  have hsq : Matrix.weightedNorm W (∫ ω, X ω ∂μ) ^ 2 ≤ (μ_G * G) ^ 2 :=
    pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) hmean 2
  rw [second_moment_eq_weightedVariance_add_sq]
  linarith [show (μ_G * G) ^ 2 = μ_G ^ 2 * G ^ 2 by ring]

section ProbabilitySpace

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- On a probability space, for any positive-semidefinite weight matrix $W$ and square-integrable
random vector $X$, `weightedVariance` equals the expected squared $W$-norm about the mean:
$\mathbb{V}_\mu[X, \|\cdot\|_W] = \int \|X(\omega) - \int X\,d\mu\|_W^2\,d\mu$. -/
theorem weightedVariance_eq_integral_sub_mean {W : Matrix ι ι ℝ} {X : Ω → EuclideanSpace ℝ ι}
    (hW : W.PosSemidef) (hX : MemLp X 2 μ) :
    weightedVariance μ W X = ∫ ω, Matrix.weightedNorm W (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt W)
  have hL_norm (u : EuclideanSpace ℝ ι) : Matrix.weightedNorm W u = ‖L u‖ := by
    simpa only [L, Matrix.toEuclideanCLM_apply] using Matrix.weightedNorm_eq_norm_sqrt hW u
  have hLX : MemLp (fun ω ↦ L (X ω)) 2 μ := L.comp_memLp' hX
  have hL_int : ∫ ω, L (X ω) ∂μ = L (∫ ω, X ω ∂μ) :=
    L.integral_comp_comm (hX.integrable one_le_two)
  have hcent := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered (μ := μ)
    hLX (memLp_const (0 : EuclideanSpace ℝ ι))
  simp only [sub_zero, integral_zero] at hcent
  rw [hL_int] at hcent
  simp_rw [← map_sub, ← hL_norm] at hcent
  rw [weightedVariance_def, hcent]
  ring

/-- Nonnegativity of `weightedVariance` on a probability space for any positive-semidefinite matrix
$W$ and square-integrable random vector $X$. -/
theorem weightedVariance_nonneg {W : Matrix ι ι ℝ} {X : Ω → EuclideanSpace ℝ ι}
    (hW : W.PosSemidef) (hX : MemLp X 2 μ) :
    0 ≤ weightedVariance μ W X := by
  rw [weightedVariance_eq_integral_sub_mean hW hX]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace-covariance identity with respect to the pushforward law `μ.map X`: for positive
semidefinite $W$ and square-integrable $X$,
$\mathbb{V}_\mu[X, \|\cdot\|_W] = \mathrm{tr}(W\,\mathrm{Cov}(\mu.\mathrm{map}\,X))$. -/
theorem weightedVariance_eq_trace_mul_covMatrix_map {W : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} (hW : W.PosSemidef) (hX : MemLp X 2 μ) :
    weightedVariance μ W X = (W * TauCeti.covMatrix (μ.map X)).trace := by
  rw [weightedVariance_eq_integral_sub_mean hW hX]
  have hpt (ω : Ω) : Matrix.weightedNorm W (X ω - ∫ ω', X ω' ∂μ) ^ 2 =
      ⟪W.toEuclideanLin (X ω - ∫ ω', X ω' ∂μ), X ω - ∫ ω', X ω' ∂μ⟫_ℝ := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hW, real_inner_comm]
  simp_rw [hpt]
  exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hX W

/-- Trace-covariance identity in terms of `ProbabilityTheory.crossCovMatrix`: for positive
semidefinite $W$ and square-integrable $X$,
$\mathbb{V}_\mu[X, \|\cdot\|_W] = \mathrm{tr}(W\,\mathrm{crossCovMatrix}\,\mu\,X\,X)$. -/
theorem weightedVariance_eq_trace_mul_crossCovMatrix {W : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} (hW : W.PosSemidef) (hX : MemLp X 2 μ) :
    weightedVariance μ W X = (W * crossCovMatrix μ X X).trace := by
  rw [weightedVariance_eq_trace_mul_covMatrix_map hW hX,
    crossCovMatrix_self_eq_covMatrix_map hX.aestronglyMeasurable.aemeasurable]

/-- Dual preconditioned variance identity in terms of `crossCovMatrix`: for positive-definite $M$
and square-integrable $X$,
$\mathbb{V}_\mu[X, \|\cdot\|_{M^{-1}}] =
\mathrm{tr}(M^{-1}\,\mathrm{crossCovMatrix}\,\mu\,X\,X)$. -/
theorem weightedVariance_inv_eq_trace_mul_crossCovMatrix {M : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} (hM : M.PosDef) (hX : MemLp X 2 μ) :
    weightedVariance μ M⁻¹ X = (M⁻¹ * crossCovMatrix μ X X).trace :=
  weightedVariance_eq_trace_mul_crossCovMatrix hM.inv.posSemidef hX

/-- Dual preconditioned variance identity in terms of `TauCeti.covMatrix (μ.map X)`: for
positive-definite $M$ and square-integrable $X$,
$\mathbb{V}_\mu[X, \|\cdot\|_{M^{-1}}] = \mathrm{tr}(M^{-1}\,\mathrm{Cov}(\mu.\mathrm{map}\,X))$. -/
theorem weightedVariance_inv_eq_trace_mul_covMatrix_map {M : Matrix ι ι ℝ}
    {X : Ω → EuclideanSpace ℝ ι} (hM : M.PosDef) (hX : MemLp X 2 μ) :
    weightedVariance μ M⁻¹ X = (M⁻¹ * TauCeti.covMatrix (μ.map X)).trace :=
  weightedVariance_eq_trace_mul_covMatrix_map hM.inv.posSemidef hX

end ProbabilitySpace

end WeightedVariance

/-! ### Section 3: Scalar Linear and Harmonic Recurrence Bounds -/

section Recurrences

/-- Finite-horizon scalar linear contraction bound: if $0 < \rho \le 1$ and
$x_{j+1} \le (1 - \rho) x_j + b$ for all $1 \le j \le T - 1$, then
$x_k \le b / \rho + (1 - \rho)^{k - 1} (x_1 - b / \rho)$ for all $1 \le k \le T$. -/
theorem linear_recurrence_le {x : ℕ → ℝ} {ρ b : ℝ} {T : ℕ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ T - 1 → x (j + 1) ≤ (1 - ρ) * x j + b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    x k ≤ b / ρ + (1 - ρ) ^ (k - 1) * (x 1 - b / ρ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with hm0 | hm_pos
    · have hm : m = 0 := by omega
      subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      have hmT1 : m ≤ T - 1 := by omega
      have hmT : m ≤ T := by omega
      have hstep := hx m hm1 hmT1
      have hprev := ih hm1 hmT
      have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
      have hcancel : (1 - ρ) * (b / ρ) + b = b / ρ := by
        have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
        calc (1 - ρ) * (b / ρ) + b = b / ρ - ρ * (b / ρ) + b := by ring
          _ = b / ρ - b + b := by rw [mul_div_cancel₀ b hρ_ne]
          _ = b / ρ := by ring
      have hexp : m + 1 - 1 = (m - 1) + 1 := by omega
      calc x (m + 1)
          ≤ (1 - ρ) * x m + b := hstep
        _ ≤ (1 - ρ) * (b / ρ + (1 - ρ) ^ (m - 1) * (x 1 - b / ρ)) + b :=
            add_le_add_left (mul_le_mul_of_nonneg_left hprev h1ρ) b
        _ = ((1 - ρ) * (b / ρ) + b) +
              ((1 - ρ) * (1 - ρ) ^ (m - 1)) * (x 1 - b / ρ) := by ring
        _ = b / ρ + (1 - ρ) ^ (m + 1 - 1) * (x 1 - b / ρ) := by
            rw [hcancel, ← pow_succ', hexp]

/-- Infinite-horizon scalar linear contraction bound: if $0 < \rho \le 1$ and
$x_{j+1} \le (1 - \rho) x_j + b$ for all $j \ge 1$, then
$x_k \le b / \rho + (1 - \rho)^{k - 1} (x_1 - b / \rho)$ for all $k \ge 1$. -/
theorem linear_recurrence_nat_le {x : ℕ → ℝ} {ρ b : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hx : ∀ j : ℕ, 1 ≤ j → x (j + 1) ≤ (1 - ρ) * x j + b)
    {k : ℕ} (hk1 : 1 ≤ k) :
    x k ≤ b / ρ + (1 - ρ) ^ (k - 1) * (x 1 - b / ρ) :=
  linear_recurrence_le hρ_pos hρ_le (fun j hj1 _ ↦ hx j hj1) hk1 le_rfl

/-- Asymptotic convergence of the geometric-plus-floor upper bound: for $0 < \rho \le 1$,
$C + (1 - \rho)^{k - 1} (x_1 - C) \to C$ as $k \to \infty$. -/
theorem tendsto_linear_recurrence_bound {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (C x₁ : ℝ) :
    Tendsto (fun k : ℕ ↦ C + (1 - ρ) ^ (k - 1) * (x₁ - C)) atTop (𝓝 C) := by
  have hsub : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun k hk ↦ by omega⟩
  have hpow : Tendsto (fun k : ℕ ↦ (1 - ρ) ^ (k - 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hρ_le)
      (sub_lt_self 1 hρ_pos)).comp hsub
  simpa using (tendsto_const_nhds (x := C)).add (hpow.mul_const (x₁ - C))

/-- Finite-horizon harmonic-stepsize recurrence bound: if $0 < \gamma$, $1 < a$, $0 \le b$, and for
every $1 \le j \le T - 1$ both $0 \le 1 - a / (\gamma + j)$ and
$x_{j+1} \le (1 - a / (\gamma + j)) x_j + b / (\gamma + j)^2$ hold, then with
$\nu := \max(b / (a - 1), (\gamma + 1) x_1)$ we have $x_k \le \nu / (\gamma + k)$ for all
$1 \le k \le T$. -/
theorem harmonic_recurrence_le {x : ℕ → ℝ} {γ a b : ℝ} {T : ℕ}
    (hγ : 0 < γ) (ha : 1 < a) (hb : 0 ≤ b)
    (hnonneg : ∀ j : ℕ, 1 ≤ j → j ≤ T - 1 → 0 ≤ 1 - a / (γ + (j : ℝ)))
    (hx : ∀ j : ℕ, 1 ≤ j → j ≤ T - 1 →
      x (j + 1) ≤ (1 - a / (γ + (j : ℝ))) * x j + b / (γ + (j : ℝ)) ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    x k ≤ max (b / (a - 1)) ((γ + 1) * x 1) / (γ + (k : ℝ)) := by
  set ν : ℝ := max (b / (a - 1)) ((γ + 1) * x 1)
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hν_nonneg : 0 ≤ ν := (div_nonneg hb ha1.le).trans (le_max_left _ _)
  have hb_le : b ≤ (a - 1) * ν := (div_le_iff₀' ha1).mp (le_max_left _ _)
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk1 with hm0 | hm_pos
    · have hm : m = 0 := by omega
      subst hm
      simp only [Nat.zero_add, Nat.cast_one]
      exact (le_div_iff₀' (by linarith : 0 < γ + 1)).mpr (le_max_right _ _)
    · have hm1 : 1 ≤ m := by omega
      have hmT1 : m ≤ T - 1 := by omega
      have hmT : m ≤ T := by omega
      set t : ℝ := γ + (m : ℝ)
      have ht_pos : 0 < t := add_pos_of_pos_of_nonneg hγ (Nat.cast_nonneg m)
      have ht1_pos : 0 < t + 1 := by linarith
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have hcast : γ + ((m + 1 : ℕ) : ℝ) = t + 1 := by
        simp only [t, Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hcast]
      have hstep := hx m hm1 hmT1
      have hprev := ih hm1 hmT
      have hcoef := hnonneg m hm1 hmT1
      calc x (m + 1)
          ≤ (1 - a / t) * x m + b / t ^ 2 := hstep
        _ ≤ (1 - a / t) * (ν / t) + b / t ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left hprev hcoef) _
        _ = ((t - 1) * ν - ((a - 1) * ν - b)) / t ^ 2 := by
            have ht_ne : t ≠ 0 := ht_pos.ne'
            field_simp [ht_ne]
            ring
        _ ≤ (t - 1) * ν / t ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ ht2_pos.le
            linarith
        _ ≤ ν / (t + 1) := by
            rw [div_le_div_iff₀ ht2_pos ht1_pos]
            nlinarith

/-- Infinite-horizon harmonic-stepsize recurrence bound: if $0 < \gamma$, $1 < a$, $0 \le b$, and
for every $j \ge 1$ both $0 \le 1 - a / (\gamma + j)$ and
$x_{j+1} \le (1 - a / (\gamma + j)) x_j + b / (\gamma + j)^2$ hold, then
$x_k \le \max(b / (a - 1), (\gamma + 1) x_1) / (\gamma + k)$ for all $k \ge 1$. -/
theorem harmonic_recurrence_nat_le {x : ℕ → ℝ} {γ a b : ℝ}
    (hγ : 0 < γ) (ha : 1 < a) (hb : 0 ≤ b)
    (hnonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ 1 - a / (γ + (j : ℝ)))
    (hx : ∀ j : ℕ, 1 ≤ j →
      x (j + 1) ≤ (1 - a / (γ + (j : ℝ))) * x j + b / (γ + (j : ℝ)) ^ 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    x k ≤ max (b / (a - 1)) ((γ + 1) * x 1) / (γ + (k : ℝ)) :=
  harmonic_recurrence_le hγ ha hb (fun j hj1 _ ↦ hnonneg j hj1)
    (fun j hj1 _ ↦ hx j hj1) hk1 le_rfl

end Recurrences

/-! ### Section 4: Conditional Second-Moment Markov Inequality and Finite-Horizon Union Bounds -/

section ConditionalMarkov

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional second-moment Markov inequality: for a sub-$\sigma$-algebra $m \le m_0$, threshold
$\Delta > 0$, measurable real random variable $Y$, and integrable $Y^2$, the conditional
probability of $\{Y > \Delta\}$ given $m$ is bounded almost everywhere by
$\mathbb{E}[Y^2 \mid m] / \Delta^2$. -/
theorem condExp_indicator_gt_le_div_sq (hm : m ≤ m0) {Y : Ω → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hY_meas : Measurable Y) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    P[Set.indicator {ω | Δ < Y ω} (1 : Ω → ℝ) | m] ≤ᵐ[P]
      fun ω ↦ P[fun ω' ↦ Y ω' ^ 2 | m] ω / Δ ^ 2 := by
  set s : Set Ω := {ω | Δ < Y ω}
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_const hY_meas
  have hint_ind : Integrable (s.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hs_meas
  have hpt : ∀ ω : Ω, s.indicator (1 : Ω → ℝ) ω ≤ Y ω ^ 2 / Δ ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Pi.one_apply, one_le_div hΔ2]
      exact pow_le_pow_left₀ hΔ.le (le_of_lt hω) 2
    · rw [Set.indicator_of_notMem hω]
      exact div_nonneg (sq_nonneg _) hΔ2.le
  have hmono : P[s.indicator (1 : Ω → ℝ) | m] ≤ᵐ[P] P[fun ω ↦ Y ω ^ 2 / Δ ^ 2 | m] :=
    condExp_mono hint_ind (hY2.div_const (Δ ^ 2)) (Eventually.of_forall hpt)
  have hdiv : P[fun ω ↦ Y ω ^ 2 / Δ ^ 2 | m] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ Y ω' ^ 2 | m] ω / Δ ^ 2 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hY2.div_const (Δ ^ 2)) ?_ ?_ ?_).symm
    · exact fun _ _ _ ↦ (integrable_condExp.div_const (Δ ^ 2)).integrableOn
    · intro u hu _
      rw [integral_div, setIntegral_condExp hm hY2 hu, ← integral_div]
    · simpa only [div_eq_mul_inv] using
        ((stronglyMeasurable_condExp (μ := P) (m := m)
          (f := fun ω' ↦ Y ω' ^ 2)).mul_const (Δ ^ 2)⁻¹).aestronglyMeasurable
  filter_upwards [hmono, hdiv] with ω h1 h2
  exact h1.trans_eq h2

/-- Complementary conditional containment inequality: under the hypotheses of
`condExp_indicator_gt_le_div_sq`, the conditional expectation of
$\mathbf{1}_{\{Y \le \Delta\}}$ given $m$ is bounded below almost everywhere by
$1 - \mathbb{E}[Y^2 \mid m] / \Delta^2$. -/
theorem condExp_indicator_le_ge_one_sub_div_sq (hm : m ≤ m0) {Y : Ω → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hY_meas : Measurable Y) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    (fun ω ↦ 1 - P[fun ω' ↦ Y ω' ^ 2 | m] ω / Δ ^ 2) ≤ᵐ[P]
      P[Set.indicator {ω | Y ω ≤ Δ} (1 : Ω → ℝ) | m] := by
  set s : Set Ω := {ω | Δ < Y ω}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_const hY_meas
  have h1_int : Integrable (1 : Ω → ℝ) P := integrable_const (1 : ℝ)
  have hint_ind : Integrable (s.indicator (1 : Ω → ℝ)) P := h1_int.indicator hs_meas
  have hcompl : Set.indicator {ω | Y ω ≤ Δ} (1 : Ω → ℝ) =
      (1 : Ω → ℝ) - s.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : Δ < Y ω
    · have hnot : ¬ Y ω ≤ Δ := not_le.mpr hω
      simp [s, hω, hnot]
    · have hle : Y ω ≤ Δ := not_lt.mp hω
      simp [s, hω, hle]
  have hsub : P[(1 : Ω → ℝ) - s.indicator (1 : Ω → ℝ) | m] =ᵐ[P]
      P[(1 : Ω → ℝ) | m] - P[s.indicator (1 : Ω → ℝ) | m] :=
    condExp_sub h1_int hint_ind m
  have hconst : P[(1 : Ω → ℝ) | m] = (1 : Ω → ℝ) := condExp_const hm (1 : ℝ)
  have hgt := condExp_indicator_gt_le_div_sq hm hΔ hY_meas hY2
  rw [hcompl]
  filter_upwards [hsub, hgt] with ω hω_sub hω_gt
  rw [hω_sub, Pi.sub_apply, hconst, Pi.one_apply]
  linarith

end ConditionalMarkov

section FiniteHorizonUnionBound

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- Finite-horizon real-valued subadditivity over the discrete interval `Finset.Icc 1 n`:
$P.\mathrm{real}(\bigcup_{k=1}^n A_k) \le \sum_{k=1}^n P.\mathrm{real}(A_k)$. -/
theorem measureReal_biUnion_Icc_le_sum (A : ℕ → Set Ω) (n : ℕ) :
    P.real (⋃ k ∈ Finset.Icc 1 n, A k) ≤ ∑ k ∈ Finset.Icc 1 n, P.real (A k) :=
  measureReal_biUnion_finset_le (Finset.Icc 1 n) A

/-- Complement-intersection union bound over `Finset.Icc 1 n`: if $P.\mathrm{real}(A_k) \le
\delta_k$ for all $k \in \mathrm{Icc}\,1\,n$, then the complement of the no-overshoot event
$\bigcap_{k=1}^n A_k^{\mathsf{c}}$ has real measure at most $\sum_{k=1}^n \delta_k$. -/
theorem measureReal_compl_biInter_Icc_le_sum {A : ℕ → Set Ω} {δ : ℕ → ℝ} {n : ℕ}
    (hδ : ∀ k ∈ Finset.Icc 1 n, P.real (A k) ≤ δ k) :
    P.real ((⋂ k ∈ Finset.Icc 1 n, (A k)ᶜ)ᶜ) ≤ ∑ k ∈ Finset.Icc 1 n, δ k := by
  have hset : (⋂ k ∈ Finset.Icc 1 n, (A k)ᶜ)ᶜ = ⋃ k ∈ Finset.Icc 1 n, A k := by
    simp [Set.compl_iInter]
  rw [hset]
  exact (measureReal_biUnion_Icc_le_sum A n).trans (Finset.sum_le_sum hδ)

end FiniteHorizonUnionBound

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and noise-attenuation witness on `Fin 2`: for the anisotropic positive-definite
preconditioner $M = \mathrm{diag}(2, 4)$ under the standard Gaussian measure on
`EuclideanSpace ℝ (Fin 2)`, `weightedVariance` in the $M^{-1}$-norm equals $3 / 4$, strictly smaller
than the unpreconditioned variance $2$. -/
theorem weightedVariance_inv_stdGaussian_fin_two :
    let γ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    M.PosDef ∧
      weightedVariance γ M⁻¹ id = 3 / 4 ∧
      weightedVariance γ (1 : Matrix (Fin 2) (Fin 2) ℝ) id = 2 := by
  dsimp only
  set γ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hid : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 γ :=
    IsGaussian.memLp_two_id
  have hcov : TauCeti.covMatrix (γ.map id) = 1 := by
    rw [Measure.map_id, show γ = stdGaussian (EuclideanSpace ℝ (Fin 2)) from rfl,
      ← multivariateGaussian_zero_one]
    ext i j
    rw [TauCeti.covMatrix_apply]
    exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine ⟨hM, ?_, ?_⟩
  · rw [weightedVariance_inv_eq_trace_mul_covMatrix_map hM hid, hcov, Matrix.mul_one, hMinv]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  · rw [weightedVariance_eq_trace_mul_covMatrix_map Matrix.PosSemidef.one hid, hcov, Matrix.mul_one]
    simp

/-- Sharpness witness for `linear_recurrence_le`: the sequence
$x_k = 2 + (1/2)^{k-1}$ satisfies $x_{j+1} = (1 - 1/2) x_j + 1$ with equality in the recurrence
bound at every iterate $k \ge 1$ and converges to the floor $b / \rho = 2$. -/
theorem linear_recurrence_equality_witness :
    let x : ℕ → ℝ := fun k ↦ 2 + (1 / 2 : ℝ) ^ (k - 1)
    (∀ j : ℕ, 1 ≤ j → x (j + 1) = (1 - 1 / 2) * x j + 1) ∧
      (∀ k : ℕ, 1 ≤ k → x k = 1 / (1 / 2) + (1 - 1 / 2 : ℝ) ^ (k - 1) * (x 1 - 1 / (1 / 2))) ∧
      Tendsto x atTop (𝓝 2) := by
  dsimp only
  refine ⟨fun j hj ↦ ?_, fun k _ ↦ by norm_num, ?_⟩
  · have hexp : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  · have hfn : (fun k : ℕ ↦ 2 + (1 / 2 : ℝ) ^ (k - 1)) =
        fun k : ℕ ↦ 2 + (1 - (1 / 2 : ℝ)) ^ (k - 1) * (3 - 2) :=
      funext fun _ ↦ by norm_num
    rw [hfn]
    exact tendsto_linear_recurrence_bound (by norm_num) (by norm_num) 2 3

end Witnesses

end Papers.arxiv_2511_19716
