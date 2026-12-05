module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Hybrid Stochastic Newton Algorithm for Logistic Regression: Model, Sherman–Morrison, and Iterates

This module formalizes Sections 1 and 2 of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi,
*"An hybrid stochastic Newton algorithm for logistic regression"* (`arXiv:2512.01790v1`), together
with the Sherman–Morrison rank-one matrix inverse recursion and the sharp derivative bounds used
throughout Appendices A–D:

1. **Logistic link and variance function (`logisticLink`, `logisticVar`)**:
   - $\pi(x) = e^x / (1 + e^x) = \mathrm{Real.sigmoid}(x)$ and $a(x) = \pi(x)(1 - \pi(x))$.
   - Global $1/4$-Lipschitz bound $|\pi(u) - \pi(v)| \le \frac{1}{4}|u - v|$
     (`abs_logisticLink_sub_le`, Appendix A, Equation (51), `\label{hsna_conv_ps_eq29b}`).
   - Sharp $\frac{1}{6\sqrt{3}}$-Lipschitz bound
     $|a(u) - a(v)| \le \frac{1}{6\sqrt{3}}|u - v|$ (`abs_logisticVar_sub_le`), repairing the
     factor-of-$2$ constant $\frac{1}{12\sqrt{3}}$ in Equation (48) (`\label{hsna_conv_ps_eq27b}`),
     together with the explicit counterexample `counterexample_eq48_one_twelfth_sqrt_three` at
     $u = \log(2 + \sqrt{3})$, $v = 0$.
2. **Sherman–Morrison rank-one matrix update (`outerSelf`, `shermanMorrisonInv`)**:
   - Rank-one outer product $\phi \phi^T$ and Sherman–Morrison inverse update
     $S^{-1} - \frac{c}{1 + c \phi^T S^{-1} \phi} S^{-1} \phi \phi^T S^{-1}$
     (Equation (7), `\label{hsna_S_n_inv}`), connected to
     `Matrix.sherman_morrison_inv_add_smul_vecMulVec` (`shermanMorrisonInv_eq_inv`).
   - Exact two-sided matrix inversion identities (`mul_shermanMorrisonInv`,
     `shermanMorrisonInv_mul`), eigenvector scaling identity
     $S_{n+1}^{-1} \Phi_{n+1} = (1 + g_{n+1})^{-1} S_n^{-1} \Phi_{n+1}$
     (Equation (25), `\label{hsna_conv_ps_eq6}`), squared-norm scaling identity
     (Equation (31), `\label{hsna_conv_ps_eq12}`), and trace decrement identity
     $\mathrm{Tr}(S_{n+1}^{-1}) = \mathrm{Tr}(S_n^{-1}) - \frac{c_{n+1}}{1 + g_{n+1}}
     \|S_n^{-1} \Phi_{n+1}\|^2$ (Equation (37), `\label{hsna_conv_ps_eq18}`).
3. **Logistic regression model and risk functional (`LogisticRegressionModel`)**:
   - Standing probability model for $(\Phi_n, Y_n) \in \mathbb{R}^d \times \{0, 1\}$ with
     Assumptions 2.1 (`\label{sna_cond1}`) and 2.2 (`\label{sna_cond2}`, a.s. bound
     $\|\Phi_{n+1}\| \le d_\Phi$).
   - Risk functional $G(h)$, gradient $\nabla G(h)$ (`\label{general_grad_logistic}`), Hessian
     $\nabla^2 G(h)$ (`\label{general_hessian_logistic}`), and gradient covariance $\Sigma(\theta)$
     (Equation (5), `\label{general_sigma_logistic}`).
4. **Hybrid Stochastic Newton Algorithm iterates (`hsnaStep`, `hsnaSeq`, `thetaHat`, `matS`,
   `matSInv`, `avgH`, `avgSigma`, `avgS`)**:
   - Recursive definition of $(a_n, b_n, c_n, S_n, S_n^{-1}, \widehat{\theta}_n, H_n, \Sigma_n,
     \overline{H}_n, \overline{\Sigma}_n, \overline{S}_n)$ (Equations (6)–(9),
     `\label{hsna_c_n}`–`\label{hsna_S_n}`) and their structural, positivity, Loewner, trace, and
     adaptedness properties.

## Main declarations

- `Papers.«arxiv-2512.01790».logisticLink`, `Papers.«arxiv-2512.01790».logisticVar`,
  `Papers.«arxiv-2512.01790».abs_logisticLink_sub_le`,
  `Papers.«arxiv-2512.01790».abs_logisticVar_sub_le`,
  `Papers.«arxiv-2512.01790».counterexample_eq48_one_twelfth_sqrt_three`.
- `Papers.«arxiv-2512.01790».outerSelf`, `Papers.«arxiv-2512.01790».shermanMorrisonGain`,
  `Papers.«arxiv-2512.01790».shermanMorrisonInv`,
  `Papers.«arxiv-2512.01790».shermanMorrisonInv_eq_inv`,
  `Papers.«arxiv-2512.01790».mul_shermanMorrisonInv`,
  `Papers.«arxiv-2512.01790».shermanMorrisonInv_mul`,
  `Papers.«arxiv-2512.01790».shermanMorrisonInv_toEuclideanLin_self`,
  `Papers.«arxiv-2512.01790».norm_shermanMorrisonInv_toEuclideanLin_self_sq`,
  `Papers.«arxiv-2512.01790».trace_shermanMorrisonInv`,
  `Papers.«arxiv-2512.01790».posDef_shermanMorrisonInv`.
- `Papers.«arxiv-2512.01790».LogisticRegressionModel`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.ae_norm_Φ_le`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.pairwise_indep_pair`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.riskG`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.gradG`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.hessianG`,
  `Papers.«arxiv-2512.01790».LogisticRegressionModel.sigmaMatrix`.
- `Papers.«arxiv-2512.01790».HSNAState`, `Papers.«arxiv-2512.01790».hsnaStep`,
  `Papers.«arxiv-2512.01790».hsnaSeq`, `Papers.«arxiv-2512.01790».thetaHat`,
  `Papers.«arxiv-2512.01790».matS`, `Papers.«arxiv-2512.01790».matSInv`,
  `Papers.«arxiv-2512.01790».avgH`, `Papers.«arxiv-2512.01790».avgSigma`,
  `Papers.«arxiv-2512.01790».avgS`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Logistic Link Function, Derivative Lipschitz Bounds, and Equation (48) Counterexample -/

section LogisticLink

/-- The logistic link function $\pi(x) = \frac{e^x}{1 + e^x} = \mathrm{Real.sigmoid}(x)$
(`main.tex`, Section 1, p. 2, line 173). -/
def logisticLink (x : ℝ) : ℝ := Real.sigmoid x

@[simp, grind =]
theorem logisticLink_def (x : ℝ) : logisticLink x = Real.sigmoid x := rfl

/-- The natural Hessian weight function $a(x) = \pi(x)(1 - \pi(x))$
(`main.tex`, Section 2, p. 3, line 213). -/
def logisticVar (x : ℝ) : ℝ := Real.sigmoid x * (1 - Real.sigmoid x)

theorem logisticVar_def (x : ℝ) : logisticVar x = Real.sigmoid x * (1 - Real.sigmoid x) := rfl

theorem logisticVar_pos (x : ℝ) : 0 < logisticVar x :=
  mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))

theorem logisticVar_nonneg (x : ℝ) : 0 ≤ logisticVar x :=
  (logisticVar_pos x).le

theorem logisticVar_le_quarter (x : ℝ) : logisticVar x ≤ 1 / 4 := by
  rw [logisticVar_def]
  nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]

/-- At $x = 0$, $\pi(0) = 1/2$ and $\mathrm{logisticVar}(0) = 1/4$. -/
@[simp, grind =]
theorem logisticVar_zero : logisticVar 0 = 1 / 4 := by
  rw [logisticVar_def, Real.sigmoid_zero]
  norm_num

/-- Global $1/4$-Lipschitz continuity of the logistic link $\pi$:
$|\pi(u) - \pi(v)| \le \frac{1}{4}|u - v|$ (`main.tex`,
Appendix A, Equation (51), `\label{hsna_conv_ps_eq29b}`). -/
theorem abs_logisticLink_sub_le (u v : ℝ) :
    |logisticLink u - logisticLink v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sigmoid)
    (f' := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x))
    (s := Set.univ) (fun x _ ↦ (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, ← logisticVar_def, abs_of_nonneg (logisticVar_nonneg x)]
      exact logisticVar_le_quarter x)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa only [logisticLink_def, Real.norm_eq_abs] using hmv

/-- First derivative of $\mathrm{logisticVar}(x) = \pi(x)(1 - \pi(x))$:
$a'(x) = \pi(x)(1 - \pi(x))(1 - 2\pi(x))$. -/
theorem hasDerivAt_logisticVar (x : ℝ) :
    HasDerivAt logisticVar
      (Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)) x := by
  have h1 := Real.hasDerivAt_sigmoid x
  have h2 := (hasDerivAt_const x (1 : ℝ)).sub h1
  convert h1.mul h2 using 1
  · ext t
    simp [logisticVar_def]
  · simp only [Pi.sub_apply]
    ring

/-- Sharp algebraic bound on the derivative of $\mathrm{logisticVar}$: for every $p \in [0, 1]$,
$|p(1 - p)(1 - 2p)| \le \frac{1}{6\sqrt{3}}$, proved via the exact polynomial factorization
$1 - 108 p^2(1 - p)^2(1 - 2p)^2 = (6p(1 - p) - 1)^2 (12p(1 - p) + 1) \ge 0$. -/
theorem abs_mul_one_sub_mul_one_sub_two_mul_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |p * (1 - p) * (1 - 2 * p)| ≤ 1 / (6 * Real.sqrt 3) := by
  have hu : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hpoly : 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 ≤ 1 := by
    have hid : 1 - 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 =
        (6 * (p * (1 - p)) - 1) ^ 2 * (12 * (p * (1 - p)) + 1) := by ring
    have hnn : 0 ≤ (6 * (p * (1 - p)) - 1) ^ 2 * (12 * (p * (1 - p)) + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hsq : (p * (1 - p) * (1 - 2 * p)) ^ 2 ≤ (1 / (6 * Real.sqrt 3)) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (6 * Real.sqrt 3) ^ 2)]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc (p * (1 - p) * (1 - 2 * p)) ^ 2 * (6 * Real.sqrt 3) ^ 2
        = 36 * Real.sqrt 3 ^ 2 * (p * (1 - p) * (1 - 2 * p)) ^ 2 := by ring
      _ = 108 * (p * (1 - p) * (1 - 2 * p)) ^ 2 := by rw [hsq3]; ring
      _ ≤ 1 := hpoly
  have habs_sq : |p * (1 - p) * (1 - 2 * p)| ^ 2 ≤ (1 / (6 * Real.sqrt 3)) ^ 2 := by
    rwa [sq_abs]
  nlinarith [abs_nonneg (p * (1 - p) * (1 - 2 * p)),
    show (0 : ℝ) ≤ 1 / (6 * Real.sqrt 3) by positivity]

/-- Pointwise derivative bound $|a'(x)| \le \frac{1}{6\sqrt{3}}$ for all $x \in \mathbb{R}$. -/
theorem abs_deriv_logisticVar_le (x : ℝ) :
    |Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x)| ≤
      1 / (6 * Real.sqrt 3) :=
  abs_mul_one_sub_mul_one_sub_two_mul_le (Real.sigmoid_nonneg x) (Real.sigmoid_le_one x)

/-- **Sharp Lipschitz bound for `logisticVar`** (repairing Equation (48),
`\label{hsna_conv_ps_eq27b}` in `main.tex`, p. 11, line 548):
for all $u, v \in \mathbb{R}$,
$|\pi(u)(1 - \pi(u)) - \pi(v)(1 - \pi(v))| \le \frac{1}{6\sqrt{3}} |u - v|$. -/
theorem abs_logisticVar_sub_le (u v : ℝ) :
    |logisticVar u - logisticVar v| ≤ (1 / (6 * Real.sqrt 3)) * |u - v| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logisticVar)
    (f' := fun x ↦ Real.sigmoid x * (1 - Real.sigmoid x) * (1 - 2 * Real.sigmoid x))
    (s := Set.univ) (fun x _ ↦ (hasDerivAt_logisticVar x).hasDerivWithinAt)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using abs_deriv_logisticVar_le x)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa only [Real.norm_eq_abs] using hmv

/-- **Counterexample to the $\frac{1}{12\sqrt{3}}$ Lipschitz constant in Equation (48)
(`\label{hsna_conv_ps_eq27b}`)** of `arXiv:2512.01790v1` (p. 11, line 548): at
$u = \log(2 + \sqrt{3})$ and $v = 0$, $\pi(u) = \frac{3 + \sqrt{3}}{6}$,
$a(u) = \frac{1}{6}$, and $a(0) = \frac{1}{4}$, so
$|a(u) - a(0)| = \frac{1}{12} > \frac{1}{12\sqrt{3}} |u - 0|$. -/
theorem counterexample_eq48_one_twelfth_sqrt_three :
    let u : ℝ := Real.log (2 + Real.sqrt 3)
    (1 / (12 * Real.sqrt 3)) * |u - 0| < |logisticVar u - logisticVar 0| := by
  intro u
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2s3_gt_one : 1 < 2 + Real.sqrt 3 := by linarith
  have h2s3_pos : 0 < 2 + Real.sqrt 3 := by linarith
  have hu_pos : 0 < u := Real.log_pos h2s3_gt_one
  have hsig_u : Real.sigmoid u = (2 + Real.sqrt 3) / (3 + Real.sqrt 3) := by
    rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log h2s3_pos]
    have hden_ne : (3 : ℝ) + Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h2s3_pos.ne', hden_ne]
    ring
  have hvar_u : logisticVar u = 1 / 6 := by
    rw [logisticVar_def, hsig_u]
    have hden_ne : (3 : ℝ) + Real.sqrt 3 ≠ 0 := by positivity
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hnum : (2 + Real.sqrt 3) * (3 + Real.sqrt 3 - (2 + Real.sqrt 3)) = 2 + Real.sqrt 3 := by
      ring
    have hden : (3 + Real.sqrt 3) ^ 2 = 6 * (2 + Real.sqrt 3) := by
      calc (3 + Real.sqrt 3) ^ 2
          = 9 + 6 * Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 3 := by ring
        _ = 6 * (2 + Real.sqrt 3) := by rw [hsq3]; ring
    calc (2 + Real.sqrt 3) / (3 + Real.sqrt 3) * (1 - (2 + Real.sqrt 3) / (3 + Real.sqrt 3))
        = ((2 + Real.sqrt 3) * (3 + Real.sqrt 3 - (2 + Real.sqrt 3))) /
            (3 + Real.sqrt 3) ^ 2 := by
          field_simp [hden_ne]
      _ = (2 + Real.sqrt 3) / (6 * (2 + Real.sqrt 3)) := by rw [hnum, hden]
      _ = 1 / 6 := by field_simp [h2s3_pos.ne']
  rw [hvar_u, logisticVar_zero, sub_zero, abs_of_pos hu_pos,
    show |(1 / 6 : ℝ) - 1 / 4| = 1 / 12 by norm_num]
  have hu_lt_s3 : u < Real.sqrt 3 := by
    rw [Real.log_lt_iff_lt_exp h2s3_pos]
    have hquad := Real.sum_le_exp_of_nonneg hs3_pos.le 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial,
      Nat.cast_one, div_one, pow_zero, pow_one, Nat.cast_mul] at hquad
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith
  have h12s3_pos : 0 < 12 * Real.sqrt 3 := by positivity
  rw [one_div_mul_eq_div, div_lt_iff₀ h12s3_pos]
  linarith

end LogisticLink

/-! ### 2. Sherman–Morrison–Woodbury Rank-One Matrix Inverse Algebra -/

section ShermanMorrison

variable {d : ℕ}

/-- Rank-one outer product $\phi \phi^T \in \mathbb{R}^{d \times d}$ of a Euclidean vector
$\phi \in \mathbb{R}^d$. -/
def outerSelf (φ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec φ.ofLp φ.ofLp

theorem outerSelf_def (φ : EuclideanSpace ℝ (Fin d)) :
    outerSelf φ = Matrix.vecMulVec φ.ofLp φ.ofLp := rfl

@[simp, grind =]
theorem outerSelf_apply (φ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerSelf φ i j = φ.ofLp i * φ.ofLp j := rfl

theorem isSymm_outerSelf (φ : EuclideanSpace ℝ (Fin d)) : (outerSelf φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, outerSelf_apply, mul_comm]

theorem isHermitian_outerSelf (φ : EuclideanSpace ℝ (Fin d)) : (outerSelf φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_outerSelf φ)

theorem posSemidef_outerSelf (φ : EuclideanSpace ℝ (Fin d)) : (outerSelf φ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star φ.ofLp

@[simp]
theorem trace_outerSelf (φ : EuclideanSpace ℝ (Fin d)) : (outerSelf φ).trace = ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, outerSelf_apply, Real.norm_eq_abs, sq,
    abs_mul_abs_self]

theorem toEuclideanLin_outerSelf (φ x : EuclideanSpace ℝ (Fin d)) :
    (outerSelf φ).toEuclideanLin x = ⟪φ, x⟫ • φ := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    outerSelf_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ j : Fin d, φ.ofLp i * φ.ofLp j * x.ofLp j
      = ∑ j : Fin d, φ.ofLp i * (x.ofLp j * φ.ofLp j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ = φ.ofLp i * ∑ j : Fin d, x.ofLp j * φ.ofLp j := (Finset.mul_sum _ _ _).symm
    _ = (∑ j : Fin d, x.ofLp j * φ.ofLp j) * φ.ofLp i := mul_comm _ _

theorem norm_outerSelf_le (φ : EuclideanSpace ℝ (Fin d)) : ‖outerSelf φ‖ ≤ ‖φ‖ ^ 2 := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (outerSelf φ)‖ ≤ ‖φ‖ ^ 2
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖φ‖) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_outerSelf, norm_smul, Real.norm_eq_abs]
  calc |⟪φ, x⟫| * ‖φ‖ ≤ (‖φ‖ * ‖x‖) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm φ x) (norm_nonneg φ)
    _ = ‖φ‖ ^ 2 * ‖x‖ := by ring

theorem inner_outerSelf_toEuclideanLin (φ x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (outerSelf φ).toEuclideanLin y⟫ = ⟪x, φ⟫ * ⟪φ, y⟫ := by
  rw [toEuclideanLin_outerSelf, real_inner_smul_right, mul_comm]

theorem inner_outerSelf_self (φ x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (outerSelf φ).toEuclideanLin x⟫ = ⟪x, φ⟫ ^ 2 := by
  rw [inner_outerSelf_toEuclideanLin, real_inner_comm φ x, sq]

/-- Fundamental rank-one sandwich identity:
$(\phi \phi^T) A (\phi \phi^T) = (\phi^T A \phi) (\phi \phi^T)$. -/
theorem outerSelf_mul_mul_outerSelf (A : Matrix (Fin d) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    outerSelf φ * A * outerSelf φ = ⟪φ, A.toEuclideanLin φ⟫ • outerSelf φ := by
  ext i j
  simp only [Matrix.mul_apply, outerSelf_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  calc ∑ k : Fin d, (∑ l : Fin d, φ.ofLp i * φ.ofLp l * A l k) * (φ.ofLp k * φ.ofLp j)
      = ∑ l : Fin d, ∑ k : Fin d, (A l k * φ.ofLp k) * φ.ofLp l * (φ.ofLp i * φ.ofLp j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ l : Fin d, (∑ k : Fin d, A l k * φ.ofLp k) * φ.ofLp l) * (φ.ofLp i * φ.ofLp j) := by
        simp_rw [← Finset.sum_mul]

/-- The Sherman–Morrison scalar denominator term $g = c \phi^T S^{-1} \phi$
(`main.tex`, Appendix A, line 447). -/
def shermanMorrisonGain (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * ⟪φ, SInv.toEuclideanLin φ⟫

@[simp, grind =]
theorem shermanMorrisonGain_def (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    shermanMorrisonGain SInv c φ = c * ⟪φ, SInv.toEuclideanLin φ⟫ := rfl

/-- The Sherman–Morrison rank-one inverse update
$S_{n+1}^{-1} = S_n^{-1} - c_{n+1}(1 + c_{n+1}\Phi_{n+1}^T S_n^{-1}\Phi_{n+1})^{-1}
S_n^{-1}\Phi_{n+1}\Phi_{n+1}^T S_n^{-1}$
(`main.tex`, Section 2, Equation (7), `\label{hsna_S_n_inv}`). -/
def shermanMorrisonInv (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  SInv - (c / (1 + shermanMorrisonGain SInv c φ)) • (SInv * outerSelf φ * SInv)

theorem shermanMorrisonInv_def (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) :
    shermanMorrisonInv SInv c φ =
      SInv - (c / (1 + shermanMorrisonGain SInv c φ)) • (SInv * outerSelf φ * SInv) := rfl

/-- Symmetry preservation of the Sherman–Morrison rank-one inverse update. -/
theorem isSymm_shermanMorrisonInv {SInv : Matrix (Fin d) (Fin d) ℝ} (hSymm : SInv.IsSymm)
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    (shermanMorrisonInv SInv c φ).IsSymm := by
  rw [Matrix.IsSymm, shermanMorrisonInv_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, hSymm.eq, (isSymm_outerSelf φ).eq,
    Matrix.mul_assoc]

/-- **Sherman–Morrison matrix inverse equivalence**: when $S \cdot S^{-1} = I_d$ and
$1 + c \phi^T S^{-1} \phi \ne 0$, the update `shermanMorrisonInv SInv c φ` equals
$(S + c \phi \phi^T)^{-1}$ via `Matrix.sherman_morrison_inv_add_smul_vecMulVec`. -/
theorem shermanMorrisonInv_eq_inv {S SInv : Matrix (Fin d) (Fin d) ℝ} (hSS : S * SInv = 1)
    {c : ℝ} {φ : EuclideanSpace ℝ (Fin d)} (hg : 1 + shermanMorrisonGain SInv c φ ≠ 0) :
    shermanMorrisonInv SInv c φ = (S + c • outerSelf φ)⁻¹ := by
  have hS_unit : IsUnit S := ⟨⟨S, SInv, hSS, mul_eq_one_comm.mp hSS⟩, rfl⟩
  have hS_inv : S⁻¹ = SInv := Matrix.inv_eq_right_inv hSS
  have hgain : shermanMorrisonGain SInv c φ = c * (φ.ofLp ⬝ᵥ (S⁻¹ *ᵥ φ.ofLp)) := by
    rw [shermanMorrisonGain_def, hS_inv]
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm]
  have hd : 1 + c * (φ.ofLp ⬝ᵥ (S⁻¹ *ᵥ φ.ofLp)) ≠ 0 := hgain ▸ hg
  rw [outerSelf_def, Matrix.sherman_morrison_inv_add_smul_vecMulVec hS_unit c hd,
    shermanMorrisonInv_def, hgain, hS_inv]
  congr 2
  ext i j
  simp only [Matrix.mul_apply, outerSelf_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    Matrix.vecMul, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Sherman–Morrison right-inverse identity**
(`main.tex`, Section 2, Equations (7) and (9),
`\label{hsna_S_n_inv}`, `\label{hsna_S_n}`): if $S \cdot S^{-1} = I_d$ and
$1 + c \phi^T S^{-1} \phi \ne 0$, then
$(S + c \phi \phi^T) \cdot \mathrm{shermanMorrisonInv}(S^{-1}, c, \phi) = I_d$. -/
theorem mul_shermanMorrisonInv {S SInv : Matrix (Fin d) (Fin d) ℝ} (hSS : S * SInv = 1)
    {c : ℝ} {φ : EuclideanSpace ℝ (Fin d)} (hg : 1 + shermanMorrisonGain SInv c φ ≠ 0) :
    (S + c • outerSelf φ) * shermanMorrisonInv SInv c φ = 1 := by
  have hS_unit : IsUnit S := ⟨⟨S, SInv, hSS, mul_eq_one_comm.mp hSS⟩, rfl⟩
  have hS_inv : S⁻¹ = SInv := Matrix.inv_eq_right_inv hSS
  have hgain : shermanMorrisonGain SInv c φ = c * (φ.ofLp ⬝ᵥ (S⁻¹ *ᵥ φ.ofLp)) := by
    rw [shermanMorrisonGain_def, hS_inv]
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm]
  have hunit : IsUnit (S + c • outerSelf φ) :=
    (Matrix.sherman_morrison_isUnit_add_smul_iff hS_unit c φ.ofLp φ.ofLp).mpr (hgain ▸ hg)
  rw [shermanMorrisonInv_eq_inv hSS hg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- **Sherman–Morrison left-inverse identity**: if $S^{-1} \cdot S = I_d$ and
$1 + c \phi^T S^{-1} \phi \ne 0$, then
$\mathrm{shermanMorrisonInv}(S^{-1}, c, \phi) \cdot (S + c \phi \phi^T) = I_d$. -/
theorem shermanMorrisonInv_mul {S SInv : Matrix (Fin d) (Fin d) ℝ} (hSS : SInv * S = 1)
    {c : ℝ} {φ : EuclideanSpace ℝ (Fin d)} (hg : 1 + shermanMorrisonGain SInv c φ ≠ 0) :
    shermanMorrisonInv SInv c φ * (S + c • outerSelf φ) = 1 := by
  have hSS' : S * SInv = 1 := mul_eq_one_comm.mp hSS
  have hS_unit : IsUnit S := ⟨⟨S, SInv, hSS', hSS⟩, rfl⟩
  have hS_inv : S⁻¹ = SInv := Matrix.inv_eq_right_inv hSS'
  have hgain : shermanMorrisonGain SInv c φ = c * (φ.ofLp ⬝ᵥ (S⁻¹ *ᵥ φ.ofLp)) := by
    rw [shermanMorrisonGain_def, hS_inv]
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm]
  have hunit : IsUnit (S + c • outerSelf φ) :=
    (Matrix.sherman_morrison_isUnit_add_smul_iff hS_unit c φ.ofLp φ.ofLp).mpr (hgain ▸ hg)
  rw [shermanMorrisonInv_eq_inv hSS' hg]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Action of $(S^{-1} \phi \phi^T S^{-1})$ on any vector $x \in \mathbb{R}^d$:
$(S^{-1} \phi \phi^T S^{-1}) x = \langle \phi, S^{-1} x \rangle S^{-1} \phi$. -/
theorem toEuclideanLin_mul_outerSelf_mul (SInv : Matrix (Fin d) (Fin d) ℝ)
    (φ x : EuclideanSpace ℝ (Fin d)) :
    (SInv * outerSelf φ * SInv).toEuclideanLin x =
      ⟪φ, SInv.toEuclideanLin x⟫ • SInv.toEuclideanLin φ := by
  have hcomp : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    intro A B v
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp, hcomp, toEuclideanLin_outerSelf, map_smul]

/-- **Sherman–Morrison eigenvector scaling identity**
(`main.tex`, Appendix A, Equation (25), `\label{hsna_conv_ps_eq6}`):
$S_{n+1}^{-1} \Phi_{n+1} = \frac{1}{1 + g_{n+1}} S_n^{-1} \Phi_{n+1}$ whenever
$1 + g_{n+1} \ne 0$. -/
theorem shermanMorrisonInv_toEuclideanLin_self (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (hg : 1 + shermanMorrisonGain SInv c φ ≠ 0) :
    (shermanMorrisonInv SInv c φ).toEuclideanLin φ =
      (1 / (1 + shermanMorrisonGain SInv c φ)) • SInv.toEuclideanLin φ := by
  have hsub : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (A - r • B).toEuclideanLin v = A.toEuclideanLin v - r • B.toEuclideanLin v := by
    intro A B r v
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [shermanMorrisonInv_def, hsub, toEuclideanLin_mul_outerSelf_mul, smul_smul]
  nth_rw 1 [← one_smul ℝ (SInv.toEuclideanLin φ)]
  rw [← sub_smul]
  congr 1
  have hg' : 1 + c * ⟪φ, SInv.toEuclideanLin φ⟫ ≠ 0 := hg
  dsimp only [shermanMorrisonGain]
  field_simp [hg']
  ring

/-- **Sherman–Morrison squared-norm scaling identity**
(`main.tex`, Appendix A, Equation (31), `\label{hsna_conv_ps_eq12}`):
$\|S_{n+1}^{-1} \Phi_{n+1}\|^2 = \frac{1}{(1 + g_{n+1})^2} \|S_n^{-1} \Phi_{n+1}\|^2$. -/
theorem norm_shermanMorrisonInv_toEuclideanLin_self_sq (SInv : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin d)) (hg : 1 + shermanMorrisonGain SInv c φ ≠ 0) :
    ‖(shermanMorrisonInv SInv c φ).toEuclideanLin φ‖ ^ 2 =
      (1 / (1 + shermanMorrisonGain SInv c φ) ^ 2) * ‖SInv.toEuclideanLin φ‖ ^ 2 := by
  rw [shermanMorrisonInv_toEuclideanLin_self SInv c φ hg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, div_pow, one_pow]

/-- Trace of $S^{-1} \phi \phi^T S^{-1}$ for a symmetric matrix $S^{-1}$ equals
$\|S^{-1} \phi\|^2 = \phi^T S^{-2} \phi$. -/
theorem trace_mul_outerSelf_mul_of_isSymm {SInv : Matrix (Fin d) (Fin d) ℝ} (hSymm : SInv.IsSymm)
    (φ : EuclideanSpace ℝ (Fin d)) :
    (SInv * outerSelf φ * SInv).trace = ‖SInv.toEuclideanLin φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerSelf_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Real.norm_eq_abs, sq, abs_mul_abs_self]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∀ k : Fin d, SInv k i = SInv i k := fun k ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm.eq i) k
  simp_rw [hrow]
  calc ∑ l : Fin d, (∑ k : Fin d, SInv i k * (φ.ofLp k * φ.ofLp l)) * SInv i l
      = ∑ k : Fin d, ∑ l : Fin d, (SInv i k * φ.ofLp k) * (SInv i l * φ.ofLp l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ k : Fin d, SInv i k * φ.ofLp k) * (∑ l : Fin d, SInv i l * φ.ofLp l) := by
        rw [Finset.sum_mul_sum]

/-- **Sherman–Morrison trace decrement identity**
(`main.tex`, Appendix A, Equation (37), `\label{hsna_conv_ps_eq18}`):
for symmetric $S_n^{-1}$,
$\mathrm{Tr}(S_{n+1}^{-1}) = \mathrm{Tr}(S_n^{-1}) -
\frac{c_{n+1}}{1 + g_{n+1}} \|S_n^{-1} \Phi_{n+1}\|^2$. -/
theorem trace_shermanMorrisonInv {SInv : Matrix (Fin d) (Fin d) ℝ} (hSymm : SInv.IsSymm)
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    (shermanMorrisonInv SInv c φ).trace =
      SInv.trace - (c / (1 + shermanMorrisonGain SInv c φ)) * ‖SInv.toEuclideanLin φ‖ ^ 2 := by
  rw [shermanMorrisonInv_def, Matrix.trace_sub, Matrix.trace_smul,
    trace_mul_outerSelf_mul_of_isSymm hSymm, smul_eq_mul]

/-- If $S$ is positive definite and $c \ge 0$, then $S + c \phi \phi^T$ is positive definite. -/
theorem posDef_add_smul_outerSelf {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (φ : EuclideanSpace ℝ (Fin d)) :
    (S + c • outerSelf φ).PosDef :=
  hS.add_posSemidef ((posSemidef_outerSelf φ).smul hc)

/-- If $S^{-1}$ is positive definite and $c \ge 0$, then the Sherman–Morrison gain
$g = c \phi^T S^{-1} \phi$ is nonnegative, so $1 + g \ge 1 > 0$. -/
theorem shermanMorrisonGain_nonneg {SInv : Matrix (Fin d) (Fin d) ℝ} (hSInv : SInv.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (φ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ shermanMorrisonGain SInv c φ := by
  rw [shermanMorrisonGain_def]
  refine mul_nonneg hc ?_
  have h := hSInv.posSemidef.re_dotProduct_nonneg φ.ofLp
  simpa only [RCLike.re_to_real, star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using h

theorem one_le_one_add_shermanMorrisonGain {SInv : Matrix (Fin d) (Fin d) ℝ} (hSInv : SInv.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (φ : EuclideanSpace ℝ (Fin d)) :
    1 ≤ 1 + shermanMorrisonGain SInv c φ :=
  le_add_of_nonneg_right (shermanMorrisonGain_nonneg hSInv hc φ)

theorem one_add_shermanMorrisonGain_pos {SInv : Matrix (Fin d) (Fin d) ℝ} (hSInv : SInv.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (φ : EuclideanSpace ℝ (Fin d)) :
    0 < 1 + shermanMorrisonGain SInv c φ :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_shermanMorrisonGain hSInv hc φ)

/-- If $S$ and $S^{-1}$ are mutual inverses with $S$ and $S^{-1}$ positive definite and $c \ge 0$,
then $\mathrm{shermanMorrisonInv}(S^{-1}, c, \phi)$ is positive definite. -/
theorem posDef_shermanMorrisonInv {S SInv : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hSInv : SInv.PosDef) (hSS : S * SInv = 1)
    {c : ℝ} (hc : 0 ≤ c) (φ : EuclideanSpace ℝ (Fin d)) :
    (shermanMorrisonInv SInv c φ).PosDef := by
  have hg_ne : 1 + shermanMorrisonGain SInv c φ ≠ 0 :=
    (one_add_shermanMorrisonGain_pos hSInv hc φ).ne'
  rw [shermanMorrisonInv_eq_inv hSS hg_ne]
  exact (posDef_add_smul_outerSelf hS hc φ).inv

end ShermanMorrison

/-! ### 3. Logistic Regression Model and Risk Functional $G$ -/

section LogisticRegressionModel

/-- Sample logistic loss
$g(\phi, y, h) = \log(1 + \exp\langle h, \phi\rangle) - \langle h, \phi\rangle y$
(`main.tex`, Section 1, Equation (2), p. 2, line 176). -/
def sampleLogisticLoss {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp ⟪h, φ⟫) - ⟪h, φ⟫ * y

@[simp, grind =]
theorem sampleLogisticLoss_def {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    sampleLogisticLoss φ y h = Real.log (1 + Real.exp ⟪h, φ⟫) - ⟪h, φ⟫ * y := rfl

theorem abs_sampleLogisticLoss_le {d : ℕ} (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ)
    (h : EuclideanSpace ℝ (Fin d)) :
    |sampleLogisticLoss φ y h| ≤ Real.log 2 + (1 + |y|) * (‖h‖ * ‖φ‖) := by
  rw [sampleLogisticLoss_def]
  have h1 : 0 < 1 + Real.exp ⟪h, φ⟫ := by positivity
  have hlog_nn : 0 ≤ Real.log (1 + Real.exp ⟪h, φ⟫) :=
    Real.log_nonneg (by linarith [Real.exp_pos ⟪h, φ⟫])
  have hlog_le : Real.log (1 + Real.exp ⟪h, φ⟫) ≤ Real.log 2 + ‖h‖ * ‖φ‖ := by
    have hexp_le : 1 + Real.exp ⟪h, φ⟫ ≤ 2 * Real.exp (‖h‖ * ‖φ‖) := by
      have hcs : ⟪h, φ⟫ ≤ ‖h‖ * ‖φ‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm h φ)
      have h0 : (1 : ℝ) ≤ Real.exp (‖h‖ * ‖φ‖) :=
        Real.one_le_exp (mul_nonneg (norm_nonneg h) (norm_nonneg φ))
      have h2 := Real.exp_le_exp.mpr hcs
      linarith
    calc Real.log (1 + Real.exp ⟪h, φ⟫)
        ≤ Real.log (2 * Real.exp (‖h‖ * ‖φ‖)) := Real.log_le_log h1 hexp_le
      _ = Real.log 2 + ‖h‖ * ‖φ‖ := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  have hprod_le : |⟪h, φ⟫ * y| ≤ |y| * (‖h‖ * ‖φ‖) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm h φ) (abs_nonneg y)
  calc |Real.log (1 + Real.exp ⟪h, φ⟫) - ⟪h, φ⟫ * y|
      ≤ |Real.log (1 + Real.exp ⟪h, φ⟫)| + |⟪h, φ⟫ * y| := abs_sub _ _
    _ = Real.log (1 + Real.exp ⟪h, φ⟫) + |⟪h, φ⟫ * y| := by rw [abs_of_nonneg hlog_nn]
    _ ≤ (Real.log 2 + ‖h‖ * ‖φ‖) + |y| * (‖h‖ * ‖φ‖) := add_le_add hlog_le hprod_le
    _ = Real.log 2 + (1 + |y|) * (‖h‖ * ‖φ‖) := by ring

/-- **Binary response quadratic identity**: whenever $y \in \{0, 1\}$ (so $y^2 = y$), for any
$p \in \mathbb{R}$,
$(p - y)^2 = p(1 - p) + (1 - 2p)(y - p)$. -/
theorem sq_sub_eq_mul_one_sub_add_of_mem_pair {y : ℝ} (hy : y = 0 ∨ y = 1) (p : ℝ) :
    (p - y) ^ 2 = p * (1 - p) + (1 - 2 * p) * (y - p) := by
  rcases hy with rfl | rfl <;> ring

/-- **Standing logistic regression model and Assumptions 2.1–2.2**
(`main.tex`, Sections 1 and 2, lines 172–193 and 241–249,
`\label{sna_cond1}`, `\label{sna_cond2}`):
an i.i.d. sequence $(\Phi_n, Y_n)_{n \ge 1}$ in $\mathbb{R}^d \times \{0, 1\}$ adapted to a
filtration $(\mathcal{F}_n)_{n \ge 0}$ on a probability space $(\Omega, \mathcal{F}, \mu)$ such
that $(\Phi_{n+1}, Y_{n+1})$ is independent of $\mathcal{F}_n$,
$\mathcal{L}(Y_{n+1} \mid \mathcal{F}_n, \Phi_{n+1}) =
\mathcal{B}(\pi(\langle \theta, \Phi_{n+1}\rangle))$,
almost surely $\|\Phi\| \le d_\Phi$ (Assumption 2.2), and $\nabla^2 G(\theta)$ and
$\mathbb{E}[\Phi \Phi^T]$ are positive definite (Assumption 2.1). -/
structure LogisticRegressionModel (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Underlying probability measure $\mathbb{P}$. -/
  μ : Measure Ω
  /-- Probability-measure witness on $\mu$. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Filtration $\mathcal{F}_n = \sigma((\Phi_1, Y_1), \dots, (\Phi_n, Y_n))$. -/
  ℱ : Filtration ℕ ‹MeasurableSpace Ω›
  /-- True unknown logistic regression parameter $\theta \in \mathbb{R}^d$. -/
  θ : EuclideanSpace ℝ (Fin d)
  /-- Feature sequence $(\Phi_n)_{n \ge 1}$ taking values in $\mathbb{R}^d$. -/
  Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  /-- Binary response sequence $(Y_n)_{n \ge 1}$ taking values in $\{0, 1\}$. -/
  Y : ℕ → Ω → ℝ
  /-- Almost-sure norm bound $d_\Phi > 0$ on the feature vectors (Assumption 2.2). -/
  d_Φ : ℝ
  /-- Adaptedness of $\Phi_{n+1}$ to $\mathcal{F}_{n+1}$. -/
  stronglyMeasurable_Φ : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (Φ (n + 1))
  /-- Adaptedness of $Y_{n+1}$ to $\mathcal{F}_{n+1}$. -/
  stronglyMeasurable_Y : ∀ n : ℕ, StronglyMeasurable[ℱ (n + 1)] (Y (n + 1))
  /-- Binary response values $Y_{n+1}(\omega) \in \{0, 1\}$. -/
  Y_binary : ∀ n : ℕ, ∀ ω : Ω, Y (n + 1) ω = 0 ∨ Y (n + 1) ω = 1
  /-- Identical distribution of the i.i.d. observation sequence $(\Phi_{n+1}, Y_{n+1})_{n \ge 0}$.
  -/
  identDistrib_pair : ∀ n : ℕ,
    IdentDistrib (fun ω ↦ (Φ (n + 1) ω, Y (n + 1) ω)) (fun ω ↦ (Φ 1 ω, Y 1 ω)) μ μ
  /-- Independence of $(\Phi_{n+1}, Y_{n+1})$ from $\mathcal{F}_n$. -/
  indep_pair : ∀ n : ℕ,
    Indep (MeasurableSpace.comap (fun ω ↦ (Φ (n + 1) ω, Y (n + 1) ω)) inferInstance) (ℱ n) μ
  /-- Conditional Bernoulli expectation $\mathbb{E}[Y_{n+1} \mid \mathcal{F}_n, \Phi_{n+1}] =
  \pi(\langle \theta, \Phi_{n+1}\rangle)$ a.s. -/
  condExp_Y : ∀ n : ℕ,
    μ[Y (n + 1) | ℱ n ⊔ MeasurableSpace.comap (Φ (n + 1)) inferInstance] =ᵐ[μ]
      fun ω ↦ Real.sigmoid ⟪θ, Φ (n + 1) ω⟫
  /-- Positivity of $d_\Phi$ (Assumption 2.2, `\label{sna_cond2}`). -/
  d_Φ_pos : 0 < d_Φ
  /-- Almost-sure feature bound $\|\Phi_1\| \le d_\Phi$ a.s.
  (Assumption 2.2, `\label{sna_cond2}`). -/
  norm_Φ_le : ∀ᵐ ω ∂μ, ‖Φ 1 ω‖ ≤ d_Φ
  /-- Positive definiteness of $\mathbb{E}[\Phi \Phi^T]$ (Assumption 2.1, `\label{sna_cond1}`). -/
  posDef_expectedOuterΦ : (∫ ω, outerSelf (Φ 1 ω) ∂μ).PosDef
  /-- Positive definiteness of the Hessian $\nabla^2 G(\theta)$
  (Assumption 2.1, `\label{sna_cond1}`). -/
  posDef_hessianG_θ :
    (∫ ω, logisticVar ⟪θ, Φ 1 ω⟫ • outerSelf (Φ 1 ω) ∂μ).PosDef

attribute [instance] LogisticRegressionModel.isProbabilityMeasure

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

/-- Ambient strong measurability of $\Phi_{n+1}$. -/
theorem stronglyMeasurable_Φ_ambient (n : ℕ) : StronglyMeasurable (M.Φ (n + 1)) :=
  (M.stronglyMeasurable_Φ n).mono (M.ℱ.le (n + 1))

/-- Ambient measurability of $\Phi_{n+1}$. -/
theorem measurable_Φ_ambient (n : ℕ) : Measurable (M.Φ (n + 1)) :=
  (M.stronglyMeasurable_Φ_ambient n).measurable

/-- Ambient strong measurability of $Y_{n+1}$. -/
theorem stronglyMeasurable_Y_ambient (n : ℕ) : StronglyMeasurable (M.Y (n + 1)) :=
  (M.stronglyMeasurable_Y n).mono (M.ℱ.le (n + 1))

/-- Ambient measurability of $Y_{n+1}$. -/
theorem measurable_Y_ambient (n : ℕ) : Measurable (M.Y (n + 1)) :=
  (M.stronglyMeasurable_Y_ambient n).measurable

/-- Pairwise independence of $(\Phi_{n+1}, Y_{n+1})_{n \ge 0}$, derived from `indep_pair` and
adaptedness. -/
theorem pairwise_indep_pair : Pairwise fun i j : ℕ ↦
    IndepFun (fun ω ↦ (M.Φ (i + 1) ω, M.Y (i + 1) ω))
      (fun ω ↦ (M.Φ (j + 1) ω, M.Y (j + 1) ω)) M.μ := by
  intro i j hij
  have hmeas : ∀ k : ℕ, Measurable[M.ℱ (k + 1)] (fun ω ↦ (M.Φ (k + 1) ω, M.Y (k + 1) ω)) :=
    fun k ↦ (M.stronglyMeasurable_Φ k).measurable.prodMk (M.stronglyMeasurable_Y k).measurable
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : MeasurableSpace.comap (fun ω ↦ (M.Φ (i + 1) ω, M.Y (i + 1) ω)) inferInstance ≤
        M.ℱ j := (hmeas i).comap_le.trans (M.ℱ.mono (Nat.succ_le_of_lt hlt))
    exact (indep_of_indep_of_le (M.indep_pair j) le_rfl hle).symm
  · have hle : MeasurableSpace.comap (fun ω ↦ (M.Φ (j + 1) ω, M.Y (j + 1) ω)) inferInstance ≤
        M.ℱ i := (hmeas j).comap_le.trans (M.ℱ.mono (Nat.succ_le_of_lt hgt))
    exact indep_of_indep_of_le (M.indep_pair i) le_rfl hle

/-- Almost-sure feature bound $\|\Phi_{n+1}\| \le d_\Phi$ a.s. at every step $n \ge 0$, derived
from `identDistrib_pair` and `norm_Φ_le`. -/
theorem norm_Φ_le_at (n : ℕ) : ∀ᵐ ω ∂M.μ, ‖M.Φ (n + 1) ω‖ ≤ M.d_Φ := by
  have hnorm : IdentDistrib (fun ω ↦ ‖M.Φ (n + 1) ω‖) (fun ω ↦ ‖M.Φ 1 ω‖) M.μ M.μ :=
    (M.identDistrib_pair n).comp (continuous_norm.comp continuous_fst).measurable
  have h0 : M.μ {ω | M.d_Φ < ‖M.Φ 1 ω‖} = 0 := by
    have hset : {ω | M.d_Φ < ‖M.Φ 1 ω‖} = {ω | ¬ ‖M.Φ 1 ω‖ ≤ M.d_Φ} := by
      ext ω; simp only [Set.mem_ofPred_eq, not_le]
    rw [hset, ← ae_iff]
    exact M.norm_Φ_le
  have hEq : M.μ {ω | M.d_Φ < ‖M.Φ (n + 1) ω‖} = M.μ {ω | M.d_Φ < ‖M.Φ 1 ω‖} :=
    hnorm.measure_mem_eq measurableSet_Ioi
  rw [ae_iff]
  simpa only [not_le] using hEq.trans h0

/-- Joint almost-sure feature bound: almost surely $\|\Phi_{n+1}\| \le d_\Phi$ for all
$n \ge 0$. -/
theorem ae_norm_Φ_le : ∀ᵐ ω ∂M.μ, ∀ n : ℕ, ‖M.Φ (n + 1) ω‖ ≤ M.d_Φ :=
  ae_all_iff.mpr M.norm_Φ_le_at

/-- Every response $Y_{n+1}(\omega)$ lies in $[0, 1]$ and satisfies $|Y_{n+1}(\omega)| \le 1$. -/
theorem Y_mem_Icc (n : ℕ) (ω : Ω) : M.Y (n + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
  rcases M.Y_binary n ω with h | h <;> simp [h]

theorem abs_Y_le_one (n : ℕ) (ω : Ω) : |M.Y (n + 1) ω| ≤ 1 := by
  rcases M.Y_binary n ω with h | h <;> simp [h]

/-- Second-moment matrix $\mathbb{E}[\Phi \Phi^T]$ of the feature distribution
(`main.tex`, Assumption 2.1, `\label{sna_cond1}`). -/
def expectedOuterΦ : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ω, outerSelf (M.Φ 1 ω) ∂M.μ

theorem expectedOuterΦ_def : M.expectedOuterΦ = ∫ ω, outerSelf (M.Φ 1 ω) ∂M.μ := rfl

/-- Expected logistic risk functional
$G(h) = \mathbb{E}[\log(1 + \exp(h^T \Phi)) - h^T \Phi Y]$
(`main.tex`, Section 1, Equation (2), p. 2, line 176). -/
def riskG (h : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h ∂M.μ

theorem riskG_def (h : EuclideanSpace ℝ (Fin d)) :
    M.riskG h = ∫ ω, sampleLogisticLoss (M.Φ 1 ω) (M.Y 1 ω) h ∂M.μ := rfl

/-- Gradient of the logistic risk functional
$\nabla G(h) = \mathbb{E}[(\pi(h^T \Phi) - Y)\Phi]$ (`main.tex`,
Section 1, Equation (3), `\label{general_grad_logistic}`). -/
def gradG (h : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω ∂M.μ

theorem gradG_def (h : EuclideanSpace ℝ (Fin d)) :
    M.gradG h = ∫ ω, (Real.sigmoid ⟪h, M.Φ 1 ω⟫ - M.Y 1 ω) • M.Φ 1 ω ∂M.μ := rfl

/-- Hessian matrix of the logistic risk functional
$\nabla^2 G(h) = \mathbb{E}[\pi(h^T \Phi)(1 - \pi(h^T \Phi))\Phi \Phi^T]$
(`main.tex`, Section 1, Equation (4),
`\label{general_hessian_logistic}`). -/
def hessianG (h : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ω, logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω) ∂M.μ

theorem hessianG_def (h : EuclideanSpace ℝ (Fin d)) :
    M.hessianG h = ∫ ω, logisticVar ⟪h, M.Φ 1 ω⟫ • outerSelf (M.Φ 1 ω) ∂M.μ := rfl

/-- Stochastic gradient covariance matrix at $\theta$:
$\Sigma(\theta) = \mathbb{E}[(\pi(\theta^T \Phi) - Y)^2 \Phi \Phi^T]$
(`main.tex`, Section 1, Equation (5),
`\label{general_sigma_logistic}`). -/
def sigmaMatrix : Matrix (Fin d) (Fin d) ℝ :=
  ∫ ω, (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω) ∂M.μ

theorem sigmaMatrix_def :
    M.sigmaMatrix =
      ∫ ω, (Real.sigmoid ⟪M.θ, M.Φ 1 ω⟫ - M.Y 1 ω) ^ 2 • outerSelf (M.Φ 1 ω) ∂M.μ := rfl

theorem hessianG_θ_posDef : (M.hessianG M.θ).PosDef := M.posDef_hessianG_θ

theorem expectedOuterΦ_posDef : M.expectedOuterΦ.PosDef := M.posDef_expectedOuterΦ

end LogisticRegressionModel

end LogisticRegressionModel

/-! ### 4. Hybrid Stochastic Newton Algorithm Iterates and Deterministic Invariants -/

section HSNAIterates

/-- State of the Hybrid Stochastic Newton Algorithm at step $n$:
parameter estimate $\widehat{\theta}_n$, Hessian matrix accumulator $S_n$, inverse accumulator
$S_n^{-1}$, and unnormalized accumulators $H_n$ and $\Sigma_n$
(`main.tex`, Section 2, Equations (6)–(9),
`\label{hsna_c_n}`–`\label{hsna_S_n}`). -/
structure HSNAState (d : ℕ) where
  /-- Parameter iterate $\widehat{\theta}_n \in \mathbb{R}^d$. -/
  theta : EuclideanSpace ℝ (Fin d)
  /-- Weighted Hessian matrix accumulator $S_n = \sum_{k=1}^n c_k \Phi_k \Phi_k^T + I_d$. -/
  matS : Matrix (Fin d) (Fin d) ℝ
  /-- Recursive Sherman–Morrison inverse $S_n^{-1}$. -/
  matSInv : Matrix (Fin d) (Fin d) ℝ
  /-- Unnormalized natural Hessian sum $H_n = \sum_{k=1}^n a_k \Phi_k \Phi_k^T$. -/
  matH : Matrix (Fin d) (Fin d) ℝ
  /-- Unnormalized outer-gradient sum $\Sigma_n = \sum_{k=1}^n b_k \Phi_k \Phi_k^T$. -/
  matSigma : Matrix (Fin d) (Fin d) ℝ

/-- Initial state $(\widehat{\theta}_0, I_d, I_d, 0, 0)$ at $n = 0$. -/
def hsnaInit {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) : HSNAState d where
  theta := θ₀
  matS := 1
  matSInv := 1
  matH := 0
  matSigma := 0

/-- Single-step update of the Hybrid Stochastic Newton Algorithm
(`main.tex`, Section 2, Equations (6)–(9),
`\label{hsna_c_n}`–`\label{hsna_S_n}`). -/
def hsnaStep {d : ℕ} (α β : ℝ) (st : HSNAState d) (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    HSNAState d :=
  let p := Real.sigmoid ⟪st.theta, φ⟫
  let a := p * (1 - p)
  let b := (p - y) ^ 2
  let c := α * a + β * b
  let sNext := st.matS + c • outerSelf φ
  let sInvNext := shermanMorrisonInv st.matSInv c φ
  let z := (p - y) • φ
  { theta := st.theta - sInvNext.toEuclideanLin z
    matS := sNext
    matSInv := sInvNext
    matH := st.matH + a • outerSelf φ
    matSigma := st.matSigma + b • outerSelf φ }

/-- Recursive pathwise sequence of HSNA states $(\widehat{\theta}_n, S_n, S_n^{-1}, H_n, \Sigma_n)$
for $n \ge 0$. -/
def hsnaSeq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) : ℕ → Ω → HSNAState d
  | 0, _ => hsnaInit θ₀
  | n + 1, ω => hsnaStep α β (hsnaSeq M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω)

/-- Parameter iterate $\widehat{\theta}_n$. -/
def thetaHat {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (hsnaSeq M α β θ₀ n ω).theta

/-- Weighted Hessian accumulator $S_n$. -/
def matS {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (hsnaSeq M α β θ₀ n ω).matS

/-- Inverse matrix iterate $S_n^{-1}$. -/
def matSInv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (hsnaSeq M α β θ₀ n ω).matSInv

/-- Averaged natural Hessian estimate $\overline{H}_n = \frac{1}{n} H_n$. -/
def avgH {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • (hsnaSeq M α β θ₀ n ω).matH

/-- Averaged stochastic gradient outer-product estimate $\overline{\Sigma}_n = \frac{1}{n}
\Sigma_n$. -/
def avgSigma {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • (hsnaSeq M α β θ₀ n ω).matSigma

/-- Averaged hybrid Hessian estimate $\overline{S}_n = \frac{1}{n} S_n$. -/
def avgS {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((n : ℝ)⁻¹) • matS M α β θ₀ n ω

/-- Inverse of the averaged hybrid Hessian estimate $\overline{S}_n^{-1} = n S_n^{-1}$. -/
def avgSInv {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ) • matSInv M α β θ₀ n ω

/-- Step weight $a_{n+1} = \pi(\widehat{\theta}_n^T \Phi_{n+1})(1 - \pi(\widehat{\theta}_n^T
\Phi_{n+1}))$. -/
def stepWeightA {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  logisticVar ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫

/-- Step weight $b_{n+1} = (\pi(\widehat{\theta}_n^T \Phi_{n+1}) - Y_{n+1})^2$. -/
def stepWeightB {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω) ^ 2

/-- Combined step weight $c_{n+1} = \alpha a_{n+1} + \beta b_{n+1}$. -/
def stepWeightC {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  α * stepWeightA M α β θ₀ n ω + β * stepWeightB M α β θ₀ n ω

/-- Stochastic gradient vector $Z_{n+1} = (\pi(\widehat{\theta}_n^T \Phi_{n+1}) -
Y_{n+1})\Phi_{n+1}$. -/
def stochGradZ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω) • M.Φ (n + 1) ω

/-- Sherman–Morrison gain $g_{n+1} = c_{n+1} \Phi_{n+1}^T S_n^{-1} \Phi_{n+1}$. -/
def stepGainG {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (ω : Ω) : ℝ :=
  shermanMorrisonGain (matSInv M α β θ₀ n ω) (stepWeightC M α β θ₀ n ω) (M.Φ (n + 1) ω)

section IterateProperties

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)
  {α β : ℝ} (θ₀ : EuclideanSpace ℝ (Fin d))

theorem hsnaInit_def :
    hsnaInit θ₀ =
      { theta := θ₀, matS := 1, matSInv := 1, matH := 0, matSigma := 0 } := rfl

theorem hsnaStep_def (α β : ℝ) (st : HSNAState d) (φ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    hsnaStep α β st φ y =
      let p := Real.sigmoid ⟪st.theta, φ⟫
      let a := p * (1 - p)
      let b := (p - y) ^ 2
      let c := α * a + β * b
      let sNext := st.matS + c • outerSelf φ
      let sInvNext := shermanMorrisonInv st.matSInv c φ
      let z := (p - y) • φ
      { theta := st.theta - sInvNext.toEuclideanLin z
        matS := sNext
        matSInv := sInvNext
        matH := st.matH + a • outerSelf φ
        matSigma := st.matSigma + b • outerSelf φ } := rfl

theorem hsnaSeq_zero (ω : Ω) : hsnaSeq M α β θ₀ 0 ω = hsnaInit θ₀ := rfl

theorem hsnaSeq_succ (n : ℕ) (ω : Ω) :
    hsnaSeq M α β θ₀ (n + 1) ω =
      hsnaStep α β (hsnaSeq M α β θ₀ n ω) (M.Φ (n + 1) ω) (M.Y (n + 1) ω) := rfl

theorem thetaHat_def (n : ℕ) (ω : Ω) :
    thetaHat M α β θ₀ n ω = (hsnaSeq M α β θ₀ n ω).theta := rfl

theorem matS_def (n : ℕ) (ω : Ω) :
    matS M α β θ₀ n ω = (hsnaSeq M α β θ₀ n ω).matS := rfl

theorem matSInv_def (n : ℕ) (ω : Ω) :
    matSInv M α β θ₀ n ω = (hsnaSeq M α β θ₀ n ω).matSInv := rfl

theorem avgH_def (n : ℕ) (ω : Ω) :
    avgH M α β θ₀ n ω = ((n : ℝ)⁻¹) • (hsnaSeq M α β θ₀ n ω).matH := rfl

theorem avgSigma_def (n : ℕ) (ω : Ω) :
    avgSigma M α β θ₀ n ω = ((n : ℝ)⁻¹) • (hsnaSeq M α β θ₀ n ω).matSigma := rfl

theorem avgS_def (n : ℕ) (ω : Ω) :
    avgS M α β θ₀ n ω = ((n : ℝ)⁻¹) • matS M α β θ₀ n ω := rfl

theorem avgSInv_def (n : ℕ) (ω : Ω) :
    avgSInv M α β θ₀ n ω = (n : ℝ) • matSInv M α β θ₀ n ω := rfl

theorem stepWeightA_def (n : ℕ) (ω : Ω) :
    stepWeightA M α β θ₀ n ω = logisticVar ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ := rfl

theorem stepWeightB_def (n : ℕ) (ω : Ω) :
    stepWeightB M α β θ₀ n ω =
      (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω) ^ 2 := rfl

theorem stepWeightC_def (n : ℕ) (ω : Ω) :
    stepWeightC M α β θ₀ n ω =
      α * stepWeightA M α β θ₀ n ω + β * stepWeightB M α β θ₀ n ω := rfl

theorem stochGradZ_def (n : ℕ) (ω : Ω) :
    stochGradZ M α β θ₀ n ω =
      (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω) •
        M.Φ (n + 1) ω := rfl

theorem stepGainG_def (n : ℕ) (ω : Ω) :
    stepGainG M α β θ₀ n ω =
      shermanMorrisonGain (matSInv M α β θ₀ n ω) (stepWeightC M α β θ₀ n ω)
        (M.Φ (n + 1) ω) := rfl

@[simp]
theorem thetaHat_zero (ω : Ω) : thetaHat M α β θ₀ 0 ω = θ₀ := rfl

@[simp]
theorem matS_zero (ω : Ω) : matS M α β θ₀ 0 ω = 1 := rfl

@[simp]
theorem matSInv_zero (ω : Ω) : matSInv M α β θ₀ 0 ω = 1 := rfl

theorem thetaHat_succ (n : ℕ) (ω : Ω) :
    thetaHat M α β θ₀ (n + 1) ω =
      thetaHat M α β θ₀ n ω - (matSInv M α β θ₀ (n + 1) ω).toEuclideanLin
        (stochGradZ M α β θ₀ n ω) := rfl

theorem matS_succ (n : ℕ) (ω : Ω) :
    matS M α β θ₀ (n + 1) ω =
      matS M α β θ₀ n ω + stepWeightC M α β θ₀ n ω • outerSelf (M.Φ (n + 1) ω) := rfl

theorem matSInv_succ (n : ℕ) (ω : Ω) :
    matSInv M α β θ₀ (n + 1) ω =
      shermanMorrisonInv (matSInv M α β θ₀ n ω) (stepWeightC M α β θ₀ n ω)
        (M.Φ (n + 1) ω) := rfl

theorem stepWeightA_nonneg (n : ℕ) (ω : Ω) : 0 ≤ stepWeightA M α β θ₀ n ω :=
  logisticVar_nonneg _

theorem stepWeightA_le_quarter (n : ℕ) (ω : Ω) : stepWeightA M α β θ₀ n ω ≤ 1 / 4 :=
  logisticVar_le_quarter _

theorem stepWeightB_nonneg (n : ℕ) (ω : Ω) : 0 ≤ stepWeightB M α β θ₀ n ω :=
  sq_nonneg _

theorem stepWeightB_le_one (n : ℕ) (ω : Ω) : stepWeightB M α β θ₀ n ω ≤ 1 := by
  dsimp only [stepWeightB]
  have hs0 : 0 < Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ := Real.sigmoid_pos _
  have hs1 : Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ < 1 := Real.sigmoid_lt_one _
  have hy := M.Y_mem_Icc n ω
  have habs : |Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  nlinarith [abs_nonneg (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω),
    sq_abs (Real.sigmoid ⟪thetaHat M α β θ₀ n ω, M.Φ (n + 1) ω⟫ - M.Y (n + 1) ω)]

theorem stepWeightC_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    0 ≤ stepWeightC M α β θ₀ n ω :=
  add_nonneg (mul_nonneg hα (stepWeightA_nonneg M θ₀ n ω))
    (mul_nonneg hβ (stepWeightB_nonneg M θ₀ n ω))

theorem stepWeightC_le_add (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    stepWeightC M α β θ₀ n ω ≤ α + β := by
  have ha := stepWeightA_le_quarter M (α := α) (β := β) θ₀ n ω
  have hb := stepWeightB_le_one M (α := α) (β := β) θ₀ n ω
  have ha_nn := stepWeightA_nonneg M (α := α) (β := β) θ₀ n ω
  dsimp only [stepWeightC]
  nlinarith

/-- Positive definiteness and mutual inversion $S_n S_n^{-1} = I_d = S_n^{-1} S_n$ for all $n \ge 0$
whenever $\alpha \ge 0$ and $\beta \ge 0$. -/
theorem matS_posDef_and_inv (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    (matS M α β θ₀ n ω).PosDef ∧ (matSInv M α β θ₀ n ω).PosDef ∧
      matS M α β θ₀ n ω * matSInv M α β θ₀ n ω = 1 ∧
      matSInv M α β θ₀ n ω * matS M α β θ₀ n ω = 1 := by
  induction n with
  | zero =>
    rw [matS_zero, matSInv_zero, Matrix.mul_one]
    exact ⟨Matrix.PosDef.one, Matrix.PosDef.one, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hS, hSInv, hmul1, hmul2⟩
    have hc := stepWeightC_nonneg M θ₀ hα hβ k ω
    have hg_ne : 1 + stepGainG M α β θ₀ k ω ≠ 0 :=
      (one_add_shermanMorrisonGain_pos hSInv hc (M.Φ (k + 1) ω)).ne'
    refine ⟨posDef_add_smul_outerSelf hS hc (M.Φ (k + 1) ω),
      posDef_shermanMorrisonInv hS hSInv hmul1 hc (M.Φ (k + 1) ω),
      mul_shermanMorrisonInv hmul1 hg_ne,
      shermanMorrisonInv_mul hmul2 hg_ne⟩

theorem matS_posDef (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    (matS M α β θ₀ n ω).PosDef :=
  (matS_posDef_and_inv M θ₀ hα hβ n ω).1

theorem matSInv_posDef (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    (matSInv M α β θ₀ n ω).PosDef :=
  (matS_posDef_and_inv M θ₀ hα hβ n ω).2.1

theorem matS_mul_matSInv (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    matS M α β θ₀ n ω * matSInv M α β θ₀ n ω = 1 :=
  (matS_posDef_and_inv M θ₀ hα hβ n ω).2.2.1

theorem matSInv_mul_matS (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    matSInv M α β θ₀ n ω * matS M α β θ₀ n ω = 1 :=
  (matS_posDef_and_inv M θ₀ hα hβ n ω).2.2.2

theorem matSInv_eq_inv (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    matSInv M α β θ₀ n ω = (matS M α β θ₀ n ω)⁻¹ :=
  (Matrix.inv_eq_right_inv (matS_mul_matSInv M θ₀ hα hβ n ω)).symm

/-- Pathwise trace upper bound $\mathrm{Tr}(S_n) \le d + (\alpha + \beta) d_\Phi^2 n$ under
the prefix feature bound $\max_{k < n} \|\Phi_{k+1}(\omega)\| \le d_\Phi$. -/
theorem trace_matS_le_of_norm_le (hα : 0 ≤ α) (hβ : 0 ≤ β) {n : ℕ} {ω : Ω}
    (hφ : ∀ k < n, ‖M.Φ (k + 1) ω‖ ≤ M.d_Φ) :
    (matS M α β θ₀ n ω).trace ≤ (d : ℝ) + (α + β) * M.d_Φ ^ 2 * (n : ℝ) := by
  induction n with
  | zero =>
    simp only [matS_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_zero, mul_zero, add_zero,
      le_rfl]
  | succ k ih =>
    rw [matS_succ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_outerSelf]
    have hc := stepWeightC_le_add M θ₀ hα hβ k ω
    have hφk : ‖M.Φ (k + 1) ω‖ ^ 2 ≤ M.d_Φ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hφ k (Nat.lt_succ_self k)) 2
    have hterm : stepWeightC M α β θ₀ k ω * ‖M.Φ (k + 1) ω‖ ^ 2 ≤ (α + β) * M.d_Φ ^ 2 :=
      mul_le_mul hc hφk (sq_nonneg _) (add_nonneg hα hβ)
    have ihk := ih fun j hj ↦ hφ j (Nat.lt_succ_of_lt hj)
    push_cast
    linarith

/-- Joint almost-sure trace upper bound $\mathrm{Tr}(S_n) \le d + (\alpha + \beta) d_\Phi^2 n$
for all $n \ge 0$. -/
theorem ae_trace_matS_le (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂M.μ, ∀ n : ℕ,
      (matS M α β θ₀ n ω).trace ≤ (d : ℝ) + (α + β) * M.d_Φ ^ 2 * (n : ℝ) := by
  filter_upwards [M.ae_norm_Φ_le] with ω hω n
  exact trace_matS_le_of_norm_le M θ₀ hα hβ fun k _ ↦ hω k

/-- Almost-sure trace upper bound $\mathrm{Tr}(S_n) \le d + (\alpha + \beta) d_\Phi^2 n$. -/
theorem trace_matS_le (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) :
    ∀ᵐ ω ∂M.μ, (matS M α β θ₀ n ω).trace ≤ (d : ℝ) + (α + β) * M.d_Φ ^ 2 * (n : ℝ) := by
  filter_upwards [M.ae_norm_Φ_le] with ω hω
  exact trace_matS_le_of_norm_le M θ₀ hα hβ fun k _ ↦ hω k

/-- Operator norm bound $\|S_n^{-1}\| \le 1$ (since $S_n \ge I_d$, all eigenvalues of $S_n^{-1}$
lie in $(0, 1]$). -/
theorem norm_matSInv_le_one (hα : 0 ≤ α) (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) :
    ‖matSInv M α β θ₀ n ω‖ ≤ 1 := by
  have hS_ge : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ matS M α β θ₀ n ω := by
    induction n with
    | zero => simp [matS_zero]
    | succ k ih =>
      rw [matS_succ]
      exact ih.trans (le_add_of_nonneg_right
        ((posSemidef_outerSelf _).smul (stepWeightC_nonneg M θ₀ hα hβ k ω)).nonneg)
  have hmul := matS_mul_matSInv M θ₀ hα hβ n ω
  change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matSInv M α β θ₀ n ω)‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, one_mul]
  set y : EuclideanSpace ℝ (Fin d) := (matSInv M α β θ₀ n ω).toEuclideanLin x
  have hSy : (matS M α β θ₀ n ω).toEuclideanLin y = x := by
    ext i
    simp only [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec]
  have hquad_le : ⟪y, y⟫ ≤ ⟪y, x⟫ := by
    have hq : 0 ≤ dotProduct y.ofLp ((matS M α β θ₀ n ω - 1) *ᵥ y.ofLp) := by
      simpa only [RCLike.re_to_real, star_trivial] using
        (Matrix.le_iff.mp hS_ge).re_dotProduct_nonneg y.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hq
    have hSx : ⟪y, (matS M α β θ₀ n ω).toEuclideanLin y⟫ = ⟪y, x⟫ := by rw [hSy]
    rw [← hSx]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hq
  have hsq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact hquad_le.trans (real_inner_le_norm y x)
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; exact norm_nonneg x
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))

/-- Adaptedness of $(\widehat{\theta}_n, S_n, S_n^{-1}, H_n, \Sigma_n)$ to the filtration
$(\mathcal{F}_n)_{n \ge 0}$. -/
theorem stronglyAdapted_iterates (α β : ℝ) :
    (∀ n : ℕ, StronglyMeasurable[M.ℱ n] (thetaHat M α β θ₀ n)) ∧
    (∀ n : ℕ, StronglyMeasurable[M.ℱ n] (matS M α β θ₀ n)) ∧
    (∀ n : ℕ, StronglyMeasurable[M.ℱ n] (matSInv M α β θ₀ n)) ∧
    (∀ n : ℕ, StronglyMeasurable[M.ℱ n] (fun ω ↦ (hsnaSeq M α β θ₀ n ω).matH)) ∧
    (∀ n : ℕ, StronglyMeasurable[M.ℱ n] (fun ω ↦ (hsnaSeq M α β θ₀ n ω).matSigma)) := by
  suffices h : ∀ n : ℕ,
      StronglyMeasurable[M.ℱ n] (thetaHat M α β θ₀ n) ∧
      StronglyMeasurable[M.ℱ n] (matS M α β θ₀ n) ∧
      StronglyMeasurable[M.ℱ n] (matSInv M α β θ₀ n) ∧
      StronglyMeasurable[M.ℱ n] (fun ω ↦ (hsnaSeq M α β θ₀ n ω).matH) ∧
      StronglyMeasurable[M.ℱ n] (fun ω ↦ (hsnaSeq M α β θ₀ n ω).matSigma) from
    ⟨fun n ↦ (h n).1, fun n ↦ (h n).2.1, fun n ↦ (h n).2.2.1, fun n ↦ (h n).2.2.2.1,
      fun n ↦ (h n).2.2.2.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hθ, hS, hSInv, hH, hSig⟩
    have hθ_k : StronglyMeasurable[M.ℱ (k + 1)] (thetaHat M α β θ₀ k) :=
      hθ.mono (M.ℱ.mono (Nat.le_succ k))
    have hS_k : StronglyMeasurable[M.ℱ (k + 1)] (matS M α β θ₀ k) :=
      hS.mono (M.ℱ.mono (Nat.le_succ k))
    have hSInv_k : StronglyMeasurable[M.ℱ (k + 1)] (matSInv M α β θ₀ k) :=
      hSInv.mono (M.ℱ.mono (Nat.le_succ k))
    have hH_k : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ (hsnaSeq M α β θ₀ k ω).matH) :=
      hH.mono (M.ℱ.mono (Nat.le_succ k))
    have hSig_k : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ (hsnaSeq M α β θ₀ k ω).matSigma) :=
      hSig.mono (M.ℱ.mono (Nat.le_succ k))
    have hΦ_k : StronglyMeasurable[M.ℱ (k + 1)] (M.Φ (k + 1)) := M.stronglyMeasurable_Φ k
    have hY_k : StronglyMeasurable[M.ℱ (k + 1)] (M.Y (k + 1)) := M.stronglyMeasurable_Y k
    have hinn : StronglyMeasurable[M.ℱ (k + 1)]
        (fun ω ↦ ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
      hθ_k.inner hΦ_k
    have hp : StronglyMeasurable[M.ℱ (k + 1)]
        (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
      Continuous.comp_stronglyMeasurable (by fun_prop) hinn
    have ha : StronglyMeasurable[M.ℱ (k + 1)] (stepWeightA M α β θ₀ k) :=
      hp.mul (stronglyMeasurable_const.sub hp)
    have hb : StronglyMeasurable[M.ℱ (k + 1)] (stepWeightB M α β θ₀ k) :=
      (hp.sub hY_k).pow 2
    have hc : StronglyMeasurable[M.ℱ (k + 1)] (stepWeightC M α β θ₀ k) :=
      (ha.const_mul α).add (hb.const_mul β)
    have houter : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ outerSelf (M.Φ (k + 1) ω)) := by
      have hcont : Continuous (outerSelf : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
        continuous_matrix fun i j ↦
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
            ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
      exact hcont.comp_stronglyMeasurable hΦ_k
    have hmulVec_sm : ∀ (A : Ω → Matrix (Fin d) (Fin d) ℝ)
        (v : Ω → EuclideanSpace ℝ (Fin d)),
        StronglyMeasurable[M.ℱ (k + 1)] A → StronglyMeasurable[M.ℱ (k + 1)] v →
        StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
      intro A v hA hv
      have hcoord_A : ∀ i j : Fin d,
          StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ A ω i j) := fun i j ↦
        (((continuous_apply j).comp (continuous_apply i) :
          Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j))).comp_stronglyMeasurable hA
      have hcoord_v : ∀ j : Fin d,
          StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ (v ω).ofLp j) := fun j ↦
        Continuous.comp_stronglyMeasurable
          ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) hv
      have hpi : StronglyMeasurable[M.ℱ (k + 1)]
          (fun ω (i : Fin d) ↦ ∑ j : Fin d, A ω i j * (v ω).ofLp j) := by
        have heq : (fun ω (i : Fin d) ↦ ∑ j : Fin d, A ω i j * (v ω).ofLp j) =
            ∑ i : Fin d, fun ω ↦
              Pi.single i ((∑ j : Fin d, (fun ω' ↦ A ω' i j) * (fun ω' ↦ (v ω').ofLp j)) ω) := by
          ext ω i
          simp [Finset.sum_apply, Pi.single_apply]
        rw [heq]
        exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
          (continuous_single i).comp_stronglyMeasurable
            (Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
              (hcoord_A i j).mul (hcoord_v j))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi
    have hSInv_next : StronglyMeasurable[M.ℱ (k + 1)] (matSInv M α β θ₀ (k + 1)) := by
      have hg : StronglyMeasurable[M.ℱ (k + 1)] (stepGainG M α β θ₀ k) :=
        hc.mul (hΦ_k.inner (hmulVec_sm _ _ hSInv_k hΦ_k))
      have hprod : StronglyMeasurable[M.ℱ (k + 1)]
          (fun ω ↦ matSInv M α β θ₀ k ω * outerSelf (M.Φ (k + 1) ω) *
            matSInv M α β θ₀ k ω) :=
        (hSInv_k.mul houter).mul hSInv_k
      exact hSInv_k.sub ((hc.div (stronglyMeasurable_const.add hg)).smul hprod)
    have hZ : StronglyMeasurable[M.ℱ (k + 1)] (stochGradZ M α β θ₀ k) :=
      (hp.sub hY_k).smul hΦ_k
    refine ⟨hθ_k.sub (hmulVec_sm _ _ hSInv_next hZ),
      hS_k.add (hc.smul houter),
      hSInv_next,
      hH_k.add (ha.smul houter),
      hSig_k.add (hb.smul houter)⟩

end IterateProperties

end HSNAIterates

end Papers.arxiv_2512_01790

end
