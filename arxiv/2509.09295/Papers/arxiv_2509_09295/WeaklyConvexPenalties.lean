module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.HighDimensional.ScadPenalty
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Strong

/-!
# Weakly Convex Regularizers (MCP and SCAD) and Composite Strongly Convex Benchmark

This module formalizes the weakly convex sparsity-inducing regularizers and the high-dimensional
synthetic composite strongly convex benchmark problem from Kansei Ushiyama,
*A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems* (`arXiv:2509.09295`).
All proofs are carried out under standard Lean axioms.

Specifically, we develop:

1. **Scalar Minimax Concave Penalty (MCP) and Smoothly Clipped Absolute Deviation (SCAD)**:
   the scalar MCP penalty (`mcpPenalty`) and the weak-convexity and strict nonconvexity theory of
   canonical SCAD (`Real.scadPenalty` from
   `PaperLib.Statistics.HighDimensional.ScadPenalty`): quadratic-shift convexity
   (`convexOn_scadPenalty_add_sq`), `-(1 / (a - 1))`-strong convexity
   (`strongConvexOn_scadPenalty`), and strict failure of convexity (`¬ ConvexOn ℝ Set.univ`).
2. **Separable Euclidean MCP regularizer**:
   the extended-real coordinatewise sum `euclideanMcpReg` on
   `EuclideanSpace ℝ (Fin d)`, together with properness, lower semicontinuity, and
   `-(1 / γ)`-geodesic convexity (`TauCeti.GeodesicallyConvex`).
3. **Section 6 synthetic $d = 10000$ composite strongly convex benchmark**:
   the smooth block-diagonal quadratic loss `ushiyamaBenchmarkG` and separable MCP
   regularizer `ushiyamaBenchmarkH` on `EuclideanSpace ℝ (Fin 10000)`, symbolic proofs
   of all parameter claims ($L_g = 5000$, $\mu_g = 1$, $\mu_h = -1/3$, $\mu_g + \mu_h = 2/3 > 0$),
   the block-split identity matching Equation `(28)`, and global optimality and uniqueness of the
   exact sparse minimizer `ushiyamaBenchmarkMinimizer`.

## Main declarations

* **Minimax Concave Penalty (`Papers.arxiv_2509_09295`)**:
  `mcpPenalty`, `mcpPenalty_def`, `mcpPenalty_of_abs_le`, `mcpPenalty_of_gt_abs`,
  `mcpPenalty_zero`, `mcpPenalty_neg`, `mcpPenalty_nonneg`, `mcpPenalty_add_sq_div`,
  `continuous_mcpPenalty`, `convexOn_mcpPenalty_add_sq`, `strongConvexOn_mcpPenalty_of_nonneg`,
  `strongConvexOn_mcpPenalty`, `not_convexOn_mcpPenalty`.
* **Smoothly Clipped Absolute Deviation weak convexity (`Papers.arxiv_2509_09295`)**:
  `convexOn_scadPenalty_add_sq`, `strongConvexOn_scadPenalty_of_nonneg`,
  `strongConvexOn_scadPenalty`, `not_convexOn_scadPenalty` (for `Real.scadPenalty`).
* **Separable Euclidean MCP regularizer (`Papers.arxiv_2509_09295`)**:
  `euclideanMcpReg`, `euclideanMcpReg_def`, `euclideanMcpReg_apply`, `euclideanMcpReg_ne_bot`,
  `euclideanMcpReg_ne_top`, `isProper_euclideanMcpReg`, `lowerSemicontinuous_euclideanMcpReg`,
  `strongConvexOn_sum_mcpPenalty`, `geodesicallyConvex_euclideanMcpReg`.
* **Section 6 $d = 10000$ benchmark (`Papers.arxiv_2509_09295`)**:
  `ushiyamaDiagWeight`, `ushiyamaDiagWeight_def`, `one_le_ushiyamaDiagWeight`,
  `ushiyamaDiagWeight_le_5000`, `ushiyamaDiagWeight_zero`, `ushiyamaDiagWeight_4999`,
  `ushiyamaTargetShift`, `ushiyamaTargetShift_def`, `ushiyamaBenchmarkG`,
  `ushiyamaBenchmarkG_def`, `ushiyamaBenchmarkG_eq_block_sum`,
  `hasGradientAt_ushiyamaBenchmarkG`, `differentiable_ushiyamaBenchmarkG`,
  `gradient_ushiyamaBenchmarkG_apply`, `lipschitz_gradient_ushiyamaBenchmarkG`,
  `hasLipschitzGrad_ushiyamaBenchmarkG`, `strongConvexOn_ushiyamaBenchmarkG`,
  `ushiyamaBenchmarkH`, `ushiyamaBenchmarkH_def`, `isProper_ushiyamaBenchmarkH`,
  `lowerSemicontinuous_ushiyamaBenchmarkH`, `geodesicallyConvex_ushiyamaBenchmarkH`,
  `ushiyamaBenchmark_overall_strong_convexity_pos`, `ushiyamaBenchmarkMinimizer`,
  `ushiyamaBenchmarkMinimizer_def`, `ushiyamaBenchmarkMinimizer_apply`,
  `isMinOn_ushiyamaBenchmarkMinimizer`, `eq_ushiyamaBenchmarkMinimizer_of_le`,
  `isMinOn_ushiyamaBenchmark_iff`.

## Source correspondence

Anchored to `main.tex`:

* `\label{sec:related}`, `\label{MCP}` (lines 256–291):
  `mcpPenalty`, `mcpPenalty_add_sq_div`,
  `continuous_mcpPenalty`, `convexOn_mcpPenalty_add_sq`,
  `strongConvexOn_mcpPenalty`, `not_convexOn_mcpPenalty`,
  `Real.scadPenalty`, `Real.continuous_scadPenalty`,
  `convexOn_scadPenalty_add_sq`, `strongConvexOn_scadPenalty`,
  `not_convexOn_scadPenalty`, `euclideanMcpReg`,
  `isProper_euclideanMcpReg`, `lowerSemicontinuous_euclideanMcpReg`,
  `geodesicallyConvex_euclideanMcpReg`.
* `\label{sec:experiment}`, `\label{exprob}` (lines 971–1005):
  `ushiyamaDiagWeight`, `ushiyamaTargetShift`,
  `ushiyamaBenchmarkG`, `ushiyamaBenchmarkG_eq_block_sum`,
  `differentiable_ushiyamaBenchmarkG`,
  `gradient_ushiyamaBenchmarkG_apply`,
  `lipschitz_gradient_ushiyamaBenchmarkG`,
  `hasLipschitzGrad_ushiyamaBenchmarkG`,
  `strongConvexOn_ushiyamaBenchmarkG`,
  `ushiyamaBenchmarkH`, `isProper_ushiyamaBenchmarkH`,
  `lowerSemicontinuous_ushiyamaBenchmarkH`,
  `geodesicallyConvex_ushiyamaBenchmarkH`,
  `ushiyamaBenchmarkMinimizer`,
  `isMinOn_ushiyamaBenchmarkMinimizer`,
  `eq_ushiyamaBenchmarkMinimizer_of_le`,
  `isMinOn_ushiyamaBenchmark_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2509_09295

/-! ### 1. Minimax Concave Penalty (MCP) and Smoothly Clipped Absolute Deviation (SCAD) -/

section McpPenalty

/-- The scalar Minimax Concave Penalty (MCP) with threshold scale `lam` and concavity reciprocal
parameter `γ`:
`mcpPenalty lam γ x = lam * |x| - x ^ 2 / (2 * γ)` for `|x| ≤ γ * lam`, and
`(1 / 2) * γ * lam ^ 2` for `|x| > γ * lam`. -/
def mcpPenalty (lam γ x : ℝ) : ℝ :=
  if |x| ≤ γ * lam then lam * |x| - x ^ 2 / (2 * γ) else (1 / 2 : ℝ) * γ * lam ^ 2

/-- Defining formula for `mcpPenalty`. -/
theorem mcpPenalty_def (lam γ x : ℝ) :
    mcpPenalty lam γ x =
      if |x| ≤ γ * lam then lam * |x| - x ^ 2 / (2 * γ) else (1 / 2 : ℝ) * γ * lam ^ 2 :=
  rfl

/-- Active quadratic branch of `mcpPenalty` when `|x| ≤ γ * lam`. -/
theorem mcpPenalty_of_abs_le {lam γ x : ℝ} (h : |x| ≤ γ * lam) :
    mcpPenalty lam γ x = lam * |x| - x ^ 2 / (2 * γ) := by
  rw [mcpPenalty_def, ite_eq_left_iff.2 fun hnot ↦ absurd h hnot]

/-- Constant saturation branch of `mcpPenalty` when `γ * lam < |x|`. -/
theorem mcpPenalty_of_gt_abs {lam γ x : ℝ} (h : γ * lam < |x|) :
    mcpPenalty lam γ x = (1 / 2 : ℝ) * γ * lam ^ 2 := by
  rw [mcpPenalty_def, ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 h)]

@[simp, grind =]
theorem mcpPenalty_zero {lam γ : ℝ} (h : 0 ≤ γ * lam) : mcpPenalty lam γ 0 = 0 := by
  rw [mcpPenalty_of_abs_le (by simpa using h)]
  simp

@[simp, grind =]
theorem mcpPenalty_neg (lam γ x : ℝ) : mcpPenalty lam γ (-x) = mcpPenalty lam γ x := by
  simp only [mcpPenalty_def, abs_neg, neg_sq]

/-- When `0 ≤ lam` and `0 < γ`, `mcpPenalty lam γ x` is nonnegative for every `x : ℝ`. -/
theorem mcpPenalty_nonneg {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (x : ℝ) :
    0 ≤ mcpPenalty lam γ x := by
  by_cases hx : |x| ≤ γ * lam
  · have _ := hlam
    rw [mcpPenalty_of_abs_le hx]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg x]
  · rw [mcpPenalty_of_gt_abs (not_le.1 hx)]
    positivity

/-- **Quadratic-shift identity for MCP.** For `0 ≤ lam` and `0 < γ`, adding `x ^ 2 / (2 * γ)` to
`mcpPenalty lam γ x` yields the globally convex decomposition
`lam * |x| + (max 0 (|x| - γ * lam)) ^ 2 / (2 * γ)`. -/
theorem mcpPenalty_add_sq_div {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) (x : ℝ) :
    mcpPenalty lam γ x + x ^ 2 / (2 * γ) =
      lam * |x| + (max 0 (|x| - γ * lam)) ^ 2 / (2 * γ) := by
  have h2γ : (2 * γ : ℝ) ≠ 0 := by positivity
  by_cases hx : |x| ≤ γ * lam
  · have _ := hlam
    rw [mcpPenalty_of_abs_le hx, max_eq_left (sub_nonpos.2 hx)]
    ring
  · have hgt : γ * lam < |x| := not_le.1 hx
    rw [mcpPenalty_of_gt_abs hgt, max_eq_right (sub_nonneg.2 hgt.le)]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq]
    field_simp
    have hmul : 0 ≤ lam * γ := mul_nonneg hlam hγ.le
    nlinarith [hmul]

/-- For `0 ≤ lam` and `0 < γ`, `mcpPenalty lam γ` is globally continuous on `ℝ`. -/
theorem continuous_mcpPenalty {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    Continuous (mcpPenalty lam γ) := by
  have heq : mcpPenalty lam γ =
      fun x : ℝ ↦ lam * |x| + (max 0 (|x| - γ * lam)) ^ 2 / (2 * γ) - x ^ 2 / (2 * γ) := by
    ext x
    linarith [mcpPenalty_add_sq_div hlam hγ x]
  rw [heq]
  fun_prop

private lemma convexOn_abs_univ : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma convexOn_max_zero_abs_sub_sq (c : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ (max 0 (|x| - c)) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| - c ≤ a * (|x| - c) + b * (|y| - c) := by
    have habs := abs_add_le (a * x) (b * y)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  have hmax : max 0 (|a * x + b * y| - c) ≤ a * max 0 (|x| - c) + b * max 0 (|y| - c) := by
    refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
      (mul_nonneg hb (le_max_left _ _))) ?_
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hpow : (max 0 (|a * x + b * y| - c)) ^ 2 ≤
      (a * max 0 (|x| - c) + b * max 0 (|y| - c)) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hmax 2
  have hsq_comb : (a * max 0 (|x| - c) + b * max 0 (|y| - c)) ^ 2 ≤
      a * (max 0 (|x| - c)) ^ 2 + b * (max 0 (|y| - c)) ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [sq_nonneg (max 0 (|x| - c) - max 0 (|y| - c)), mul_nonneg ha hb]
  exact hpow.trans hsq_comb

/-- **Convexity of quadratically shifted MCP.** For `0 ≤ lam` and `0 < γ`, the shifted function
`x ↦ mcpPenalty lam γ x + (1 / γ) / 2 * x ^ 2` is convex on `ℝ`. -/
theorem convexOn_mcpPenalty_add_sq {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ mcpPenalty lam γ x + (1 / γ) / 2 * x ^ 2) := by
  have h1 : ConvexOn ℝ univ (fun x : ℝ ↦ lam * |x|) := convexOn_abs_univ.smul hlam
  have h2 : ConvexOn ℝ univ (fun x : ℝ ↦ (1 / (2 * γ)) * (max 0 (|x| - γ * lam)) ^ 2) :=
    (convexOn_max_zero_abs_sub_sq (γ * lam)).smul (by positivity)
  refine (h1.add h2).congr fun x _ ↦ ?_
  simp only [Pi.add_apply]
  have hid := mcpPenalty_add_sq_div hlam hγ x
  have hdiv : (1 / γ) / 2 * x ^ 2 = x ^ 2 / (2 * γ) := by ring
  linarith [show (1 / (2 * γ)) * (max 0 (|x| - γ * lam)) ^ 2 =
    (max 0 (|x| - γ * lam)) ^ 2 / (2 * γ) by ring]

/-- **`(-1 / γ)`-strong convexity (`(1 / γ)`-weak convexity) of MCP for `0 ≤ lam` and `0 < γ`.** -/
theorem strongConvexOn_mcpPenalty_of_nonneg {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    StrongConvexOn univ (-(1 / γ)) (mcpPenalty lam γ) := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_mcpPenalty_add_sq hlam hγ).congr fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- **`(-1 / γ)`-strong convexity (`(1 / γ)`-weak convexity) of MCP** in the parameter regime
`0 < lam`, `1 < γ` of Equation `(MCP)`. -/
theorem strongConvexOn_mcpPenalty {lam γ : ℝ} (hlam : 0 < lam) (hγ : 1 < γ) :
    StrongConvexOn univ (-(1 / γ)) (mcpPenalty lam γ) :=
  strongConvexOn_mcpPenalty_of_nonneg hlam.le (zero_lt_one.trans hγ)

/-- **Strict nonconvexity of MCP.** Whenever `0 < lam` and `0 < γ`, `mcpPenalty lam γ` is not
convex on `ℝ`. -/
theorem not_convexOn_mcpPenalty {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) :
    ¬ ConvexOn ℝ univ (mcpPenalty lam γ) := by
  intro hconv
  have hγlam : 0 < γ * lam := mul_pos hγ hlam
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (γ * lam))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  have h0 : mcpPenalty lam γ 0 = 0 := mcpPenalty_zero hγlam.le
  have h1 : mcpPenalty lam γ (γ * lam) = (1 / 2 : ℝ) * γ * lam ^ 2 := by
    rw [mcpPenalty_of_abs_le (by rw [abs_of_pos hγlam]), abs_of_pos hγlam]
    have h2γ : (2 * γ : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hhalf : mcpPenalty lam γ (1 / 2 * (γ * lam)) = (3 / 8 : ℝ) * γ * lam ^ 2 := by
    have hpos : 0 < (1 / 2 : ℝ) * (γ * lam) := by positivity
    rw [mcpPenalty_of_abs_le (by rw [abs_of_pos hpos]; linarith), abs_of_pos hpos]
    have h2γ : (2 * γ : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [h0, h1, hhalf] at hmid
  nlinarith [mul_pos hγ (sq_pos_of_pos hlam)]

end McpPenalty

section ScadPenalty

private def scadShiftedProfile (lam a u : ℝ) : ℝ :=
  if u ≤ lam then lam * u + u ^ 2 / (2 * (a - 1))
  else if u ≤ a * lam then (2 * a * lam * u - lam ^ 2) / (2 * (a - 1))
  else (a + 1) / 2 * lam ^ 2 + u ^ 2 / (2 * (a - 1))

private def scadShiftedDeriv (lam a u : ℝ) : ℝ :=
  if u ≤ lam then lam + u / (a - 1)
  else if u ≤ a * lam then a * lam / (a - 1)
  else u / (a - 1)

private lemma scadPenalty_add_sq_eq_profile {lam a : ℝ} (ha : 1 < a) (x : ℝ) :
    Real.scadPenalty a lam x + x ^ 2 / (2 * (a - 1)) = scadShiftedProfile lam a |x| := by
  have ha1 : (2 * (a - 1) : ℝ) ≠ 0 := by linarith
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [Real.scadPenalty_def, scadShiftedProfile, hsq]
  split_ifs with h1 h2
  · rfl
  · field_simp
    ring
  · field_simp

private lemma hasDerivAt_scadPiece1 {lam a : ℝ} (ha : 1 < a) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lam * t + t ^ 2 / (2 * (a - 1))) (lam + u / (a - 1)) u := by
  have ha1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam u := by
    simpa using (hasDerivAt_id u).const_mul lam
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (a - 1))) (u / (a - 1)) u := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    convert hp.div_const (2 * (a - 1)) using 1
    field_simp
  exact hlin.add hquad

private lemma hasDerivAt_scadPiece2 (lam a u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (2 * a * lam * t - lam ^ 2) / (2 * (a - 1)))
      (a * lam / (a - 1)) u := by
  by_cases ha1 : a - 1 = 0
  · have hzero : (fun t : ℝ ↦ (2 * a * lam * t - lam ^ 2) / (2 * (a - 1))) = fun _ ↦ 0 := by
      ext t; simp [ha1]
    rw [hzero, ha1, div_zero]
    exact hasDerivAt_const u 0
  · have hlin : HasDerivAt (fun t : ℝ ↦ 2 * a * lam * t - lam ^ 2) (2 * a * lam) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * a * lam)).sub_const (lam ^ 2)
    convert hlin.div_const (2 * (a - 1)) using 1
    field_simp

private lemma hasDerivAt_scadPiece3 {lam a : ℝ} (ha : 1 < a) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a + 1) / 2 * lam ^ 2 + t ^ 2 / (2 * (a - 1)))
      (u / (a - 1)) u := by
  have ha1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * (a - 1))) (u / (a - 1)) u := by
    convert hp.div_const (2 * (a - 1)) using 1
    field_simp
  simpa using hq.const_add ((a + 1) / 2 * lam ^ 2)

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h₀ : f c = g c) (h₁ : f' c = g' c) (t : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ c then f s else g s)
      (if t ≤ c then f' t else g' t) t := by
  rcases lt_trichotomy t c with ht | rfl | ht
  · simp only [ite_eq_left_iff.2 fun hnot ↦ absurd ht.le hnot]
    exact (hf t).congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds ht] with s hs
      exact ite_eq_left_iff.2 fun hnot ↦ absurd hs.le hnot)
  · simp only [le_refl, ite_true]
    have hleft : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Iic t) t :=
      (hf t).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left_iff.2 fun hnot ↦ absurd hs hnot)
        (by simp)
    have hright : HasDerivWithinAt (fun s ↦ if s ≤ t then f s else g s) (f' t) (Ici t) t := by
      rw [h₁]
      refine (hg t).hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [h₀])
      by_cases hst : s ≤ t
      · have hseq : s = t := le_antisymm hst hs
        subst hseq
        simp [h₀]
      · exact ite_eq_right_iff.2 fun hle ↦ absurd hle hst
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · simp only [ite_eq_right_iff.2 fun hle ↦ absurd hle ht.not_ge]
    exact (hg t).congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact ite_eq_right_iff.2 fun hle ↦ absurd hle hs.not_ge)

private lemma hasDerivAt_scadShiftedProfile {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 1 < a) (u : ℝ) :
    HasDerivAt (scadShiftedProfile lam a) (scadShiftedDeriv lam a u) u := by
  have ha1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  have h2a1 : 2 * (a - 1) ≠ 0 := mul_ne_zero two_ne_zero ha1
  let mid : ℝ → ℝ := fun s ↦
    if s ≤ a * lam then (2 * a * lam * s - lam ^ 2) / (2 * (a - 1))
    else (a + 1) / 2 * lam ^ 2 + s ^ 2 / (2 * (a - 1))
  let mid' : ℝ → ℝ := fun s ↦
    if s ≤ a * lam then a * lam / (a - 1) else s / (a - 1)
  have hmid : ∀ s, HasDerivAt mid (mid' s) s :=
    hasDerivAt_if_le (hasDerivAt_scadPiece2 lam a) (hasDerivAt_scadPiece3 ha)
      (by field_simp; ring) (by ring)
  have halam : lam ≤ a * lam := le_mul_of_one_le_left hlam ha.le
  have hval_lam : lam * lam + lam ^ 2 / (2 * (a - 1)) = mid lam := by
    simp only [mid, ite_eq_left_iff.2 fun hnot ↦ absurd halam hnot]
    field_simp
    ring
  have hder_lam : lam + lam / (a - 1) = mid' lam := by
    simp only [mid', ite_eq_left_iff.2 fun hnot ↦ absurd halam hnot]
    field_simp
    ring
  exact hasDerivAt_if_le (hasDerivAt_scadPiece1 ha) hmid hval_lam hder_lam u

private lemma monotone_scadShiftedDeriv {lam a : ℝ} (ha : 1 < a) :
    Monotone (scadShiftedDeriv lam a) := by
  intro u v huv
  have ha1 : 0 < a - 1 := sub_pos.2 ha
  have hlam_eq : lam + lam / (a - 1) = a * lam / (a - 1) := by
    field_simp
    ring
  simp only [scadShiftedDeriv]
  split_ifs with hu1 hv1 hv2 hu2 hv1' hv2' hv1'' hv2''
  · exact add_le_add_right (div_le_div_of_nonneg_right huv ha1.le) lam
  · calc lam + u / (a - 1) ≤ lam + lam / (a - 1) :=
          add_le_add_right (div_le_div_of_nonneg_right hu1 ha1.le) lam
      _ = a * lam / (a - 1) := hlam_eq
  · have hv_gt : a * lam < v := not_le.1 hv2
    calc lam + u / (a - 1) ≤ lam + lam / (a - 1) :=
          add_le_add_right (div_le_div_of_nonneg_right hu1 ha1.le) lam
      _ = a * lam / (a - 1) := hlam_eq
      _ ≤ v / (a - 1) := div_le_div_of_nonneg_right hv_gt.le ha1.le
  · exact absurd (huv.trans hv1') hu1
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (not_le.1 hv2').le ha1.le
  · exact absurd (huv.trans hv1'') hu1
  · exact absurd (huv.trans hv2'') hu2
  · exact div_le_div_of_nonneg_right huv ha1.le

private lemma convexOn_scadShiftedProfile {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 1 < a) :
    ConvexOn ℝ univ (scadShiftedProfile lam a) := by
  have hd : Differentiable ℝ (scadShiftedProfile lam a) :=
    fun u ↦ (hasDerivAt_scadShiftedProfile hlam ha u).differentiableAt
  have hderiv_eq : deriv (scadShiftedProfile lam a) = scadShiftedDeriv lam a :=
    funext fun u ↦ (hasDerivAt_scadShiftedProfile hlam ha u).deriv
  refine Monotone.convexOn_univ_of_deriv hd ?_
  rw [hderiv_eq]
  exact monotone_scadShiftedDeriv ha

private lemma monotoneOn_scadShiftedProfile_Ici {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 1 < a) :
    MonotoneOn (scadShiftedProfile lam a) (Ici 0) := by
  have hd : Differentiable ℝ (scadShiftedProfile lam a) :=
    fun u ↦ (hasDerivAt_scadShiftedProfile hlam ha u).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn fun u hu ↦ ?_
  rw [interior_Ici, mem_Ioi] at hu
  rw [(hasDerivAt_scadShiftedProfile hlam ha u).deriv]
  have h0 : 0 ≤ scadShiftedDeriv lam a 0 := by
    simp only [scadShiftedDeriv, ite_eq_left_iff.2 fun hnot ↦ absurd hlam hnot, zero_div, add_zero]
    exact hlam
  exact h0.trans (monotone_scadShiftedDeriv ha hu.le)

/-- **Convexity of quadratically shifted SCAD.** For `0 ≤ lam` and `1 < a`, the shifted function
`x ↦ Real.scadPenalty a lam x + (1 / (a - 1)) / 2 * x ^ 2` is convex on `ℝ`. -/
theorem convexOn_scadPenalty_add_sq {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 1 < a) :
    ConvexOn ℝ univ (fun x : ℝ ↦ Real.scadPenalty a lam x + (1 / (a - 1)) / 2 * x ^ 2) := by
  have hprof_conv := convexOn_scadShiftedProfile hlam ha
  have hprof_mono := monotoneOn_scadShiftedProfile_Ici hlam ha
  have ha1 : a - 1 ≠ 0 := (sub_pos.2 ha).ne'
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid (z : ℝ) :
      Real.scadPenalty a lam z + (1 / (a - 1)) / 2 * z ^ 2 = scadShiftedProfile lam a |z| := by
    have hdiv : (1 / (a - 1)) / 2 * z ^ 2 = z ^ 2 / (2 * (a - 1)) := by
      field_simp
    rw [hdiv]
    exact scadPenalty_add_sq_eq_profile ha z
  rw [hid, hid, hid]
  have htri : |s * x + t * y| ≤ s * |x| + t * |y| := by
    have habs := abs_add_le (s * x) (t * y)
    rwa [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at habs
  have hcomb_nn : 0 ≤ s * |x| + t * |y| := by positivity
  calc scadShiftedProfile lam a |s * x + t * y|
      ≤ scadShiftedProfile lam a (s * |x| + t * |y|) :=
        hprof_mono (abs_nonneg _) hcomb_nn htri
    _ ≤ s * scadShiftedProfile lam a |x| + t * scadShiftedProfile lam a |y| := by
        simpa only [smul_eq_mul] using
          hprof_conv.2 (mem_univ |x|) (mem_univ |y|) hs ht hst

/-- **`(-1 / (a - 1))`-strong convexity (`(1 / (a - 1))`-weak convexity) of SCAD** for `0 ≤ lam`
and `1 < a`. -/
theorem strongConvexOn_scadPenalty_of_nonneg {lam a : ℝ} (hlam : 0 ≤ lam) (ha : 1 < a) :
    StrongConvexOn univ (-(1 / (a - 1))) (Real.scadPenalty a lam) := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_scadPenalty_add_sq hlam ha).congr fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  ring

/-- **`(-1 / (a - 1))`-strong convexity (`(1 / (a - 1))`-weak convexity) of SCAD** in the parameter
regime `0 < lam`, `2 < a`. -/
theorem strongConvexOn_scadPenalty {lam a : ℝ} (hlam : 0 < lam) (ha : 2 < a) :
    StrongConvexOn univ (-(1 / (a - 1))) (Real.scadPenalty a lam) :=
  strongConvexOn_scadPenalty_of_nonneg hlam.le (by linarith)

/-- **Strict nonconvexity of SCAD.** Whenever `0 < lam` and `2 < a`, `Real.scadPenalty a lam` is
not convex on `ℝ`. -/
theorem not_convexOn_scadPenalty {lam a : ℝ} (hlam : 0 < lam) (ha : 2 < a) :
    ¬ ConvexOn ℝ univ (Real.scadPenalty a lam) := by
  intro hconv
  have ha1 : 0 < a - 1 := by linarith
  have h2a1 : (2 * (a - 1) : ℝ) ≠ 0 := by positivity
  have halam : lam < a * lam := lt_mul_of_one_lt_left hlam (by linarith)
  have halam_pos : 0 < a * lam := by positivity
  let midPt : ℝ := (1 / 2 : ℝ) * lam + (1 / 2 : ℝ) * (a * lam)
  have hmidPt_pos : 0 < midPt := by positivity
  have hmid := hconv.2 (mem_univ lam) (mem_univ (a * lam))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hleft_val : Real.scadPenalty a lam lam = lam ^ 2 := by
    rw [Real.scadPenalty_eq_mul_abs_of_le (by rw [abs_of_pos hlam]), abs_of_pos hlam, sq]
  have hright_val : Real.scadPenalty a lam (a * lam) = (a + 1) / 2 * lam ^ 2 := by
    rw [Real.scadPenalty_eq_const_of_ge (by linarith) hlam.le (by rw [abs_of_pos halam_pos])]
    ring
  have hmid_val :
      Real.scadPenalty a lam midPt = (3 * a ^ 2 + 2 * a - 5) / (8 * (a - 1)) * lam ^ 2 := by
    have hgt : lam ≤ |midPt| := by
      rw [abs_of_pos hmidPt_pos]
      dsimp only [midPt]
      linarith
    have hle : |midPt| ≤ a * lam := by
      rw [abs_of_pos hmidPt_pos]
      dsimp only [midPt]
      linarith
    rw [Real.scadPenalty_eq_mid_of_le (by linarith) hgt hle, abs_of_pos hmidPt_pos]
    dsimp only [midPt]
    field_simp
    ring
  change Real.scadPenalty a lam midPt ≤ _ at hmid
  rw [hleft_val, hright_val, hmid_val] at hmid
  have hmul := mul_le_mul_of_nonneg_right hmid (by positivity : 0 ≤ 8 * (a - 1))
  have hlhs_eq : (3 * a ^ 2 + 2 * a - 5) / (8 * (a - 1)) * lam ^ 2 * (8 * (a - 1)) =
      (3 * a ^ 2 + 2 * a - 5) * lam ^ 2 := by
    field_simp
  have hrhs_eq : (1 / 2 * lam ^ 2 + 1 / 2 * ((a + 1) / 2 * lam ^ 2)) * (8 * (a - 1)) =
      (2 * a ^ 2 + 4 * a - 6) * lam ^ 2 := by
    ring
  rw [hlhs_eq, hrhs_eq] at hmul
  have hdiff : (a - 1) ^ 2 * lam ^ 2 ≤ 0 := by
    nlinarith [sq_pos_of_pos hlam]
  have hpos : 0 < (a - 1) ^ 2 * lam ^ 2 := mul_pos (sq_pos_of_pos ha1) (sq_pos_of_pos hlam)
  linarith

end ScadPenalty

/-! ### 2. Separable Euclidean MCP Regularizer on `EuclideanSpace ℝ (Fin d)` -/

section EuclideanMcpReg

/-- Separable extended-real MCP regularizer on `EuclideanSpace ℝ (Fin d)`:
`euclideanMcpReg d lam γ x = ((∑ i : Fin d, mcpPenalty lam γ (x i) : ℝ) : EReal)`. -/
def euclideanMcpReg (d : ℕ) (lam γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ((∑ i : Fin d, mcpPenalty lam γ (x i) : ℝ) : EReal)

/-- Defining formula for `euclideanMcpReg`. -/
theorem euclideanMcpReg_def (d : ℕ) (lam γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMcpReg d lam γ x = ((∑ i : Fin d, mcpPenalty lam γ (x i) : ℝ) : EReal) :=
  rfl

@[simp, grind =]
theorem euclideanMcpReg_apply (d : ℕ) (lam γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMcpReg d lam γ x = ((∑ i : Fin d, mcpPenalty lam γ (x i) : ℝ) : EReal) :=
  rfl

theorem euclideanMcpReg_ne_bot (d : ℕ) (lam γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMcpReg d lam γ x ≠ ⊥ :=
  EReal.coe_ne_bot _

theorem euclideanMcpReg_ne_top (d : ℕ) (lam γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMcpReg d lam γ x ≠ ⊤ :=
  EReal.coe_ne_top _

/-- `euclideanMcpReg d lam γ` is a proper extended-real functional for all `d`, `lam`, `γ`. -/
theorem isProper_euclideanMcpReg (d : ℕ) (lam γ : ℝ) :
    TauCeti.IsProper (euclideanMcpReg d lam γ) :=
  TauCeti.isProper_coe _

/-- For `0 ≤ lam` and `0 < γ`, `euclideanMcpReg d lam γ` is globally lower semicontinuous on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lowerSemicontinuous_euclideanMcpReg (d : ℕ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    LowerSemicontinuous (euclideanMcpReg d lam γ) := by
  have hcont_real : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, mcpPenalty lam γ (x i)) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact (continuous_mcpPenalty hlam hγ).comp (EuclideanSpace.proj i).continuous
  exact (EReal.continuous_coe_iff.2 hcont_real).lowerSemicontinuous

private lemma convexOn_finsetSum {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `0 ≤ lam` and `0 < γ`, the real-valued coordinatewise sum
`x ↦ ∑ i : Fin d, mcpPenalty lam γ (x i)` is `(-(1 / γ))`-strongly convex on
`EuclideanSpace ℝ (Fin d)`. -/
theorem strongConvexOn_sum_mcpPenalty (d : ℕ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    StrongConvexOn univ (-(1 / γ))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, mcpPenalty lam γ (x i)) := by
  rw [strongConvexOn_iff_convex]
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦
        mcpPenalty lam γ (x i) + (1 / γ) / 2 * (x i) ^ 2) := by
    intro i _
    exact (convexOn_mcpPenalty_add_sq hlam hγ).comp_linearMap (EuclideanSpace.projₗ i)
  refine (convexOn_finsetSum Finset.univ hcoord).congr fun x _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `0 ≤ lam` and `0 < γ`, `euclideanMcpReg d lam γ` is `(-(1 / γ))`-geodesically convex on
`EuclideanSpace ℝ (Fin d)`. -/
theorem geodesicallyConvex_euclideanMcpReg (d : ℕ) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    TauCeti.GeodesicallyConvex (-(1 / γ)) (euclideanMcpReg d lam γ) :=
  (strongConvexOn_sum_mcpPenalty d hlam hγ).geodesicallyConvex

end EuclideanMcpReg

/-! ### 3. Section 6 Concrete $d = 10000$ Composite Strongly Convex Benchmark -/

section Benchmark10000

/-- Diagonal weight `A = diag(1, 2, ..., 5000)` repeated across the two `5000`-dimensional blocks
of `Fin 10000`: `i.val + 1` on `{0, ..., 4999}` and `(i.val - 5000) + 1` on `{5000, ..., 9999}`. -/
def ushiyamaDiagWeight (i : Fin 10000) : ℝ :=
  if i.val < 5000 then (i.val : ℝ) + 1 else ((i.val - 5000 : ℕ) : ℝ) + 1

/-- Defining formula for `ushiyamaDiagWeight`. -/
theorem ushiyamaDiagWeight_def (i : Fin 10000) :
    ushiyamaDiagWeight i =
      if i.val < 5000 then (i.val : ℝ) + 1 else ((i.val - 5000 : ℕ) : ℝ) + 1 :=
  rfl

/-- Every coordinate weight `ushiyamaDiagWeight i` satisfies `1 ≤ ushiyamaDiagWeight i`. -/
theorem one_le_ushiyamaDiagWeight (i : Fin 10000) : 1 ≤ ushiyamaDiagWeight i := by
  rw [ushiyamaDiagWeight_def]
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · linarith [Nat.cast_nonneg (α := ℝ) (i.val - 5000)]

/-- Every coordinate weight `ushiyamaDiagWeight i` satisfies `ushiyamaDiagWeight i ≤ 5000`. -/
theorem ushiyamaDiagWeight_le_5000 (i : Fin 10000) : ushiyamaDiagWeight i ≤ 5000 := by
  rw [ushiyamaDiagWeight_def]
  split_ifs with hi
  · have hle : i.val ≤ 4999 := by omega
    have hcast : (i.val : ℝ) ≤ (4999 : ℝ) := by exact_mod_cast hle
    linarith
  · have hle : i.val - 5000 ≤ 4999 := by omega
    have hcast : ((i.val - 5000 : ℕ) : ℝ) ≤ (4999 : ℝ) := by exact_mod_cast hle
    linarith

@[simp, grind =]
theorem ushiyamaDiagWeight_zero : ushiyamaDiagWeight 0 = 1 := by
  rw [ushiyamaDiagWeight_def]
  simp

@[simp, grind =]
theorem ushiyamaDiagWeight_4999 : ushiyamaDiagWeight ⟨4999, by omega⟩ = 5000 := by
  rw [ushiyamaDiagWeight_def]
  norm_num

/-- Coordinate target centers of the synthetic `d = 10000` benchmark: `10` on the first `5000`
coordinates and `10⁻⁴ = 1 / 10000` on the last `5000` coordinates. -/
def ushiyamaTargetShift (i : Fin 10000) : ℝ :=
  if i.val < 5000 then 10 else (1 / 10000 : ℝ)

/-- Defining formula for `ushiyamaTargetShift`. -/
theorem ushiyamaTargetShift_def (i : Fin 10000) :
    ushiyamaTargetShift i = if i.val < 5000 then 10 else (1 / 10000 : ℝ) :=
  rfl

/-- Smooth diagonal quadratic loss `g : EuclideanSpace ℝ (Fin 10000) → ℝ` of the synthetic
benchmark:
`g(x) = ∑ i : Fin 10000, (1 / 2) * ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) ^ 2`. -/
def ushiyamaBenchmarkG (x : EuclideanSpace ℝ (Fin 10000)) : ℝ :=
  ∑ i : Fin 10000, (1 / 2 : ℝ) * ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) ^ 2

/-- Defining formula for `ushiyamaBenchmarkG`. -/
theorem ushiyamaBenchmarkG_def (x : EuclideanSpace ℝ (Fin 10000)) :
    ushiyamaBenchmarkG x =
      ∑ i : Fin 10000, (1 / 2 : ℝ) * ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) ^ 2 :=
  rfl

/-- **Exact two-block decomposition of `ushiyamaBenchmarkG`.** Splitting `Fin 10000` into its
first `5000` coordinates and last `5000` coordinates identifies `ushiyamaBenchmarkG x` with
`(1 / 2) * ∑ j : Fin 5000, (j + 1) * (x_first j - 10) ^ 2 +
 (1 / 2) * ∑ j : Fin 5000, (j + 1) * (x_second j - 10⁻¹ ^ 4) ^ 2`. -/
theorem ushiyamaBenchmarkG_eq_block_sum (x : EuclideanSpace ℝ (Fin 10000)) :
    ushiyamaBenchmarkG x =
      (1 / 2 : ℝ) * (∑ j : Fin 5000, ((j.val : ℝ) + 1) *
        (x ⟨j.val, by omega⟩ - 10) ^ 2) +
      (1 / 2 : ℝ) * (∑ j : Fin 5000, ((j.val : ℝ) + 1) *
        (x ⟨5000 + j.val, by omega⟩ - (10 : ℝ)⁻¹ ^ 4) ^ 2) := by
  let f : Fin 10000 → ℝ := fun i ↦
    (1 / 2 : ℝ) * ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) ^ 2
  have hcast : ushiyamaBenchmarkG x = ∑ i : Fin (5000 + 5000), f i := rfl
  rw [hcast, Fin.sum_univ_add, Finset.mul_sum, Finset.mul_sum]
  have hfirst : ∀ j ∈ (Finset.univ : Finset (Fin 5000)),
      f (Fin.castAdd 5000 j) =
        (1 / 2 : ℝ) * (((j.val : ℝ) + 1) * (x ⟨j.val, by omega⟩ - 10) ^ 2) := by
    intro j _
    have hj_lt : j.val < 5000 := j.isLt
    have hidx : Fin.castAdd 5000 j = ⟨j.val, by omega⟩ := Fin.ext rfl
    dsimp only [f]
    rw [hidx, ushiyamaDiagWeight_def, ushiyamaTargetShift_def,
      ite_eq_left_iff.2 (fun hnot ↦ absurd hj_lt hnot),
      ite_eq_left_iff.2 (fun hnot ↦ absurd hj_lt hnot), mul_assoc]
  have hsecond : ∀ j ∈ (Finset.univ : Finset (Fin 5000)),
      f (Fin.natAdd 5000 j) = (1 / 2 : ℝ) * (((j.val : ℝ) + 1) *
        (x ⟨5000 + j.val, by omega⟩ - (10 : ℝ)⁻¹ ^ 4) ^ 2) := by
    intro j _
    have hj_not : ¬ (5000 + j.val < 5000) := by omega
    have hidx : Fin.natAdd 5000 j = ⟨5000 + j.val, by omega⟩ := Fin.ext rfl
    have hsub : 5000 + j.val - 5000 = j.val := by omega
    have hpow : (1 / 10000 : ℝ) = (10 : ℝ)⁻¹ ^ 4 := by norm_num
    dsimp only [f]
    rw [hidx, ushiyamaDiagWeight_def, ushiyamaTargetShift_def,
      ite_eq_right_iff.2 (fun h ↦ absurd h hj_not),
      ite_eq_right_iff.2 (fun h ↦ absurd h hj_not)]
    simp only [hsub, hpow, mul_assoc]
  rw [Finset.sum_congr rfl hfirst, Finset.sum_congr rfl hsecond]

private lemma hasGradientAt_weightedQuad {d : ℕ} (w c : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (1 / 2 : ℝ) * w i * (y i - c i) ^ 2)
      (WithLp.toLp 2 fun i : Fin d ↦ w i * (x i - c i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * w i * (y i - c i) ^ 2)
        ((w i * (x i - c i)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
    intro i _
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i - c i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const (c i)
    have hpow := (hsub.pow 2).const_mul ((1 / 2 : ℝ) * w i)
    refine hpow.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Explicit `HasGradientAt` characterization of `ushiyamaBenchmarkG` at every
`x : EuclideanSpace ℝ (Fin 10000)`. -/
theorem hasGradientAt_ushiyamaBenchmarkG (x : EuclideanSpace ℝ (Fin 10000)) :
    HasGradientAt ushiyamaBenchmarkG
      (WithLp.toLp 2 fun i : Fin 10000 ↦ ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i))
      x :=
  hasGradientAt_weightedQuad ushiyamaDiagWeight ushiyamaTargetShift x

/-- `ushiyamaBenchmarkG` is globally Fréchet differentiable on `EuclideanSpace ℝ (Fin 10000)`. -/
theorem differentiable_ushiyamaBenchmarkG : Differentiable ℝ ushiyamaBenchmarkG :=
  fun x ↦ (hasGradientAt_ushiyamaBenchmarkG x).differentiableAt

/-- Coordinate formula for the Hilbert gradient of `ushiyamaBenchmarkG`:
`(∇ ushiyamaBenchmarkG x) i = ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i)`. -/
@[simp, grind =]
theorem gradient_ushiyamaBenchmarkG_apply (x : EuclideanSpace ℝ (Fin 10000)) (i : Fin 10000) :
    (∇ ushiyamaBenchmarkG x) i = ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) := by
  have hg := (hasGradientAt_ushiyamaBenchmarkG x).gradient
  exact congrArg (fun z : EuclideanSpace ℝ (Fin 10000) ↦ z i) hg

/-- **`L_g = 5000`-Lipschitz continuity of `∇ ushiyamaBenchmarkG`.** -/
theorem lipschitz_gradient_ushiyamaBenchmarkG (x y : EuclideanSpace ℝ (Fin 10000)) :
    ‖∇ ushiyamaBenchmarkG x - ∇ ushiyamaBenchmarkG y‖ ≤ 5000 * ‖x - y‖ := by
  have hrhs_nn : 0 ≤ (5000 : ℝ) * ‖x - y‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, gradient_ushiyamaBenchmarkG_apply]
  have hdiff : ushiyamaDiagWeight i * (x i - ushiyamaTargetShift i) -
      ushiyamaDiagWeight i * (y i - ushiyamaTargetShift i) =
      ushiyamaDiagWeight i * (x i - y i) := by ring
  rw [hdiff, mul_pow]
  have hw0 : 0 ≤ ushiyamaDiagWeight i :=
    zero_le_one.trans (one_le_ushiyamaDiagWeight i)
  have hw_sq : ushiyamaDiagWeight i ^ 2 ≤ (5000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hw0 (ushiyamaDiagWeight_le_5000 i) 2
  exact mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)

/-- Bundled `TauCeti.HasLipschitzGrad 5000` certificate for `ushiyamaBenchmarkG`. -/
theorem hasLipschitzGrad_ushiyamaBenchmarkG :
    TauCeti.HasLipschitzGrad 5000 ushiyamaBenchmarkG (∇ ushiyamaBenchmarkG) :=
  ⟨by norm_num, fun x ↦ (hasGradientAt_ushiyamaBenchmarkG x).gradient ▸
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_ushiyamaBenchmarkG x),
    lipschitz_gradient_ushiyamaBenchmarkG⟩

/-- **`μ_g = 1`-strong convexity of `ushiyamaBenchmarkG` on `EuclideanSpace ℝ (Fin 10000)`.** -/
theorem strongConvexOn_ushiyamaBenchmarkG :
    StrongConvexOn univ 1 ushiyamaBenchmarkG := by
  rw [strongConvexOn_iff_convex]
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin 10000)),
      ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 10000) ↦
        (1 / 2 : ℝ) * (ushiyamaDiagWeight i - 1) * (x i) ^ 2 -
          ushiyamaDiagWeight i * ushiyamaTargetShift i * x i +
          (1 / 2 : ℝ) * ushiyamaDiagWeight i * ushiyamaTargetShift i ^ 2) := by
    intro i _
    have hw1 : 0 ≤ (1 / 2 : ℝ) * (ushiyamaDiagWeight i - 1) := by
      linarith [one_le_ushiyamaDiagWeight i]
    have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
    have hquad : ConvexOn ℝ univ (fun t : ℝ ↦ (1 / 2 : ℝ) * (ushiyamaDiagWeight i - 1) * t ^ 2) :=
      hsq.smul hw1
    have hlin : ConvexOn ℝ univ
        (fun t : ℝ ↦ -(ushiyamaDiagWeight i * ushiyamaTargetShift i) * t +
          (1 / 2 : ℝ) * ushiyamaDiagWeight i * ushiyamaTargetShift i ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hc : (1 / 2 : ℝ) * ushiyamaDiagWeight i * ushiyamaTargetShift i ^ 2 =
          (a + b) * ((1 / 2 : ℝ) * ushiyamaDiagWeight i * ushiyamaTargetShift i ^ 2) := by
        rw [hab, one_mul]
      linarith
    have h1d : ConvexOn ℝ univ (fun t : ℝ ↦
        (1 / 2 : ℝ) * (ushiyamaDiagWeight i - 1) * t ^ 2 -
          ushiyamaDiagWeight i * ushiyamaTargetShift i * t +
          (1 / 2 : ℝ) * ushiyamaDiagWeight i * ushiyamaTargetShift i ^ 2) := by
      refine (hquad.add hlin).congr fun t _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    exact h1d.comp_linearMap (EuclideanSpace.projₗ i)
  refine (convexOn_finsetSum Finset.univ hcoord).congr fun x _ ↦ ?_
  rw [ushiyamaBenchmarkG_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Separable MCP regularizer `h : EuclideanSpace ℝ (Fin 10000) → EReal` of the synthetic
benchmark with parameters `λ = 2` and `γ = 3`. -/
def ushiyamaBenchmarkH : EuclideanSpace ℝ (Fin 10000) → EReal :=
  euclideanMcpReg 10000 2 3

/-- Defining formula for `ushiyamaBenchmarkH`. -/
theorem ushiyamaBenchmarkH_def :
    ushiyamaBenchmarkH = euclideanMcpReg 10000 2 3 :=
  rfl

/-- `ushiyamaBenchmarkH` is proper (`TauCeti.IsProper`). -/
theorem isProper_ushiyamaBenchmarkH : TauCeti.IsProper ushiyamaBenchmarkH :=
  isProper_euclideanMcpReg 10000 2 3

/-- `ushiyamaBenchmarkH` is globally lower semicontinuous. -/
theorem lowerSemicontinuous_ushiyamaBenchmarkH : LowerSemicontinuous ushiyamaBenchmarkH :=
  lowerSemicontinuous_euclideanMcpReg 10000 (by norm_num) (by norm_num)

/-- **`μ_h = -1 / 3`-geodesic convexity of `ushiyamaBenchmarkH`.** -/
theorem geodesicallyConvex_ushiyamaBenchmarkH :
    TauCeti.GeodesicallyConvex (-(1 / 3 : ℝ)) ushiyamaBenchmarkH :=
  geodesicallyConvex_euclideanMcpReg 10000 (by norm_num) (by norm_num)

/-- The overall strong-convexity modulus `μ = μ_g + μ_h = 1 + (-1 / 3) = 2 / 3` of the synthetic
benchmark is strictly positive. -/
theorem ushiyamaBenchmark_overall_strong_convexity_pos :
    (1 : ℝ) + (-(1 / 3 : ℝ)) = 2 / 3 ∧ (0 : ℝ) < 1 + (-(1 / 3 : ℝ)) := by
  norm_num

/-- Exact global minimizer `x⋆ = (10, ..., 10, 0, ..., 0)` of the synthetic composite benchmark
on `EuclideanSpace ℝ (Fin 10000)`. -/
def ushiyamaBenchmarkMinimizer : EuclideanSpace ℝ (Fin 10000) :=
  WithLp.toLp 2 fun i : Fin 10000 ↦ if i.val < 5000 then (10 : ℝ) else 0

/-- Defining formula for `ushiyamaBenchmarkMinimizer`. -/
theorem ushiyamaBenchmarkMinimizer_def :
    ushiyamaBenchmarkMinimizer =
      WithLp.toLp 2 fun i : Fin 10000 ↦ if i.val < 5000 then (10 : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem ushiyamaBenchmarkMinimizer_apply (i : Fin 10000) :
    ushiyamaBenchmarkMinimizer i = if i.val < 5000 then (10 : ℝ) else 0 :=
  rfl

private def ushiyamaCoordObj (i : Fin 10000) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ushiyamaDiagWeight i * (u - ushiyamaTargetShift i) ^ 2 + mcpPenalty 2 3 u

private lemma compositeObj_ushiyama_eq_sum (x : EuclideanSpace ℝ (Fin 10000)) :
    TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH x =
      ((∑ i : Fin 10000, ushiyamaCoordObj i (x i) : ℝ) : EReal) := by
  rw [TauCeti.erealCompositeObj_def, ushiyamaBenchmarkG_def, ushiyamaBenchmarkH_def,
    euclideanMcpReg_apply, ← EReal.coe_add, ← Finset.sum_add_distrib]
  rfl

private lemma ushiyamaCoordObj_first_block_ge {i : Fin 10000} (hi : i.val < 5000) (u : ℝ) :
    ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) ≤ ushiyamaCoordObj i u ∧
      (ushiyamaCoordObj i u ≤ ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) →
        u = ushiyamaBenchmarkMinimizer i) := by
  have hmin_i : ushiyamaBenchmarkMinimizer i = 10 := by simp [hi]
  have hshift_i : ushiyamaTargetShift i = 10 := by
    rw [ushiyamaTargetShift_def, ite_eq_left_iff.2 fun hnot ↦ absurd hi hnot]
  have hw1 : 1 ≤ ushiyamaDiagWeight i := one_le_ushiyamaDiagWeight i
  have hval_min : ushiyamaCoordObj i 10 = 6 := by
    dsimp only [ushiyamaCoordObj]
    rw [hshift_i, mcpPenalty_of_gt_abs (by norm_num)]
    norm_num
  rw [hmin_i, hval_min]
  dsimp only [ushiyamaCoordObj]
  rw [hshift_i]
  by_cases hu : |u| ≤ 6
  · have hu_upper : u ≤ 6 := (le_abs_self u).trans hu
    have hsq : 16 ≤ (u - 10) ^ 2 := by nlinarith
    have hmcp_nn : 0 ≤ mcpPenalty 2 3 u := mcpPenalty_nonneg (by norm_num) (by norm_num) u
    have hstrict : 6 < (1 / 2 : ℝ) * ushiyamaDiagWeight i * (u - 10) ^ 2 + mcpPenalty 2 3 u := by
      nlinarith
    exact ⟨hstrict.le, fun hle ↦ absurd hle hstrict.not_ge⟩
  · have hu_gt : (3 : ℝ) * 2 < |u| := by linarith [not_le.1 hu]
    rw [mcpPenalty_of_gt_abs hu_gt]
    have h6 : (1 / 2 : ℝ) * 3 * (2 : ℝ) ^ 2 = 6 := by norm_num
    rw [h6]
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ushiyamaDiagWeight i * (u - 10) ^ 2 := by positivity
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hquad_le : (1 / 2 : ℝ) * ushiyamaDiagWeight i * (u - 10) ^ 2 ≤ 0 := by linarith
    have hsq0 : (u - 10) ^ 2 ≤ 0 := by nlinarith
    have hsq_eq : (u - 10) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    linarith [sq_eq_zero_iff.1 hsq_eq]

private lemma ushiyamaCoordObj_second_block_ge {i : Fin 10000} (hi : ¬ i.val < 5000) (u : ℝ) :
    ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) ≤ ushiyamaCoordObj i u ∧
      (ushiyamaCoordObj i u ≤ ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) →
        u = ushiyamaBenchmarkMinimizer i) := by
  have hmin_i : ushiyamaBenchmarkMinimizer i = 0 := by simp [hi]
  have hshift_i : ushiyamaTargetShift i = (1 / 10000 : ℝ) := by
    rw [ushiyamaTargetShift_def, ite_eq_right_iff.2 fun hlt ↦ absurd hlt hi]
  have hw1 : 1 ≤ ushiyamaDiagWeight i := one_le_ushiyamaDiagWeight i
  have hw5000 : ushiyamaDiagWeight i ≤ 5000 := ushiyamaDiagWeight_le_5000 i
  have hval_min : ushiyamaCoordObj i 0 =
      (1 / 2 : ℝ) * ushiyamaDiagWeight i * (1 / 10000 : ℝ) ^ 2 := by
    dsimp only [ushiyamaCoordObj]
    rw [hshift_i, mcpPenalty_zero (by norm_num)]
    ring
  rw [hmin_i, hval_min]
  dsimp only [ushiyamaCoordObj]
  rw [hshift_i]
  have hexp : (1 / 2 : ℝ) * ushiyamaDiagWeight i * (u - 1 / 10000) ^ 2 =
      (1 / 2 : ℝ) * ushiyamaDiagWeight i * (1 / 10000 : ℝ) ^ 2 +
        (1 / 2 : ℝ) * ushiyamaDiagWeight i * u ^ 2 -
        (ushiyamaDiagWeight i / 10000) * u := by ring
  rw [hexp]
  have hlin_bound : -(1 / 2 : ℝ) * |u| ≤ -(ushiyamaDiagWeight i / 10000) * u := by
    have h1 : (ushiyamaDiagWeight i / 10000) * u ≤ (ushiyamaDiagWeight i / 10000) * |u| :=
      mul_le_mul_of_nonneg_left (le_abs_self u) (by positivity)
    have h2 : (ushiyamaDiagWeight i / 10000) * |u| ≤ (1 / 2 : ℝ) * |u| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
    linarith
  by_cases hu : |u| ≤ 6
  · have hu32 : |u| ≤ 3 * 2 := by linarith
    rw [mcpPenalty_of_abs_le hu32]
    have hsq_abs : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hquad_low : (1 / 3 : ℝ) * |u| ^ 2 + (3 / 2 : ℝ) * |u| ≤
        (1 / 2 : ℝ) * ushiyamaDiagWeight i * u ^ 2 -
          (ushiyamaDiagWeight i / 10000) * u + (2 * |u| - u ^ 2 / (2 * 3)) := by
      rw [hsq_abs]
      nlinarith [sq_nonneg |u|]
    have hnn : 0 ≤ (1 / 3 : ℝ) * |u| ^ 2 + (3 / 2 : ℝ) * |u| := by positivity
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have habs_le : (1 / 3 : ℝ) * |u| ^ 2 + (3 / 2 : ℝ) * |u| ≤ 0 := by linarith
    have habs0 : |u| ≤ 0 := by nlinarith [sq_nonneg |u|, abs_nonneg u]
    exact abs_eq_zero.1 (le_antisymm habs0 (abs_nonneg u))
  · have hu_gt : (3 : ℝ) * 2 < |u| := by linarith [not_le.1 hu]
    rw [mcpPenalty_of_gt_abs hu_gt]
    have hsq_abs : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hstrict : 0 < (1 / 2 : ℝ) * ushiyamaDiagWeight i * u ^ 2 -
        (ushiyamaDiagWeight i / 10000) * u + (1 / 2 : ℝ) * 3 * (2 : ℝ) ^ 2 := by
      rw [hsq_abs]
      nlinarith [abs_nonneg u, sq_nonneg (|u| - 1 / 2)]
    exact ⟨by linarith, fun hle ↦ absurd hle (by linarith)⟩

private lemma ushiyamaCoordObj_ge (i : Fin 10000) (u : ℝ) :
    ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) ≤ ushiyamaCoordObj i u ∧
      (ushiyamaCoordObj i u ≤ ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) →
        u = ushiyamaBenchmarkMinimizer i) := by
  by_cases hi : i.val < 5000
  · exact ushiyamaCoordObj_first_block_ge hi u
  · exact ushiyamaCoordObj_second_block_ge hi u

/-- **Global optimality of `ushiyamaBenchmarkMinimizer`** for the synthetic composite objective
`TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH`. -/
theorem isMinOn_ushiyamaBenchmarkMinimizer :
    IsMinOn (TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH) univ
      ushiyamaBenchmarkMinimizer := by
  rw [isMinOn_univ_iff]
  intro x
  rw [compositeObj_ushiyama_eq_sum, compositeObj_ushiyama_eq_sum, EReal.coe_le_coe_iff]
  exact Finset.sum_le_sum fun i _ ↦ (ushiyamaCoordObj_ge i (x i)).1

/-- **Uniqueness of the global minimizer** for the synthetic composite benchmark: any vector
`x : EuclideanSpace ℝ (Fin 10000)` whose composite objective value does not exceed that of
`ushiyamaBenchmarkMinimizer` equals `ushiyamaBenchmarkMinimizer`. -/
theorem eq_ushiyamaBenchmarkMinimizer_of_le (x : EuclideanSpace ℝ (Fin 10000))
    (hle : TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH x ≤
      TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH
        ushiyamaBenchmarkMinimizer) :
    x = ushiyamaBenchmarkMinimizer := by
  rw [compositeObj_ushiyama_eq_sum, compositeObj_ushiyama_eq_sum, EReal.coe_le_coe_iff] at hle
  have hterm_ge : ∀ i ∈ (Finset.univ : Finset (Fin 10000)),
      ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) ≤ ushiyamaCoordObj i (x i) :=
    fun i _ ↦ (ushiyamaCoordObj_ge i (x i)).1
  have hsum_eq : ∑ i : Fin 10000, ushiyamaCoordObj i (ushiyamaBenchmarkMinimizer i) =
      ∑ i : Fin 10000, ushiyamaCoordObj i (x i) :=
    le_antisymm (Finset.sum_le_sum hterm_ge) hle
  have hcoord_eq := (Finset.sum_eq_sum_iff_of_le hterm_ge).1 hsum_eq
  ext i
  exact (ushiyamaCoordObj_ge i (x i)).2 (hcoord_eq i (Finset.mem_univ i)).symm.le

/-- Exact characterization of global minimizers of the synthetic composite benchmark: `x`
minimizes `TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH` on `Set.univ` if and
only if `x = ushiyamaBenchmarkMinimizer`. -/
theorem isMinOn_ushiyamaBenchmark_iff (x : EuclideanSpace ℝ (Fin 10000)) :
    IsMinOn (TauCeti.erealCompositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH) univ x ↔
      x = ushiyamaBenchmarkMinimizer :=
  ⟨fun hmin ↦ eq_ushiyamaBenchmarkMinimizer_of_le x (hmin (mem_univ ushiyamaBenchmarkMinimizer)),
    fun hEq ↦ hEq ▸ isMinOn_ushiyamaBenchmarkMinimizer⟩

end Benchmark10000

end Papers.arxiv_2509_09295

end
