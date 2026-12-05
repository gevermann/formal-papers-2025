module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Dandan Wang, Zixuan Liu, and
Jie Lu, "Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence", arXiv:2511.02283 (v1), https://arxiv.org/abs/2511.02283. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_02283.Defs

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Regularized Distributed Binary Classification

Distributed binary classification with nonconvex Geman–McClure / Antoniadis coordinate
regularizers from Section VI of Zichong Ou, Dandan Wang, Zixuan
Liu, and Jie Lu, *Distributed Nonconvex Optimization with Double Privacy Protection and Exact
Convergence* (`arXiv:2511.02283v1`), formalized under standard Lean axioms:

$$f_i(x) = \frac{1}{m} \sum_{s=1}^m \log\bigl(1 + \exp(-y_{is} \langle x, z_{is} \rangle)\bigr)
  + \sum_{t=1}^d \frac{\lambda \omega ([x]_t)^2}{1 + \omega ([x]_t)^2}.$$

We establish exact Fréchet gradients, local $M_i$-smoothness (`IsSmoothLocalObjectives`), global
lower boundedness (`IsLowerBoundedGlobal`), genuine nonconvexity on $\mathbb{R}^d$ for every
dataset whenever $d > 0$, $\lambda > 0$, and $\omega > 0$, and node-specific $\delta$-adjacency
(`IsNodeDeltaAdjacent`) under single-sample replacement.

## Main declarations

- **Single-sample logistic loss**: `logisticSampleLoss`, `logisticSampleLoss_pos`,
  `logisticSampleLoss_nonneg`, `hasGradientAt_logisticSampleLoss`, `gradient_logisticSampleLoss`,
  `norm_gradient_logisticSampleLoss_le`, `hasLipschitzGrad_logisticSampleLoss`.
- **Nonconvex coordinate regularizer**: `nonconvexCoordReg`, `nonconvexCoordReg_nonneg`,
  `nonconvexCoordReg_le`, `hasDerivAt_nonconvexCoordReg`, `abs_deriv_nonconvexCoordReg_sub_le`,
  `not_convexOn_nonconvexCoordReg`, `hasGradientAt_sum_nonconvexCoordReg`,
  `gradient_sum_nonconvexCoordReg`, `hasLipschitzGrad_sum_nonconvexCoordReg`.
- **Distributed binary classification family**: `binaryClassObjective`, `binaryClassSmoothness`,
  `binaryClassObjective_nonneg`, `hasGradientAt_binaryClassObjective`,
  `gradient_binaryClassObjective`, `isSmoothLocalObjectives_binaryClassObjective`,
  `isLowerBoundedGlobal_binaryClassObjective`, `not_convexOn_binaryClassObjective`,
  `isNodeDeltaAdjacent_binaryClassObjective_replace_sample`,
  `isDeltaAdjacent_binaryClassObjective_replace_sample`,
  `isNodeDeltaAdjacent_binaryClassObjective_replace_sample_unit_label`.

## Source correspondence

From `single-column_SupplementaryMaterial.tex`
(`arXiv:2511.02283v1`), proved under standard Lean axioms:
- Section VI, Assumptions 1–2, and Definition 1:
  `logisticSampleLoss`, `nonconvexCoordReg`, `binaryClassObjective`, `binaryClassSmoothness`,
  `isSmoothLocalObjectives_binaryClassObjective`, `isLowerBoundedGlobal_binaryClassObjective`,
  `not_convexOn_binaryClassObjective`, `isNodeDeltaAdjacent_binaryClassObjective_replace_sample`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_02283

open InnerProductSpace Set
open scoped RealInnerProductSpace

/-! ### 1. Single-Sample Logistic Loss -/

section LogisticLoss

variable {d : ℕ}

/-- Single-sample logistic loss $x \mapsto \log(1 + \exp(-y_s \langle x, z_s \rangle))$ on
$\mathbb{R}^d$. -/
def logisticSampleLoss (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp (-y_s * ⟪x, z_s⟫))

theorem logisticSampleLoss_def (y_s : ℝ) (z_s : EuclideanSpace ℝ (Fin d)) :
    logisticSampleLoss y_s z_s = fun x ↦ Real.log (1 + Real.exp (-y_s * ⟪x, z_s⟫)) := by rfl

@[simp, grind =] theorem logisticSampleLoss_apply (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) :
    logisticSampleLoss y_s z_s x = Real.log (1 + Real.exp (-y_s * ⟪x, z_s⟫)) := by rfl

/-- Strict positivity of the single-sample logistic loss everywhere on $\mathbb{R}^d$. -/
theorem logisticSampleLoss_pos (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) :
    0 < logisticSampleLoss y_s z_s x :=
  Real.log_pos (by linarith [Real.exp_pos (-y_s * ⟪x, z_s⟫)])

/-- Nonnegativity of the single-sample logistic loss everywhere on $\mathbb{R}^d$. -/
theorem logisticSampleLoss_nonneg (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ logisticSampleLoss y_s z_s x :=
  (logisticSampleLoss_pos y_s z_s x).le

private lemma hasDerivAt_neg_inv_one_add_exp (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -1 / (1 + Real.exp t))
      (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have hden : 1 + Real.exp u ≠ 0 := by positivity
  have hd : HasDerivAt (fun t : ℝ ↦ -1 / (1 + Real.exp t))
      ((0 * (1 + Real.exp u) - (-1) * (0 + Real.exp u)) / (1 + Real.exp u) ^ 2) u :=
    (hasDerivAt_const u (-1 : ℝ)).div
      ((hasDerivAt_const u (1 : ℝ)).add (Real.hasDerivAt_exp u)) hden
  exact hd.congr_deriv (by ring)

private lemma abs_neg_inv_one_add_exp_sub_le (u v : ℝ) :
    |(-1 / (1 + Real.exp u)) - (-1 / (1 + Real.exp v))| ≤ (1 / 4 : ℝ) * |u - v| := by
  have hbound : ∀ t ∈ (univ : Set ℝ),
      ‖Real.exp t / (1 + Real.exp t) ^ 2‖ ≤ (1 / 4 : ℝ) := by
    intro t _
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp t - 1)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_neg_inv_one_add_exp t).hasDerivWithinAt)
    hbound convex_univ (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Exact `HasGradientAt` witness for `logisticSampleLoss y_s z_s` at $x \in \mathbb{R}^d$. -/
theorem hasGradientAt_logisticSampleLoss (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logisticSampleLoss y_s z_s)
      ((-y_s / (1 + Real.exp (y_s * ⟪x, z_s⟫))) • z_s) x := by
  have hinner : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ -y_s * ⟪w, z_s⟫)
      ((-y_s) • z_s) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((innerSL ℝ z_s).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ real_inner_comm z_s w)).const_mul
      (-y_s)).congr_fderiv ?_
    ext v
    simp only [toDual_apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_left]
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp (-y_s * ⟪x, z_s⟫) / (1 + Real.exp (-y_s * ⟪x, z_s⟫))) (-y_s * ⟪x, z_s⟫) := by
    have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (0 + Real.exp (-y_s * ⟪x, z_s⟫))
        (-y_s * ⟪x, z_s⟫) :=
      (hasDerivAt_const (-y_s * ⟪x, z_s⟫) (1 : ℝ)).add (Real.hasDerivAt_exp (-y_s * ⟪x, z_s⟫))
    exact (hexp.congr_deriv (zero_add _)).log
      (by linarith [Real.exp_pos (-y_s * ⟪x, z_s⟫)] : (0 : ℝ) < _).ne'
  have hcomp : HasGradientAt (logisticSampleLoss y_s z_s)
      ((Real.exp (-y_s * ⟪x, z_s⟫) / (1 + Real.exp (-y_s * ⟪x, z_s⟫))) • ((-y_s) • z_s)) x :=
    HasDerivAt.comp_hasGradientAt (g := fun w : EuclideanSpace ℝ (Fin d) ↦ -y_s * ⟪w, z_s⟫)
      hlog hinner
  have hgrad :
      ((Real.exp (-y_s * ⟪x, z_s⟫) / (1 + Real.exp (-y_s * ⟪x, z_s⟫))) • ((-y_s) • z_s)) =
        (-y_s / (1 + Real.exp (y_s * ⟪x, z_s⟫))) • z_s := by
    rw [smul_smul]
    congr 1
    have hp : 0 < Real.exp (y_s * ⟪x, z_s⟫) := Real.exp_pos _
    have h1 : 0 < 1 + (Real.exp (y_s * ⟪x, z_s⟫))⁻¹ := add_pos zero_lt_one (inv_pos.mpr hp)
    have h2 : 0 < 1 + Real.exp (y_s * ⟪x, z_s⟫) := add_pos zero_lt_one hp
    rw [neg_mul, Real.exp_neg]
    have hp_ne := hp.ne'
    have h1_ne := h1.ne'
    have h2_ne := h2.ne'
    field_simp
    ring
  rwa [hgrad] at hcomp

/-- Global differentiability of `logisticSampleLoss y_s z_s`. -/
theorem differentiable_logisticSampleLoss (y_s : ℝ) (z_s : EuclideanSpace ℝ (Fin d)) :
    Differentiable ℝ (logisticSampleLoss y_s z_s) :=
  fun x ↦ (hasGradientAt_logisticSampleLoss y_s z_s x).differentiableAt

/-- Gradient formula
$\nabla \ell_s(x) = \frac{-y_s}{1 + \exp(y_s \langle x, z_s \rangle)} z_s$. -/
@[simp, grind =] theorem gradient_logisticSampleLoss (y_s : ℝ)
    (z_s x : EuclideanSpace ℝ (Fin d)) :
    gradient (logisticSampleLoss y_s z_s) x =
      (-y_s / (1 + Real.exp (y_s * ⟪x, z_s⟫))) • z_s :=
  (hasGradientAt_logisticSampleLoss y_s z_s x).gradient

/-- Uniform gradient norm bound $\|\nabla \ell_s(x)\| \le |y_s| \|z_s\|$. -/
theorem norm_gradient_logisticSampleLoss_le (y_s : ℝ) (z_s x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (logisticSampleLoss y_s z_s) x‖ ≤ |y_s| * ‖z_s‖ := by
  have hden : 1 ≤ 1 + Real.exp (y_s * ⟪x, z_s⟫) := by linarith [Real.exp_pos (y_s * ⟪x, z_s⟫)]
  have hden_pos : 0 < 1 + Real.exp (y_s * ⟪x, z_s⟫) := by positivity
  rw [gradient_logisticSampleLoss, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos hden_pos]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg y_s) hden) (norm_nonneg z_s)

/-- Smoothness of `logisticSampleLoss y_s z_s` with constant $\frac{1}{4} y_s^2 \|z_s\|^2$. -/
theorem hasLipschitzGrad_logisticSampleLoss (y_s : ℝ) (z_s : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * y_s ^ 2 * ‖z_s‖ ^ 2)
      (logisticSampleLoss y_s z_s) (gradient (logisticSampleLoss y_s z_s)) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨by positivity, differentiable_logisticSampleLoss y_s z_s, fun x w ↦ ?_⟩
  rw [gradient_logisticSampleLoss, gradient_logisticSampleLoss, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have hfactor : (-y_s / (1 + Real.exp (y_s * ⟪x, z_s⟫))) -
      (-y_s / (1 + Real.exp (y_s * ⟪w, z_s⟫))) =
      y_s * ((-1 / (1 + Real.exp (y_s * ⟪x, z_s⟫))) -
        (-1 / (1 + Real.exp (y_s * ⟪w, z_s⟫)))) := by ring
  rw [hfactor, abs_mul]
  have hmvt := abs_neg_inv_one_add_exp_sub_le (y_s * ⟪x, z_s⟫) (y_s * ⟪w, z_s⟫)
  have hdiff : y_s * ⟪x, z_s⟫ - y_s * ⟪w, z_s⟫ = y_s * ⟪x - w, z_s⟫ := by
    rw [← mul_sub, inner_sub_left]
  rw [hdiff, abs_mul] at hmvt
  have hcs : |⟪x - w, z_s⟫| ≤ ‖x - w‖ * ‖z_s‖ := abs_real_inner_le_norm (x - w) z_s
  calc |y_s| * |(-1 / (1 + Real.exp (y_s * ⟪x, z_s⟫))) -
          (-1 / (1 + Real.exp (y_s * ⟪w, z_s⟫)))| * ‖z_s‖
      ≤ |y_s| * ((1 / 4 : ℝ) * (|y_s| * |⟪x - w, z_s⟫|)) * ‖z_s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmvt (abs_nonneg y_s))
          (norm_nonneg z_s)
    _ ≤ |y_s| * ((1 / 4 : ℝ) * (|y_s| * (‖x - w‖ * ‖z_s‖))) * ‖z_s‖ := by
        gcongr
    _ = (1 / 4 : ℝ) * |y_s| ^ 2 * ‖z_s‖ ^ 2 * ‖x - w‖ := by ring
    _ = (1 / 4 : ℝ) * y_s ^ 2 * ‖z_s‖ ^ 2 * ‖x - w‖ := by rw [sq_abs]

end LogisticLoss

/-! ### 2. Nonconvex Coordinate Regularizer -/

section CoordinateRegularizer

/-- Nonconvex Geman–McClure / Antoniadis coordinate penalty
$\varphi(u) = \frac{\lambda \omega u^2}{1 + \omega u^2}$. -/
def nonconvexCoordReg (lam ω u : ℝ) : ℝ :=
  lam * ω * u ^ 2 / (1 + ω * u ^ 2)

theorem nonconvexCoordReg_def (lam ω : ℝ) :
    nonconvexCoordReg lam ω = fun u ↦ lam * ω * u ^ 2 / (1 + ω * u ^ 2) := by rfl

@[simp, grind =] theorem nonconvexCoordReg_apply (lam ω u : ℝ) :
    nonconvexCoordReg lam ω u = lam * ω * u ^ 2 / (1 + ω * u ^ 2) := by rfl

/-- At $u = 0$, the coordinate penalty vanishes. -/
@[grind =] theorem nonconvexCoordReg_zero (lam ω : ℝ) :
    nonconvexCoordReg lam ω 0 = 0 := by simp

/-- Nonnegativity of `nonconvexCoordReg lam ω u` when $\lambda \ge 0$ and $\omega \ge 0$. -/
theorem nonconvexCoordReg_nonneg {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω) (u : ℝ) :
    0 ≤ nonconvexCoordReg lam ω u := by
  rw [nonconvexCoordReg_apply]
  positivity

/-- Uniform upper bound $\varphi(u) \le \lambda$ when $\lambda \ge 0$ and $\omega \ge 0$. -/
theorem nonconvexCoordReg_le {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω) (u : ℝ) :
    nonconvexCoordReg lam ω u ≤ lam := by
  rw [nonconvexCoordReg_apply, div_le_iff₀ (by positivity)]
  linarith

/-- Scalar derivative $\varphi'(u) = \frac{2 \lambda \omega u}{(1 + \omega u^2)^2}$ for
$\omega \ge 0$. -/
theorem hasDerivAt_nonconvexCoordReg (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (u : ℝ) :
    HasDerivAt (nonconvexCoordReg lam ω) (2 * lam * ω * u / (1 + ω * u ^ 2) ^ 2) u := by
  have hden : 1 + ω * u ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ lam * ω * t ^ 2) (lam * ω * (2 * u ^ (2 - 1))) u :=
    (hasDerivAt_pow 2 u).const_mul (lam * ω)
  have hq : HasDerivAt (fun t : ℝ ↦ 1 + ω * t ^ 2) (0 + ω * (2 * u ^ (2 - 1))) u :=
    (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul ω)
  exact (hnum.div hq hden).congr_deriv (by ring)

private lemma hasDerivAt_deriv_nonconvexCoordReg (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * lam * ω * t / (1 + ω * t ^ 2) ^ 2)
      (2 * lam * ω * (1 - 3 * ω * u ^ 2) / (1 + ω * u ^ 2) ^ 3) u := by
  have hbase : 1 + ω * u ^ 2 ≠ 0 := by positivity
  have hden : (1 + ω * u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hbase
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * lam * ω * t) (2 * lam * ω * 1) u :=
    (hasDerivAt_id u).const_mul (2 * lam * ω)
  have hq1 : HasDerivAt (fun t : ℝ ↦ 1 + ω * t ^ 2) (0 + ω * (2 * u ^ (2 - 1))) u :=
    (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_pow 2 u).const_mul ω)
  have hq : HasDerivAt (fun t : ℝ ↦ (1 + ω * t ^ 2) ^ 2)
      (2 * (1 + ω * u ^ 2) ^ (2 - 1) * (0 + ω * (2 * u ^ (2 - 1)))) u := hq1.pow 2
  refine (hnum.div hq hden).congr_deriv ?_
  field_simp
  ring

/-- Scalar $2 \lambda \omega$-Lipschitz continuity of $\varphi'(u) = \frac{2 \lambda \omega u}
{(1 + \omega u^2)^2}$ for $\lambda \ge 0$ and $\omega \ge 0$. -/
theorem abs_deriv_nonconvexCoordReg_sub_le {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω)
    (u v : ℝ) :
    |(2 * lam * ω * u / (1 + ω * u ^ 2) ^ 2) - (2 * lam * ω * v / (1 + ω * v ^ 2) ^ 2)| ≤
      2 * lam * ω * |u - v| := by
  have hbound : ∀ t ∈ (univ : Set ℝ),
      ‖2 * lam * ω * (1 - 3 * ω * t ^ 2) / (1 + ω * t ^ 2) ^ 3‖ ≤ 2 * lam * ω := by
    intro t _
    have hs : 0 ≤ ω * t ^ 2 := by positivity
    have hs2 : 0 ≤ (ω * t ^ 2) ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ (ω * t ^ 2) ^ 3 := by positivity
    have hpos : 0 < (1 + ω * t ^ 2) ^ 3 := by positivity
    have hcoeff : 0 ≤ 2 * lam * ω := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hcoeff, abs_of_pos hpos,
      mul_div_assoc]
    have habs : |1 - 3 * ω * t ^ 2| ≤ (1 + ω * t ^ 2) ^ 3 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_right hcoeff ((div_le_one hpos).mpr habs)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_deriv_nonconvexCoordReg lam hω t).hasDerivWithinAt)
    hbound convex_univ (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs] using hmvt

/-- Genuine nonconvexity of `nonconvexCoordReg lam ω` on $\mathbb{R}$ when $\lambda > 0$ and
$\omega > 0$, witnessed by the midpoint of $1 / \sqrt{\omega}$ and $3 / \sqrt{\omega}$. -/
theorem not_convexOn_nonconvexCoordReg {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) :
    ¬ ConvexOn ℝ univ (nonconvexCoordReg lam ω) := by
  intro hconv
  have hsq : Real.sqrt ω ^ 2 = ω := Real.sq_sqrt hω.le
  have hsqrt_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  let u₁ : ℝ := 1 / Real.sqrt ω
  let u₂ : ℝ := 3 / Real.sqrt ω
  have hmid := hconv.2 (mem_univ u₁) (mem_univ u₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmideq : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ = 2 / Real.sqrt ω := by
    simp only [u₁, u₂, smul_eq_mul]; ring
  have hw1 : ω * u₁ ^ 2 = 1 := by simp only [u₁, div_pow, hsq]; field_simp
  have hw2 : ω * u₂ ^ 2 = 9 := by simp only [u₂, div_pow, hsq]; field_simp; ring
  have hwmid : ω * (2 / Real.sqrt ω) ^ 2 = 4 := by rw [div_pow, hsq]; field_simp; ring
  rw [hmideq] at hmid
  simp only [nonconvexCoordReg_apply, smul_eq_mul, mul_assoc, hw1, hw2, hwmid] at hmid
  linarith

private lemma hasGradientAt_coord {d : ℕ} (t : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w t)
      (EuclideanSpace.single t (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ (EuclideanSpace.single t (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ ?_)).congr_fderiv (by ext v; simp)
  rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    simp [hst]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

/-- Exact `HasGradientAt` witness for the separable coordinate regularizer
$x \mapsto \sum_{t=1}^d \varphi([x]_t)$ on $\mathbb{R}^d$ when $\omega \ge 0$. -/
theorem hasGradientAt_sum_nonconvexCoordReg {d : ℕ} (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin d, nonconvexCoordReg lam ω (w t))
      (WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) x := by
  have hterm : ∀ t : Fin d,
      HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) ↦ nonconvexCoordReg lam ω (w t))
        ((2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) • EuclideanSpace.single t (1 : ℝ)) x :=
    fun t ↦ HasDerivAt.comp_hasGradientAt (g := fun w : EuclideanSpace ℝ (Fin d) ↦ w t)
      (hasDerivAt_nonconvexCoordReg lam hω (x t)) (hasGradientAt_coord t x)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin d, nonconvexCoordReg lam ω (w t))
      (∑ t : Fin d, toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) • EuclideanSpace.single t (1 : ℝ))) x :=
    (HasFDerivAt.sum fun t (_ : t ∈ (Finset.univ : Finset (Fin d))) ↦
      hasGradientAt_iff_hasFDerivAt.mp (hterm t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦
        (Finset.sum_apply w Finset.univ fun t u ↦ nonconvexCoordReg lam ω (u t)).symm)
  refine hsum.congr_fderiv ?_
  rw [← map_sum]
  congr 1
  ext s
  change (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) _) s = _
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    simp [Pi.single_eq_of_ne hts.symm]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))

/-- Gradient of the separable coordinate regularizer $x \mapsto \sum_{t=1}^d \varphi([x]_t)$ for
$\omega \ge 0$. -/
theorem gradient_sum_nonconvexCoordReg {d : ℕ} (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin d, nonconvexCoordReg lam ω (w t)) x =
      WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2 :=
  (hasGradientAt_sum_nonconvexCoordReg lam hω x).gradient

/-- Coordinate-sum smoothness: $x \mapsto \sum_{t=1}^d \varphi([x]_t)$ has $2 \lambda \omega$-
Lipschitz gradient on $\mathbb{R}^d$ when $\lambda \ge 0$ and $\omega \ge 0$. -/
theorem hasLipschitzGrad_sum_nonconvexCoordReg {d : ℕ} {lam ω : ℝ} (hlam : 0 ≤ lam)
    (hω : 0 ≤ ω) :
    TauCeti.HasLipschitzGrad (2 * lam * ω)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin d, nonconvexCoordReg lam ω (x t))
      (gradient (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ t : Fin d, nonconvexCoordReg lam ω (x t))) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  have hL : 0 ≤ 2 * lam * ω := by positivity
  refine ⟨hL, fun x ↦ (hasGradientAt_sum_nonconvexCoordReg lam hω x).differentiableAt,
    fun x w ↦ ?_⟩
  rw [gradient_sum_nonconvexCoordReg lam hω x, gradient_sum_nonconvexCoordReg lam hω w]
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hL (norm_nonneg (x - w))) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hcoord := abs_deriv_nonconvexCoordReg_sub_le hlam hω (x t) (w t)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  simpa only [sq_abs, mul_pow] using hsq

end CoordinateRegularizer

/-! ### 3. Distributed Regularized Binary Classification -/

section BinaryClassification

variable {N m d : ℕ}

/-- Local regularized binary classification objective at node $i$:
$$f_i(x) = \frac{1}{m} \sum_{s=1}^m \log\bigl(1 + \exp(-y_{is} \langle x, z_{is} \rangle)\bigr)
  + \sum_{t=1}^d \frac{\lambda \omega ([x]_t)^2}{1 + \omega ([x]_t)^2}.$$ -/
def binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ s : Fin m, logisticSampleLoss (y i s) (z i s) x +
    ∑ t : Fin d, nonconvexCoordReg lam ω (x t)

theorem binaryClassObjective_def (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) :
    binaryClassObjective y z lam ω = fun i x ↦
      (m : ℝ)⁻¹ * ∑ s : Fin m, logisticSampleLoss (y i s) (z i s) x +
        ∑ t : Fin d, nonconvexCoordReg lam ω (x t) := by rfl

@[simp, grind =] theorem binaryClassObjective_apply (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    binaryClassObjective y z lam ω i x =
      (m : ℝ)⁻¹ * ∑ s : Fin m, logisticSampleLoss (y i s) (z i s) x +
        ∑ t : Fin d, nonconvexCoordReg lam ω (x t) := by rfl

/-- Local smoothness parameter
$M_i = \frac{1}{m} \sum_{s=1}^m \frac{1}{4} y_{is}^2 \|z_{is}\|^2 + 2 \lambda \omega$ for node $i$
in `binaryClassObjective`. -/
def binaryClassSmoothness (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) (i : Fin N) : ℝ :=
  (m : ℝ)⁻¹ * (∑ s : Fin m, (1 / 4 : ℝ) * (y i s) ^ 2 * ‖z i s‖ ^ 2) + 2 * lam * ω

theorem binaryClassSmoothness_def (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) :
    binaryClassSmoothness y z lam ω = fun i ↦
      (m : ℝ)⁻¹ * (∑ s : Fin m, (1 / 4 : ℝ) * (y i s) ^ 2 * ‖z i s‖ ^ 2) + 2 * lam * ω := by rfl

@[simp, grind =] theorem binaryClassSmoothness_apply (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam ω : ℝ) (i : Fin N) :
    binaryClassSmoothness y z lam ω i =
      (m : ℝ)⁻¹ * (∑ s : Fin m, (1 / 4 : ℝ) * (y i s) ^ 2 * ‖z i s‖ ^ 2) + 2 * lam * ω := by rfl

/-- Nonnegativity of every local objective `binaryClassObjective y z lam ω i x` when
$\lambda \ge 0$ and $\omega \ge 0$. -/
theorem binaryClassObjective_nonneg (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ binaryClassObjective y z lam ω i x := by
  rw [binaryClassObjective_apply]
  refine add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ logisticSampleLoss_nonneg (y i s) (z i s) x))
    (Finset.sum_nonneg fun t _ ↦ nonconvexCoordReg_nonneg hlam hω (x t))

/-- Exact `HasGradientAt` witness for `binaryClassObjective y z lam ω i` when $\omega \ge 0$. -/
theorem hasGradientAt_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (binaryClassObjective y z lam ω i)
      ((m : ℝ)⁻¹ • ∑ s : Fin m,
          (-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s +
        WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ s : Fin m, logisticSampleLoss (y i s) (z i s) w)
      (∑ s : Fin m, toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s)) x :=
    (HasFDerivAt.sum fun s (_ : s ∈ (Finset.univ : Finset (Fin m))) ↦
      hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_logisticSampleLoss (y i s) (z i s) x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦
        (Finset.sum_apply w Finset.univ fun s u ↦ logisticSampleLoss (y i s) (z i s) u).symm)
  have hreg := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_sum_nonconvexCoordReg lam hω x)
  refine ((hsum.const_mul (m : ℝ)⁻¹).add hreg).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
    smul_eq_mul, ← map_sum]

/-- Differentiability of `binaryClassObjective y z lam ω i` when $\omega \ge 0$. -/
theorem differentiable_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (i : Fin N) :
    Differentiable ℝ (binaryClassObjective y z lam ω i) :=
  fun x ↦ (hasGradientAt_binaryClassObjective y z lam hω i x).differentiableAt

/-- Gradient formula for `binaryClassObjective y z lam ω i` when $\omega \ge 0$. -/
theorem gradient_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) {ω : ℝ} (hω : 0 ≤ ω)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (binaryClassObjective y z lam ω i) x =
      (m : ℝ)⁻¹ • ∑ s : Fin m,
          (-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s +
        WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2 :=
  (hasGradientAt_binaryClassObjective y z lam hω i x).gradient

/-- Local gradient smoothness of `binaryClassObjective` with nodewise parameters
`binaryClassSmoothness y z lam ω` when $\lambda \ge 0$ and $\omega \ge 0$. -/
theorem isSmoothLocalObjectives_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω) :
    IsSmoothLocalObjectives (binaryClassSmoothness y z lam ω)
      (binaryClassObjective y z lam ω) := by
  rw [isSmoothLocalObjectives_iff_lipschitz]
  intro i
  have hMi : 0 ≤ binaryClassSmoothness y z lam ω i := by
    rw [binaryClassSmoothness_apply]
    exact add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun s _ ↦ by positivity)) (by positivity)
  refine ⟨hMi, differentiable_binaryClassObjective y z lam hω i, fun x w ↦ ?_⟩
  have hreg := (hasLipschitzGrad_sum_nonconvexCoordReg (d := d) hlam hω).lipschitz x w
  rw [gradient_sum_nonconvexCoordReg lam hω x, gradient_sum_nonconvexCoordReg lam hω w] at hreg
  rw [gradient_binaryClassObjective y z lam hω i x, gradient_binaryClassObjective y z lam hω i w,
    add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib]
  have hloss : ∀ s : Fin m,
      ‖(-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s -
          (-y i s / (1 + Real.exp (y i s * ⟪w, z i s⟫))) • z i s‖ ≤
        (1 / 4 : ℝ) * (y i s) ^ 2 * ‖z i s‖ ^ 2 * ‖x - w‖ := by
    intro s
    simpa only [gradient_logisticSampleLoss] using
      (hasLipschitzGrad_logisticSampleLoss (y i s) (z i s)).lipschitz x w
  calc ‖(m : ℝ)⁻¹ • ∑ s : Fin m,
            ((-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s -
              (-y i s / (1 + Real.exp (y i s * ⟪w, z i s⟫))) • z i s) +
          ((WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) -
            WithLp.toLp 2 fun t ↦ 2 * lam * ω * w t / (1 + ω * (w t) ^ 2) ^ 2)‖
      ≤ ‖(m : ℝ)⁻¹ • ∑ s : Fin m,
            ((-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s -
              (-y i s / (1 + Real.exp (y i s * ⟪w, z i s⟫))) • z i s)‖ +
          ‖(WithLp.toLp 2 fun t ↦ 2 * lam * ω * x t / (1 + ω * (x t) ^ 2) ^ 2) -
            WithLp.toLp 2 fun t ↦ 2 * lam * ω * w t / (1 + ω * (w t) ^ 2) ^ 2‖ :=
        norm_add_le _ _
    _ ≤ (m : ℝ)⁻¹ * (∑ s : Fin m,
          ‖(-y i s / (1 + Real.exp (y i s * ⟪x, z i s⟫))) • z i s -
            (-y i s / (1 + Real.exp (y i s * ⟪w, z i s⟫))) • z i s‖) +
          2 * lam * ω * ‖x - w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) hreg
    _ ≤ (m : ℝ)⁻¹ * (∑ s : Fin m, (1 / 4 : ℝ) * (y i s) ^ 2 * ‖z i s‖ ^ 2 * ‖x - w‖) +
          2 * lam * ω * ‖x - w‖ := by
        gcongr with s
        exact hloss s
    _ = binaryClassSmoothness y z lam ω i * ‖x - w‖ := by
        rw [binaryClassSmoothness_apply, ← Finset.sum_mul]
        ring

/-- Global lower boundedness of `binaryClassObjective y z lam ω` when $\lambda \ge 0$ and
$\omega \ge 0$. -/
theorem isLowerBoundedGlobal_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω) :
    IsLowerBoundedGlobal (binaryClassObjective y z lam ω) := by
  rw [isLowerBoundedGlobal_iff]
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_apply]
  exact Finset.sum_nonneg fun i _ ↦ binaryClassObjective_nonneg y z hlam hω i x

/-- Nonnegativity of the global optimal value $f^*$ of `binaryClassObjective y z lam ω` when
$\lambda \ge 0$ and $\omega \ge 0$. -/
theorem optValue_binaryClassObjective_nonneg (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) {lam ω : ℝ} (hlam : 0 ≤ lam) (hω : 0 ≤ ω) :
    0 ≤ optValue (binaryClassObjective y z lam ω) := by
  rw [optValue_def]
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rw [globalObjective_apply]
  exact Finset.sum_nonneg fun i _ ↦ binaryClassObjective_nonneg y z hlam hω i x

private lemma logistic_slope_diff_le (c : ℝ) {t : ℝ} (ht : 0 < t) :
    (-c / (1 + Real.exp (2 * c * t))) - (-c / (1 + Real.exp (c * t))) ≤
      (if c = 0 then 0 else 256 / (|c| ^ 3 * t ^ 4)) := by
  split_ifs with hc0
  · simp [hc0]
  · have hac : 0 < |c| := abs_pos.mpr hc0
    have hexp_bound : |c| / Real.exp (|c| * t) ≤ 256 / (|c| ^ 3 * t ^ 4) := by
      have h1 : |c| * t / 4 ≤ Real.exp (|c| * t / 4) := by
        linarith [Real.add_one_le_exp (|c| * t / 4)]
      have h4 : (|c| * t / 4) ^ 4 ≤ Real.exp (|c| * t) := by
        calc (|c| * t / 4) ^ 4
            ≤ (Real.exp (|c| * t / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
          _ = Real.exp ((4 : ℕ) * (|c| * t / 4)) := (Real.exp_nat_mul _ 4).symm
          _ = Real.exp (|c| * t) := by congr 1; push_cast; ring
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hrew : |c| * (|c| ^ 3 * t ^ 4) = 256 * (|c| * t / 4) ^ 4 := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    refine le_trans ?_ hexp_bound
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · have ha : |c| = -c := abs_of_neg hc
      have heq1 : -c / (1 + Real.exp (2 * c * t)) =
          (-c) - (-c) / (1 + Real.exp (2 * (-c) * t)) := by
        have hp : 0 < Real.exp (2 * (-c) * t) := Real.exp_pos _
        have h1 : (1 + (Real.exp (2 * (-c) * t))⁻¹) ≠ 0 :=
          (add_pos zero_lt_one (inv_pos.mpr hp)).ne'
        have h2 : (1 + Real.exp (2 * (-c) * t)) ≠ 0 := (add_pos zero_lt_one hp).ne'
        have hp_ne : Real.exp (2 * (-c) * t) ≠ 0 := hp.ne'
        have hexp : Real.exp (2 * c * t) = (Real.exp (2 * (-c) * t))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp]; field_simp; ring
      have heq2 : -c / (1 + Real.exp (c * t)) =
          (-c) - (-c) / (1 + Real.exp ((-c) * t)) := by
        have hp : 0 < Real.exp ((-c) * t) := Real.exp_pos _
        have h1 : (1 + (Real.exp ((-c) * t))⁻¹) ≠ 0 :=
          (add_pos zero_lt_one (inv_pos.mpr hp)).ne'
        have h2 : (1 + Real.exp ((-c) * t)) ≠ 0 := (add_pos zero_lt_one hp).ne'
        have hp_ne : Real.exp ((-c) * t) ≠ 0 := hp.ne'
        have hexp : Real.exp (c * t) = (Real.exp ((-c) * t))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp]; field_simp; ring
      rw [heq1, heq2, ha]
      have hnonneg : 0 ≤ (-c) / (1 + Real.exp (2 * (-c) * t)) :=
        div_nonneg (by linarith) (by positivity)
      have hden : Real.exp ((-c) * t) ≤ 1 + Real.exp ((-c) * t) := by linarith
      have hdiv : (-c) / (1 + Real.exp ((-c) * t)) ≤ (-c) / Real.exp ((-c) * t) :=
        div_le_div_of_nonneg_left (by linarith) (Real.exp_pos _) hden
      linarith
    · rw [abs_of_pos hc, neg_div, neg_div]
      have hnonpos : c / (1 + Real.exp (2 * c * t)) ≥ 0 := by positivity
      have hden : Real.exp (c * t) ≤ 1 + Real.exp (c * t) := by linarith
      have hdiv : c / (1 + Real.exp (c * t)) ≤ c / Real.exp (c * t) :=
        div_le_div_of_nonneg_left hc.le (Real.exp_pos _) hden
      linarith

/-- Genuine nonconvexity of `binaryClassObjective y z lam ω i` on $\mathbb{R}^d$ for every dataset
$(y, z)$ whenever $d > 0$, $\lambda > 0$, and $\omega > 0$. -/
theorem not_convexOn_binaryClassObjective (y : Fin N → Fin m → ℝ)
    (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) {lam ω : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hω : 0 < ω) (i : Fin N) :
    ¬ ConvexOn ℝ univ (binaryClassObjective y z lam ω i) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let c : Fin m → ℝ := fun s ↦ y i s * ⟪e₀, z i s⟫
  let B : ℝ := (m : ℝ)⁻¹ * ∑ s : Fin m, if c s = 0 then 0 else 256 / (|c s| ^ 3)
  have hB : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ by
    split_ifs with hs
    · exact le_rfl
    · have : 0 < |c s| := abs_pos.mpr hs
      positivity)
  let t : ℝ := max 1 (max (1 / ω) (4 * ω * B / lam + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htω : 1 / ω ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htB : 4 * ω * B / lam + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hωt : 1 ≤ ω * t := by
    have := (div_le_iff₀ hω).mp htω
    linarith
  have hωt2 : 1 ≤ ω * t ^ 2 := by nlinarith
  let x₁ : EuclideanSpace ℝ (Fin d) := t • e₀
  let x₂ : EuclideanSpace ℝ (Fin d) := (2 * t) • e₀
  have hsub : x₂ - x₁ = t • e₀ := by simp only [x₁, x₂, ← sub_smul]; ring_nf
  have hsub' : x₁ - x₂ = -(t • e₀) := by rw [← neg_sub, hsub]
  have hd1 : HasFDerivAt (binaryClassObjective y z lam ω i)
      (innerSL ℝ (gradient (binaryClassObjective y z lam ω i) x₁)) x₁ :=
    (hasGradientAt_iff_hasFDerivAt.mp
      (differentiable_binaryClassObjective y z lam hω.le i x₁).hasGradientAt).congr_fderiv
      (by ext v; simp)
  have hd2 : HasFDerivAt (binaryClassObjective y z lam ω i)
      (innerSL ℝ (gradient (binaryClassObjective y z lam ω i) x₂)) x₂ :=
    (hasGradientAt_iff_hasFDerivAt.mp
      (differentiable_binaryClassObjective y z lam hω.le i x₂).hasGradientAt).congr_fderiv
      (by ext v; simp)
  have h12 := hconv.add_inner_le_of_hasFDerivAt hd1 x₂
  have h21 := hconv.add_inner_le_of_hasFDerivAt hd2 x₁
  have hmono : 0 ≤ ⟪gradient (binaryClassObjective y z lam ω i) x₂ -
      gradient (binaryClassObjective y z lam ω i) x₁, e₀⟫ := by
    rw [hsub, real_inner_smul_right] at h12
    rw [hsub', inner_neg_right, real_inner_smul_right] at h21
    rw [inner_sub_left]
    nlinarith
  rw [gradient_binaryClassObjective y z lam hω.le i x₂,
    gradient_binaryClassObjective y z lam hω.le i x₁] at hmono
  have hinner_eval : ∀ u : ℝ,
      ⟪(m : ℝ)⁻¹ • ∑ s : Fin m,
          (-y i s / (1 + Real.exp (y i s * ⟪u • e₀, z i s⟫))) • z i s +
        (WithLp.toLp 2 fun k ↦ 2 * lam * ω * (u • e₀) k / (1 + ω * ((u • e₀) k) ^ 2) ^ 2),
        e₀⟫ =
      (m : ℝ)⁻¹ * (∑ s : Fin m, (-c s / (1 + Real.exp (c s * u)))) +
        2 * lam * ω * u / (1 + ω * u ^ 2) ^ 2 := by
    intro u
    rw [inner_add_left, real_inner_smul_left, sum_inner]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm e₀ (z i s)]
      have hexp_eq : y i s * (u * ⟪e₀, z i s⟫) = c s * u := by simp only [c]; ring
      rw [hexp_eq]
      simp only [c]
      ring
    · rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, hd⟩]
      · simp [e₀]
      · intro k _ hk
        simp [e₀, hk]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ _))
  rw [inner_sub_left, hinner_eval (2 * t), hinner_eval t] at hmono
  have hlog_sum :
      (m : ℝ)⁻¹ * (∑ s : Fin m, (-c s / (1 + Real.exp (c s * (2 * t))))) -
        (m : ℝ)⁻¹ * (∑ s : Fin m, (-c s / (1 + Real.exp (c s * t)))) ≤ B / t ^ 4 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    calc (m : ℝ)⁻¹ * ∑ s : Fin m,
            ((-c s / (1 + Real.exp (c s * (2 * t)))) - (-c s / (1 + Real.exp (c s * t))))
        ≤ (m : ℝ)⁻¹ * ∑ s : Fin m,
            (if c s = 0 then 0 else 256 / (|c s| ^ 3 * t ^ 4)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
          simpa only [mul_left_comm (c s) 2 t, mul_assoc] using
            logistic_slope_diff_le (c s) ht_pos
      _ = B / t ^ 4 := by
          simp only [B, mul_div_assoc, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs with hs
          · simp
          · rw [div_div]
  have hreg_diff :
      2 * lam * ω * (2 * t) / (1 + ω * (2 * t) ^ 2) ^ 2 -
        2 * lam * ω * t / (1 + ω * t ^ 2) ^ 2 ≤ -(lam / (4 * ω * t ^ 3)) := by
    have hr2 : 2 * lam * ω * (2 * t) / (1 + ω * (2 * t) ^ 2) ^ 2 ≤ lam / (4 * ω * t ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ lam * ω * t ^ 4 * (1 + 8 * (ω * t ^ 2)) := by positivity
      nlinarith
    have hr1 : 2 * (lam / (4 * ω * t ^ 3)) ≤ 2 * lam * ω * t / (1 + ω * t ^ 2) ^ 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hident : 2 * lam * (1 + ω * t ^ 2) ^ 2 +
          2 * lam * ((ω * t ^ 2 - 1) * (3 * ω * t ^ 2 + 1)) =
          2 * lam * ω * t * (4 * ω * t ^ 3) := by ring
      have hnn : 0 ≤ 2 * lam * ((ω * t ^ 2 - 1) * (3 * ω * t ^ 2 + 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
      linarith
    linarith
  have hlt : B / t ^ 4 - lam / (4 * ω * t ^ 3) < 0 := by
    have h4ωB : 4 * ω * B < lam * t := by
      have := (div_lt_iff₀ hlam).mp (by linarith : 4 * ω * B / lam < t)
      linarith
    have hdiv : B / t ^ 4 < lam / (4 * ω * t ^ 3) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht_pos 3]
    linarith
  linarith

/-- Node-specific $\delta$-adjacency (`IsNodeDeltaAdjacent`) of `binaryClassObjective` when a
single sample $(y_{i_0 s_0}, z_{i_0 s_0})$ at node $i_0$ is replaced by $(y', z')$ with
$(|y_{i_0 s_0}| \|z_{i_0 s_0}\| + |y'| \|z'\|) / m \le \delta$. -/
theorem isNodeDeltaAdjacent_binaryClassObjective_replace_sample
    (y : Fin N → Fin m → ℝ) (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    {lam ω δ : ℝ} (i₀ : Fin N) (s₀ : Fin m) (y' : ℝ) (z' : EuclideanSpace ℝ (Fin d))
    (hω : 0 ≤ ω) (hδ : 0 < δ)
    (hb : (|y i₀ s₀| * ‖z i₀ s₀‖ + |y'| * ‖z'‖) / (m : ℝ) ≤ δ) :
    IsNodeDeltaAdjacent δ i₀ (binaryClassObjective y z lam ω)
      (binaryClassObjective (Function.update y i₀ (Function.update (y i₀) s₀ y'))
        (Function.update z i₀ (Function.update (z i₀) s₀ z')) lam ω) := by
  let y₂ := Function.update y i₀ (Function.update (y i₀) s₀ y')
  let z₂ := Function.update z i₀ (Function.update (z i₀) s₀ z')
  rw [isNodeDeltaAdjacent_iff]
  refine ⟨hδ, fun i hi ↦ ?_,
    fun i ↦ ⟨differentiable_binaryClassObjective y z lam hω i,
      differentiable_binaryClassObjective y₂ z₂ lam hω i⟩, fun x ↦ ?_⟩
  · ext x
    simp [Function.update_of_ne hi]
  · rw [gradient_binaryClassObjective y z lam hω i₀ x,
      gradient_binaryClassObjective y₂ z₂ lam hω i₀ x,
      add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    have hsum_eq :
        ∑ s : Fin m,
          ((-y i₀ s / (1 + Real.exp (y i₀ s * ⟪x, z i₀ s⟫))) • z i₀ s -
            (-y₂ i₀ s / (1 + Real.exp (y₂ i₀ s * ⟪x, z₂ i₀ s⟫))) • z₂ i₀ s) =
        gradient (logisticSampleLoss (y i₀ s₀) (z i₀ s₀)) x -
          gradient (logisticSampleLoss y' z') x := by
      rw [Finset.sum_eq_single s₀]
      · dsimp only [y₂, z₂]
        simp
      · intro s _ hs
        dsimp only [y₂, z₂]
        simp [Function.update_of_ne hs]
      · intro hs₀
        exact False.elim (hs₀ (Finset.mem_univ s₀))
    rw [hsum_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (m : ℝ)⁻¹ * ‖gradient (logisticSampleLoss (y i₀ s₀) (z i₀ s₀)) x -
            gradient (logisticSampleLoss y' z') x‖
        ≤ (m : ℝ)⁻¹ * (‖gradient (logisticSampleLoss (y i₀ s₀) (z i₀ s₀)) x‖ +
            ‖gradient (logisticSampleLoss y' z') x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * (|y i₀ s₀| * ‖z i₀ s₀‖ + |y'| * ‖z'‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (norm_gradient_logisticSampleLoss_le (y i₀ s₀) (z i₀ s₀) x)
              (norm_gradient_logisticSampleLoss_le y' z' x))
            (by positivity)
      _ = (|y i₀ s₀| * ‖z i₀ s₀‖ + |y'| * ‖z'‖) / (m : ℝ) := inv_mul_eq_div _ _
      _ ≤ δ := hb

/-- Function-family $\delta$-adjacency (`IsDeltaAdjacent`) of `binaryClassObjective` under
single-sample replacement at node $i_0$. -/
theorem isDeltaAdjacent_binaryClassObjective_replace_sample
    (y : Fin N → Fin m → ℝ) (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    {lam ω δ : ℝ} (i₀ : Fin N) (s₀ : Fin m) (y' : ℝ) (z' : EuclideanSpace ℝ (Fin d))
    (hω : 0 ≤ ω) (hδ : 0 < δ)
    (hb : (|y i₀ s₀| * ‖z i₀ s₀‖ + |y'| * ‖z'‖) / (m : ℝ) ≤ δ) :
    IsDeltaAdjacent δ (binaryClassObjective y z lam ω)
      (binaryClassObjective (Function.update y i₀ (Function.update (y i₀) s₀ y'))
        (Function.update z i₀ (Function.update (z i₀) s₀ z')) lam ω) :=
  isDeltaAdjacent_iff.mpr
    ⟨i₀, isNodeDeltaAdjacent_binaryClassObjective_replace_sample y z i₀ s₀ y' z' hω hδ hb⟩

/-- Node-specific $\delta$-adjacency under single-sample replacement for binary labels in
$\{-1, 1\}$ and bounded features $\|z\| \le R$ whenever $2 R / m \le \delta$. -/
theorem isNodeDeltaAdjacent_binaryClassObjective_replace_sample_unit_label
    (y : Fin N → Fin m → ℝ) (z : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    {lam ω R δ : ℝ} (i₀ : Fin N) (s₀ : Fin m) (y' : ℝ) (z' : EuclideanSpace ℝ (Fin d))
    (hy : y i₀ s₀ ∈ ({-1, 1} : Set ℝ)) (hy' : y' ∈ ({-1, 1} : Set ℝ))
    (hz : ‖z i₀ s₀‖ ≤ R) (hz' : ‖z'‖ ≤ R)
    (hω : 0 ≤ ω) (hδ : 0 < δ) (hR : 2 * R / (m : ℝ) ≤ δ) :
    IsNodeDeltaAdjacent δ i₀ (binaryClassObjective y z lam ω)
      (binaryClassObjective (Function.update y i₀ (Function.update (y i₀) s₀ y'))
        (Function.update z i₀ (Function.update (z i₀) s₀ z')) lam ω) := by
  have habs_y : |y i₀ s₀| = 1 := by
    rcases hy with h | h
    · rw [h]; norm_num
    · rw [mem_singleton_iff.mp h]; norm_num
  have habs_y' : |y'| = 1 := by
    rcases hy' with h | h
    · rw [h]; norm_num
    · rw [mem_singleton_iff.mp h]; norm_num
  refine isNodeDeltaAdjacent_binaryClassObjective_replace_sample y z i₀ s₀ y' z' hω hδ ?_
  rw [habs_y, habs_y', one_mul, one_mul]
  exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hR

end BinaryClassification

end Papers.arxiv_2511_02283

end
