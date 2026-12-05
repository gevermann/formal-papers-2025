module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Oberta, "On the existence of
   solutions of fractional differential equations in Banach spaces", arXiv:2511.01944v1,
   https://arxiv.org/abs/2511.01944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Semi-Discretisation of Fractional PDEs with $p$-Laplacian in $c_0$

Formalizes the spatial semi-discretisation of one-dimensional Caputo fractional diffusion equations
with $p$-Laplacian nonlinearity on the half-line $[0, \infty)$ into countable systems in the Banach
sequence space $c_0 = C_0(\mathbb{N}, \mathbb{R})$, under standard Lean axioms, following Dušan
Oberta, *On the existence of solutions of fractional differential equations in Banach spaces*
(`arXiv:2511.01944v1`).

## Main declarations

- `Papers.«arxiv-2511.01944».pLaplacianPhi`,
  `Papers.«arxiv-2511.01944».pLaplacianPhi_eq_abs_rpow_mul_sign`,
  `Papers.«arxiv-2511.01944».abs_pLaplacianPhi`: the $p$-Laplacian scalar nonlinearity
  $\Phi_p(x) = |x|^{p-2} x = |x|^{p-1}\mathrm{sgn}(x)$ for $p \ge 2$, reducing to the identity at
  $p = 2$.
- `Papers.«arxiv-2511.01944».abs_pLaplacianPhi_sub_le_add_rpow`,
  `Papers.«arxiv-2511.01944».add_abs_rpow_le_two_rpow_mul_add`,
  `Papers.«arxiv-2511.01944».two_rpow_mul_add_abs_rpow_le`,
  `Papers.«arxiv-2511.01944».abs_pLaplacianPhi_sub_le_two_rpow`: the three-step convexity and
  Jensen inequality chain $|\Phi_p(x - y)| \le (|x| + |y|)^{p-1} \le 2^{p-2}(|x|^{p-1} + |y|^{p-1})
  \le 2^{p-1} z^{p-1}$ for $\max(|x|, |y|) \le z$.
- `Papers.«arxiv-2511.01944».hasDerivAt_pLaplacianPhi`,
  `Papers.«arxiv-2511.01944».continuous_pLaplacianPhi`,
  `Papers.«arxiv-2511.01944».lipschitzOnWith_pLaplacianPhi`,
  `Papers.«arxiv-2511.01944».abs_pLaplacianPhi_sub_pLaplacianPhi_le`: scalar derivative
  $\Phi_p'(x) = (p - 1)|x|^{p-2}$ for $p > 2$, continuity for $p \ge 2$, and the mean-value local
  Lipschitz bound $|\Phi_p(a) - \Phi_p(b)| \le (p - 1) R^{p-2} |a - b|$ on $[-R, R]$ for all
  $p \ge 2$.
- `Papers.«arxiv-2511.01944».extendBoundary`,
  `Papers.«arxiv-2511.01944».discreteInitialData`,
  `Papers.«arxiv-2511.01944».discretePLaplacianCoord`,
  `Papers.«arxiv-2511.01944».tendsto_discretePLaplacianCoord_zero`,
  `Papers.«arxiv-2511.01944».discretePLaplacian`,
  `Papers.«arxiv-2511.01944».semiDiscreteForcing`,
  `Papers.«arxiv-2511.01944».semiDiscreteRHS`: boundary-extended grid sequences, semi-discrete
  central-difference $p$-Laplacian operator $\mathbf{\Lambda}^p$, spatial forcing $\mathbf{F}$, and
  combined right-hand side $\mathbf{f}^p = \mathbf{\Lambda}^p + \mathbf{F}$ on $C_0(\mathbb{N},
  \mathbb{R})$.
- `Papers.«arxiv-2511.01944».uniformContinuousOn_semiDiscreteRHS`,
  `Papers.«arxiv-2511.01944».semiDiscreteTailP`,
  `Papers.«arxiv-2511.01944».semiDiscreteTailQ`,
  `Papers.«arxiv-2511.01944».abs_semiDiscreteRHS_coord_le`: uniform continuity on
  $[0, T] \times \overline{B}_{c_0}(\varphi_0, \beta)$ and coordinate-tail growth estimates for
  continuous Dirichlet boundary data $\psi : [0, T] \to \mathbb{R}$ as well as homogeneous boundary
  data $\psi \equiv 0$.

## Source correspondence

* `main.tex` (`\label{sec_04_03}`, Section 4.3, and Section 5 line
  1070):
  - Lines 945–949 & 959: `pLaplacianPhi`, `pLaplacianPhi_two`,
    `pLaplacianPhi_eq_abs_rpow_mul_sign`, `discretePLaplacianCoord_two_const_one`.
  - `\label{eq_04_10}`–`\label{eq_04_13}`: `extendBoundary`, `discreteInitialData`,
    `discretePLaplacianCoord`, `tendsto_discretePLaplacianCoord_zero`, `discretePLaplacian`,
    `semiDiscreteForcing`, `semiDiscreteRHS`.
  - `\label{eq_04_14}`: `abs_pLaplacianPhi_sub_le_add_rpow`,
    `add_abs_rpow_le_two_rpow_mul_add`, `two_rpow_mul_add_abs_rpow_le`,
    `abs_pLaplacianPhi_sub_le_two_rpow`.
  - `\label{ex_01}` (`\label{eq_04_15}`–`\label{eq_04_17}`) and Section 5 continuous-boundary
    extension (line 1070): `hasDerivAt_pLaplacianPhi`, `lipschitzOnWith_pLaplacianPhi`,
    `abs_pLaplacianPhi_sub_pLaplacianPhi_le`, `uniformContinuousOn_semiDiscreteRHS`,
    `uniformContinuousOn_semiDiscreteRHS_zero`, `semiDiscreteTailP`, `semiDiscreteTailQ`,
    `continuousOn_semiDiscreteTailP`, `continuousOn_semiDiscreteTailQ`,
    `tendsto_semiDiscreteTailP_zero`, `exists_pos_semiDiscreteTailP_le`,
    `exists_nonneg_semiDiscreteTailQ_le`, `abs_semiDiscreteRHS_coord_le`,
    `abs_semiDiscreteRHS_zero_coord_le`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2511_01944

/-! ### Scalar $p$-Laplacian Nonlinearity $\Phi_p$ and Convexity / Mean-Value Estimates -/

/-- The scalar $p$-Laplacian nonlinearity $\Phi_p(x) = |x|^{p-2} x$ on $\mathbb{R}$. -/
noncomputable def pLaplacianPhi (p x : ℝ) : ℝ :=
  |x| ^ (p - 2) * x

/-- Definitional unfolding of `pLaplacianPhi`. -/
lemma pLaplacianPhi_def (p x : ℝ) : pLaplacianPhi p x = |x| ^ (p - 2) * x := by
  rfl

/-- At $p = 2$, the nonlinearity $\Phi_2$ coincides with the identity map on $\mathbb{R}$. -/
@[simp, grind =]
theorem pLaplacianPhi_two (x : ℝ) : pLaplacianPhi 2 x = x := by
  simp [pLaplacianPhi]

/-- For every exponent $p \in \mathbb{R}$, $\Phi_p(0) = 0$. -/
@[simp, grind =]
theorem pLaplacianPhi_zero_right (p : ℝ) : pLaplacianPhi p 0 = 0 := by
  simp [pLaplacianPhi]

/-- Oddness of the $p$-Laplacian nonlinearity: $\Phi_p(-x) = -\Phi_p(x)$. -/
@[simp, grind =]
theorem pLaplacianPhi_neg (p x : ℝ) : pLaplacianPhi p (-x) = -pLaplacianPhi p x := by
  simp [pLaplacianPhi, mul_neg]

/-- Evaluation of $\Phi_p(x)$ on non-negative arguments $x \ge 0$ for $p \ge 2$:
$\Phi_p(x) = x^{p-1}$. -/
theorem pLaplacianPhi_of_nonneg {p x : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x) :
    pLaplacianPhi p x = x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [pLaplacianPhi_zero_right, Real.zero_rpow (by linarith)]
  · rw [pLaplacianPhi, abs_of_pos hx_pos]
    have h1 : x ^ (p - 2) * x = x ^ (p - 2) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hx_pos]
    congr 1
    ring

/-- Evaluation of $\Phi_p(x)$ on non-positive arguments $x \le 0$ for $p \ge 2$:
$\Phi_p(x) = -(-x)^{p-1}$. -/
theorem pLaplacianPhi_of_nonpos {p x : ℝ} (hp : 2 ≤ p) (hx : x ≤ 0) :
    pLaplacianPhi p x = -((-x) ^ (p - 1)) := by
  have hneg : 0 ≤ -x := neg_nonneg.mpr hx
  rw [← neg_neg (pLaplacianPhi p x), ← pLaplacianPhi_neg, pLaplacianPhi_of_nonneg hp hneg]

/-- Sign-magnitude representation $\Phi_p(x) = |x|^{p-1}\mathrm{sgn}(x)$ for $p \ge 2$. -/
theorem pLaplacianPhi_eq_abs_rpow_mul_sign {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    pLaplacianPhi p x = |x| ^ (p - 1) * Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [pLaplacianPhi_of_nonpos hp hx.le, abs_of_neg hx, Real.sign_of_neg hx, mul_neg_one]
  · simp
  · rw [pLaplacianPhi_of_nonneg hp hx.le, abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Magnitude identity $|\Phi_p(x)| = |x|^{p-1}$ for $p \ge 2$. -/
theorem abs_pLaplacianPhi {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    |pLaplacianPhi p x| = |x| ^ (p - 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [pLaplacianPhi_zero_right, abs_zero, Real.zero_rpow (by linarith)]
  · rw [pLaplacianPhi_eq_abs_rpow_mul_sign hp, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    rcases Real.sign_apply_eq_of_ne_zero x hx with hs | hs <;> simp [hs]

private lemma two_rpow_sub_two_mul_two (p : ℝ) : 2 ^ (p - 2) * (2 : ℝ) = 2 ^ (p - 1) := by
  have h1 : (2 : ℝ) ^ (p - 2) * 2 = 2 ^ (p - 2) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add two_pos]
  congr 1
  ring

private lemma two_rpow_sub_one_add_self (p : ℝ) :
    (2 : ℝ) ^ (p - 1) + 2 ^ (p - 1) = 2 ^ p := by
  have h : (2 : ℝ) ^ (p - 1) + 2 ^ (p - 1) = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    ring
  rw [h, ← Real.rpow_add two_pos]
  congr 1
  ring

/-- First inequality in the $p$-Laplacian difference bound: for $p \ge 2$ and $x, y \in \mathbb{R}$,
$|\Phi_p(x - y)| \le (|x| + |y|)^{p-1}$. -/
theorem abs_pLaplacianPhi_sub_le_add_rpow {p : ℝ} (hp : 2 ≤ p) (x y : ℝ) :
    |pLaplacianPhi p (x - y)| ≤ (|x| + |y|) ^ (p - 1) := by
  rw [abs_pLaplacianPhi hp]
  exact Real.rpow_le_rpow (abs_nonneg (x - y)) (abs_sub x y) (by linarith)

/-- Second inequality in the $p$-Laplacian difference bound, deduced from the convexity of
$t \mapsto t^{p-1}$ on $[0, \infty)$ for $p \ge 2$:
$(|x| + |y|)^{p-1} \le 2^{p-2} (|x|^{p-1} + |y|^{p-1})$. -/
theorem add_abs_rpow_le_two_rpow_mul_add {p : ℝ} (hp : 2 ≤ p) (x y : ℝ) :
    (|x| + |y|) ^ (p - 1) ≤ 2 ^ (p - 2) * (|x| ^ (p - 1) + |y| ^ (p - 1)) := by
  have hconv := (convexOn_rpow (by linarith : 1 ≤ p - 1)).2
    (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
  simp only [smul_eq_mul] at hconv
  have hmid : (1 / 2 : ℝ) * |x| + 1 / 2 * |y| = (|x| + |y|) / 2 := by ring
  rw [hmid, Real.div_rpow (by positivity) zero_le_two] at hconv
  have h2pos : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos two_pos _
  have hmul := (div_le_iff₀ h2pos).mp hconv
  have hrhs : (1 / 2 * |x| ^ (p - 1) + 1 / 2 * |y| ^ (p - 1)) * 2 ^ (p - 1) =
      2 ^ (p - 2) * (|x| ^ (p - 1) + |y| ^ (p - 1)) := by
    rw [← two_rpow_sub_two_mul_two p]
    ring
  linarith

/-- Third inequality in the $p$-Laplacian difference bound: for $p \ge 2$ and
$\max(|x|, |y|) \le z$, $2^{p-2} (|x|^{p-1} + |y|^{p-1}) \le 2^{p-1} z^{p-1}$. -/
theorem two_rpow_mul_add_abs_rpow_le {p x y z : ℝ} (hp : 2 ≤ p) (hxz : max |x| |y| ≤ z) :
    2 ^ (p - 2) * (|x| ^ (p - 1) + |y| ^ (p - 1)) ≤ 2 ^ (p - 1) * z ^ (p - 1) := by
  have hx : |x| ^ (p - 1) ≤ z ^ (p - 1) :=
    Real.rpow_le_rpow (abs_nonneg x) ((le_max_left _ _).trans hxz) (by linarith)
  have hy : |y| ^ (p - 1) ≤ z ^ (p - 1) :=
    Real.rpow_le_rpow (abs_nonneg y) ((le_max_right _ _).trans hxz) (by linarith)
  have hsum : |x| ^ (p - 1) + |y| ^ (p - 1) ≤ 2 * z ^ (p - 1) := by linarith
  calc
    2 ^ (p - 2) * (|x| ^ (p - 1) + |y| ^ (p - 1))
      ≤ 2 ^ (p - 2) * (2 * z ^ (p - 1)) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_two _)
    _ = (2 ^ (p - 2) * 2) * z ^ (p - 1) := by ring
    _ = 2 ^ (p - 1) * z ^ (p - 1) := by rw [two_rpow_sub_two_mul_two]

/-- Combined $p$-Laplacian difference bound: for $p \ge 2$ and $\max(|x|, |y|) \le z$,
$|\Phi_p(x - y)| \le 2^{p-1} z^{p-1}$. -/
theorem abs_pLaplacianPhi_sub_le_two_rpow {p x y z : ℝ} (hp : 2 ≤ p) (hxz : max |x| |y| ≤ z) :
    |pLaplacianPhi p (x - y)| ≤ 2 ^ (p - 1) * z ^ (p - 1) :=
  (abs_pLaplacianPhi_sub_le_add_rpow hp x y).trans <|
    (add_abs_rpow_le_two_rpow_mul_add hp x y).trans <|
      two_rpow_mul_add_abs_rpow_le hp hxz

/-- Derivative of $\Phi_p$ on $\mathbb{R}$ for $p > 2$: at every $x \in \mathbb{R}$ (including
$x = 0$), $\Phi_p$ has derivative $(p - 1)|x|^{p-2}$. -/
theorem hasDerivAt_pLaplacianPhi {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (pLaplacianPhi p) ((p - 1) * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (p - 1)) ((p - 1) * (-x) ^ (p - 1 - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl hnx.ne')
    have hcomp : HasDerivAt (fun y : ℝ ↦ -((-y) ^ (p - 1)))
        (-(((p - 1) * (-x) ^ (p - 1 - 1)) * (-1))) x :=
      (hpow.comp x (hasDerivAt_neg x)).neg
    have heq : (fun y : ℝ ↦ -((-y) ^ (p - 1))) =ᶠ[𝓝 x] pLaplacianPhi p := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (pLaplacianPhi_of_nonpos hp.le hy.le).symm
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]
    ring
  · rw [abs_zero, Real.zero_rpow (by linarith : p - 2 ≠ 0), mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h1 := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [abs_zero, Real.zero_rpow (by linarith)] at h1
    refine htend.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, smul_eq_mul, pLaplacianPhi]
    rw [mul_zero, sub_zero, mul_comm (|t| ^ (p - 2)) t, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  · have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (p - 1)) ((p - 1) * x ^ (p - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have heq : (fun y : ℝ ↦ y ^ (p - 1)) =ᶠ[𝓝 x] pLaplacianPhi p := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (pLaplacianPhi_of_nonneg hp.le hy.le).symm
    refine (hpow.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]

/-- Continuity of the $p$-Laplacian nonlinearity $\Phi_p$ on $\mathbb{R}$ for $p \ge 2$. -/
theorem continuous_pLaplacianPhi {p : ℝ} (hp : 2 ≤ p) : Continuous (pLaplacianPhi p) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simpa only [funext pLaplacianPhi_two] using continuous_id'
  · exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pLaplacianPhi hp' x).continuousAt

/-- Local Lipschitz continuity of $\Phi_p$ on $[-R, R]$ with Lipschitz constant
$(p - 1) R^{p-2}$ for $p \ge 2$ and $R \ge 0$. -/
theorem lipschitzOnWith_pLaplacianPhi {p R : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal ((p - 1) * R ^ (p - 2)))
      (pLaplacianPhi p) (Icc (-R) R) := by
  have hC_nn : 0 ≤ (p - 1) * R ^ (p - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hR _)
  rcases eq_or_lt_of_le hp with rfl | hp'
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.coe_toNNReal _ hC_nn]
    simp only [pLaplacianPhi_two, sub_self, Real.rpow_zero, mul_one]
    linarith
  · refine (convex_Icc (-R) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (hasDerivAt_pLaplacianPhi hp' x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC_nn, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg x) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (by linarith)) (by linarith)

/-- Mean-value local Lipschitz estimate for $\Phi_p$ on $[-R, R]$: for $p \ge 2$, $R \ge 0$, and
$|a| \le R$, $|b| \le R$, $|\Phi_p(a) - \Phi_p(b)| \le (p - 1) R^{p-2} |a - b|$. -/
theorem abs_pLaplacianPhi_sub_pLaplacianPhi_le {p R a b : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |pLaplacianPhi p a - pLaplacianPhi p b| ≤ (p - 1) * R ^ (p - 2) * |a - b| := by
  have hC_nn : 0 ≤ (p - 1) * R ^ (p - 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hR _)
  have h := (lipschitzOnWith_pLaplacianPhi hp hR).dist_le_mul a (abs_le.mp ha) b (abs_le.mp hb)
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC_nn] at h

/-! ### Semi-Discrete Spatial Operators on $c_0 = C_0(\mathbb{N}, \mathbb{R})$ -/

/-- Prepend a boundary value $\psi_0 \in \mathbb{R}$ at grid node $0$ to an interior sequence
$u \in C_0(\mathbb{N}, \mathbb{R})$ indexed so that $u_j$ represents grid node $j + 1$. -/
def extendBoundary (ψ₀ : ℝ) (u : C₀(ℕ, ℝ)) : ℕ → ℝ
  | 0 => ψ₀
  | k + 1 => u k

/-- Definitional unfolding of `extendBoundary`. -/
lemma extendBoundary_def (ψ₀ : ℝ) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    extendBoundary ψ₀ u j = match j with | 0 => ψ₀ | k + 1 => u k := by
  rfl

/-- At grid node $0$, `extendBoundary ψ₀ u` takes the boundary value $\psi_0$. -/
@[simp, grind =]
theorem extendBoundary_zero (ψ₀ : ℝ) (u : C₀(ℕ, ℝ)) :
    extendBoundary ψ₀ u 0 = ψ₀ := by
  rfl

/-- At interior grid node $k + 1$, `extendBoundary ψ₀ u` evaluates to $u_k$. -/
@[simp, grind =]
theorem extendBoundary_succ (ψ₀ : ℝ) (u : C₀(ℕ, ℝ)) (k : ℕ) :
    extendBoundary ψ₀ u (k + 1) = u k := by
  rfl

/-- Pointwise bound on `extendBoundary ψ₀ u` in terms of $|\psi_0|$ and $\|u\|_{c_0}$. -/
theorem abs_extendBoundary_le (ψ₀ : ℝ) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    |extendBoundary ψ₀ u j| ≤ max |ψ₀| ‖u‖ := by
  cases j with
  | zero => exact le_max_left _ _
  | succ k =>
    simpa only [extendBoundary_succ, Real.norm_eq_abs] using
      (ZeroAtInftyContinuousMap.norm_coe_le_norm u k).trans (le_max_right |ψ₀| ‖u‖)

/-- Pointwise difference bound for `extendBoundary` at two boundary values and two sequences in
$C_0(\mathbb{N}, \mathbb{R})$. -/
theorem abs_extendBoundary_sub_le (ψ₁ ψ₂ : ℝ) (u v : C₀(ℕ, ℝ)) (j : ℕ) :
    |extendBoundary ψ₁ u j - extendBoundary ψ₂ v j| ≤ max |ψ₁ - ψ₂| ‖u - v‖ := by
  cases j with
  | zero => exact le_max_left _ _
  | succ k =>
    have hle : |u k - v k| ≤ ‖u - v‖ := by
      rw [← sub_apply u v k, ← Real.norm_eq_abs]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (u - v) k
    simpa only [extendBoundary_succ] using hle.trans (le_max_right _ _)

private lemma tendsto_nat_add_one_atTop :
    Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- Semi-discrete initial sequence $\boldsymbol{\varphi} = (\varphi(j + 1))_{j \in \mathbb{N}}$ in
$C_0(\mathbb{N}, \mathbb{R})$, returning $0$ when the grid samples do not vanish at infinity. -/
noncomputable def discreteInitialData (φ : ℝ → ℝ) : C₀(ℕ, ℝ) := by
  classical
  exact if h : Tendsto (fun j : ℕ ↦ φ ((j : ℝ) + 1)) atTop (𝓝 0) then
    ZeroAtInftyContinuousMap.mkOfDiscrete (fun j : ℕ ↦ φ ((j : ℝ) + 1))
      (Nat.cofinite_eq_atTop.symm ▸ h)
  else 0

/-- Unfolding of `discreteInitialData`. -/
lemma discreteInitialData_def (φ : ℝ → ℝ)
    [Decidable (Tendsto (fun j : ℕ ↦ φ ((j : ℝ) + 1)) atTop (𝓝 0))] :
    discreteInitialData φ =
      if h : Tendsto (fun j : ℕ ↦ φ ((j : ℝ) + 1)) atTop (𝓝 0) then
        ZeroAtInftyContinuousMap.mkOfDiscrete (fun j : ℕ ↦ φ ((j : ℝ) + 1))
          (Nat.cofinite_eq_atTop.symm ▸ h)
      else 0 := by
  unfold discreteInitialData
  congr

/-- Coordinate evaluation of `discreteInitialData φ` when the sequence $j \mapsto \varphi(j + 1)$
tends to $0$. -/
theorem discreteInitialData_apply_of_tendsto_seq {φ : ℝ → ℝ}
    (hφ : Tendsto (fun j : ℕ ↦ φ ((j : ℝ) + 1)) atTop (𝓝 0)) (j : ℕ) :
    discreteInitialData φ j = φ ((j : ℝ) + 1) := by
  classical
  rw [discreteInitialData_def, dite_eq_left_of_eq_true (eq_true hφ),
    ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Coordinate evaluation of `discreteInitialData φ` when $\varphi(x) \to 0$ as $x \to \infty$. -/
theorem discreteInitialData_apply {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝 0)) (j : ℕ) :
    discreteInitialData φ j = φ ((j : ℝ) + 1) :=
  discreteInitialData_apply_of_tendsto_seq (hφ.comp tendsto_nat_add_one_atTop) j

/-- Coordinate $j \in \mathbb{N}$ (corresponding to spatial node $n = j + 1$) of the central
difference $p$-Laplacian operator:
$r(t, j + \tfrac{3}{2})\,\Phi_p(u_{j+1} - u_j) -
r(t, j + \tfrac{1}{2})\,\Phi_p(u_j - \widetilde{u}_j)$, where $\widetilde{u}_0 = \psi(t)$ and
$\widetilde{u}_{k+1} = u_k$. -/
noncomputable def discretePLaplacianCoord (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (t : ℝ) (u : C₀(ℕ, ℝ)) (j : ℕ) : ℝ :=
  r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
    r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j)

/-- Definitional unfolding of `discretePLaplacianCoord`. -/
lemma discretePLaplacianCoord_def (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (t : ℝ) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    discretePLaplacianCoord p r ψ t u j =
      r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
        r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j) := by
  rfl

/-- At the boundary-adjacent interior index $j = 0$ (spatial node $x = 1$), the backward difference
uses the Dirichlet datum $\psi(t)$ at $x = 0$. -/
theorem discretePLaplacianCoord_zero (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (t : ℝ) (u : C₀(ℕ, ℝ)) :
    discretePLaplacianCoord p r ψ t u 0 =
      r (t, 3 / 2) * pLaplacianPhi p (u 1 - u 0) -
        r (t, 1 / 2) * pLaplacianPhi p (u 0 - ψ t) := by
  simp [discretePLaplacianCoord]

/-- At interior index $j = m + 1$ (spatial node $x = m + 2 \ge 2$), `discretePLaplacianCoord`
involves only the interior unknowns $u_m, u_{m+1}, u_{m+2}$. -/
theorem discretePLaplacianCoord_succ (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (t : ℝ) (u : C₀(ℕ, ℝ)) (m : ℕ) :
    discretePLaplacianCoord p r ψ t u (m + 1) =
      r (t, ((m + 1 : ℕ) : ℝ) + 3 / 2) * pLaplacianPhi p (u (m + 2) - u (m + 1)) -
        r (t, ((m + 1 : ℕ) : ℝ) + 1 / 2) * pLaplacianPhi p (u (m + 1) - u m) := by
  simp [discretePLaplacianCoord]

/-- For $p = 2$ and unit diffusivity $r \equiv 1$, the semi-discrete $p$-Laplacian coordinate
reduces to the standard second central difference $u_{j+1} - 2 u_j + \widetilde{u}_j$. -/
theorem discretePLaplacianCoord_two_const_one (ψ : ℝ → ℝ) (t : ℝ) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    discretePLaplacianCoord 2 (fun _ ↦ 1) ψ t u j =
      u (j + 1) - 2 * u j + extendBoundary (ψ t) u j := by
  simp only [discretePLaplacianCoord, pLaplacianPhi_two]
  ring

/-- For $p \ge 2$ and $r(t, \cdot)$ bounded on $[0, \infty)$, the semi-discrete $p$-Laplacian
coordinates of every $u \in C_0(\mathbb{N}, \mathbb{R})$ converge to $0$ as $j \to \infty$. -/
theorem tendsto_discretePLaplacianCoord_zero {p : ℝ} (hp : 2 ≤ p) {r : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    {t : ℝ} (hr : ∃ B, ∀ x ≥ 0, |r (t, x)| ≤ B) (u : C₀(ℕ, ℝ)) :
    Tendsto (discretePLaplacianCoord p r ψ t u) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hr
  set B' : ℝ := max B 0
  have hu : Tendsto (fun j : ℕ ↦ u j) atTop (𝓝 0) :=
    Nat.cofinite_eq_atTop ▸ u.tendsto_cofinite
  have hu_succ : Tendsto (fun j : ℕ ↦ u (j + 1)) atTop (𝓝 0) :=
    hu.comp (tendsto_add_atTop_nat 1)
  have hu_ext : Tendsto (fun j : ℕ ↦ extendBoundary (ψ t) u j) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp (by simpa only [extendBoundary_succ] using hu)
  have hphi_cont := continuous_pLaplacianPhi hp
  have hphi_fwd : Tendsto (fun j : ℕ ↦ |pLaplacianPhi p (u (j + 1) - u j)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ pLaplacianPhi p (u (j + 1) - u j)) atTop (𝓝 0) := by
      have h0 : pLaplacianPhi p (0 - 0) = 0 := by simp
      exact h0 ▸ (hphi_cont.continuousAt (x := 0 - 0)).tendsto.comp (hu_succ.sub hu)
    simpa only [Real.norm_eq_abs, norm_zero] using h1.norm
  have hphi_bwd :
      Tendsto (fun j : ℕ ↦ |pLaplacianPhi p (u j - extendBoundary (ψ t) u j)|) atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun j : ℕ ↦ pLaplacianPhi p (u j - extendBoundary (ψ t) u j)) atTop (𝓝 0) := by
      have h0 : pLaplacianPhi p (0 - 0) = 0 := by simp
      exact h0 ▸ (hphi_cont.continuousAt (x := 0 - 0)).tendsto.comp (hu.sub hu_ext)
    simpa only [Real.norm_eq_abs, norm_zero] using h1.norm
  have hmaj : Tendsto (fun j : ℕ ↦
      B' * |pLaplacianPhi p (u (j + 1) - u j)| +
        B' * |pLaplacianPhi p (u j - extendBoundary (ψ t) u j)|) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hphi_fwd.const_mul B').add (hphi_bwd.const_mul B')
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj
  rw [Real.norm_eq_abs, discretePLaplacianCoord]
  have hr1 : |r (t, (j : ℝ) + 3 / 2)| ≤ B' :=
    (hB ((j : ℝ) + 3 / 2) (by positivity)).trans (le_max_left B 0)
  have hr2 : |r (t, (j : ℝ) + 1 / 2)| ≤ B' :=
    (hB ((j : ℝ) + 1 / 2) (by positivity)).trans (le_max_left B 0)
  calc
    |r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
        r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j)|
      ≤ |r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j)| +
          |r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j)| :=
        abs_sub _ _
    _ = |r (t, (j : ℝ) + 3 / 2)| * |pLaplacianPhi p (u (j + 1) - u j)| +
          |r (t, (j : ℝ) + 1 / 2)| * |pLaplacianPhi p (u j - extendBoundary (ψ t) u j)| := by
        rw [abs_mul, abs_mul]
    _ ≤ B' * |pLaplacianPhi p (u (j + 1) - u j)| +
          B' * |pLaplacianPhi p (u j - extendBoundary (ψ t) u j)| :=
        add_le_add (mul_le_mul_of_nonneg_right hr1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hr2 (abs_nonneg _))

/-- The semi-discrete $p$-Laplacian operator $\mathbf{\Lambda}^p : \mathbb{R} \times
C_0(\mathbb{N}, \mathbb{R}) \to C_0(\mathbb{N}, \mathbb{R})$, returning $0$ outside the domain where
its coordinate sequence tends to $0$. -/
noncomputable def discretePLaplacian (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (tu : ℝ × C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) := by
  classical
  exact if h : Tendsto (discretePLaplacianCoord p r ψ tu.1 tu.2) atTop (𝓝 0) then
    ZeroAtInftyContinuousMap.mkOfDiscrete (discretePLaplacianCoord p r ψ tu.1 tu.2)
      (Nat.cofinite_eq_atTop.symm ▸ h)
  else 0

/-- Unfolding of `discretePLaplacian`. -/
lemma discretePLaplacian_def (p : ℝ) (r : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (tu : ℝ × C₀(ℕ, ℝ))
    [Decidable (Tendsto (discretePLaplacianCoord p r ψ tu.1 tu.2) atTop (𝓝 0))] :
    discretePLaplacian p r ψ tu =
      if h : Tendsto (discretePLaplacianCoord p r ψ tu.1 tu.2) atTop (𝓝 0) then
        ZeroAtInftyContinuousMap.mkOfDiscrete (discretePLaplacianCoord p r ψ tu.1 tu.2)
          (Nat.cofinite_eq_atTop.symm ▸ h)
      else 0 := by
  unfold discretePLaplacian
  congr

/-- Coordinate evaluation of `discretePLaplacian` when $p \ge 2$ and $r(t, \cdot)$ is bounded on
$[0, \infty)$. -/
theorem discretePLaplacian_apply {p : ℝ} (hp : 2 ≤ p) {r : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    {tu : ℝ × C₀(ℕ, ℝ)} (hr : ∃ B, ∀ x ≥ 0, |r (tu.1, x)| ≤ B) (j : ℕ) :
    discretePLaplacian p r ψ tu j = discretePLaplacianCoord p r ψ tu.1 tu.2 j := by
  classical
  have ht := tendsto_discretePLaplacianCoord_zero hp ψ hr tu.2
  rw [discretePLaplacian_def, dite_eq_left_of_eq_true (eq_true ht),
    ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Semi-discrete forcing sequence $\mathbf{F}(t) = (F(t, j + 1))_{j \in \mathbb{N}}$ in
$C_0(\mathbb{N}, \mathbb{R})$, returning $0$ when the spatial samples do not tend to $0$. -/
noncomputable def semiDiscreteForcing (F : ℝ × ℝ → ℝ) (t : ℝ) : C₀(ℕ, ℝ) := by
  classical
  exact if h : Tendsto (fun j : ℕ ↦ F (t, (j : ℝ) + 1)) atTop (𝓝 0) then
    ZeroAtInftyContinuousMap.mkOfDiscrete (fun j : ℕ ↦ F (t, (j : ℝ) + 1))
      (Nat.cofinite_eq_atTop.symm ▸ h)
  else 0

/-- Unfolding of `semiDiscreteForcing`. -/
lemma semiDiscreteForcing_def (F : ℝ × ℝ → ℝ) (t : ℝ)
    [Decidable (Tendsto (fun j : ℕ ↦ F (t, (j : ℝ) + 1)) atTop (𝓝 0))] :
    semiDiscreteForcing F t =
      if h : Tendsto (fun j : ℕ ↦ F (t, (j : ℝ) + 1)) atTop (𝓝 0) then
        ZeroAtInftyContinuousMap.mkOfDiscrete (fun j : ℕ ↦ F (t, (j : ℝ) + 1))
          (Nat.cofinite_eq_atTop.symm ▸ h)
      else 0 := by
  unfold semiDiscreteForcing
  congr

/-- Coordinate evaluation of `semiDiscreteForcing F t` when $j \mapsto F(t, j + 1)$ tends to $0$. -/
theorem semiDiscreteForcing_apply_of_tendsto_seq {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : Tendsto (fun j : ℕ ↦ F (t, (j : ℝ) + 1)) atTop (𝓝 0)) (j : ℕ) :
    semiDiscreteForcing F t j = F (t, (j : ℝ) + 1) := by
  classical
  rw [semiDiscreteForcing_def, dite_eq_left_of_eq_true (eq_true hF),
    ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Coordinate evaluation of `semiDiscreteForcing F t` when $F(t, x) \to 0$ as $x \to \infty$. -/
theorem semiDiscreteForcing_apply {F : ℝ × ℝ → ℝ} {t : ℝ}
    (hF : Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) (j : ℕ) :
    semiDiscreteForcing F t j = F (t, (j : ℝ) + 1) :=
  semiDiscreteForcing_apply_of_tendsto_seq (hF.comp tendsto_nat_add_one_atTop) j

/-- Combined semi-discrete right-hand side
$\mathbf{f}^p(t, u) = \mathbf{\Lambda}^p(t, u) + \mathbf{F}(t)$ on
$\mathbb{R} \times C_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def semiDiscreteRHS (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (tu : ℝ × C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  discretePLaplacian p r ψ tu + semiDiscreteForcing F tu.1

/-- Definitional unfolding of `semiDiscreteRHS`. -/
lemma semiDiscreteRHS_def (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (tu : ℝ × C₀(ℕ, ℝ)) :
    semiDiscreteRHS p r F ψ tu = discretePLaplacian p r ψ tu + semiDiscreteForcing F tu.1 := by
  rfl

/-- Coordinate evaluation of `semiDiscreteRHS` when $p \ge 2$, $r(t, \cdot)$ is bounded on
$[0, \infty)$, and $F(t, x) \to 0$ as $x \to \infty$. -/
theorem semiDiscreteRHS_apply {p : ℝ} (hp : 2 ≤ p) {r F : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    {tu : ℝ × C₀(ℕ, ℝ)} (hr : ∃ B, ∀ x ≥ 0, |r (tu.1, x)| ≤ B)
    (hF : Tendsto (fun x : ℝ ↦ F (tu.1, x)) atTop (𝓝 0)) (j : ℕ) :
    semiDiscreteRHS p r F ψ tu j =
      discretePLaplacianCoord p r ψ tu.1 tu.2 j + F (tu.1, (j : ℝ) + 1) := by
  rw [semiDiscreteRHS_def, add_apply, discretePLaplacian_apply hp ψ hr j,
    semiDiscreteForcing_apply hF j]

/-! ### Uniform Continuity and Coordinate-Tail Growth Bounds on $[0, T] \times \overline{B}$ -/

private lemma exists_nonneg_abs_le_of_isBounded_strip {T : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Bornology.IsBounded (g '' (Icc 0 T ×ˢ Ici 0))) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x ≥ 0, |g (t, x)| ≤ M := by
  obtain ⟨C, hC⟩ := hg.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right C 0, fun t ht x hx ↦ ?_⟩
  have hmem : g (t, x) ∈ closedBall (0 : ℝ) C := hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma exists_nonneg_abs_le_of_continuousOn_Icc {T : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 T)) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, |ψ t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hψ).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hmem : ψ t ∈ closedBall (0 : ℝ) C := hC ⟨t, ht, rfl⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hmem
  exact hmem.trans (le_max_left C 0)

private lemma flux_term_sub_le {p R Mr : ℝ} (hp : 2 ≤ p) (hR : 0 ≤ R)
    {r_t : ℝ} (r_s : ℝ) {d₁ d₂ : ℝ} (hr_t : |r_t| ≤ Mr) (hd₁ : |d₁| ≤ R) (hd₂ : |d₂| ≤ R) :
    |r_t * pLaplacianPhi p d₁ - r_s * pLaplacianPhi p d₂| ≤
      Mr * ((p - 1) * R ^ (p - 2) * |d₁ - d₂|) + |r_t - r_s| * R ^ (p - 1) := by
  have hsplit : r_t * pLaplacianPhi p d₁ - r_s * pLaplacianPhi p d₂ =
      r_t * (pLaplacianPhi p d₁ - pLaplacianPhi p d₂) +
        (r_t - r_s) * pLaplacianPhi p d₂ := by ring
  have hlip := abs_pLaplacianPhi_sub_pLaplacianPhi_le hp hR hd₁ hd₂
  have hmag : |pLaplacianPhi p d₂| ≤ R ^ (p - 1) := by
    rw [abs_pLaplacianPhi hp]
    exact Real.rpow_le_rpow (abs_nonneg d₂) hd₂ (by linarith)
  calc
    |r_t * pLaplacianPhi p d₁ - r_s * pLaplacianPhi p d₂|
      = |r_t * (pLaplacianPhi p d₁ - pLaplacianPhi p d₂) +
          (r_t - r_s) * pLaplacianPhi p d₂| := by rw [hsplit]
    _ ≤ |r_t * (pLaplacianPhi p d₁ - pLaplacianPhi p d₂)| +
          |(r_t - r_s) * pLaplacianPhi p d₂| := abs_add_le _ _
    _ = |r_t| * |pLaplacianPhi p d₁ - pLaplacianPhi p d₂| +
          |r_t - r_s| * |pLaplacianPhi p d₂| := by rw [abs_mul, abs_mul]
    _ ≤ Mr * ((p - 1) * R ^ (p - 2) * |d₁ - d₂|) + |r_t - r_s| * R ^ (p - 1) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hmag (abs_nonneg _))
      exact mul_le_mul hr_t hlip (abs_nonneg _) ((abs_nonneg r_t).trans hr_t)

private lemma uniformContinuousOn_semiDiscreteForcing {T β : ℝ} (φ₀ : C₀(ℕ, ℝ))
    {F : ℝ × ℝ → ℝ} (hF_uc : UniformContinuousOn F (Icc 0 T ×ˢ Ici 0))
    (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    UniformContinuousOn (fun tu : ℝ × C₀(ℕ, ℝ) ↦ semiDiscreteForcing F tu.1)
      (Icc 0 T ×ˢ closedBall φ₀ β) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hF_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun tu₁ htu₁ tu₂ htu₂ hdist ↦ ?_⟩
  have ht₁ : tu₁.1 ∈ Icc 0 T := htu₁.1
  have ht₂ : tu₂.1 ∈ Icc 0 T := htu₂.1
  have hts : dist tu₁.1 tu₂.1 < δ := (le_max_left _ _).trans_lt hdist
  rw [dist_eq_norm]
  refine ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun j ↦ ?_).trans_lt
    (half_lt_self hε)
  have hx_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hd_pair : dist (tu₁.1, (j : ℝ) + 1) (tu₂.1, (j : ℝ) + 1) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hts
  have hFj := hδ (tu₁.1, (j : ℝ) + 1) ⟨ht₁, hx_nn⟩ (tu₂.1, (j : ℝ) + 1) ⟨ht₂, hx_nn⟩ hd_pair
  rw [Real.dist_eq] at hFj
  rw [Real.norm_eq_abs, sub_apply, semiDiscreteForcing_apply (hF_tendsto tu₁.1 ht₁) j,
    semiDiscreteForcing_apply (hF_tendsto tu₂.1 ht₂) j]
  exact hFj.le

private lemma uniformContinuousOn_discretePLaplacian {T p β : ℝ} (hp : 2 ≤ p)
    (φ₀ : C₀(ℕ, ℝ)) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 T))
    {r : ℝ × ℝ → ℝ} (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0))) :
    UniformContinuousOn (discretePLaplacian p r ψ) (Icc 0 T ×ˢ closedBall φ₀ β) := by
  obtain ⟨Mr, hMr_nn, hMr⟩ := exists_nonneg_abs_le_of_isBounded_strip hr_bdd
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_nonneg_abs_le_of_continuousOn_Icc hψ
  have hψ_uc : UniformContinuousOn ψ (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ
  set B₀ : ℝ := max Mψ (‖φ₀‖ + β)
  have hB₀_nn : 0 ≤ B₀ := hMψ_nn.trans (le_max_left _ _)
  set R : ℝ := 2 * B₀
  have hR_nn : 0 ≤ R := by positivity
  set K₁ : ℝ := 2 * Mr * (p - 1) * R ^ (p - 2) + 1
  have hK₁_pos : 0 < K₁ := by
    have : 0 ≤ 2 * Mr * (p - 1) * R ^ (p - 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMr_nn) (by linarith))
        (Real.rpow_nonneg hR_nn _)
    linarith
  set K₂ : ℝ := 2 * R ^ (p - 1) + 1
  have hK₂_pos : 0 < K₂ := by
    have : 0 ≤ 2 * R ^ (p - 1) := mul_nonneg zero_le_two (Real.rpow_nonneg hR_nn _)
    linarith
  have hball_norm : ∀ u ∈ closedBall φ₀ β, ‖u‖ ≤ B₀ := fun u hu ↦ by
    have hd : ‖u - φ₀‖ ≤ β := by rwa [mem_closedBall, dist_eq_norm] at hu
    have htri : ‖u‖ ≤ ‖φ₀‖ + ‖u - φ₀‖ := norm_le_insert' u φ₀
    exact (htri.trans (by linarith)).trans (le_max_right Mψ _)
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hr_uc hψ_uc
  obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := hr_uc (ε / (4 * K₂)) (div_pos hε (by positivity))
  obtain ⟨δ_ψ, hδ_ψ_pos, hδ_ψ⟩ := hψ_uc (ε / (4 * K₁)) (div_pos hε (by positivity))
  set δ_u : ℝ := ε / (8 * K₁)
  have hδ_u_pos : 0 < δ_u := div_pos hε (by positivity)
  set δ : ℝ := min δ_u (min δ_r δ_ψ)
  have hδ_pos : 0 < δ := lt_min hδ_u_pos (lt_min hδ_r_pos hδ_ψ_pos)
  refine ⟨δ, hδ_pos, fun tu₁ htu₁ tu₂ htu₂ hdist ↦ ?_⟩
  rcases tu₁ with ⟨t, u⟩
  rcases tu₂ with ⟨s, v⟩
  have ht : t ∈ Icc 0 T := htu₁.1
  have hs : s ∈ Icc 0 T := htu₂.1
  have hu_B₀ : ‖u‖ ≤ B₀ := hball_norm u htu₁.2
  have hv_B₀ : ‖v‖ ≤ B₀ := hball_norm v htu₂.2
  have hts_lt : dist t s < min δ_r δ_ψ :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have huv_lt : ‖u - v‖ < δ_u := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hψ_diff : |ψ t - ψ s| ≤ ε / (4 * K₁) := by
    have h := hδ_ψ t ht s hs (hts_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h
    exact h.le
  have hr_diff : ∀ x ≥ 0, |r (t, x) - r (s, x)| ≤ ε / (4 * K₂) := fun x hx ↦ by
    have hd : dist (t, x) (s, x) < δ_r := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hts_lt.trans_le (min_le_left _ _)
    have h := hδ_r (t, x) ⟨ht, hx⟩ (s, x) ⟨hs, hx⟩ hd
    rw [Real.dist_eq] at h
    exact h.le
  rw [dist_eq_norm]
  have h34 : 3 * ε / 4 < ε := by linarith
  refine ((ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun j ↦ ?_).trans_lt h34
  rw [Real.norm_eq_abs, sub_apply,
    discretePLaplacian_apply hp ψ (tu := (t, u)) ⟨Mr, hMr t ht⟩ j,
    discretePLaplacian_apply hp ψ (tu := (s, v)) ⟨Mr, hMr s hs⟩ j]
  dsimp only
  have hu_coord : ∀ k : ℕ, |u k| ≤ B₀ := fun k ↦
    (Real.norm_eq_abs (u k) ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm u k).trans hu_B₀
  have hv_coord : ∀ k : ℕ, |v k| ≤ B₀ := fun k ↦
    (Real.norm_eq_abs (v k) ▸ ZeroAtInftyContinuousMap.norm_coe_le_norm v k).trans hv_B₀
  have hu_ext_B₀ : |extendBoundary (ψ t) u j| ≤ B₀ :=
    (abs_extendBoundary_le (ψ t) u j).trans (max_le ((hMψ t ht).trans (le_max_left _ _)) hu_B₀)
  have hv_ext_B₀ : |extendBoundary (ψ s) v j| ≤ B₀ :=
    (abs_extendBoundary_le (ψ s) v j).trans (max_le ((hMψ s hs).trans (le_max_left _ _)) hv_B₀)
  have hd_fwd_u : |u (j + 1) - u j| ≤ R :=
    (abs_sub _ _).trans (by dsimp only [R]; linarith [hu_coord (j + 1), hu_coord j])
  have hd_fwd_v : |v (j + 1) - v j| ≤ R :=
    (abs_sub _ _).trans (by dsimp only [R]; linarith [hv_coord (j + 1), hv_coord j])
  have hd_bwd_u : |u j - extendBoundary (ψ t) u j| ≤ R :=
    (abs_sub _ _).trans (by dsimp only [R]; linarith [hu_coord j, hu_ext_B₀])
  have hd_bwd_v : |v j - extendBoundary (ψ s) v j| ≤ R :=
    (abs_sub _ _).trans (by dsimp only [R]; linarith [hv_coord j, hv_ext_B₀])
  have hsub_coord : ∀ k : ℕ, |u k - v k| ≤ ‖u - v‖ := fun k ↦ by
    rw [← sub_apply u v k, ← Real.norm_eq_abs]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm (u - v) k
  have hdiff_fwd : |(u (j + 1) - u j) - (v (j + 1) - v j)| ≤ 2 * ‖u - v‖ + |ψ t - ψ s| := by
    have h1 : (u (j + 1) - u j) - (v (j + 1) - v j) = (u (j + 1) - v (j + 1)) - (u j - v j) := by
      ring
    rw [h1]
    have h2 := (abs_sub (u (j + 1) - v (j + 1)) (u j - v j)).trans
      (add_le_add (hsub_coord (j + 1)) (hsub_coord j))
    linarith [abs_nonneg (ψ t - ψ s)]
  have hdiff_bwd :
      |(u j - extendBoundary (ψ t) u j) - (v j - extendBoundary (ψ s) v j)| ≤
        2 * ‖u - v‖ + |ψ t - ψ s| := by
    have h1 : (u j - extendBoundary (ψ t) u j) - (v j - extendBoundary (ψ s) v j) =
        (u j - v j) - (extendBoundary (ψ t) u j - extendBoundary (ψ s) v j) := by ring
    rw [h1]
    have hext := abs_extendBoundary_sub_le (ψ t) (ψ s) u v j
    have hext' : max |ψ t - ψ s| ‖u - v‖ ≤ |ψ t - ψ s| + ‖u - v‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have h2 := (abs_sub (u j - v j) (extendBoundary (ψ t) u j - extendBoundary (ψ s) v j)).trans
      (add_le_add (hsub_coord j) (hext.trans hext'))
    linarith
  have hflux1 := flux_term_sub_le hp hR_nn (r (s, (j : ℝ) + 3 / 2))
    (hMr t ht ((j : ℝ) + 3 / 2) (by positivity)) hd_fwd_u hd_fwd_v
  have hflux2 := flux_term_sub_le hp hR_nn (r (s, (j : ℝ) + 1 / 2))
    (hMr t ht ((j : ℝ) + 1 / 2) (by positivity)) hd_bwd_u hd_bwd_v
  have hsplit_coord :
      discretePLaplacianCoord p r ψ t u j - discretePLaplacianCoord p r ψ s v j =
        (r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
          r (s, (j : ℝ) + 3 / 2) * pLaplacianPhi p (v (j + 1) - v j)) -
        (r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j) -
          r (s, (j : ℝ) + 1 / 2) * pLaplacianPhi p (v j - extendBoundary (ψ s) v j)) := by
    simp only [discretePLaplacianCoord]
    ring
  have hMr_nn_fac : 0 ≤ Mr * (p - 1) * R ^ (p - 2) :=
    mul_nonneg (mul_nonneg hMr_nn (by linarith)) (Real.rpow_nonneg hR_nn _)
  have hR_p1_nn : 0 ≤ R ^ (p - 1) := Real.rpow_nonneg hR_nn _
  have hK₁_ge : 2 * (Mr * (p - 1) * R ^ (p - 2)) ≤ K₁ := by dsimp only [K₁]; linarith
  have hK₂_ge : 2 * R ^ (p - 1) ≤ K₂ := by dsimp only [K₂]; linarith
  have hterm1 :
      2 * (Mr * (p - 1) * R ^ (p - 2)) * (2 * ‖u - v‖ + |ψ t - ψ s|) ≤ ε / 2 := by
    have hnn_sum : 0 ≤ 2 * ‖u - v‖ + |ψ t - ψ s| := by positivity
    have hsum_le : 2 * ‖u - v‖ + |ψ t - ψ s| ≤ ε / (2 * K₁) := by
      have hu2 : 2 * ‖u - v‖ ≤ 2 * (ε / (8 * K₁)) := by linarith
      have hsimp : 2 * (ε / (8 * K₁)) + ε / (4 * K₁) = ε / (2 * K₁) := by
        field_simp [hK₁_pos.ne']
        ring
      linarith
    calc
      2 * (Mr * (p - 1) * R ^ (p - 2)) * (2 * ‖u - v‖ + |ψ t - ψ s|)
        ≤ K₁ * (2 * ‖u - v‖ + |ψ t - ψ s|) := mul_le_mul_of_nonneg_right hK₁_ge hnn_sum
      _ ≤ K₁ * (ε / (2 * K₁)) := mul_le_mul_of_nonneg_left hsum_le hK₁_pos.le
      _ = ε / 2 := by field_simp [hK₁_pos.ne']
  have hterm2 :
      (|r (t, (j : ℝ) + 3 / 2) - r (s, (j : ℝ) + 3 / 2)| +
        |r (t, (j : ℝ) + 1 / 2) - r (s, (j : ℝ) + 1 / 2)|) * R ^ (p - 1) ≤ ε / 4 := by
    have hr1 := hr_diff ((j : ℝ) + 3 / 2) (by positivity)
    have hr2 := hr_diff ((j : ℝ) + 1 / 2) (by positivity)
    calc
      (|r (t, (j : ℝ) + 3 / 2) - r (s, (j : ℝ) + 3 / 2)| +
          |r (t, (j : ℝ) + 1 / 2) - r (s, (j : ℝ) + 1 / 2)|) * R ^ (p - 1)
        ≤ (2 * (ε / (4 * K₂))) * R ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hR_p1_nn
      _ = (2 * R ^ (p - 1)) * (ε / (4 * K₂)) := by ring
      _ ≤ K₂ * (ε / (4 * K₂)) :=
          mul_le_mul_of_nonneg_right hK₂_ge (div_nonneg hε.le (by positivity))
      _ = ε / 4 := by field_simp [hK₂_pos.ne']
  calc
    |discretePLaplacianCoord p r ψ t u j - discretePLaplacianCoord p r ψ s v j|
      ≤ |r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
            r (s, (j : ℝ) + 3 / 2) * pLaplacianPhi p (v (j + 1) - v j)| +
          |r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j) -
            r (s, (j : ℝ) + 1 / 2) * pLaplacianPhi p (v j - extendBoundary (ψ s) v j)| := by
        rw [hsplit_coord]; exact abs_sub _ _
    _ ≤ (Mr * ((p - 1) * R ^ (p - 2) * |(u (j + 1) - u j) - (v (j + 1) - v j)|) +
            |r (t, (j : ℝ) + 3 / 2) - r (s, (j : ℝ) + 3 / 2)| * R ^ (p - 1)) +
          (Mr * ((p - 1) * R ^ (p - 2) *
              |(u j - extendBoundary (ψ t) u j) - (v j - extendBoundary (ψ s) v j)|) +
            |r (t, (j : ℝ) + 1 / 2) - r (s, (j : ℝ) + 1 / 2)| * R ^ (p - 1)) :=
        add_le_add hflux1 hflux2
    _ ≤ 2 * (Mr * (p - 1) * R ^ (p - 2)) * (2 * ‖u - v‖ + |ψ t - ψ s|) +
          (|r (t, (j : ℝ) + 3 / 2) - r (s, (j : ℝ) + 3 / 2)| +
            |r (t, (j : ℝ) + 1 / 2) - r (s, (j : ℝ) + 1 / 2)|) * R ^ (p - 1) := by
        have hm1 : Mr * ((p - 1) * R ^ (p - 2) * |(u (j + 1) - u j) - (v (j + 1) - v j)|) ≤
            (Mr * (p - 1) * R ^ (p - 2)) * (2 * ‖u - v‖ + |ψ t - ψ s|) := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hdiff_fwd hMr_nn_fac
        have hm2 :
            Mr * ((p - 1) * R ^ (p - 2) *
                |(u j - extendBoundary (ψ t) u j) - (v j - extendBoundary (ψ s) v j)|) ≤
              (Mr * (p - 1) * R ^ (p - 2)) * (2 * ‖u - v‖ + |ψ t - ψ s|) := by
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hdiff_bwd hMr_nn_fac
        linarith
    _ ≤ ε / 2 + ε / 4 := add_le_add hterm1 hterm2
    _ = 3 * ε / 4 := by ring

/-- Uniform continuity of the semi-discrete $p$-Laplacian right-hand side $\mathbf{f}^p$ on the
cylinder $[0, T] \times \overline{B}_{c_0}(\varphi_0, \beta)$ for continuous Dirichlet boundary data
$\psi$ on $[0, T]$. -/
theorem uniformContinuousOn_semiDiscreteRHS {T p β : ℝ} (hp : 2 ≤ p) (φ₀ : C₀(ℕ, ℝ))
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 T))
    {r F : ℝ × ℝ → ℝ} (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_uc : UniformContinuousOn F (Icc 0 T ×ˢ Ici 0))
    (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    UniformContinuousOn (semiDiscreteRHS p r F ψ) (Icc 0 T ×ˢ closedBall φ₀ β) := by
  have hL := uniformContinuousOn_discretePLaplacian (β := β) hp φ₀ hψ hr_uc hr_bdd
  have hF := uniformContinuousOn_semiDiscreteForcing (β := β) φ₀ hF_uc hF_tendsto
  rw [Metric.uniformContinuousOn_iff] at hL hF ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hL (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
  have h1 := hδ₁ x hx y hy (hxy.trans_le (min_le_left _ _))
  have h2 := hδ₂ x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h1 h2 ⊢
  calc
    ‖semiDiscreteRHS p r F ψ x - semiDiscreteRHS p r F ψ y‖
      = ‖(discretePLaplacian p r ψ x - discretePLaplacian p r ψ y) +
          (semiDiscreteForcing F x.1 - semiDiscreteForcing F y.1)‖ := by
        rw [semiDiscreteRHS_def, semiDiscreteRHS_def]; congr 1; abel
    _ ≤ ‖discretePLaplacian p r ψ x - discretePLaplacian p r ψ y‖ +
          ‖semiDiscreteForcing F x.1 - semiDiscreteForcing F y.1‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Specialization of `uniformContinuousOn_semiDiscreteRHS` to homogeneous Dirichlet boundary data
$\psi \equiv 0$. -/
theorem uniformContinuousOn_semiDiscreteRHS_zero {T p β : ℝ} (hp : 2 ≤ p) (φ₀ : C₀(ℕ, ℝ))
    {r F : ℝ × ℝ → ℝ} (hr_uc : UniformContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_uc : UniformContinuousOn F (Icc 0 T ×ˢ Ici 0))
    (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    UniformContinuousOn (semiDiscreteRHS p r F 0) (Icc 0 T ×ˢ closedBall φ₀ β) :=
  uniformContinuousOn_semiDiscreteRHS hp φ₀ continuousOn_const hr_uc hr_bdd hF_uc hF_tendsto

/-- Additive comparison term $p_j(t)$ in the coordinate-tail majorant for the semi-discrete
$p$-Laplacian system, incorporating the boundary contribution at $j = 0$ when $\psi(t) \ne 0$. -/
noncomputable def semiDiscreteTailP (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (j : ℕ) (t : ℝ) : ℝ :=
  |F (t, (j : ℝ) + 1)| +
    if j = 0 then 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) else 0

/-- Definitional unfolding of `semiDiscreteTailP`. -/
lemma semiDiscreteTailP_def (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    semiDiscreteTailP p r F ψ j t =
      |F (t, (j : ℝ) + 1)| +
        if j = 0 then 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) else 0 := by
  rfl

/-- Evaluation of `semiDiscreteTailP` at $j = 0$. -/
@[simp, grind =]
theorem semiDiscreteTailP_zero_coord (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    semiDiscreteTailP p r F ψ 0 t =
      |F (t, 1)| + 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) := by
  simp [semiDiscreteTailP]

/-- Evaluation of `semiDiscreteTailP` at interior indices $j = m + 1 \ge 1$. -/
@[simp, grind =]
theorem semiDiscreteTailP_succ_coord (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    semiDiscreteTailP p r F ψ (m + 1) t = |F (t, ((m + 1 : ℕ) : ℝ) + 1)| := by
  simp [semiDiscreteTailP]

/-- For homogeneous boundary data $\psi \equiv 0$ and $p \ge 2$, `semiDiscreteTailP` simplifies to
$|F(t, j + 1)|$ at every coordinate $j \in \mathbb{N}$. -/
theorem semiDiscreteTailP_zero_boundary {p : ℝ} (hp : 2 ≤ p) (r F : ℝ × ℝ → ℝ) (j : ℕ) (t : ℝ) :
    semiDiscreteTailP p r F 0 j t = |F (t, (j : ℝ) + 1)| := by
  simp [semiDiscreteTailP, Real.zero_rpow (by linarith : p - 1 ≠ 0)]

/-- Multiplicative comparison coefficient $q_j(t) = 2^p \max(|r(t, j + \tfrac{1}{2})|,
|r(t, j + \tfrac{3}{2})|)$ in the coordinate-tail majorant for the semi-discrete $p$-Laplacian
system. -/
noncomputable def semiDiscreteTailQ (p : ℝ) (r : ℝ × ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  2 ^ p * max |r (t, (j : ℝ) + 1 / 2)| |r (t, (j : ℝ) + 3 / 2)|

/-- Definitional unfolding of `semiDiscreteTailQ`. -/
lemma semiDiscreteTailQ_def (p : ℝ) (r : ℝ × ℝ → ℝ) (j : ℕ) (t : ℝ) :
    semiDiscreteTailQ p r j t =
      2 ^ p * max |r (t, (j : ℝ) + 1 / 2)| |r (t, (j : ℝ) + 3 / 2)| := by
  rfl

/-- Non-negativity of `semiDiscreteTailP`. -/
theorem semiDiscreteTailP_nonneg (p : ℝ) (r F : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ semiDiscreteTailP p r F ψ j t := by
  rw [semiDiscreteTailP]
  refine add_nonneg (abs_nonneg _) ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- Non-negativity of `semiDiscreteTailQ`. -/
theorem semiDiscreteTailQ_nonneg (p : ℝ) (r : ℝ × ℝ → ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ semiDiscreteTailQ p r j t := by
  rw [semiDiscreteTailQ]
  positivity

private lemma continuousOn_slice_strip {T c : ℝ} (hc : 0 ≤ c) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ Ici 0)) :
    ContinuousOn (fun t : ℝ ↦ g (t, c)) (Icc 0 T) :=
  hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, hc⟩

/-- Continuity of $t \mapsto p_j(t)$ (`semiDiscreteTailP`) on $[0, T]$ for $p \ge 2$. -/
theorem continuousOn_semiDiscreteTailP {T p : ℝ} (hp : 2 ≤ p) {r F : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T ×ˢ Ici 0))
    (hF : ContinuousOn F (Icc 0 T ×ˢ Ici 0)) (j : ℕ) :
    ContinuousOn (semiDiscreteTailP p r F ψ j) (Icc 0 T) := by
  have hF_j : ContinuousOn (fun t : ℝ ↦ |F (t, (j : ℝ) + 1)|) (Icc 0 T) :=
    (continuousOn_slice_strip (by positivity) hF).abs
  cases j with
  | zero =>
    have h_eq : semiDiscreteTailP p r F ψ 0 =
        fun t ↦ |F (t, ((0 : ℕ) : ℝ) + 1)| +
          2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) := by
      ext t; simp [semiDiscreteTailP]
    rw [h_eq]
    have hr_half : ContinuousOn (fun t : ℝ ↦ |r (t, 1 / 2)|) (Icc 0 T) :=
      (continuousOn_slice_strip (by positivity) hr).abs
    have hψ_pow : ContinuousOn (fun t : ℝ ↦ |ψ t| ^ (p - 1)) (Icc 0 T) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_continuousOn hψ.abs
    exact hF_j.add ((continuousOn_const.mul hr_half).mul hψ_pow)
  | succ m =>
    have h_eq : semiDiscreteTailP p r F ψ (m + 1) =
        fun t ↦ |F (t, ((m + 1 : ℕ) : ℝ) + 1)| := by
      ext t; simp [semiDiscreteTailP]
    rwa [h_eq]

/-- Continuity of $t \mapsto q_j(t)$ (`semiDiscreteTailQ`) on $[0, T]$. -/
theorem continuousOn_semiDiscreteTailQ {T : ℝ} (p : ℝ) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Ici 0)) (j : ℕ) :
    ContinuousOn (semiDiscreteTailQ p r j) (Icc 0 T) := by
  have hr1 : ContinuousOn (fun t : ℝ ↦ |r (t, (j : ℝ) + 1 / 2)|) (Icc 0 T) :=
    (continuousOn_slice_strip (by positivity) hr).abs
  have hr2 : ContinuousOn (fun t : ℝ ↦ |r (t, (j : ℝ) + 3 / 2)|) (Icc 0 T) :=
    (continuousOn_slice_strip (by positivity) hr).abs
  exact continuousOn_const.mul (continuous_max.comp_continuousOn (hr1.prodMk hr2))

/-- Pointwise vanishing of `semiDiscreteTailP` as $j \to \infty$ whenever $F(t, x) \to 0$ as
$x \to \infty$. -/
theorem tendsto_semiDiscreteTailP_zero {T : ℝ} (p : ℝ) (r : ℝ × ℝ → ℝ) {F : ℝ × ℝ → ℝ}
    (ψ : ℝ → ℝ) (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T, Tendsto (fun j : ℕ ↦ semiDiscreteTailP p r F ψ j t) atTop (𝓝 0) := by
  intro t ht
  have hF_seq : Tendsto (fun j : ℕ ↦ F (t, (j : ℝ) + 1)) atTop (𝓝 0) :=
    (hF_tendsto t ht).comp tendsto_nat_add_one_atTop
  have hF_abs : Tendsto (fun j : ℕ ↦ |F (t, (j : ℝ) + 1)|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, norm_zero] using hF_seq.norm
  refine hF_abs.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  simp [semiDiscreteTailP, hj]

/-- Uniform positive upper bound on `semiDiscreteTailP` across all coordinates $j \in \mathbb{N}$
and $t \in [0, T]$. -/
theorem exists_pos_semiDiscreteTailP_le {T p : ℝ} (hp : 2 ≤ p) {r F : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 T))
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_bdd : Bornology.IsBounded (F '' (Icc 0 T ×ˢ Ici 0))) :
    ∃ P > 0, ∀ j : ℕ, ∀ t ∈ Icc 0 T, semiDiscreteTailP p r F ψ j t ≤ P := by
  obtain ⟨Mr, hMr_nn, hMr⟩ := exists_nonneg_abs_le_of_isBounded_strip hr_bdd
  obtain ⟨MF, hMF_nn, hMF⟩ := exists_nonneg_abs_le_of_isBounded_strip hF_bdd
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := exists_nonneg_abs_le_of_continuousOn_Icc hψ
  set P : ℝ := MF + 2 ^ (p - 2) * Mr * Mψ ^ (p - 1) + 1
  have hP_pos : 0 < P := by positivity
  refine ⟨P, hP_pos, fun j t ht ↦ ?_⟩
  have hFj : |F (t, (j : ℝ) + 1)| ≤ MF := hMF t ht ((j : ℝ) + 1) (by positivity)
  have hbnd_nn : 0 ≤ 2 ^ (p - 2) * Mr * Mψ ^ (p - 1) := by positivity
  rw [semiDiscreteTailP]
  split_ifs with hj
  · have hr_half : |r (t, 1 / 2)| ≤ Mr := hMr t ht (1 / 2) (by positivity)
    have hψ_pow : |ψ t| ^ (p - 1) ≤ Mψ ^ (p - 1) :=
      Real.rpow_le_rpow (abs_nonneg (ψ t)) (hMψ t ht) (by linarith)
    have hprod : 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) ≤
        2 ^ (p - 2) * Mr * Mψ ^ (p - 1) := by
      have h1 : 2 ^ (p - 2) * |r (t, 1 / 2)| ≤ 2 ^ (p - 2) * Mr :=
        mul_le_mul_of_nonneg_left hr_half (Real.rpow_nonneg zero_le_two _)
      exact mul_le_mul h1 hψ_pow (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    dsimp only [P]
    linarith
  · dsimp only [P]
    linarith

/-- Uniform non-negative upper bound on `semiDiscreteTailQ` across all coordinates
$j \in \mathbb{N}$ and $t \in [0, T]$. -/
theorem exists_nonneg_semiDiscreteTailQ_le {T : ℝ} (p : ℝ) {r : ℝ × ℝ → ℝ}
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0))) :
    ∃ Q ≥ 0, ∀ j : ℕ, ∀ t ∈ Icc 0 T, semiDiscreteTailQ p r j t ≤ Q := by
  obtain ⟨Mr, hMr_nn, hMr⟩ := exists_nonneg_abs_le_of_isBounded_strip hr_bdd
  refine ⟨2 ^ p * Mr, by positivity, fun j t ht ↦ ?_⟩
  rw [semiDiscreteTailQ]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Real.rpow_nonneg zero_le_two _)
  · exact hMr t ht ((j : ℝ) + 1 / 2) (by positivity)
  · exact hMr t ht ((j : ℝ) + 3 / 2) (by positivity)

/-- Boundedness above of the $(p - 1)$-st power coordinate tail of any sequence in
$C_0(\mathbb{N}, \mathbb{R})$ for $p \ge 2$. -/
theorem bddAbove_tail_abs_rpow {p : ℝ} (hp : 2 ≤ p) (u : C₀(ℕ, ℝ)) (k : ℕ) :
    BddAbove (range fun i : {i : ℕ // k ≤ i} ↦ |u i.1| ^ (p - 1)) := by
  refine ⟨‖u‖ ^ (p - 1), ?_⟩
  rintro _ ⟨i, rfl⟩
  have hi : |u i.1| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm u i.1
  exact Real.rpow_le_rpow (abs_nonneg _) hi (by linarith)

/-- Monotonicity of the shifted tail-index sequence $j \mapsto j - 1$ on $\mathbb{N}$. -/
theorem monotone_pred_nat : Monotone (fun j : ℕ ↦ j - 1) :=
  fun _ _ h ↦ Nat.sub_le_sub_right h 1

/-- Divergence to infinity of the shifted tail-index sequence $j \mapsto j - 1$ on $\mathbb{N}$. -/
theorem tendsto_pred_nat_atTop : Tendsto (fun j : ℕ ↦ j - 1) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun _ hn ↦ Nat.le_sub_of_add_le hn⟩

/-- Coordinate-tail growth estimate for the semi-discrete $p$-Laplacian right-hand side on $[0, T]$
with continuous Dirichlet boundary data $\psi$:
$|f_j^p(t, u)| \le p_j(t) + q_j(t) \sup_{i \ge j - 1} |u_i|^{p-1}$. -/
theorem abs_semiDiscreteRHS_coord_le {T p : ℝ} (hp : 2 ≤ p) {r F : ℝ × ℝ → ℝ} (ψ : ℝ → ℝ)
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    |semiDiscreteRHS p r F ψ (t, u) j| ≤
      semiDiscreteTailP p r F ψ j t +
        semiDiscreteTailQ p r j t * ⨆ i : {i : ℕ // j - 1 ≤ i}, |u i.1| ^ (p - 1) := by
  obtain ⟨Mr, _, hMr⟩ := exists_nonneg_abs_le_of_isBounded_strip hr_bdd
  rw [semiDiscreteRHS_apply hp ψ (tu := (t, u)) ⟨Mr, hMr t ht⟩ (hF_tendsto t ht) j]
  dsimp only
  set S : ℝ := ⨆ i : {i : ℕ // j - 1 ≤ i}, |u i.1| ^ (p - 1)
  have hbdd : BddAbove (range fun i : {i : ℕ // j - 1 ≤ i} ↦ |u i.1| ^ (p - 1)) :=
    bddAbove_tail_abs_rpow hp u (j - 1)
  have hle_S : ∀ k : ℕ, j - 1 ≤ k → |u k| ^ (p - 1) ≤ S :=
    fun k hk ↦ le_ciSup hbdd ⟨k, hk⟩
  have hS_nn : 0 ≤ S :=
    (Real.rpow_nonneg (abs_nonneg (u j)) _).trans (hle_S j (Nat.sub_le j 1))
  set M : ℝ := max |r (t, (j : ℝ) + 1 / 2)| |r (t, (j : ℝ) + 3 / 2)|
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have h_fwd :
      |r (t, (j : ℝ) + 3 / 2)| * |pLaplacianPhi p (u (j + 1) - u j)| ≤
        2 ^ (p - 1) * M * S := by
    have hz : (max |u (j + 1)| |u j|) ^ (p - 1) ≤ S := by
      rcases max_choice |u (j + 1)| |u j| with hmax | hmax <;> rw [hmax]
      · exact hle_S (j + 1) ((Nat.sub_le j 1).trans (Nat.le_succ j))
      · exact hle_S j (Nat.sub_le j 1)
    have hphi : |pLaplacianPhi p (u (j + 1) - u j)| ≤ 2 ^ (p - 1) * S :=
      (abs_pLaplacianPhi_sub_le_two_rpow hp le_rfl).trans
        (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg zero_le_two _))
    calc
      |r (t, (j : ℝ) + 3 / 2)| * |pLaplacianPhi p (u (j + 1) - u j)|
        ≤ M * (2 ^ (p - 1) * S) :=
          mul_le_mul (le_max_right _ _) hphi (abs_nonneg _) hM_nn
      _ = 2 ^ (p - 1) * M * S := by ring
  have htri :
      |discretePLaplacianCoord p r ψ t u j + F (t, (j : ℝ) + 1)| ≤
        |r (t, (j : ℝ) + 3 / 2)| * |pLaplacianPhi p (u (j + 1) - u j)| +
          |r (t, (j : ℝ) + 1 / 2)| * |pLaplacianPhi p (u j - extendBoundary (ψ t) u j)| +
          |F (t, (j : ℝ) + 1)| := by
    rw [discretePLaplacianCoord]
    have h1 := abs_add_le
      (r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j) -
        r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j))
      (F (t, (j : ℝ) + 1))
    have h2 := abs_sub
      (r (t, (j : ℝ) + 3 / 2) * pLaplacianPhi p (u (j + 1) - u j))
      (r (t, (j : ℝ) + 1 / 2) * pLaplacianPhi p (u j - extendBoundary (ψ t) u j))
    rw [abs_mul, abs_mul] at h2
    linarith
  have h2p : (2 : ℝ) ^ (p - 1) * M * S + 2 ^ (p - 1) * M * S = semiDiscreteTailQ p r j t * S := by
    rw [semiDiscreteTailQ]
    change (2 : ℝ) ^ (p - 1) * M * S + 2 ^ (p - 1) * M * S = (2 ^ p * M) * S
    rw [← two_rpow_sub_one_add_self p]
    ring
  rcases j with _ | m
  · have h_bwd :
        |r (t, ((0 : ℕ) : ℝ) + 1 / 2)| *
            |pLaplacianPhi p (u 0 - extendBoundary (ψ t) u 0)| ≤
          2 ^ (p - 1) * M * S + 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1) := by
      have h0_half : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
      have hr_le : |r (t, 1 / 2)| ≤ M :=
        h0_half ▸ le_max_left |r (t, ((0 : ℕ) : ℝ) + 1 / 2)| |r (t, ((0 : ℕ) : ℝ) + 3 / 2)|
      rw [h0_half, extendBoundary_zero]
      have hphi := (abs_pLaplacianPhi_sub_le_add_rpow hp (u 0) (ψ t)).trans
        (add_abs_rpow_le_two_rpow_mul_add hp (u 0) (ψ t))
      have hmul := mul_le_mul_of_nonneg_left hphi (abs_nonneg (r (t, 1 / 2)))
      have h2_le : (2 : ℝ) ^ (p - 2) ≤ 2 ^ (p - 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hu0_S : |u 0| ^ (p - 1) ≤ S := hle_S 0 (Nat.zero_le 0)
      have h_u0_term :
          |r (t, 1 / 2)| * (2 ^ (p - 2) * |u 0| ^ (p - 1)) ≤ 2 ^ (p - 1) * M * S := by
        have h1 : |r (t, 1 / 2)| * 2 ^ (p - 2) ≤ M * 2 ^ (p - 1) :=
          mul_le_mul hr_le h2_le (Real.rpow_nonneg zero_le_two _) hM_nn
        calc
          |r (t, 1 / 2)| * (2 ^ (p - 2) * |u 0| ^ (p - 1))
            = (|r (t, 1 / 2)| * 2 ^ (p - 2)) * |u 0| ^ (p - 1) := by ring
          _ ≤ (M * 2 ^ (p - 1)) * S :=
              mul_le_mul h1 hu0_S (Real.rpow_nonneg (abs_nonneg _) _)
                (mul_nonneg hM_nn (Real.rpow_nonneg zero_le_two _))
          _ = 2 ^ (p - 1) * M * S := by ring
      linarith
    have h0_one : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    calc
      |discretePLaplacianCoord p r ψ t u 0 + F (t, ((0 : ℕ) : ℝ) + 1)|
        ≤ 2 ^ (p - 1) * M * S +
            (2 ^ (p - 1) * M * S + 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1)) +
            |F (t, ((0 : ℕ) : ℝ) + 1)| :=
          htri.trans (add_le_add (add_le_add h_fwd h_bwd) le_rfl)
      _ = (|F (t, 1)| + 2 ^ (p - 2) * |r (t, 1 / 2)| * |ψ t| ^ (p - 1)) +
            (2 ^ (p - 1) * M * S + 2 ^ (p - 1) * M * S) := by rw [h0_one]; ring
      _ = semiDiscreteTailP p r F ψ 0 t + semiDiscreteTailQ p r 0 t * S := by
          rw [semiDiscreteTailP_zero_coord, h2p]
  · have h_bwd :
        |r (t, ((m + 1 : ℕ) : ℝ) + 1 / 2)| *
            |pLaplacianPhi p (u (m + 1) - extendBoundary (ψ t) u (m + 1))| ≤
          2 ^ (p - 1) * M * S := by
      rw [extendBoundary_succ]
      have hz : (max |u (m + 1)| |u m|) ^ (p - 1) ≤ S := by
        rcases max_choice |u (m + 1)| |u m| with hmax | hmax <;> rw [hmax]
        · exact hle_S (m + 1) (Nat.sub_le (m + 1) 1)
        · exact hle_S m (by omega)
      have hphi : |pLaplacianPhi p (u (m + 1) - u m)| ≤ 2 ^ (p - 1) * S :=
        (abs_pLaplacianPhi_sub_le_two_rpow hp le_rfl).trans
          (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg zero_le_two _))
      calc
        |r (t, ((m + 1 : ℕ) : ℝ) + 1 / 2)| * |pLaplacianPhi p (u (m + 1) - u m)|
          ≤ M * (2 ^ (p - 1) * S) :=
            mul_le_mul (le_max_left _ _) hphi (abs_nonneg _) hM_nn
        _ = 2 ^ (p - 1) * M * S := by ring
    calc
      |discretePLaplacianCoord p r ψ t u (m + 1) + F (t, ((m + 1 : ℕ) : ℝ) + 1)|
        ≤ 2 ^ (p - 1) * M * S + 2 ^ (p - 1) * M * S + |F (t, ((m + 1 : ℕ) : ℝ) + 1)| :=
          htri.trans (add_le_add (add_le_add h_fwd h_bwd) le_rfl)
      _ = |F (t, ((m + 1 : ℕ) : ℝ) + 1)| +
            (2 ^ (p - 1) * M * S + 2 ^ (p - 1) * M * S) := by ring
      _ = semiDiscreteTailP p r F ψ (m + 1) t + semiDiscreteTailQ p r (m + 1) t * S := by
          rw [semiDiscreteTailP_succ_coord, h2p]

/-- Specialization of `abs_semiDiscreteRHS_coord_le` to homogeneous Dirichlet boundary data
$\psi \equiv 0$: $|f_j^p(t, u)| \le |F(t, j + 1)| + q_j(t) \sup_{i \ge j - 1} |u_i|^{p-1}$. -/
theorem abs_semiDiscreteRHS_zero_coord_le {T p : ℝ} (hp : 2 ≤ p) {r F : ℝ × ℝ → ℝ}
    (hr_bdd : Bornology.IsBounded (r '' (Icc 0 T ×ˢ Ici 0)))
    (hF_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun x : ℝ ↦ F (t, x)) atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : C₀(ℕ, ℝ)) (j : ℕ) :
    |semiDiscreteRHS p r F 0 (t, u) j| ≤
      |F (t, (j : ℝ) + 1)| +
        semiDiscreteTailQ p r j t * ⨆ i : {i : ℕ // j - 1 ≤ i}, |u i.1| ^ (p - 1) := by
  simpa only [semiDiscreteTailP_zero_boundary hp r F j t] using
    abs_semiDiscreteRHS_coord_le hp (0 : ℝ → ℝ) hr_bdd hF_tendsto ht u j

end Papers.arxiv_2511_01944
