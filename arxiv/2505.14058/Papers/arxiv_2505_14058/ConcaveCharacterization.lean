module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Adwan and Nicola Sottocornola,
   "A Characterization of a Subclass of Separate Ratio-Type Copulas", arXiv:2505.14058 (v1),
   https://arxiv.org/abs/2505.14058. Original paper copyright (c) 2025 Ziad Adwan and Nicola
   Sottocornola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_14058.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concave Characterization and Converse Theory for Separate Ratio-Type Copulas

This module formalizes the non-reversibility of the sufficient parameter interval
$[1/\alpha_1, 1/\alpha_2]$ for general non-concave generators, the concave upper-envelope theory via
piecewise-linear caps $h_M$, the necessity of $\theta \in [1/\alpha_1, 1/\alpha_2]$ when the global
maximum $\alpha_2$ of $G$ is attained on $\partial S$, the failure of boundary attainment under
concavity alone, and the complete necessary and sufficient characterization of separate ratio-type
copulas under concavity and the joint derivative bound
$$H(u, v) = f(u)(1 - v g'(v)) + g(v)(1 - u f'(u)) \le \max\{-f'(1), -g'(1)\} + 1.$$

## Main declarations

* `Papers.arxiv_2505_14058.cubicRatioGen`,
  `Papers.arxiv_2505_14058.separateRatioG_cubicRatioGen_diag`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMin_cubicRatioGen`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMax_cubicRatioGen`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_neg_thirty_cubicRatioGen`,
  `Papers.arxiv_2505_14058.neg_thirty_notMem_Icc_cubicRatioGen`,
  `Papers.arxiv_2505_14058.exists_isCopula_separateRatioFun_notMem_Icc`: cubic generator
  $f(u) = (1 - u)^3$ witnessing that the sufficiency interval $[1/\alpha_1, 1/\alpha_2]$ is not
  necessary without concavity.
* `Papers.arxiv_2505_14058.continuous_piecewiseLinearCap`,
  `Papers.arxiv_2505_14058.one_le_neg_derivWithin_one_of_concaveOn`,
  `Papers.arxiv_2505_14058.le_piecewiseLinearCap_of_concaveOn`,
  `Papers.arxiv_2505_14058.piecewiseLinearCap_mul_le`,
  `Papers.arxiv_2505_14058.mul_le_alphaMax_mul_one_sub_mul`: piecewise-linear upper envelope $h_M$
  and product inequality $f(u) g(v) \le \alpha_2 (1 - u v)$ for concave generators.
* `Papers.arxiv_2505_14058.monotoneOn_sub_mul_derivWithin_of_concaveOn`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax_eq_max_neg_deriv_one`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMin_eq_neg_mul_deriv_one`,
  `Papers.arxiv_2505_14058.mem_Icc_of_isCopula_separateRatioFun_of_alphaMax_eq_boundaryMax`:
  monotonicity of $f(u) - u f'(u)$, explicit boundary maximum
  $\max_{\partial S} G = \max\{-f'(1), -g'(1)\}$ and global minimum
  $\alpha_1 = -(-f'(1))(-g'(1))$, and necessity of $\theta \in [1/\alpha_1, 1/\alpha_2]$ when
  $\alpha_2 = \max_{\partial S} G$.
* `Papers.arxiv_2505_14058.deriv_piecewiseLinearCap_of_gt`,
  `Papers.arxiv_2505_14058.diag_piecewiseLinearCap_of_gt`,
  `Papers.arxiv_2505_14058.exists_mem_Ioo_diag_piecewiseLinearCap_gt`,
  `Papers.arxiv_2505_14058.hyperbolicCapRaw`, `Papers.arxiv_2505_14058.hyperbolicCapGen`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax_lt_alphaMax_hyperbolicCapGen`:
  right-neighborhood diagonal excess of $h_M$ for $1 < M < 2$ and smooth $C^1$ concave
  counterexample with $\max_{\partial S} G < \alpha_2$.
* `Papers.arxiv_2505_14058.derivWithin_one_sub_rpow_one`,
  `Papers.arxiv_2505_14058.separateRatioH_one_sub_rpow_le`,
  `Papers.arxiv_2505_14058.separateRatioH_one_sub_rpow_crit`,
  `Papers.arxiv_2505_14058.sSup_separateRatioH_one_sub_rpow`: verification of the derivative
  restriction $H \le n + 1$ for power generators $1 - u^n$ and $1 - v^m$ ($1 \le m \le n$).
* `Papers.arxiv_2505_14058.separateRatioAlphaMax_eq_boundaryMax_of_B4`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff`,
  `Papers.arxiv_2505_14058.Copula.ofSeparateRatioConcave`: main characterization
  `IsCopula (separateRatioFun θ f g) ↔ θ ∈ [1 / α₁, 1 / α₂]` under B1–B4 and bundled copula
  constructor.
* `Papers.arxiv_2505_14058.sSup_separateRatioH_eq_max_add_one`,
  `Papers.arxiv_2505_14058.exists_concave_B4_not_A3`: attainment $\sup_S H = \max\{a, b\} + 1$
  under B1 and B4, and witness showing B1–B4 does not imply condition A3.

## Source correspondence

* Section 4 (`lines 381–486` of `2025.A_characterization....tex`):
  cubic counterexample (`lines 395–408`, `Papers.arxiv_2505_14058.cubicRatioGen`,
  `Papers.arxiv_2505_14058.separateRatioG_cubicRatioGen_diag`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMin_cubicRatioGen`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMax_cubicRatioGen`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_neg_thirty_cubicRatioGen`,
  `Papers.arxiv_2505_14058.neg_thirty_notMem_Icc_cubicRatioGen`,
  `Papers.arxiv_2505_14058.exists_isCopula_separateRatioFun_notMem_Icc`), `\label{eq_h}`
  (`lines 436–442`, `Papers.arxiv_2505_14058.continuous_piecewiseLinearCap`,
  `Papers.arxiv_2505_14058.one_le_neg_derivWithin_one_of_concaveOn`,
  `Papers.arxiv_2505_14058.le_piecewiseLinearCap_of_concaveOn`,
  `Papers.arxiv_2505_14058.piecewiseLinearCap_mul_le`), and `\label{rem1}` (`lines 445–486`,
  `Papers.arxiv_2505_14058.mul_le_alphaMax_mul_one_sub_mul`).
* Section 5 (`lines 495–552`): `\label{eq_al2}` (`line 518`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax_eq_max_neg_deriv_one`), `\label{eq_al1}`
  (`line 540`, `Papers.arxiv_2505_14058.separateRatioAlphaMin_eq_neg_mul_deriv_one`), and
  `\label{th2}` (`lines 509–549`,
  `Papers.arxiv_2505_14058.mem_Icc_of_isCopula_separateRatioFun_of_alphaMax_eq_boundaryMax`).
* Section 6 (`lines 595–683`): `\label{eq_M}` (`lines 616–625`,
  `Papers.arxiv_2505_14058.deriv_piecewiseLinearCap_of_gt`,
  `Papers.arxiv_2505_14058.diag_piecewiseLinearCap_of_gt`,
  `Papers.arxiv_2505_14058.exists_mem_Ioo_diag_piecewiseLinearCap_gt`,
  `Papers.arxiv_2505_14058.hyperbolicCapRaw`, `Papers.arxiv_2505_14058.hyperbolicCapGen`,
  `Papers.arxiv_2505_14058.separateRatioBoundaryMax_lt_alphaMax_hyperbolicCapGen`), condition B4
  (`line 648`), and `\label{ex2}` (`lines 664–680`,
  `Papers.arxiv_2505_14058.derivWithin_one_sub_rpow_one`,
  `Papers.arxiv_2505_14058.separateRatioH_one_sub_rpow_le`,
  `Papers.arxiv_2505_14058.separateRatioH_one_sub_rpow_crit`,
  `Papers.arxiv_2505_14058.sSup_separateRatioH_one_sub_rpow`).
* Section 7 (`lines 693–795`): `\label{th5}` and `\label{eq*}` (`lines 703–777`,
  `Papers.arxiv_2505_14058.separateRatioAlphaMax_eq_boundaryMax_of_B4`,
  `Papers.arxiv_2505_14058.isCopula_separateRatioFun_iff`,
  `Papers.arxiv_2505_14058.Copula.ofSeparateRatioConcave`), and final remarks (`lines 780–794`,
  `Papers.arxiv_2505_14058.sSup_separateRatioH_eq_max_add_one`,
  `Papers.arxiv_2505_14058.exists_concave_B4_not_A3`).

## Formalization Notes

* In `\label{rem1}` (`line 450`), the proof writes $\alpha_2 = M \ge N$ for $M = -f'(1)$ and
  $N = -g'(1)$, whereas under B1–B3 alone $\max\{M, N\} = \max_{\partial S} G$ is only a lower bound
  on $\alpha_2 = \max_S G$ (as shown in Section 6, $\max_{\partial S} G < \alpha_2$ can occur when
  $1 < \max\{M, N\} < 2$). Since $1 - u v \ge 0$ on $[0, 1]^2$, the stated inequality
  $f(u) g(v) \le \max\{M, N\}(1 - u v) \le \alpha_2 (1 - u v)$ holds unconditionally under B1–B3.
* In `\label{ex2}` (`line 670`), the stationary point
  $(u_0, v_0) = (((m - 1)/(n + m))^{1/n}, ((n - 1)/(n + m))^{1/m})$ lies in the open interior
  $(0, 1)^2$ when $1 < m \le n$ (for $m = 1$, $u_0 = 0$ lies on the boundary), while the global
  bound $H \le n + 1$ and $\sup_S H = n + 1$ hold for all $1 \le m \le n$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_14058

open Function Set Topology ProbabilityTheory

/-! ### Section 4: Non-Reversibility Under `A1–A3` and Concave Upper Envelopes -/

/-- Cubic ratio-copula generator $f(u) = (1 - u)^3$. -/
def cubicRatioGen (u : ℝ) : ℝ := (1 - u) ^ 3

theorem cubicRatioGen_def (u : ℝ) : cubicRatioGen u = (1 - u) ^ 3 := (rfl)

@[simp, grind =]
theorem cubicRatioGen_apply (u : ℝ) : cubicRatioGen u = (1 - u) ^ 3 := (rfl)

/-- `cubicRatioGen` is $C^1$ on `Set.Icc 0 1`. -/
theorem contDiffOn_cubicRatioGen : ContDiffOn ℝ 1 cubicRatioGen (Set.Icc 0 1) := by
  rw [funext cubicRatioGen_def]
  exact ((contDiff_const.sub contDiff_id).pow 3).contDiffOn

/-- Normalization `cubicRatioGen 0 = 1` at the left endpoint. -/
theorem cubicRatioGen_zero : cubicRatioGen 0 = 1 := by simp

/-- Boundary vanishing `cubicRatioGen 1 = 0` at the right endpoint. -/
theorem cubicRatioGen_one : cubicRatioGen 1 = 0 := by simp

/-- `cubicRatioGen` is strictly decreasing on `Set.Icc 0 1`. -/
theorem strictAntiOn_cubicRatioGen : StrictAntiOn cubicRatioGen (Set.Icc 0 1) := by
  intro x _ y hy hxy; simp only [cubicRatioGen_apply]
  exact pow_lt_pow_left₀ (by linarith) (by linarith [hy.2]) (by norm_num)

/-- The pair `(cubicRatioGen, cubicRatioGen)` satisfies
`cubicRatioGen u * cubicRatioGen v ≤ 1 - u * v` for all `u, v : unitInterval`. -/
theorem cubicRatioGen_mul_le_one_sub_mul (u v : unitInterval) :
    cubicRatioGen u * cubicRatioGen v ≤ 1 - (u : ℝ) * v := by
  simp only [cubicRatioGen_apply]
  set w := (1 - (u : ℝ)) * (1 - v)
  have hw0 : 0 ≤ w := mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
  have hw_le : w ≤ 1 - (u : ℝ) * v := by
    have hdiff : (1 - (u : ℝ) * v) - w = (u : ℝ) * (1 - v) + v * (1 - u) := by
      simp only [w]; ring
    linarith [mul_nonneg u.2.1 (unitInterval.one_sub_nonneg v),
      mul_nonneg v.2.1 (unitInterval.one_sub_nonneg u)]
  have hw1 : w ≤ 1 := hw_le.trans (by nlinarith [u.2.1, v.2.1])
  have hpow : (1 - (u : ℝ)) ^ 3 * (1 - (v : ℝ)) ^ 3 = w ^ 3 := by simp only [w]; ring
  rw [hpow]
  have hw3_le : w ^ 3 ≤ w := by
    have hfac : w - w ^ 3 = w * (1 - w) * (1 + w) := by ring
    have hpos : 0 ≤ w * (1 - w) * (1 + w) :=
      mul_nonneg (mul_nonneg hw0 (by linarith)) (by linarith)
    linarith
  exact hw3_le.trans hw_le

private lemma derivWithin_cubicRatioGen {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin cubicRatioGen (Set.Icc 0 1) u = -3 * (1 - u) ^ 2 := by
  have hd : HasDerivAt cubicRatioGen (-3 * (1 - u) ^ 2) u := by
    change HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (-3 * (1 - u) ^ 2) u
    convert ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 3 using 1
    ring
  rw [derivWithin_Icc_zero_one_eq_deriv hd.differentiableAt hu, hd.deriv]

private lemma separateRatioG_cubicRatioGen (u v : unitInterval) :
    separateRatioG cubicRatioGen cubicRatioGen u v =
      (1 - (u : ℝ)) ^ 2 * (1 - v) ^ 2 * (1 + 2 * u + 2 * v - 14 * u * v) := by
  rw [separateRatioG_apply, derivWithin_cubicRatioGen u.2, derivWithin_cubicRatioGen v.2]
  simp only [cubicRatioGen_apply]
  ring

/-- Diagonal expression $G(u, u) = -(u - 1)^4 (14 u^2 - 4 u - 1)$ for `cubicRatioGen`. -/
theorem separateRatioG_cubicRatioGen_diag (u : unitInterval) :
    separateRatioG cubicRatioGen cubicRatioGen u u =
      -((u : ℝ) - 1) ^ 4 * (14 * (u : ℝ) ^ 2 - 4 * u - 1) := by
  rw [separateRatioG_cubicRatioGen]; ring

private lemma two_mul_sqrt_mul_le_add (u v : unitInterval) :
    2 * Real.sqrt ((u : ℝ) * v) ≤ (u : ℝ) + v := by
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt u - Real.sqrt v) ^ 2 =
      (u : ℝ) + v - 2 * Real.sqrt ((u : ℝ) * v) := by
    rw [sub_sq, Real.sq_sqrt u.2.1, Real.sq_sqrt v.2.1, Real.sqrt_mul u.2.1]
    ring
  linarith

/-- Global minimum $\alpha_1 = -729 / 16807$ of `separateRatioG cubicRatioGen cubicRatioGen` on
`unitInterval × unitInterval`, attained at `(4/7, 4/7)`. -/
theorem separateRatioAlphaMin_cubicRatioGen :
    separateRatioAlphaMin cubicRatioGen cubicRatioGen = -729 / 16807 := by
  apply le_antisymm
  · let u₀ : unitInterval := ⟨4 / 7, by norm_num, by norm_num⟩
    refine (separateRatioAlphaMin_le contDiffOn_cubicRatioGen contDiffOn_cubicRatioGen
      u₀ u₀).trans_eq ?_
    rw [separateRatioG_cubicRatioGen_diag]; simp only [u₀]; norm_num
  · rw [le_separateRatioAlphaMin_iff contDiffOn_cubicRatioGen contDiffOn_cubicRatioGen]
    intro u v; rw [separateRatioG_cubicRatioGen]
    set t := Real.sqrt ((u : ℝ) * v)
    have ht2 : t ^ 2 = (u : ℝ) * v := Real.sq_sqrt (mul_nonneg u.2.1 v.2.1)
    have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2])
    have huv_add : 2 * t ≤ (u : ℝ) + v := two_mul_sqrt_mul_le_add u v
    have hw0 := mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
    have hw_le : (1 - (u : ℝ)) * (1 - v) ≤ (1 - t) ^ 2 := by
      have hid : (1 - t) ^ 2 - (1 - (u : ℝ)) * (1 - v) =
          ((u : ℝ) + v - 2 * t) + (t ^ 2 - (u : ℝ) * v) := by ring
      linarith
    have hw2_le : (1 - (u : ℝ)) ^ 2 * (1 - (v : ℝ)) ^ 2 ≤ (1 - t) ^ 4 := by
      have hsq := pow_le_pow_left₀ hw0 hw_le 2
      linarith [show ((1 - (u : ℝ)) * (1 - v)) ^ 2 = (1 - (u : ℝ)) ^ 2 * (1 - (v : ℝ)) ^ 2 by ring,
        show ((1 - t) ^ 2) ^ 2 = (1 - t) ^ 4 by ring]
    rcases le_or_gt 0 (1 + 2 * (u : ℝ) + 2 * v - 14 * u * v) with hpos | hneg
    · linarith [mul_nonneg (mul_nonneg (sq_nonneg (1 - (u : ℝ))) (sq_nonneg (1 - (v : ℝ)))) hpos]
    · have hprod_le : (1 - (u : ℝ)) ^ 2 * (1 - (v : ℝ)) ^ 2 *
            (-(1 + 2 * (u : ℝ) + 2 * v - 14 * u * v)) ≤
          (1 - t) ^ 4 * (14 * t ^ 2 - 4 * t - 1) :=
        mul_le_mul hw2_le (by linarith) (by linarith) (pow_nonneg (by linarith) 4)
      set s := 1 - t
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith [Real.sqrt_nonneg ((u : ℝ) * v)]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hpoly : 729 - 16807 * ((1 - t) ^ 4 * (14 * t ^ 2 - 4 * t - 1)) =
          (7 * s - 3) ^ 2 *
            (4116 * s ^ 3 * (1 - s) + s ^ 2 * (1323 - 686 * s ^ 2) + 378 * s + 81) := by
        simp only [s]; ring
      have hq_nonneg :
          0 ≤ 4116 * s ^ 3 * (1 - s) + s ^ 2 * (1323 - 686 * s ^ 2) + 378 * s + 81 := by
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4116) (pow_nonneg hs0 3))
          (by linarith : 0 ≤ 1 - s),
          mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ 1323 - 686 * s ^ 2)]
      have h729 : 0 ≤ 729 - 16807 * ((1 - t) ^ 4 * (14 * t ^ 2 - 4 * t - 1)) := by
        rw [hpoly]; exact mul_nonneg (sq_nonneg _) hq_nonneg
      linarith

/-- Global maximum $\alpha_2 = 1$ of `separateRatioG cubicRatioGen cubicRatioGen` on
`unitInterval × unitInterval`, attained at `(0, 0)`. -/
theorem separateRatioAlphaMax_cubicRatioGen :
    separateRatioAlphaMax cubicRatioGen cubicRatioGen = 1 := by
  apply le_antisymm
  · rw [separateRatioAlphaMax_le_iff contDiffOn_cubicRatioGen contDiffOn_cubicRatioGen]
    intro u v; rw [separateRatioG_cubicRatioGen]
    have hfac : (1 - (u : ℝ)) ^ 2 * (1 - v) ^ 2 * (1 + 2 * u + 2 * v - 14 * u * v) =
        ((1 - (u : ℝ)) ^ 2 * (1 + 2 * u)) * ((1 - (v : ℝ)) ^ 2 * (1 + 2 * v)) -
          18 * u * v * (1 - u) ^ 2 * (1 - v) ^ 2 := by ring
    rw [hfac]
    have hbu : (1 - (u : ℝ)) ^ 2 * (1 + 2 * u) ≤ 1 := by
      have hid : 1 - (1 - (u : ℝ)) ^ 2 * (1 + 2 * u) = (u : ℝ) ^ 2 * (3 - 2 * u) := by ring
      nlinarith [sq_nonneg (u : ℝ), u.2.2]
    have hbv : (1 - (v : ℝ)) ^ 2 * (1 + 2 * v) ≤ 1 := by
      have hid : 1 - (1 - (v : ℝ)) ^ 2 * (1 + 2 * v) = (v : ℝ) ^ 2 * (3 - 2 * v) := by ring
      nlinarith [sq_nonneg (v : ℝ), v.2.2]
    have hbv0 : 0 ≤ (1 - (v : ℝ)) ^ 2 * (1 + 2 * v) :=
      mul_nonneg (sq_nonneg _) (by linarith [v.2.1])
    have hrem : 0 ≤ 18 * (u : ℝ) * v * (1 - u) ^ 2 * (1 - v) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) u.2.1) v.2.1)
        (sq_nonneg _)) (sq_nonneg _)
    nlinarith [mul_le_mul hbu hbv hbv0 zero_le_one]
  · exact one_le_separateRatioAlphaMax contDiffOn_cubicRatioGen contDiffOn_cubicRatioGen
      cubicRatioGen_zero cubicRatioGen_zero

/-- At `θ = -30`, `separateRatioFun (-30) cubicRatioGen cubicRatioGen` is a valid bivariate
copula. -/
theorem isCopula_separateRatioFun_neg_thirty_cubicRatioGen :
    IsCopula (separateRatioFun (-30) cubicRatioGen cubicRatioGen) := by
  rw [isCopula_separateRatioFun_iff_ineq contDiffOn_cubicRatioGen contDiffOn_cubicRatioGen
    cubicRatioGen_zero cubicRatioGen_zero cubicRatioGen_one cubicRatioGen_one
    strictAntiOn_cubicRatioGen strictAntiOn_cubicRatioGen]
  intro u v
  set w := (1 - (u : ℝ)) * (1 - v)
  set p := (u : ℝ) * v
  set t := Real.sqrt w
  have hw0 : 0 ≤ w := mul_nonneg (unitInterval.one_sub_nonneg u) (unitInterval.one_sub_nonneg v)
  have hw1 : w ≤ 1 := by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
  have hp0 : 0 ≤ p := mul_nonneg u.2.1 v.2.1
  have hp1 : p ≤ 1 := by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg w
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hw1
  have ht2 : t ^ 2 = w := Real.sq_sqrt hw0
  have hsp1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have huv_add : 2 * Real.sqrt p ≤ (u : ℝ) + v := two_mul_sqrt_mul_le_add u v
  have ht_le : t ≤ 1 - Real.sqrt p := by
    have hsq_le : w ≤ (1 - Real.sqrt p) ^ 2 := by
      have hsp2 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0
      have hid : (1 - Real.sqrt p) ^ 2 - w =
          ((u : ℝ) + v - 2 * Real.sqrt p) + ((Real.sqrt p) ^ 2 - p) := by
        simp only [w, p]; ring
      linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by linarith))
  have hp_le : p ≤ (1 - t) ^ 2 := by
    have hsp_le : Real.sqrt p ≤ 1 - t := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg p) hsp_le 2
    rwa [Real.sq_sqrt hp0] at hsq
  have hden : 1 - (-30 : ℝ) * cubicRatioGen u * cubicRatioGen v = 1 + 30 * w ^ 3 := by
    simp only [cubicRatioGen_apply, w]; ring
  have hden_pos : 0 < 1 + 30 * w ^ 3 := by positivity
  have hnum_id : (1 + 30 * w ^ 3) * separateRatioIneqLHS (-30) cubicRatioGen cubicRatioGen u v =
      (1 + 30 * w ^ 3) * (1 + 90 * w ^ 2 - 60 * w ^ 3) - 180 * p * w ^ 2 * (2 - 30 * w ^ 3) := by
    rw [separateRatioIneqLHS_apply, separateRatioFun_apply, hden,
      derivWithin_cubicRatioGen u.2, derivWithin_cubicRatioGen v.2]
    simp only [cubicRatioGen_apply]
    field_simp [hden_pos.ne']
    simp only [w, p]
    ring
  suffices hnum_nonneg : 0 ≤ (1 + 30 * w ^ 3) *
      separateRatioIneqLHS (-30) cubicRatioGen cubicRatioGen u v from
    nonneg_of_mul_nonneg_right hnum_nonneg hden_pos
  rw [hnum_id]
  rcases le_or_gt (2 - 30 * w ^ 3) 0 with hcase | hcase
  · have h3w : 1 + 90 * w ^ 2 - 60 * w ^ 3 = 1 + 30 * w ^ 2 * (3 - 2 * w) := by ring
    rw [h3w]
    have h1 : 0 ≤ (1 + 30 * w ^ 3) * (1 + 30 * w ^ 2 * (3 - 2 * w)) :=
      mul_nonneg hden_pos.le (by nlinarith [sq_nonneg w])
    have h2 : 0 ≤ -180 * p * w ^ 2 * (2 - 30 * w ^ 3) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp0)
          (sq_nonneg w)) hcase
    linarith
  · have hsub_le : 180 * p * w ^ 2 * (2 - 30 * w ^ 3) ≤
        180 * (1 - t) ^ 2 * w ^ 2 * (2 - 30 * w ^ 3) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le (by norm_num)) (sq_nonneg w))
        hcase.le
    have hsos : (1 + 30 * t ^ 6) * (1 + 90 * t ^ 4 - 60 * t ^ 6) -
          180 * (1 - t) ^ 2 * t ^ 4 * (2 - 30 * t ^ 6) =
        6765 / 65536 + (90 * t ^ 5 - 60 * t ^ 6 - 1 / 4) ^ 2 +
          (t - 3 / 8) ^ 2 * (6075 / 1024 + 2025 / 64 * t + 2025 / 16 * t ^ 2 +
            30 * t ^ 3 + 420 * t ^ 3 * (1 - t)) := by ring
    have hw_t : w ^ 2 = t ^ 4 ∧ w ^ 3 = t ^ 6 := ⟨by rw [← ht2]; ring, by rw [← ht2]; ring⟩
    have htail : 0 ≤ 6075 / 1024 + 2025 / 64 * t + 2025 / 16 * t ^ 2 +
        30 * t ^ 3 + 420 * t ^ 3 * (1 - t) := by
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have ht3_1 : 0 ≤ 420 * t ^ 3 * (1 - t) :=
        mul_nonneg (mul_nonneg (by norm_num) ht3) (by linarith)
      nlinarith [sq_nonneg t]
    have hsos_pos : 0 < (1 + 30 * t ^ 6) * (1 + 90 * t ^ 4 - 60 * t ^ 6) -
        180 * (1 - t) ^ 2 * t ^ 4 * (2 - 30 * t ^ 6) := by
      rw [hsos]
      have hsq1 := sq_nonneg (90 * t ^ 5 - 60 * t ^ 6 - 1 / 4)
      have hsq2 := mul_nonneg (sq_nonneg (t - 3 / 8)) htail
      linarith
    rw [hw_t.1, hw_t.2] at hsub_le ⊢
    linarith

/-- The parameter `-30` lies strictly outside the sufficiency interval
`[1 / separateRatioAlphaMin cubicRatioGen cubicRatioGen,
  1 / separateRatioAlphaMax cubicRatioGen cubicRatioGen]`. -/
theorem neg_thirty_notMem_Icc_cubicRatioGen :
    (-30 : ℝ) ∉ Set.Icc (1 / separateRatioAlphaMin cubicRatioGen cubicRatioGen)
      (1 / separateRatioAlphaMax cubicRatioGen cubicRatioGen) := by
  rw [separateRatioAlphaMin_cubicRatioGen, separateRatioAlphaMax_cubicRatioGen, Set.mem_Icc]
  norm_num

/-- Non-reversibility of the sufficiency parameter interval under conditions A1–A3 alone: there
exist $C^1$ strictly decreasing generators `f, g` on `[0, 1]` with `f 0 = g 0 = 1`,
`f 1 = g 1 = 0`, and `f u * g v ≤ 1 - u * v` together with a parameter `θ` such that
`separateRatioFun θ f g` is a bivariate copula while
`θ ∉ [1 / separateRatioAlphaMin f g, 1 / separateRatioAlphaMax f g]`. -/
theorem exists_isCopula_separateRatioFun_notMem_Icc :
    ∃ (θ : ℝ) (f g : ℝ → ℝ),
      ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
      f 0 = 1 ∧ g 0 = 1 ∧ f 1 = 0 ∧ g 1 = 0 ∧
      StrictAntiOn f (Set.Icc 0 1) ∧ StrictAntiOn g (Set.Icc 0 1) ∧
      (∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v) ∧
      IsCopula (separateRatioFun θ f g) ∧
      θ ∉ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g) :=
  ⟨-30, cubicRatioGen, cubicRatioGen, contDiffOn_cubicRatioGen, contDiffOn_cubicRatioGen,
    cubicRatioGen_zero, cubicRatioGen_zero, cubicRatioGen_one, cubicRatioGen_one,
    strictAntiOn_cubicRatioGen, strictAntiOn_cubicRatioGen, cubicRatioGen_mul_le_one_sub_mul,
    isCopula_separateRatioFun_neg_thirty_cubicRatioGen, neg_thirty_notMem_Icc_cubicRatioGen⟩

/-- Continuity of `piecewiseLinearCap M` on `ℝ` when `0 < M`. -/
theorem continuous_piecewiseLinearCap {M : ℝ} (hM : 0 < M) :
    Continuous (piecewiseLinearCap M) := by
  rw [funext (piecewiseLinearCap_eq_min hM)]
  exact continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))

/-- For any concave $C^1$ function `f` on `Set.Icc 0 1` with `f 0 = 1` and `f 1 = 0`, the negated
right-endpoint derivative satisfies `1 ≤ -derivWithin f (Set.Icc 0 1) 1`. -/
theorem one_le_neg_derivWithin_one_of_concaveOn {f : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) :
    1 ≤ -derivWithin f (Set.Icc 0 1) 1 := by
  have hsl := hf_conc.derivWithin_le_slope
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
    (hf_reg.differentiableOn one_ne_zero 1 (Set.right_mem_Icc.mpr zero_le_one))
  rw [slope_def_field, hf1, hf0] at hsl; linarith

/-- Every antitone concave $C^1$ generator `f` on `Set.Icc 0 1` with `f 0 = 1` and `f 1 = 0` is
pointwise bounded above on `[0, 1]` by `piecewiseLinearCap (-derivWithin f (Set.Icc 0 1) 1)`. -/
theorem le_piecewiseLinearCap_of_concaveOn {f : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf0 : f 0 = 1) (hf1 : f 1 = 0)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    f u ≤ piecewiseLinearCap (-derivWithin f (Set.Icc 0 1) 1) u := by
  have hM := one_le_neg_derivWithin_one_of_concaveOn hf_reg hf0 hf1 hf_conc
  rw [piecewiseLinearCap_eq_min (zero_lt_one.trans_le hM), le_min_iff]
  refine ⟨by rw [← hf0]; exact hf_anti (Set.left_mem_Icc.mpr zero_le_one) hu hu.1, ?_⟩
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · simp [hf1]
  · have hsl := hf_conc.derivWithin_le_slope hu (Set.right_mem_Icc.mpr zero_le_one) hu_lt
      (hf_reg.differentiableOn one_ne_zero 1 (Set.right_mem_Icc.mpr zero_le_one))
    rw [slope_def_field, hf1, zero_sub, le_div_iff₀ (sub_pos.mpr hu_lt)] at hsl; linarith

private lemma piecewiseLinearCap_mul_le_of_le {M N u v : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ M) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    piecewiseLinearCap M u * piecewiseLinearCap N v ≤ M * (1 - u * v) := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hM : 1 ≤ M := hN.trans hNM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  rcases le_or_gt u (1 - 1 / M) with hu_cap | hu_cap <;>
    rcases le_or_gt v (1 - 1 / N) with hv_cap | hv_cap
  · rw [piecewiseLinearCap_of_le hu_cap, piecewiseLinearCap_of_le hv_cap, mul_one]
    have hinv : 1 / M ≤ 1 / N := one_div_le_one_div_of_le hN_pos hNM
    have hv_M : v ≤ 1 - 1 / M := by linarith
    have huv : u * v ≤ (1 - 1 / M) * (1 - 1 / M) :=
      mul_le_mul hu_cap hv_M hv.1 (by linarith [hu.1])
    have hsub : 1 - (1 - 1 / M) * (1 - 1 / M) ≤ 1 - u * v := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hM_pos.le
    have hsimp : M * (1 - (1 - 1 / M) * (1 - 1 / M)) = 2 - 1 / M := by
      field_simp [hM_pos.ne']; ring
    have h1M : 1 / M ≤ 1 := div_le_one_of_le₀ hM hM_pos.le
    linarith
  · rw [piecewiseLinearCap_of_le hu_cap, piecewiseLinearCap_of_gt hv_cap, one_mul]
    have hv_nonneg : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
    have h1 : N * (1 - v) ≤ M * (1 - v) := mul_le_mul_of_nonneg_right hNM hv_nonneg
    have h2 : 1 - v ≤ 1 - u * v := by nlinarith [hu.2, hv.1]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)
  · rw [piecewiseLinearCap_of_gt hu_cap, piecewiseLinearCap_of_le hv_cap, mul_one]
    have h2 : 1 - u ≤ 1 - u * v := by nlinarith [hu.1, hv.2]
    exact mul_le_mul_of_nonneg_left h2 hM_pos.le
  · rw [piecewiseLinearCap_of_gt hu_cap, piecewiseLinearCap_of_gt hv_cap]
    have hNv_lt : N * (1 - v) < 1 := by
      have h := mul_lt_mul_of_pos_left (show 1 - v < 1 / N by linarith) hN_pos
      rwa [mul_one_div_cancel hN_pos.ne'] at h
    have hMu_nonneg : 0 ≤ M * (1 - u) := mul_nonneg hM_pos.le (sub_nonneg.mpr hu.2)
    have h1 : M * (1 - u) * (N * (1 - v)) ≤ M * (1 - u) * 1 :=
      mul_le_mul_of_nonneg_left hNv_lt.le hMu_nonneg
    have h2 : 1 - u ≤ 1 - u * v := by nlinarith [hu.1, hv.2]
    exact (h1.trans_eq (mul_one _)).trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)

/-- Product upper bound `piecewiseLinearCap M u * piecewiseLinearCap N v ≤ max M N * (1 - u * v)`
for `1 ≤ M`, `1 ≤ N`, and `u, v ∈ Set.Icc 0 1`. -/
theorem piecewiseLinearCap_mul_le {M N u v : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    piecewiseLinearCap M u * piecewiseLinearCap N v ≤ max M N * (1 - u * v) := by
  rcases le_total N M with hNM | hMN
  · rw [max_eq_left hNM]
    exact piecewiseLinearCap_mul_le_of_le hN hNM hu hv
  · rw [max_eq_right hMN, mul_comm (piecewiseLinearCap M u), mul_comm u v]
    exact piecewiseLinearCap_mul_le_of_le hM hMN hv hu

/-- For strictly decreasing concave $C^1$ generators `f, g` on `Set.Icc 0 1` with
`f 0 = g 0 = 1` and `f 1 = g 1 = 0`, the product bound
`f u * g v ≤ separateRatioAlphaMax f g * (1 - u * v)` holds on `unitInterval × unitInterval`. -/
theorem mul_le_alphaMax_mul_one_sub_mul {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (u v : unitInterval) :
    f u * g v ≤ separateRatioAlphaMax f g * (1 - (u : ℝ) * v) := by
  set M := -derivWithin f (Set.Icc 0 1) 1; set N := -derivWithin g (Set.Icc 0 1) 1
  have hM := one_le_neg_derivWithin_one_of_concaveOn hf_reg hf0 hf1 hf_conc
  have hN := one_le_neg_derivWithin_one_of_concaveOn hg_reg hg0 hg1 hg_conc
  have hfu_le := le_piecewiseLinearCap_of_concaveOn hf_reg hf0 hf1 hf_anti.antitoneOn hf_conc u.2
  have hgv_le := le_piecewiseLinearCap_of_concaveOn hg_reg hg0 hg1 hg_anti.antitoneOn hg_conc v.2
  have hfu0 : 0 ≤ f u := by
    rw [← hf1]; exact hf_anti.antitoneOn u.2 (Set.right_mem_Icc.mpr zero_le_one) u.2.2
  have hgv0 : 0 ≤ g v := by
    rw [← hg1]; exact hg_anti.antitoneOn v.2 (Set.right_mem_Icc.mpr zero_le_one) v.2.2
  have hM_le_α₂ : M ≤ separateRatioAlphaMax f g := by
    have h10 := le_separateRatioAlphaMax hf_reg hg_reg 1 0
    rwa [separateRatioG_zero_right, hg0, mul_one, Icc.coe_one, hf1, zero_sub, one_mul] at h10
  have hN_le_α₂ : N ≤ separateRatioAlphaMax f g := by
    have h01 := le_separateRatioAlphaMax hf_reg hg_reg 0 1
    rwa [separateRatioG_zero_left, hf0, one_mul, Icc.coe_one, hg1, zero_sub, one_mul] at h01
  exact ((mul_le_mul hfu_le hgv_le hgv0 (hfu0.trans hfu_le)).trans
    (piecewiseLinearCap_mul_le hM hN u.2 v.2)).trans
    (mul_le_mul_of_nonneg_right (max_le hM_le_α₂ hN_le_α₂)
      (by nlinarith [u.2.1, u.2.2, v.2.1, v.2.2]))

/-! ### Section 5: Necessity When the Boundary Attains the Global Maximum -/

/-- For any concave $C^1$ function `f` on `Set.Icc 0 1`, the auxiliary function
`u ↦ f u - u * derivWithin f (Set.Icc 0 1) u` is monotone nondecreasing on `Set.Icc 0 1`. -/
theorem monotoneOn_sub_mul_derivWithin_of_concaveOn {f : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) :
    MonotoneOn (fun u ↦ f u - u * derivWithin f (Set.Icc 0 1) u) (Set.Icc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  rcases eq_or_lt_of_le hu with rfl | hlt
  · exact le_rfl
  · have hdf := hf_reg.differentiableOn one_ne_zero
    have hsl := hf_conc.derivWithin_le_slope hu₁ hu₂ hlt (hdf u₂ hu₂)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    have hanti := hf_conc.antitoneOn_derivWithin hdf hu₁ hu₂ hu
    have hmul := mul_le_mul_of_nonneg_left hanti hu₁.1
    linarith

private lemma sSup_sub_mul_derivWithin_eq {f : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hf1 : f 1 = 0)
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) :
    sSup (Set.range (fun u : unitInterval ↦
      f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u)) = -derivWithin f (Set.Icc 0 1) 1 := by
  have hmono := monotoneOn_sub_mul_derivWithin_of_concaveOn hf_reg hf_conc
  have hub : ∀ u : unitInterval,
      f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u ≤ -derivWithin f (Set.Icc 0 1) 1 := fun u ↦ by
    have h := hmono u.2 (Set.right_mem_Icc.mpr zero_le_one) u.2.2
    simpa only [hf1, zero_sub, one_mul] using h
  have hbdd : BddAbove (Set.range (fun u : unitInterval ↦
      f u - (u : ℝ) * derivWithin f (Set.Icc 0 1) u)) :=
    ⟨-derivWithin f (Set.Icc 0 1) 1, by rintro _ ⟨u, rfl⟩; exact hub u⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hub u)) ?_
  exact le_csSup hbdd ⟨1, by simp [hf1]⟩

/-- For antitone concave $C^1$ generators `f, g` on `Set.Icc 0 1` with `f 0 = g 0 = 1` and
`f 1 = g 1 = 0`, the boundary maximum `separateRatioBoundaryMax f g` equals
`max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1)`. -/
theorem separateRatioBoundaryMax_eq_max_neg_deriv_one {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) (hg_anti : AntitoneOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g) :
    separateRatioBoundaryMax f g =
      max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) := by
  rw [separateRatioBoundaryMax_eq_max hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti,
    sSup_sub_mul_derivWithin_eq hf_reg hf1 hf_conc,
    sSup_sub_mul_derivWithin_eq hg_reg hg1 hg_conc]

/-- For antitone concave $C^1$ generators `f, g` on `Set.Icc 0 1` vanishing at `1`, the global
minimum `separateRatioAlphaMin f g` equals
`-((-derivWithin f (Set.Icc 0 1) 1) * (-derivWithin g (Set.Icc 0 1) 1))`, attained at `(1, 1)`. -/
theorem separateRatioAlphaMin_eq_neg_mul_deriv_one {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) (hg_anti : AntitoneOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g) :
    separateRatioAlphaMin f g =
      -((-derivWithin f (Set.Icc 0 1) 1) * (-derivWithin g (Set.Icc 0 1) 1)) := by
  apply le_antisymm
  · refine (separateRatioAlphaMin_le hf_reg hg_reg 1 1).trans_eq ?_
    rw [separateRatioG_one_one hf1 hg1]; ring
  · rw [le_separateRatioAlphaMin_iff hf_reg hg_reg]; intro u v
    have hfu0 : 0 ≤ f u := by
      rw [← hf1]; exact hf_anti u.2 (Set.right_mem_Icc.mpr zero_le_one) u.2.2
    have hgv0 : 0 ≤ g v := by
      rw [← hg1]; exact hg_anti v.2 (Set.right_mem_Icc.mpr zero_le_one) v.2.2
    have hdf_le := derivWithin_Icc_nonpos_of_antitoneOn hf_anti u.2
    have hdg_le := derivWithin_Icc_nonpos_of_antitoneOn hg_anti v.2
    have hdf_anti := hf_conc.antitoneOn_derivWithin (hf_reg.differentiableOn one_ne_zero)
      u.2 (Set.right_mem_Icc.mpr zero_le_one) u.2.2
    have hdg_anti := hg_conc.antitoneOn_derivWithin (hg_reg.differentiableOn one_ne_zero)
      v.2 (Set.right_mem_Icc.mpr zero_le_one) v.2.2
    have huf_le : (u : ℝ) * (-derivWithin f (Set.Icc 0 1) u) ≤ -derivWithin f (Set.Icc 0 1) 1 :=
      (mul_le_mul_of_nonneg_right u.2.2 (neg_nonneg.mpr hdf_le)).trans (by linarith)
    have hvg_le : (v : ℝ) * (-derivWithin g (Set.Icc 0 1) v) ≤ -derivWithin g (Set.Icc 0 1) 1 :=
      (mul_le_mul_of_nonneg_right v.2.2 (neg_nonneg.mpr hdg_le)).trans (by linarith)
    have hprod_le := mul_le_mul huf_le hvg_le (mul_nonneg v.2.1 (neg_nonneg.mpr hdg_le))
      ((mul_nonneg u.2.1 (neg_nonneg.mpr hdf_le)).trans huf_le)
    have hexp : separateRatioG f g u v =
        f u * g v + (v : ℝ) * f u * (-derivWithin g (Set.Icc 0 1) v) +
          (u : ℝ) * (-derivWithin f (Set.Icc 0 1) u) * g v -
          ((u : ℝ) * (-derivWithin f (Set.Icc 0 1) u)) *
            ((v : ℝ) * (-derivWithin g (Set.Icc 0 1) v)) := by rw [separateRatioG_apply]; ring
    rw [hexp]
    linarith [mul_nonneg hfu0 hgv0, mul_nonneg (mul_nonneg v.2.1 hfu0) (neg_nonneg.mpr hdg_le),
      mul_nonneg (mul_nonneg u.2.1 (neg_nonneg.mpr hdf_le)) hgv0]

/-- **Necessity of the parameter interval when the boundary attains $\alpha_2$**: if `f, g` are
strictly decreasing concave $C^1$ generators on `Set.Icc 0 1` with `f 0 = g 0 = 1` and
`f 1 = g 1 = 0` satisfying `separateRatioAlphaMax f g = separateRatioBoundaryMax f g`, then
`IsCopula (separateRatioFun θ f g)` implies
`θ ∈ [1 / separateRatioAlphaMin f g, 1 / separateRatioAlphaMax f g]`. -/
theorem mem_Icc_of_isCopula_separateRatioFun_of_alphaMax_eq_boundaryMax {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hα₂ : separateRatioAlphaMax f g = separateRatioBoundaryMax f g)
    (hC : IsCopula (separateRatioFun θ f g)) :
    θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g) := by
  have hineq := (isCopula_separateRatioFun_iff_ineq hf_reg hg_reg hf0 hg0 hf1 hg1
    hf_anti hg_anti).mp hC
  set a := -derivWithin f (Set.Icc 0 1) 1; set b := -derivWithin g (Set.Icc 0 1) 1
  have ha_pos : 0 < a := zero_lt_one.trans_le
    (one_le_neg_derivWithin_one_of_concaveOn hf_reg hf0 hf1 hf_conc)
  have hb_pos : 0 < b := zero_lt_one.trans_le
    (one_le_neg_derivWithin_one_of_concaveOn hg_reg hg0 hg1 hg_conc)
  refine ⟨?_, ?_⟩
  · rw [separateRatioAlphaMin_eq_neg_mul_deriv_one hf_reg hg_reg hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc]
    have h11 := hineq 1 1
    simp only [separateRatioIneqLHS_apply, separateRatioFun_apply, Icc.coe_one, hf1, hg1,
      mul_zero, sub_zero, div_one, zero_sub, one_mul] at h11
    have hle := (div_le_iff₀ (mul_pos ha_pos hb_pos)).mpr (show -1 ≤ θ * (a * b) by
      simp only [a, b]; linarith)
    rwa [show (1 : ℝ) / -(a * b) = -1 / (a * b) by ring]
  · rw [hα₂, separateRatioBoundaryMax_eq_max_neg_deriv_one hf_reg hg_reg hf0 hg0 hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc]
    have h10 := hineq 1 0
    simp only [separateRatioIneqLHS_apply, separateRatioFun_zero_right, Icc.coe_one, Icc.coe_zero,
      hf1, hg0, zero_mul, sub_zero, zero_sub, one_mul, mul_one] at h10
    have hθa : θ ≤ 1 / a := (le_div_iff₀ ha_pos).mpr (by simp only [a]; linarith)
    have h01 := hineq 0 1
    simp only [separateRatioIneqLHS_apply, separateRatioFun_zero_left, Icc.coe_zero, Icc.coe_one,
      hf0, hg1, zero_mul, sub_zero, zero_sub, one_mul] at h01
    have hθb : θ ≤ 1 / b := (le_div_iff₀ hb_pos).mpr (by simp only [b]; linarith)
    rcases le_total a b with hab | hba
    · rwa [max_eq_right hab]
    · rwa [max_eq_left hba]

/-! ### Section 6: Derivative Restriction `B4`, Smooth Counterexample, and Main Characterization -/

/-- On the affine ramp `1 - 1 / M < u`, `piecewiseLinearCap M` has constant derivative `-M`. -/
theorem deriv_piecewiseLinearCap_of_gt {M u : ℝ} (hu : 1 - 1 / M < u) :
    deriv (piecewiseLinearCap M) u = -M := by
  have hev : piecewiseLinearCap M =ᶠ[𝓝 u] fun x ↦ M * (1 - x) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact piecewiseLinearCap_of_gt hx
  have hd : HasDerivAt (fun x : ℝ ↦ M * (1 - x)) (-M) u := by
    convert ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).const_mul M using 1
    ring
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- On the affine ramp `1 - 1 / M < u`, the diagonal auxiliary expression for
`piecewiseLinearCap M` simplifies to `M ^ 2 - 2 * M ^ 2 * u ^ 2`. -/
theorem diag_piecewiseLinearCap_of_gt {M u : ℝ} (hu : 1 - 1 / M < u) :
    (piecewiseLinearCap M u - u * deriv (piecewiseLinearCap M) u) ^ 2 -
        2 * u ^ 2 * (deriv (piecewiseLinearCap M) u) ^ 2 =
      M ^ 2 - 2 * M ^ 2 * u ^ 2 := by
  rw [piecewiseLinearCap_of_gt hu, deriv_piecewiseLinearCap_of_gt hu]; ring

/-- When `1 < M < 2`, the right-hand limit `-M ^ 2 - 2 + 4 * M` at `1 - 1 / M` strictly exceeds `M`,
and there exists `u ∈ Set.Ioo (1 - 1 / M) 1` where the diagonal expression of
`piecewiseLinearCap M` strictly exceeds `M`. -/
theorem exists_mem_Ioo_diag_piecewiseLinearCap_gt {M : ℝ} (hM₁ : 1 < M) (hM₂ : M < 2) :
    -M ^ 2 - 2 + 4 * M > M ∧
      ∃ u ∈ Set.Ioo (1 - 1 / M) 1,
        M < (piecewiseLinearCap M u - u * deriv (piecewiseLinearCap M) u) ^ 2 -
          2 * u ^ 2 * (deriv (piecewiseLinearCap M) u) ^ 2 := by
  have hM_pos : 0 < M := zero_lt_one.trans hM₁
  have hlim_gt : M < -M ^ 2 - 2 + 4 * M := by
    have hfac : (-M ^ 2 - 2 + 4 * M) - M = (M - 1) * (2 - M) := by ring
    nlinarith
  refine ⟨hlim_gt, ?_⟩
  have hx0_lt_one : 1 - 1 / M < 1 := sub_lt_self 1 (one_div_pos.mpr hM_pos)
  have hx0_pos : 0 < 1 - 1 / M := sub_pos.mpr (div_lt_one hM_pos |>.mpr hM₁)
  let δ := min ((1 - (1 - 1 / M)) / 2) (((-M ^ 2 - 2 + 4 * M) - M) / (8 * M ^ 2))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hx0_lt_one))
    (div_pos (sub_pos.mpr hlim_gt) (by positivity))
  let u := (1 - 1 / M) + δ
  have hu_gt : 1 - 1 / M < u := by simp only [u]; linarith
  have hu_lt : u < 1 := by
    have hle : δ ≤ (1 - (1 - 1 / M)) / 2 := min_le_left _ _
    simp only [u]; linarith
  refine ⟨u, ⟨hu_gt, hu_lt⟩, ?_⟩
  rw [diag_piecewiseLinearCap_of_gt hu_gt]
  have hx0_val : M ^ 2 - 2 * M ^ 2 * (1 - 1 / M) ^ 2 = -M ^ 2 - 2 + 4 * M := by
    field_simp [hM_pos.ne']; ring
  have hu_sq : u ^ 2 - (1 - 1 / M) ^ 2 = δ * (u + (1 - 1 / M)) := by simp only [u]; ring
  have hsum_le : u + (1 - 1 / M) ≤ 2 := by linarith
  have hδ_bound : δ ≤ ((-M ^ 2 - 2 + 4 * M) - M) / (8 * M ^ 2) := min_le_right _ _
  have hdiff_le : 2 * M ^ 2 * (u ^ 2 - (1 - 1 / M) ^ 2) ≤ ((-M ^ 2 - 2 + 4 * M) - M) / 2 := by
    rw [hu_sq]
    have h1 : δ * (u + (1 - 1 / M)) ≤ δ * 2 :=
      mul_le_mul_of_nonneg_left hsum_le hδ_pos.le
    have h2 : 2 * M ^ 2 * (δ * (u + (1 - 1 / M))) ≤ 4 * M ^ 2 * δ := by nlinarith
    have h3 : 4 * M ^ 2 * δ ≤ ((-M ^ 2 - 2 + 4 * M) - M) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hδ_bound (by positivity : (0 : ℝ) ≤ 4 * M ^ 2)
      have hsimp : 4 * M ^ 2 * (((-M ^ 2 - 2 + 4 * M) - M) / (8 * M ^ 2)) =
          ((-M ^ 2 - 2 + 4 * M) - M) / 2 := by field_simp [hM_pos.ne']; ring
      linarith
    linarith
  linarith

/-- Unnormalized smooth hyperbolic-cap approximation
$1 + \frac{3}{2}(1 - u) - \sqrt{(1 - \frac{3}{2}(1 - u))^2 + \frac{1}{1000}}$. -/
def hyperbolicCapRaw (u : ℝ) : ℝ :=
  1 + (3 / 2 : ℝ) * (1 - u) - Real.sqrt ((1 - (3 / 2 : ℝ) * (1 - u)) ^ 2 + 1 / 1000)

theorem hyperbolicCapRaw_def (u : ℝ) :
    hyperbolicCapRaw u = 1 + (3 / 2 : ℝ) * (1 - u) -
      Real.sqrt ((1 - (3 / 2 : ℝ) * (1 - u)) ^ 2 + 1 / 1000) := (rfl)

@[simp, grind =]
theorem hyperbolicCapRaw_apply (u : ℝ) :
    hyperbolicCapRaw u = 1 + (3 / 2 : ℝ) * (1 - u) -
      Real.sqrt ((1 - (3 / 2 : ℝ) * (1 - u)) ^ 2 + 1 / 1000) := (rfl)

/-- Normalized smooth hyperbolic-cap generator on `[0, 1]` satisfying `hyperbolicCapGen 0 = 1` and
`hyperbolicCapGen 1 = 0`. -/
def hyperbolicCapGen (u : ℝ) : ℝ :=
  (hyperbolicCapRaw u - hyperbolicCapRaw 1) / (hyperbolicCapRaw 0 - hyperbolicCapRaw 1)

theorem hyperbolicCapGen_def (u : ℝ) :
    hyperbolicCapGen u =
      (hyperbolicCapRaw u - hyperbolicCapRaw 1) / (hyperbolicCapRaw 0 - hyperbolicCapRaw 1) := (rfl)

@[simp, grind =]
theorem hyperbolicCapGen_apply (u : ℝ) :
    hyperbolicCapGen u =
      (hyperbolicCapRaw u - hyperbolicCapRaw 1) / (hyperbolicCapRaw 0 - hyperbolicCapRaw 1) := (rfl)

private lemma contDiff_hyperbolicCapRaw : ContDiff ℝ 1 hyperbolicCapRaw := by
  rw [funext hyperbolicCapRaw_def]
  have hw : ContDiff ℝ 1 (fun u : ℝ ↦ 1 - (3 / 2 : ℝ) * (1 - u)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))).sub
    ((hw.pow 2 |>.add contDiff_const).sqrt fun u ↦ by positivity)

private lemma hasDerivAt_hyperbolicCapRaw (u : ℝ) :
    HasDerivAt hyperbolicCapRaw
      (-(3 / 2 : ℝ) * (1 + (1 - (3 / 2 : ℝ) * (1 - u)) /
        Real.sqrt ((1 - (3 / 2 : ℝ) * (1 - u)) ^ 2 + 1 / 1000))) u := by
  set w := 1 - (3 / 2 : ℝ) * (1 - u)
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    convert (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u) using 1; ring
  have hw : HasDerivAt (fun x : ℝ ↦ 1 - (3 / 2 : ℝ) * (1 - x)) (3 / 2) u := by
    convert (hasDerivAt_const u (1 : ℝ)).fun_sub (h1x.const_mul (3 / 2 : ℝ)) using 1; ring
  have hrad_pos : 0 < w ^ 2 + 1 / 1000 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 - (3 / 2 : ℝ) * (1 - x)) ^ 2 + 1 / 1000)
      (2 * w * (3 / 2)) u := by
    convert (hw.fun_pow 2).fun_add (hasDerivAt_const u (1 / 1000 : ℝ)) using 1
    simp only [w]; ring
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (3 / 2 : ℝ) * (1 - x)) (-(3 / 2)) u := by
    convert (hasDerivAt_const u (1 : ℝ)).fun_add (h1x.const_mul (3 / 2 : ℝ)) using 1; ring
  change HasDerivAt (fun x : ℝ ↦ 1 + (3 / 2 : ℝ) * (1 - x) -
      Real.sqrt ((1 - (3 / 2 : ℝ) * (1 - x)) ^ 2 + 1 / 1000)) _ u
  convert hlin.fun_sub (hsq.sqrt hrad_pos.ne') using 1
  have hsqrt_pos : 0 < Real.sqrt (w ^ 2 + 1 / 1000) := Real.sqrt_pos.mpr hrad_pos
  change _ = -(3 / 2 : ℝ) - 2 * w * (3 / 2) / (2 * Real.sqrt (w ^ 2 + 1 / 1000))
  field_simp [hsqrt_pos.ne']
  ring

private lemma deriv_hyperbolicCapRaw_neg (u : ℝ) : deriv hyperbolicCapRaw u < 0 := by
  rw [(hasDerivAt_hyperbolicCapRaw u).deriv]
  set w := 1 - (3 / 2 : ℝ) * (1 - u)
  have hs_pos : 0 < Real.sqrt (w ^ 2 + 1 / 1000) := Real.sqrt_pos.mpr (by positivity)
  have habs_lt : |w| < Real.sqrt (w ^ 2 + 1 / 1000) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
  have hw_gt : -Real.sqrt (w ^ 2 + 1 / 1000) < w :=
    (neg_lt_neg habs_lt).trans_le (neg_abs_le w)
  have hdiv : -1 < w / Real.sqrt (w ^ 2 + 1 / 1000) :=
    (lt_div_iff₀ hs_pos).mpr (by linarith)
  linarith

private lemma strictAntiOn_hyperbolicCapRaw : StrictAntiOn hyperbolicCapRaw (Set.Icc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 1) contDiff_hyperbolicCapRaw.continuous.continuousOn
    fun x _ ↦ deriv_hyperbolicCapRaw_neg x

private lemma hyperbolicCapRaw_denom_pos : 0 < hyperbolicCapRaw 0 - hyperbolicCapRaw 1 :=
  sub_pos.mpr (strictAntiOn_hyperbolicCapRaw (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one)

/-- `hyperbolicCapGen` is $C^1$ on `Set.Icc 0 1`. -/
theorem contDiffOn_hyperbolicCapGen : ContDiffOn ℝ 1 hyperbolicCapGen (Set.Icc 0 1) := by
  have heq : hyperbolicCapGen = fun u ↦
      (hyperbolicCapRaw u - hyperbolicCapRaw 1) / (hyperbolicCapRaw 0 - hyperbolicCapRaw 1) :=
    funext hyperbolicCapGen_def
  rw [heq]
  exact ((contDiff_hyperbolicCapRaw.sub contDiff_const).div_const _).contDiffOn

/-- Left-endpoint normalization `hyperbolicCapGen 0 = 1`. -/
theorem hyperbolicCapGen_zero : hyperbolicCapGen 0 = 1 := by
  rw [hyperbolicCapGen_apply, div_self hyperbolicCapRaw_denom_pos.ne']

/-- Right-endpoint vanishing `hyperbolicCapGen 1 = 0`. -/
theorem hyperbolicCapGen_one : hyperbolicCapGen 1 = 0 := by
  rw [hyperbolicCapGen_apply, sub_self, zero_div]

/-- `hyperbolicCapGen` is strictly decreasing on `Set.Icc 0 1`. -/
theorem strictAntiOn_hyperbolicCapGen : StrictAntiOn hyperbolicCapGen (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [hyperbolicCapGen_apply, hyperbolicCapGen_apply]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (strictAntiOn_hyperbolicCapRaw hx hy hxy) _) hyperbolicCapRaw_denom_pos

/-- `hyperbolicCapGen` is concave on `Set.Icc 0 1`. -/
theorem concaveOn_hyperbolicCapGen : ConcaveOn ℝ (Set.Icc 0 1) hyperbolicCapGen := by
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt (t ^ 2 + 1 / 1000)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      ((1 / 1000) / ((t ^ 2 + 1 / 1000) * Real.sqrt (t ^ 2 + 1 / 1000))) t := fun t ↦ by
    have hrad_pos : 0 < t ^ 2 + 1 / 1000 := by positivity
    have hs_pos : 0 < Real.sqrt (t ^ 2 + 1 / 1000) := Real.sqrt_pos.mpr hrad_pos
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1 / 1000) (2 * t) t := by
      convert ((hasDerivAt_id' t).fun_pow 2).fun_add (hasDerivAt_const t (1 / 1000 : ℝ)) using 1
      ring
    have hq := (hasDerivAt_id' t).fun_div (hsq.sqrt hrad_pos.ne') hs_pos.ne'
    convert hq using 1
    set s := Real.sqrt (t ^ 2 + 1 / 1000)
    have hsq_s : s ^ 2 = t ^ 2 + 1 / 1000 := Real.sq_sqrt hrad_pos.le
    have hlhs : (1 / 1000 : ℝ) / ((t ^ 2 + 1 / 1000) * s) = (s ^ 2 - t ^ 2) / (s ^ 2 * s) := by
      rw [hsq_s]; ring
    rw [hlhs]
    field_simp [hs_pos.ne']
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun t ↦ (hφ_deriv t).differentiableAt) fun t ↦ by
      rw [(hφ_deriv t).deriv]; positivity
  have hraw_anti_deriv : AntitoneOn (deriv hyperbolicCapRaw) (interior (Set.Icc 0 1)) := by
    intro x _ y _ hxy
    rw [(hasDerivAt_hyperbolicCapRaw x).deriv, (hasDerivAt_hyperbolicCapRaw y).deriv]
    have hw_le : 1 - (3 / 2 : ℝ) * (1 - x) ≤ 1 - (3 / 2 : ℝ) * (1 - y) := by linarith
    have hφ_le : φ (1 - (3 / 2 : ℝ) * (1 - x)) ≤ φ (1 - (3 / 2 : ℝ) * (1 - y)) := hφ_mono hw_le
    simp only [φ] at hφ_le
    linarith
  have hraw_conc : ConcaveOn ℝ (Set.Icc 0 1) hyperbolicCapRaw :=
    hraw_anti_deriv.concaveOn_of_deriv (convex_Icc 0 1)
      contDiff_hyperbolicCapRaw.continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_hyperbolicCapRaw x).differentiableAt.differentiableWithinAt)
  have heq : hyperbolicCapGen =
      (hyperbolicCapRaw 0 - hyperbolicCapRaw 1)⁻¹ •
        fun u ↦ hyperbolicCapRaw u + (-hyperbolicCapRaw 1) := by
    ext u; simp [hyperbolicCapGen_apply, sub_eq_add_neg, div_eq_inv_mul]
  rw [heq]
  exact (hraw_conc.add_const _).smul (inv_nonneg.mpr hyperbolicCapRaw_denom_pos.le)

/-- Smooth concave counterexample showing condition B4 cannot be omitted: `hyperbolicCapGen`
satisfies B1, B2, and B3 (`ContDiffOn ℝ 1`, `0 ↦ 1`, `1 ↦ 0`, `StrictAntiOn`, `ConcaveOn`), yet
`separateRatioBoundaryMax hyperbolicCapGen hyperbolicCapGen` is strictly less than
`separateRatioAlphaMax hyperbolicCapGen hyperbolicCapGen`. -/
theorem separateRatioBoundaryMax_lt_alphaMax_hyperbolicCapGen :
    separateRatioBoundaryMax hyperbolicCapGen hyperbolicCapGen <
      separateRatioAlphaMax hyperbolicCapGen hyperbolicCapGen := by
  rw [separateRatioBoundaryMax_eq_max_neg_deriv_one contDiffOn_hyperbolicCapGen
    contDiffOn_hyperbolicCapGen hyperbolicCapGen_zero hyperbolicCapGen_zero
    hyperbolicCapGen_one hyperbolicCapGen_one strictAntiOn_hyperbolicCapGen.antitoneOn
    strictAntiOn_hyperbolicCapGen.antitoneOn concaveOn_hyperbolicCapGen concaveOn_hyperbolicCapGen,
    max_self]
  let u₀ : unitInterval := ⟨9 / 25, by norm_num, by norm_num⟩
  refine lt_of_lt_of_le ?_
    (le_separateRatioAlphaMax contDiffOn_hyperbolicCapGen contDiffOn_hyperbolicCapGen u₀ u₀)
  set D := hyperbolicCapRaw 0 - hyperbolicCapRaw 1
  have hD_pos : 0 < D := hyperbolicCapRaw_denom_pos
  have hd_gen : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin hyperbolicCapGen (Set.Icc 0 1) x = deriv hyperbolicCapRaw x / D := fun x hx ↦ by
    have hd : HasDerivAt hyperbolicCapGen (deriv hyperbolicCapRaw x / D) x := by
      have h1 := ((hasDerivAt_hyperbolicCapRaw x).sub_const (hyperbolicCapRaw 1)).div_const D
      have heq : (fun t ↦ (hyperbolicCapRaw t - hyperbolicCapRaw 1) / D) = hyperbolicCapGen :=
        funext fun t ↦ (hyperbolicCapGen_def t).symm
      rw [heq, ← (hasDerivAt_hyperbolicCapRaw x).deriv] at h1
      exact h1
    rw [derivWithin_Icc_zero_one_eq_deriv hd.differentiableAt hx, hd.deriv]
  set s₀ := Real.sqrt (251 / 1000)
  set s₁ := Real.sqrt (1001 / 1000)
  set sᵤ := Real.sqrt (13 / 5000)
  have hs₀_lo : (1 / 2 : ℝ) < s₀ := by simp only [s₀]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs₀_hi : s₀ < 502 / 1000 := by simp only [s₀]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs₁_lo : (1 : ℝ) < s₁ := by simp only [s₁]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs₁_hi : s₁ < 1001 / 1000 := by simp only [s₁]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsᵤ_lo : (1 / 20 : ℝ) < sᵤ := by simp only [sᵤ]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsᵤ_hi : sᵤ < 51 / 1000 := by simp only [sᵤ]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hD_eq : D = 3 / 2 - s₀ + s₁ := by
    simp only [D, hyperbolicCapRaw_apply, s₀, s₁]; norm_num; ring
  have hd1 : -derivWithin hyperbolicCapGen (Set.Icc 0 1) 1 = ((3 / 2 : ℝ) * (1 + 1 / s₁)) / D := by
    rw [hd_gen 1 (Set.right_mem_Icc.mpr zero_le_one), (hasDerivAt_hyperbolicCapRaw 1).deriv]
    simp only [s₁]; norm_num; ring
  have hdu₀ : derivWithin hyperbolicCapGen (Set.Icc 0 1) u₀ =
      -((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ)) / D := by
    rw [hd_gen u₀ u₀.2, (hasDerivAt_hyperbolicCapRaw u₀).deriv]; simp only [u₀, sᵤ]; norm_num
  have hfu₀ : hyperbolicCapGen u₀ = (24 / 25 - sᵤ + s₁) / D := by
    rw [hyperbolicCapGen_apply, show hyperbolicCapRaw u₀ - hyperbolicCapRaw 1 = 24 / 25 - sᵤ + s₁
      by simp only [hyperbolicCapRaw_apply, u₀, sᵤ, s₁]; norm_num; ring]
  rw [separateRatioG_apply, hd1, hdu₀, hfu₀]
  set A := (24 / 25 : ℝ) - sᵤ + s₁
  set B := (9 / 25 : ℝ) * ((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ))
  have hlhs_eq : ((3 / 2 : ℝ) * (1 + 1 / s₁)) / D =
      ((3 / 2 : ℝ) * (1 + 1 / s₁) * D) / D ^ 2 := by field_simp [hD_pos.ne']
  have hgoal_eq : (A / D - (u₀ : ℝ) * (-((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ)) / D)) *
        (A / D - (u₀ : ℝ) * (-((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ)) / D)) -
      2 * (u₀ : ℝ) * u₀ * (-((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ)) / D) *
        (-((3 / 2 : ℝ) * (1 + (1 / 25) / sᵤ)) / D) =
      (A ^ 2 + 2 * A * B - B ^ 2) / D ^ 2 := by simp only [u₀, B]; field_simp [hD_pos.ne']; ring
  rw [hlhs_eq, hgoal_eq, div_lt_div_iff_of_pos_right (sq_pos_of_pos hD_pos)]
  have hA_lo : 1909 / 1000 < A := by simp only [A]; linarith
  have h1s₁ : 1 / s₁ < 1 := (div_lt_one (by linarith)).mpr hs₁_lo
  have hD_hi : D < 2001 / 1000 := by linarith
  have hB_lo : 96 / 100 < B := by
    simp only [B]; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 25)
      (by linarith : (0 : ℝ) < sᵤ) hsᵤ_hi]
  have hB_hi : B < 243 / 250 := by
    simp only [B]; linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1 / 25)
      (by norm_num : (0 : ℝ) < 1 / 20) hsᵤ_lo]
  exact (show (3 / 2 : ℝ) * (1 + 1 / s₁) * D < 6003 / 1000 by nlinarith).trans (by nlinarith)

private lemma derivWithin_one_sub_rpow {n x : ℝ} (hn : 1 ≤ n) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun u : ℝ ↦ 1 - u ^ n) (Set.Icc 0 1) x = -n * x ^ (n - 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - u ^ n) (-n * x ^ (n - 1)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_rpow_const (Or.inr hn)) using 1
    ring
  rw [derivWithin_Icc_zero_one_eq_deriv hd.differentiableAt hx, hd.deriv]

/-- For `1 ≤ n`, the negated right-endpoint derivative of `u ↦ 1 - u ^ n` on `Set.Icc 0 1` equals
`n`. -/
theorem derivWithin_one_sub_rpow_one {n : ℝ} (hn : 1 ≤ n) :
    -derivWithin (fun u : ℝ ↦ 1 - u ^ n) (Set.Icc 0 1) 1 = n := by
  rw [derivWithin_one_sub_rpow hn (Set.right_mem_Icc.mpr zero_le_one), Real.one_rpow]
  ring

private lemma separateRatioH_one_sub_rpow_eq {m n : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (u v : unitInterval) :
    separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m) u v =
      2 + (n - 1) * (u : ℝ) ^ n + (m - 1) * (v : ℝ) ^ m -
        (n + m) * (u : ℝ) ^ n * (v : ℝ) ^ m := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [separateRatioH_apply, derivWithin_one_sub_rpow hn u.2, derivWithin_one_sub_rpow hm v.2]
  have hu_mul : (u : ℝ) * (-n * (u : ℝ) ^ (n - 1)) = -n * (u : ℝ) ^ n := by
    have hrw : (u : ℝ) ^ (1 + (n - 1)) = (u : ℝ) * (u : ℝ) ^ (n - 1) :=
      Real.rpow_one_add' u.2.1 (by linarith)
    rw [show 1 + (n - 1) = n by ring] at hrw
    rw [hrw]; ring
  have hv_mul : (v : ℝ) * (-m * (v : ℝ) ^ (m - 1)) = -m * (v : ℝ) ^ m := by
    have hrw : (v : ℝ) ^ (1 + (m - 1)) = (v : ℝ) * (v : ℝ) ^ (m - 1) :=
      Real.rpow_one_add' v.2.1 (by linarith)
    rw [show 1 + (m - 1) = m by ring] at hrw
    rw [hrw]; ring
  rw [hu_mul, hv_mul]
  ring

/-- For power generators `x ↦ 1 - x ^ n` and `y ↦ 1 - y ^ m` with `1 ≤ m ≤ n`, `separateRatioH` is
bounded above by `n + 1` on `unitInterval × unitInterval`. -/
theorem separateRatioH_one_sub_rpow_le {m n : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (u v : unitInterval) :
    separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m) u v ≤ n + 1 := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [separateRatioH_one_sub_rpow_eq hm hmn]
  set A := (u : ℝ) ^ n
  set B := (v : ℝ) ^ m
  have hA0 : 0 ≤ A := Real.rpow_nonneg u.2.1 n
  have hA1 : A ≤ 1 := Real.rpow_le_one u.2.1 u.2.2 (by linarith)
  have hB0 : 0 ≤ B := Real.rpow_nonneg v.2.1 m
  have hB1 : B ≤ 1 := Real.rpow_le_one v.2.1 v.2.2 (by linarith)
  have hid : (n + 1) - (2 + (n - 1) * A + (m - 1) * B - (n + m) * A * B) =
      (n - 1) * (1 - A) * (1 - B) + (n - m) * B + (m + 1) * A * B := by ring
  have ht1 : 0 ≤ (n - 1) * (1 - A) * (1 - B) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have ht2 : 0 ≤ (n - m) * B := mul_nonneg (by linarith) hB0
  have ht3 : 0 ≤ (m + 1) * A * B := mul_nonneg (mul_nonneg (by linarith) hA0) hB0
  linarith

/-- For `1 < m ≤ n`, the interior stationary point
`u₀ = ((m - 1) / (n + m)) ^ (1 / n)`, `v₀ = ((n - 1) / (n + m)) ^ (1 / m)` lies in
`Set.Ioo 0 1 ×ˢ Set.Ioo 0 1` and satisfies
`separateRatioH (1 - x ^ n) (1 - y ^ m) (u₀, v₀) = 2 + (n - 1) * (m - 1) / (n + m) ≤ n + 1`. -/
theorem separateRatioH_one_sub_rpow_crit {m n : ℝ} (hm : 1 < m) (hmn : m ≤ n) :
    ∃ (hu₀ : ((m - 1) / (n + m)) ^ (1 / n) ∈ Set.Ioo (0 : ℝ) 1)
      (hv₀ : ((n - 1) / (n + m)) ^ (1 / m) ∈ Set.Ioo (0 : ℝ) 1),
      separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m)
        ⟨((m - 1) / (n + m)) ^ (1 / n), Set.Ioo_subset_Icc_self hu₀⟩
        ⟨((n - 1) / (n + m)) ^ (1 / m), Set.Ioo_subset_Icc_self hv₀⟩ =
          2 + (n - 1) * (m - 1) / (n + m) ∧
      2 + (n - 1) * (m - 1) / (n + m) ≤ n + 1 := by
  have hn : 1 < n := hm.trans_le hmn
  have hnm_pos : 0 < n + m := by linarith
  have hbase_u_pos : 0 < (m - 1) / (n + m) := div_pos (by linarith) hnm_pos
  have hbase_u_lt : (m - 1) / (n + m) < 1 := (div_lt_one hnm_pos).mpr (by linarith)
  have hbase_v_pos : 0 < (n - 1) / (n + m) := div_pos (by linarith) hnm_pos
  have hbase_v_lt : (n - 1) / (n + m) < 1 := (div_lt_one hnm_pos).mpr (by linarith)
  have hu₀ : ((m - 1) / (n + m)) ^ (1 / n) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hbase_u_pos _,
     Real.rpow_lt_one hbase_u_pos.le hbase_u_lt (one_div_pos.mpr (by linarith))⟩
  have hv₀ : ((n - 1) / (n + m)) ^ (1 / m) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hbase_v_pos _,
     Real.rpow_lt_one hbase_v_pos.le hbase_v_lt (one_div_pos.mpr (by linarith))⟩
  refine ⟨hu₀, hv₀, ?_, ?_⟩
  · have hval : separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m)
        ⟨((m - 1) / (n + m)) ^ (1 / n), Set.Ioo_subset_Icc_self hu₀⟩
        ⟨((n - 1) / (n + m)) ^ (1 / m), Set.Ioo_subset_Icc_self hv₀⟩ =
        2 + (n - 1) * (((m - 1) / (n + m)) ^ (1 / n)) ^ n +
          (m - 1) * (((n - 1) / (n + m)) ^ (1 / m)) ^ m -
          (n + m) * (((m - 1) / (n + m)) ^ (1 / n)) ^ n *
            (((n - 1) / (n + m)) ^ (1 / m)) ^ m :=
      separateRatioH_one_sub_rpow_eq hm.le hmn _ _
    rw [hval, ← Real.rpow_mul hbase_u_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one,
      ← Real.rpow_mul hbase_v_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
    field_simp [hnm_pos.ne']
    ring
  · have hdiv_le : (n - 1) * (m - 1) / (n + m) ≤ n - 1 := by
      rw [div_le_iff₀ hnm_pos]
      nlinarith
    linarith

/-- For `1 ≤ m ≤ n`, the global supremum of `separateRatioH (1 - x ^ n) (1 - y ^ m)` over
`unitInterval × unitInterval` equals `n + 1`. -/
theorem sSup_separateRatioH_one_sub_rpow {m n : ℝ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    sSup (Set.range (Function.uncurry
      (separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m)))) = n + 1 := by
  have hbdd : BddAbove (Set.range (Function.uncurry
      (separateRatioH (fun x ↦ 1 - x ^ n) (fun y ↦ 1 - y ^ m)))) :=
    ⟨n + 1, by rintro _ ⟨⟨u, v⟩, rfl⟩; exact separateRatioH_one_sub_rpow_le hm hmn u v⟩
  refine le_antisymm
    (csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨⟨u, v⟩, rfl⟩; exact separateRatioH_one_sub_rpow_le hm hmn u v)) ?_
  refine le_csSup hbdd ⟨(1, 0), ?_⟩
  simp only [Function.uncurry_apply_pair,
    separateRatioH_one_sub_rpow_eq hm hmn 1 0, Icc.coe_one, Icc.coe_zero, Real.one_rpow,
    Real.zero_rpow (by linarith : m ≠ 0)]
  ring

/-- Under antitone concavity (B1–B3) and the derivative bound B4, the global maximum
`separateRatioAlphaMax f g` is attained on the boundary `unitSquareBoundary`:
`separateRatioAlphaMax f g = separateRatioBoundaryMax f g`. -/
theorem separateRatioAlphaMax_eq_boundaryMax_of_B4 {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) (hg_anti : AntitoneOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1) :
    separateRatioAlphaMax f g = separateRatioBoundaryMax f g := by
  refine le_antisymm ?_ (separateRatioBoundaryMax_le_alphaMax hf_reg hg_reg)
  rw [separateRatioBoundaryMax_eq_max_neg_deriv_one hf_reg hg_reg hf0 hg0 hf1 hg1
    hf_anti hg_anti hf_conc hg_conc, separateRatioAlphaMax_le_iff hf_reg hg_reg]; intro u v
  have hmf := monotoneOn_sub_mul_derivWithin_of_concaveOn hf_reg hf_conc
    (Set.left_mem_Icc.mpr zero_le_one) u.2 u.2.1
  simp only [hf0, zero_mul, sub_zero] at hmf
  have hmg := monotoneOn_sub_mul_derivWithin_of_concaveOn hg_reg hg_conc
    (Set.left_mem_Icc.mpr zero_le_one) v.2 v.2.1
  simp only [hg0, zero_mul, sub_zero] at hmg
  have h1f : 0 ≤ 1 - f u := by
    linarith [hf_anti (Set.left_mem_Icc.mpr zero_le_one) u.2 u.2.1]
  have h1g : 0 ≤ 1 - g v := by
    linarith [hg_anti (Set.left_mem_Icc.mpr zero_le_one) v.2 v.2.1]
  have hprod : (1 - f u) * (1 - g v) ≤
      (-(u : ℝ) * derivWithin f (Set.Icc 0 1) u) * (-(v : ℝ) * derivWithin g (Set.Icc 0 1) v) :=
    mul_le_mul (by linarith) (by linarith) h1g (h1f.trans (by linarith))
  have hGH : separateRatioG f g u v - (separateRatioH f g u v - 1) =
      (1 - f u) * (1 - g v) -
        (-(u : ℝ) * derivWithin f (Set.Icc 0 1) u) *
          (-(v : ℝ) * derivWithin g (Set.Icc 0 1) v) := by
    rw [separateRatioG_apply, separateRatioH_apply]; ring
  linarith [hB4 u v]

/-- **Characterization of separate ratio-type copulas for concave generators**: if `f, g` are
strictly decreasing concave $C^1$ generators on `Set.Icc 0 1` satisfying `f 0 = g 0 = 1`,
`f 1 = g 1 = 0`, and
`separateRatioH f g u v ≤ max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1`
on `unitInterval × unitInterval`, then `separateRatioFun θ f g` is a bivariate copula if and only
if `θ ∈ [1 / separateRatioAlphaMin f g, 1 / separateRatioAlphaMax f g]`. -/
theorem isCopula_separateRatioFun_iff {θ : ℝ} {f g : ℝ → ℝ}
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1))
    (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f)
    (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1) :
    IsCopula (separateRatioFun θ f g) ↔
      θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g) := by
  refine ⟨fun hC ↦ mem_Icc_of_isCopula_separateRatioFun_of_alphaMax_eq_boundaryMax hf_reg hg_reg
    hf0 hg0 hf1 hg1 hf_anti hg_anti hf_conc hg_conc
    (separateRatioAlphaMax_eq_boundaryMax_of_B4 hf_reg hg_reg hf0 hg0 hf1 hg1
      hf_anti.antitoneOn hg_anti.antitoneOn hf_conc hg_conc hB4) hC, fun hθ ↦ ?_⟩
  have hα₁_neg := separateRatioAlphaMin_lt_zero hf_reg hg_reg hf1 hg1 hf_anti hg_anti
  have hα₂_ge_one := one_le_separateRatioAlphaMax hf_reg hg_reg hf0 hg0
  have hα₂_pos : 0 < separateRatioAlphaMax f g := zero_lt_one.trans_le hα₂_ge_one
  have hθ_le_one : θ ≤ 1 := hθ.2.trans (div_le_one_of_le₀ hα₂_ge_one hα₂_pos.le)
  rw [isCopula_separateRatioFun_iff_ineq hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti]
  intro u v
  refine (?_ : 0 ≤ 1 - θ * separateRatioG f g u v).trans
    (one_sub_mul_separateRatioG_le_ineqLHS hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti
      hθ_le_one u v)
  rcases le_or_gt θ 0 with hθ_nonpos | hθ_pos
  · have hm := mul_le_mul_of_nonpos_right hθ.1 hα₁_neg.le
    rw [one_div_mul_cancel hα₁_neg.ne] at hm
    linarith [mul_le_mul_of_nonpos_left (separateRatioAlphaMin_le hf_reg hg_reg u v) hθ_nonpos]
  · have hm := mul_le_mul_of_nonneg_right hθ.2 hα₂_pos.le
    rw [one_div_mul_cancel hα₂_pos.ne'] at hm
    linarith [mul_le_mul_of_nonneg_left (le_separateRatioAlphaMax hf_reg hg_reg u v) hθ_pos.le]

/-- Bundled **separate ratio-type bivariate copula** constructed from concave generators satisfying
conditions B1–B4 via `isCopula_separateRatioFun_iff`. -/
def Copula.ofSeparateRatioConcave (θ : ℝ) (f g : ℝ → ℝ)
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g)) :
    Copula :=
  Copula.ofIsCopula (separateRatioFun θ f g)
    ((isCopula_separateRatioFun_iff hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti
      hf_conc hg_conc hB4).mpr hθ)

@[simp, grind =]
theorem Copula.ofSeparateRatioConcave_apply (θ : ℝ) (f g : ℝ → ℝ)
    (hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (hg_reg : ContDiffOn ℝ 1 g (Set.Icc 0 1))
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hf_anti : StrictAntiOn f (Set.Icc 0 1)) (hg_anti : StrictAntiOn g (Set.Icc 0 1))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hg_conc : ConcaveOn ℝ (Set.Icc 0 1) g)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1)
    (hθ : θ ∈ Set.Icc (1 / separateRatioAlphaMin f g) (1 / separateRatioAlphaMax f g))
    (u v : unitInterval) :
    Copula.ofSeparateRatioConcave θ f g hf_reg hg_reg hf0 hg0 hf1 hg1 hf_anti hg_anti
        hf_conc hg_conc hB4 hθ u v =
      ((u : ℝ) * v) / (1 - θ * f u * g v) := by
  simp [Copula.ofSeparateRatioConcave]

/-- Whenever `f 0 = g 0 = 1`, `f 1 = g 1 = 0`, and condition B4 holds, the global supremum of
`separateRatioH f g` on `unitInterval × unitInterval` equals
`max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1`, attained at `(1, 0)`
or `(0, 1)`. -/
theorem sSup_separateRatioH_eq_max_add_one {f g : ℝ → ℝ}
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) (hf1 : f 1 = 0) (hg1 : g 1 = 0)
    (hB4 : ∀ u v : unitInterval,
      separateRatioH f g u v ≤
        max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1) :
    sSup (Set.range (Function.uncurry (separateRatioH f g))) =
      max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1 := by
  set M := max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1
  have hbdd : BddAbove (Set.range (Function.uncurry (separateRatioH f g))) :=
    ⟨M, by rintro _ ⟨⟨u, v⟩, rfl⟩; exact hB4 u v⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨u, v⟩, rfl⟩; exact hB4 u v)) ?_
  have h10 : -derivWithin f (Set.Icc 0 1) 1 + 1 ≤
      sSup (Set.range (Function.uncurry (separateRatioH f g))) := by
    refine le_csSup hbdd ⟨(1, 0), ?_⟩
    simp only [Function.uncurry_apply_pair, separateRatioH_apply, Icc.coe_one, Icc.coe_zero,
      hf1, hg0, zero_mul, one_mul]; ring
  have h01 : -derivWithin g (Set.Icc 0 1) 1 + 1 ≤
      sSup (Set.range (Function.uncurry (separateRatioH f g))) := by
    refine le_csSup hbdd ⟨(0, 1), ?_⟩
    simp only [Function.uncurry_apply_pair, separateRatioH_apply, Icc.coe_zero, Icc.coe_one,
      hf0, hg1, zero_mul, one_mul]; ring
  simp only [M]
  rcases le_total (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- Concave generators satisfying conditions B1–B4 need not satisfy condition A3: the pair
`(fun u ↦ 1 - u ^ 3, fun v ↦ 1 - v ^ 3)` satisfies `ContDiffOn ℝ 1`, B1, B2, B3, and B4 on
`Set.Icc 0 1`, while violating `∀ u v : unitInterval, f u * g v ≤ 1 - u * v`. -/
theorem exists_concave_B4_not_A3 :
    ∃ f g : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 g (Set.Icc 0 1) ∧
      f 0 = 1 ∧ g 0 = 1 ∧ f 1 = 0 ∧ g 1 = 0 ∧
      StrictAntiOn f (Set.Icc 0 1) ∧ StrictAntiOn g (Set.Icc 0 1) ∧
      ConcaveOn ℝ (Set.Icc 0 1) f ∧ ConcaveOn ℝ (Set.Icc 0 1) g ∧
      (∀ u v : unitInterval,
        separateRatioH f g u v ≤
          max (-derivWithin f (Set.Icc 0 1) 1) (-derivWithin g (Set.Icc 0 1) 1) + 1) ∧
      ¬ (∀ u v : unitInterval, f u * g v ≤ 1 - (u : ℝ) * v) := by
  let f : ℝ → ℝ := fun u ↦ 1 - u ^ 3
  have hf_reg : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
    (contDiff_const.sub (contDiff_id.pow 3)).contDiffOn
  have hf_anti : StrictAntiOn f (Set.Icc 0 1) := fun x hx y _ hxy ↦
    sub_lt_sub_left (pow_lt_pow_left₀ hxy hx.1 (by norm_num)) 1
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (-3 * x ^ 2) x := fun x ↦ by
    change HasDerivAt (fun u : ℝ ↦ 1 - u ^ 3) (-3 * x ^ 2) x
    convert (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).fun_pow 3) using 1
    ring
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hf_reg.continuousOn
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) fun x hx y _ hxy ↦ ?_
    rw [interior_Icc] at hx
    rw [(hf_deriv x).deriv, (hf_deriv y).deriv]
    nlinarith [pow_le_pow_left₀ hx.1.le hxy 2]
  have hd_within : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin f (Set.Icc 0 1) x = -3 * x ^ 2 :=
    fun x hx ↦ by rw [derivWithin_Icc_zero_one_eq_deriv (hf_deriv x).differentiableAt hx,
      (hf_deriv x).deriv]
  refine ⟨f, f, hf_reg, hf_reg, by simp [f], by simp [f], by simp [f], by simp [f],
    hf_anti, hf_anti, hf_conc, hf_conc, fun u v ↦ ?_, fun hA3 ↦ ?_⟩
  · rw [separateRatioH_apply, hd_within u u.2, hd_within v v.2,
      hd_within 1 (Set.right_mem_Icc.mpr zero_le_one), max_self]
    simp only [f]
    have hu3 : 0 ≤ (u : ℝ) ^ 3 ∧ (u : ℝ) ^ 3 ≤ 1 :=
      ⟨pow_nonneg u.2.1 3, pow_le_one₀ u.2.1 u.2.2⟩
    have hv3 : 0 ≤ (v : ℝ) ^ 3 ∧ (v : ℝ) ^ 3 ≤ 1 :=
      ⟨pow_nonneg v.2.1 3, pow_le_one₀ v.2.1 v.2.2⟩
    have hid : (-(-3 * (1 : ℝ) ^ 2) + 1) -
        ((1 - (u : ℝ) ^ 3) * (1 - (v : ℝ) * (-3 * (v : ℝ) ^ 2)) +
          (1 - (v : ℝ) ^ 3) * (1 - (u : ℝ) * (-3 * (u : ℝ) ^ 2))) =
        2 * (1 - (u : ℝ) ^ 3) * (1 - (v : ℝ) ^ 3) + 4 * (u : ℝ) ^ 3 * (v : ℝ) ^ 3 := by ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (u : ℝ) ^ 3) (by linarith : 0 ≤ 1 - (v : ℝ) ^ 3),
      mul_nonneg hu3.1 hv3.1]
  · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h := hA3 half half
    simp only [f, half] at h
    norm_num at h

end Papers.arxiv_2505_14058
