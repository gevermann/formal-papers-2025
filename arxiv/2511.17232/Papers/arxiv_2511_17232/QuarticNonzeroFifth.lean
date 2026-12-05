module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17232.Defs
public import Papers.arxiv_2511_17232.ClassicalKernels
public import Papers.arxiv_2511_17232.CubicLinearKernel
public import Papers.arxiv_2511_17232.QuarticZeroDeriv
public import Papers.arxiv_2511_17232.QuarticZeroSecond
public import Papers.arxiv_2511_17232.QuarticNonzeroDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Second Nonzero-Derivative Quartic/Linear Kernel ($S_{4/1}^5$), Branch 2 PU, and Table 1

Formalization of the second half of Section 4.2 and Section 4.3 of `arXiv:2511.17232v1`
(lines 951–954 and 1013–1075):

1. **Second nonzero-derivative quartic/linear kernel (`S41_5`)**: specialization from `S41Branch2`,
   denominator positivity (`S41_5_inner_denom_pos`, `S41_5_outer_denom_pos`) for `-1 < a01`,
   cardinal $\mathrm{sinc}$ interpolation, global $C^1(\mathbb{R})$ regularity with slope
   `-(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01)` at `t = 1`, degenerations to `S4` and `S3`,
   exact $C^2(\mathbb{R})$ characterization, global $C^3(\mathbb{R})$ impossibility, pointwise
   partition of unity, $\int_{\mathbb{R}} S_{4/1}^5 = 1$, and exact characterizations of
   approximation orders `2` and `3` (failing `4`).
2. **Branch 2 partition of unity classification (`S41Branch2_partition_branches`)**: under
   nonvanishing denominators on `[0, 1]` and `[1, 2]`, every partition-of-unity solution of
   `S41Branch2` is `S41_4`, `S41_5`, or the cubic kernel `S3 a02`.
3. **Section 4.3 and Table 1 summary theorems**: compact support in $[-2, 2]$, cardinal
   interpolation, $C^1$ regularity, partition of unity, unit integral, derivative at $t = 1$,
   exact approximation order `1` for genuinely rational forms, maximal approximation order `3`
   degenerating to `S3 (-5 / 2)` (failing `4`) and maximal order `2` for $S_{4/1}^2$
   (failing `3`), $C^2$ loci, $C^3$ impossibility, and special cases across the five quartic/linear
   kernels $S_{4/1}^1$–$S_{4/1}^5$ and $S_4$.

## Main declarations

* `S41_5`, `S41Branch2_eq_S41_5`, `S41_5_inner_denom_pos`, `S41_5_outer_denom_pos`,
  `hasSincInterp_S41_5`, `contDiff_one_S41_5`, `deriv_S41_5_one`, `S41_5_zero_eq_S4`,
  `S41_5_eq_S3`, `contDiff_two_S41_5_iff`, `not_contDiff_three_S41_5`,
  `hasPartitionOfUnity_S41_5`, `integrable_S41_5_and_integral_eq_one`,
  `hasApproxOrder_two_S41_5_iff`, `hasApproxOrder_three_S41_5_iff`,
  `not_hasApproxOrder_four_S41_5`
* `S41Branch2_partition_branches`
* `quarticLinearKernels_support_two`, `quarticLinearKernels_integral_one`,
  `quarticLinearKernels_deriv_one`, `quarticLinearKernels_rational_approxOrder_one`,
  `quarticLinearKernels_max_approxOrder_three`, `quarticLinearKernels_S41_2_max_approxOrder_two`,
  `quarticLinearKernels_regularity`, `quarticLinearKernels_special_cases`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 4.2 intro (lines 951–954) and `eqn:second 4/1 nonzero` (lines 1013–1039).
* Section 4.3 and Table 1 (`tab:Properties of all kernels`, lines 1041–1075).

## Formalization Notes

* Lines 1035–1037 state that $S_{4/1}^5$ attains approximation order `> 1` only when $a_{01} = 0$
  (degenerating to $S_4$). In fact, along $(a_{02}, a_{03}) = (-5/2, 3/2 - 5 a_{01}/2)$ the common
  denominator factor cancels for every `-1 < a01`, collapsing $S_{4/1}^5$ to `S3 (-5 / 2)` with
  approximation order `3` (matching Table 1 and line 1072).
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology

/-! ### Private Polynomial and Higher-Derivative Helpers -/

private noncomputable def poly4 (c0 c1 c2 c3 c4 r : ℝ) : ℝ :=
  c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4
private noncomputable def poly4D1 (c1 c2 c3 c4 r : ℝ) : ℝ :=
  c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3
private noncomputable def poly4D2 (c2 c3 c4 r : ℝ) : ℝ :=
  2 * c2 + 6 * c3 * r + 12 * c4 * r ^ 2
private noncomputable def poly4D3 (c3 c4 r : ℝ) : ℝ := 6 * c3 + 24 * c4 * r

private lemma continuousOn_poly4 (c0 c1 c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4 c0 c1 c2 c3 c4) s := by unfold poly4; fun_prop
private lemma continuousOn_poly4D1 (c1 c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4D1 c1 c2 c3 c4) s := by unfold poly4D1; fun_prop
private lemma continuousOn_poly4D2 (c2 c3 c4 : ℝ) (s : Set ℝ) :
    ContinuousOn (poly4D2 c2 c3 c4) s := by unfold poly4D2; fun_prop

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4 c0 c1 c2 c3 c4) (poly4D1 c1 c2 c3 c4 r) r := by
  refine ((((((hasDerivAt_id' r).const_mul c1).const_add c0).fun_add
    ((hasDerivAt_pow 2 r).const_mul c2)).fun_add ((hasDerivAt_pow 3 r).const_mul c3)).fun_add
    ((hasDerivAt_pow 4 r).const_mul c4)).congr_deriv (by simp [poly4D1]; ring)

private lemma hasDerivAt_poly4D1 (c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4D1 c1 c2 c3 c4) (poly4D2 c2 c3 c4 r) r := by
  refine (((((hasDerivAt_id' r).const_mul (2 * c2)).const_add c1).fun_add
    ((hasDerivAt_pow 2 r).const_mul (3 * c3))).fun_add
    ((hasDerivAt_pow 3 r).const_mul (4 * c4))).congr_deriv (by simp [poly4D2]; ring)

private lemma hasDerivAt_poly4D2 (c2 c3 c4 r : ℝ) :
    HasDerivAt (poly4D2 c2 c3 c4) (poly4D3 c3 c4 r) r := by
  refine ((((hasDerivAt_id' r).const_mul (6 * c3)).const_add (2 * c2)).fun_add
    ((hasDerivAt_pow 2 r).const_mul (12 * c4))).congr_deriv (by simp [poly4D3]; ring)

private lemma radialKernel_contDiff_two_conds {p₀ p₁ d₀ d₁ dd₀ dd₁ : ℝ → ℝ}
    (hp₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ t) t)
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d₀ (dd₀ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (h01 : p₀ 1 = p₁ 1) (h12 : p₁ 2 = 0)
    (hd0 : d₀ 0 = 0) (hd1 : d₀ 1 = d₁ 1) (hd2 : d₁ 2 = 0)
    (hc2 : ContDiff ℝ 2 (radialKernel p₀ p₁)) : dd₀ 1 = dd₁ 1 ∧ dd₁ 2 = 0 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
  have hcont1 := hc2.2.2.continuous; have hdiff1 := hc2.2.2.differentiable one_ne_zero
  have hL1 := hasDerivWithinAt_deriv_Iic (by norm_num : (0 : ℝ) < 1) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_inner_of_Icc h01 hx.1.le hx.2.le)
    (fun x hx ↦ hp₀ x ⟨hx.1.le, hx.2.le⟩) (hd₀ 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
  have hR1 := hasDerivWithinAt_deriv_Ici (by norm_num : (1 : ℝ) < 2) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (hd₁ 1 ⟨le_rfl, by norm_num⟩).hasDerivWithinAt
  have hL2 := hasDerivWithinAt_deriv_Iic (by norm_num : (1 : ℝ) < 2) hcont1.continuousAt
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (hd₁ 2 ⟨by norm_num, le_rfl⟩).hasDerivWithinAt
  have hR2 : HasDerivWithinAt (deriv (radialKernel p₀ p₁)) 0 (Ici 2) 2 := by
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 x,
        radialDeriv_eq_zero_of_two_le _ _ (le_trans (mem_Ici.mp hx) (le_abs_self x))]
    · rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 2, radialDeriv_two]
  exact ⟨((uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _
      (hdiff1 1).hasDerivAt.hasDerivWithinAt hL1).symm.trans
    ((uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ (hdiff1 1).hasDerivAt.hasDerivWithinAt hR1),
    ((uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _
      (hdiff1 2).hasDerivAt.hasDerivWithinAt hL2).symm.trans
    ((uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ (hdiff1 2).hasDerivAt.hasDerivWithinAt hR2)⟩

private lemma not_contDiff_three_radialKernel_at_two {p₀ p₁ d₁ dd₁ : ℝ → ℝ} {v : ℝ}
    (hp₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ t) t)
    (hd₁ : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt d₁ (dd₁ t) t)
    (h12 : p₁ 2 = 0) (hdd₁ : HasDerivWithinAt dd₁ v (Iic 2) 2) (hv : v ≠ 0)
    (hc3 : ContDiff ℝ 3 (radialKernel p₀ p₁)) : False := by
  have hcont2 : ContinuousAt (iteratedDeriv 2 (radialKernel p₀ p₁)) 2 :=
    (hc3.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
  have hL := hasDerivWithinAt_iteratedDeriv_two_Iic (by norm_num : (1 : ℝ) < 2) hcont2
    (fun x hx ↦ radialKernel_eq_outer_of_Icc h12 hx.1.le hx.2.le)
    (fun x hx ↦ hp₁ x ⟨hx.1.le, hx.2.le⟩) (fun x hx ↦ hd₁ x ⟨hx.1.le, hx.2.le⟩) hdd₁
  have hgt2 : ∀ x : ℝ, 2 < x → iteratedDeriv 2 (radialKernel p₀ p₁) x = 0 := fun x hx ↦ by
    have hev : radialKernel p₀ p₁ =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans (mem_Ioi.mp hy).le (le_abs_self y))
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_zero]
  have h2_eq_0 : iteratedDeriv 2 (radialKernel p₀ p₁) 2 = 0 := by
    have _ : (𝓝[Ioi (2 : ℝ)] (2 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have htend : Tendsto (iteratedDeriv 2 (radialKernel p₀ p₁)) (𝓝[Ioi 2] 2) (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with x hx; exact (hgt2 x (mem_Ioi.mp hx)).symm
    exact tendsto_nhds_unique hcont2.continuousWithinAt htend
  have hR : HasDerivWithinAt (iteratedDeriv 2 (radialKernel p₀ p₁)) 0 (Ici 2) 2 :=
    (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ (mem_Ici.mp hx).eq_or_lt.elim (fun h ↦ h ▸ h2_eq_0) (hgt2 x)) h2_eq_0
  exact not_contDiff_three_of_thirdDeriv_jump hL hR hv hc3

/-! ### 1. Second Nonzero-Derivative Quartic/Linear Kernel ($S_{4/1}^5$) -/

/-- The second 3-parameter $C^1$ quartic/linear interpolation kernel
$S_{4/1}^5(a_{01}, a_{02}, a_{03}, t)$ with nonzero derivative at $t = 1$ (equation (1020) of
the source). -/
noncomputable def S41_5 (a01 a02 a03 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
      (1 + 3 * a01 + a02 + a03) * r) / (1 + 2 * a01 - a01 * r)) t

/-- Definitional unfolding of `S41_5`. -/
theorem S41_5_def (a01 a02 a03 t : ℝ) :
    S41_5 a01 a02 a03 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
          (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
          (1 + 3 * a01 + a02 + a03) * r) / (1 + 2 * a01 - a01 * r)) t := by rfl

/-- Evenness of `S41_5`. -/
@[simp] theorem S41_5_neg (a01 a02 a03 t : ℝ) : S41_5 a01 a02 a03 (-t) = S41_5 a01 a02 a03 t := by
  simp [S41_5_def]

/-- Value of `S41_5` at `0`. -/
@[simp] theorem S41_5_zero (a01 a02 a03 : ℝ) : S41_5 a01 a02 a03 0 = 1 := by simp [S41_5_def]

/-- Value of `S41_5` at `1`. -/
@[simp] theorem S41_5_one (a01 a02 a03 : ℝ) : S41_5 a01 a02 a03 1 = 0 := by simp [S41_5_def]

/-- Value of `S41_5` at `2`. -/
@[simp] theorem S41_5_two (a01 a02 a03 : ℝ) : S41_5 a01 a02 a03 2 = 0 := by simp [S41_5_def]

/-- Derivation of `S41_5` from `S41Branch2`: when `1 + 2 * a01 ≠ 0` and
`branch2Denom a01 a02 a03 ≠ 0`, substituting the solution of lines 1015–1016 specializes
`S41Branch2` to `S41_5`. -/
theorem S41Branch2_eq_S41_5 {a01 a02 a03 a10 a11 : ℝ}
    (hden : 1 + 2 * a01 ≠ 0) (hD : branch2Denom a01 a02 a03 ≠ 0)
    (ha10 : a10 = 4 * (5 + 6 * a01 + 3 * a02 + 2 * a03) / (1 + 2 * a01))
    (ha11 : a11 = -4 * (11 + 15 * a01 + 7 * a02 + 5 * a03) / (1 + 2 * a01)) :
    S41Branch2 a01 a02 a03 a10 a11 = S41_5 a01 a02 a03 := by
  have ha10' : (1 + 2 * a01) * a10 = 4 * (5 + 6 * a01 + 3 * a02 + 2 * a03) := by
    rw [ha10, mul_div_cancel₀ _ hden]
  have ha11' : (1 + 2 * a01) * a11 = -4 * (11 + 15 * a01 + 7 * a02 + 5 * a03) := by
    rw [ha11, mul_div_cancel₀ _ hden]
  have hb11 : branch2B11 a01 a02 a03 a10 a11 = -a01 / (1 + 2 * a01) := by
    rw [branch2B11_def, div_eq_div_iff (mul_ne_zero (by norm_num) hD) hden, branch2Denom_def]
    linear_combination (3 + 3 * a01) * ha10' + (1 + a01) * ha11'
  ext t; rw [S41Branch2_def, S41_5_def]
  refine congr_fun (radialKernel_congr (fun _ _ ↦ rfl) (fun r _ ↦ ?_)) t
  have hnum_rel : (1 + 2 * a01) * (a10 + (2 * a10 + a11) * r) =
      4 * (5 + 6 * a01 + 3 * a02 + 2 * a03 - (1 + 3 * a01 + a02 + a03) * r) := by
    linear_combination (1 + 2 * r) * ha10' + r * ha11'
  have hden_eq : 4 * (1 + -a01 / (1 + 2 * a01) * r) =
      4 * (1 + 2 * a01 - a01 * r) / (1 + 2 * a01) := by
    rw [eq_div_iff hden]; linear_combination -4 * r * div_mul_cancel₀ a01 hden
  rw [hb11, hden_eq]
  by_cases hz : 1 + 2 * a01 - a01 * r = 0
  · rw [hz, mul_zero, zero_div, div_zero, div_zero]
  · rw [div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hz) hz]
    linear_combination (1 - r) * (2 - r) ^ 2 * (1 + 2 * a01 - a01 * r) * hnum_rel

/-- Strict positivity of the inner denominator `1 + a01 * r` on $[0, 1]$ for `-1 < a01`. -/
theorem S41_5_inner_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 + a01 * r := S31_inner_den_pos ha ⟨hr0, hr1⟩

/-- Strict positivity of the outer denominator `1 + 2 * a01 - a01 * r` on $[1, 2]$ for
`-1 < a01`. -/
theorem S41_5_outer_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    0 < 1 + 2 * a01 - a01 * r := by
  rw [show 1 + 2 * a01 - a01 * r = 1 + a01 * (2 - r) by ring]
  exact S31_inner_den_pos ha ⟨by linarith, by linarith⟩

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S41_5`. -/
theorem hasSincInterp_S41_5 (a01 a02 a03 : ℝ) : HasSincInterp (S41_5 a01 a02 a03) := by
  rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

private lemma s41_5_hd0_ne {a01 : ℝ} (ha : -1 < a01) : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0 :=
  fun _ hr ↦ (S41_5_inner_denom_pos ha hr.1 hr.2).ne'

private lemma s41_5_hd1_ne {a01 : ℝ} (ha : -1 < a01) :
    ∀ r ∈ Icc (1 : ℝ) 2, (1 + 2 * a01) + (-a01) * r ≠ 0 := fun r hr ↦ by
  rw [show (1 + 2 * a01) + (-a01) * r = 1 + 2 * a01 - a01 * r by ring]
  exact (S41_5_outer_denom_pos ha hr.1 hr.2).ne'

private noncomputable def s41_5N0 (a01 a02 a03 : ℝ) :=
  poly4 1 a01 a02 a03 (-1 - a01 - a02 - a03)
private noncomputable def s41_5N01 (a01 a02 a03 : ℝ) :=
  poly4D1 a01 a02 a03 (-1 - a01 - a02 - a03)
private noncomputable def s41_5N02 (a01 a02 a03 : ℝ) :=
  poly4D2 a02 a03 (-1 - a01 - a02 - a03)

private noncomputable def s41_5N1 (a01 a02 a03 : ℝ) :=
  let A := 5 + 6 * a01 + 3 * a02 + 2 * a03; let B := -(1 + 3 * a01 + a02 + a03)
  poly4 (4 * A) (-8 * A + 4 * B) (5 * A - 8 * B) (-A + 5 * B) (-B)
private noncomputable def s41_5N11 (a01 a02 a03 : ℝ) :=
  let A := 5 + 6 * a01 + 3 * a02 + 2 * a03; let B := -(1 + 3 * a01 + a02 + a03)
  poly4D1 (-8 * A + 4 * B) (5 * A - 8 * B) (-A + 5 * B) (-B)
private noncomputable def s41_5N12 (a01 a02 a03 : ℝ) :=
  let A := 5 + 6 * a01 + 3 * a02 + 2 * a03; let B := -(1 + 3 * a01 + a02 + a03)
  poly4D2 (5 * A - 8 * B) (-A + 5 * B) (-B)

private lemma s41_5_deriv0 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ s41_5N0 a01 a02 a03 x / (1 + a01 * x))
      (divLinearDeriv1 (s41_5N0 a01 a02 a03) (s41_5N01 a01 a02 a03) 1 a01 r) r :=
  fun r hr ↦ divLinear_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r) (s41_5_hd0_ne ha r hr)

private lemma s41_5_deriv1 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (1 : ℝ) 2,
      HasDerivAt (fun x ↦ s41_5N1 a01 a02 a03 x / ((1 + 2 * a01) + (-a01) * x))
        (divLinearDeriv1 (s41_5N1 a01 a02 a03) (s41_5N11 a01 a02 a03)
          (1 + 2 * a01) (-a01) r) r :=
  fun r hr ↦ divLinear_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r) (s41_5_hd1_ne ha r hr)

private lemma s41_5_dderiv0 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt
      (divLinearDeriv1 (s41_5N0 a01 a02 a03) (s41_5N01 a01 a02 a03) 1 a01)
      (divLinearDeriv2 (s41_5N0 a01 a02 a03) (s41_5N01 a01 a02 a03)
        (s41_5N02 a01 a02 a03) 1 a01 r) r :=
  fun r hr ↦ divLinear_deriv1_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r)
    (hasDerivAt_poly4D1 _ _ _ _ r) (s41_5_hd0_ne ha r hr)

private lemma s41_5_dderiv1 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt
      (divLinearDeriv1 (s41_5N1 a01 a02 a03) (s41_5N11 a01 a02 a03) (1 + 2 * a01) (-a01))
      (divLinearDeriv2 (s41_5N1 a01 a02 a03) (s41_5N11 a01 a02 a03)
        (s41_5N12 a01 a02 a03) (1 + 2 * a01) (-a01) r) r :=
  fun r hr ↦ divLinear_deriv1_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ r)
    (hasDerivAt_poly4D1 _ _ _ _ r) (s41_5_hd1_ne ha r hr)

private lemma s41_5_poly_eq (a01 a02 a03 : ℝ) :
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
        (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r)) =
      (fun r ↦ s41_5N0 a01 a02 a03 r / (1 + a01 * r)) ∧
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
        (1 + 3 * a01 + a02 + a03) * r) / (1 + 2 * a01 - a01 * r)) =
      (fun r ↦ s41_5N1 a01 a02 a03 r / ((1 + 2 * a01) + (-a01) * r)) := by
  refine ⟨?_, ?_⟩
  · ext r; congr 1; simp only [s41_5N0, poly4]; ring
  · ext r; congr 1 <;> [simp only [s41_5N1, poly4]; skip] <;> ring

private lemma s41_5_deriv_match {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    let d₀ := divLinearDeriv1 (s41_5N0 a01 a02 a03) (s41_5N01 a01 a02 a03) 1 a01
    let d₁ := divLinearDeriv1 (s41_5N1 a01 a02 a03) (s41_5N11 a01 a02 a03) (1 + 2 * a01) (-a01)
    s41_5N0 a01 a02 a03 1 / (1 + a01 * 1) =
        s41_5N1 a01 a02 a03 1 / ((1 + 2 * a01) + (-a01) * 1) ∧
      s41_5N1 a01 a02 a03 2 / ((1 + 2 * a01) + (-a01) * 2) = 0 ∧
      d₀ 0 = 0 ∧ d₀ 1 = d₁ 1 ∧ d₁ 2 = 0 ∧ d₁ 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
  have h1 : 1 + a01 ≠ 0 := by linarith
  have hd01 : (1 + a01 * 1 : ℝ) = 1 + a01 := by ring
  have hd11 : (1 + 2 * a01) + (-a01) * 1 = 1 + a01 := by ring
  simp only [divLinearDeriv1_def, s41_5N0, s41_5N01, s41_5N1, s41_5N11, poly4, poly4D1,
    hd01, hd11]
  refine ⟨by ring, by ring, by ring, ?_, by ring, ?_⟩
  · rw [div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h1)]; ring
  · rw [div_eq_div_iff (pow_ne_zero 2 h1) h1]; ring

/-- Global $C^1(\mathbb{R})$ regularity of `S41_5 a01 a02 a03` for `-1 < a01`. -/
theorem contDiff_one_S41_5 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ContDiff ℝ 1 (S41_5 a01 a02 a03) := by
  obtain ⟨hp0, hp1⟩ := s41_5_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s41_5_deriv_match ha a02 a03
  rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03), hp0, hp1]
  exact contDiff_one_radialKernel (s41_5_deriv0 ha a02 a03) (s41_5_deriv1 ha a02 a03)
    (continuousOn_divLinearDeriv1 (continuousOn_poly4 _ _ _ _ _ _)
      (continuousOn_poly4D1 _ _ _ _ _) (s41_5_hd0_ne ha))
    (continuousOn_divLinearDeriv1 (continuousOn_poly4 _ _ _ _ _ _)
      (continuousOn_poly4D1 _ _ _ _ _) (s41_5_hd1_ne ha))
    h01 h12 hd0 hd1 hd2

/-- First derivative of `S41_5 a01 a02 a03` at $t = 1$ equals
`-(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01)` for `-1 < a01`. -/
theorem deriv_S41_5_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    deriv (S41_5 a01 a02 a03) 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
  obtain ⟨hp0, hp1⟩ := s41_5_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, hslope⟩ := s41_5_deriv_match ha a02 a03
  rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03), hp0, hp1,
    deriv_radialKernel (s41_5_deriv0 ha a02 a03) (s41_5_deriv1 ha a02 a03) h01 h12 hd0 hd1 hd2 1,
    radialDeriv_one]
  exact hslope

/-- At `a01 = 0`, `S41_5 0 a02 a03` degenerates to the quartic polynomial kernel `S4 a02 a03`. -/
theorem S41_5_zero_eq_S4 (a02 a03 : ℝ) : S41_5 0 a02 a03 = S4 a02 a03 := by
  ext t; rw [S41_5_def, S4_def]
  exact congr_fun (radialKernel_congr (fun r _ ↦ by ring) (fun r _ ↦ by ring)) t

/-- For `-1 < a01`, specializing `S41_5` to `a03 = -1 - a02 + a01 * a02` recovers the cubic
kernel `S3 a02`. -/
theorem S41_5_eq_S3 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    S41_5 a01 a02 (-1 - a02 + a01 * a02) = S3 a02 := by
  ext t; rw [S41_5_def, S3_def]
  refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)) t
  · rw [div_eq_iff (S41_5_inner_denom_pos ha hr.1 hr.2.le).ne']; ring
  · rw [div_eq_iff (S41_5_outer_denom_pos ha hr.1 hr.2.le).ne']; ring

/-- Exact characterization of $C^2(\mathbb{R})$ regularity for `S41_5 a01 a02 a03` when
`-1 < a01`: it holds if and only if $a_{02} = -3$ and
$a_{03} = (15 - 4 a_{01} - 9 a_{01}^2) / (2 (3 + 2 a_{01}))$. -/
theorem contDiff_two_S41_5_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ContDiff ℝ 2 (S41_5 a01 a02 a03) ↔
      a02 = -3 ∧ a03 = (15 - 4 * a01 - 9 * a01 ^ 2) / (2 * (3 + 2 * a01)) := by
  have ⟨h1, h3⟩ : a01 + 1 ≠ 0 ∧ 3 + 2 * a01 ≠ 0 := ⟨by linarith, by linarith⟩
  obtain ⟨hp0, hp1⟩ := s41_5_poly_eq a01 a02 a03
  obtain ⟨h01, h12, hd0, hd1, hd2, _⟩ := s41_5_deriv_match ha a02 a03
  let dd₀ := divLinearDeriv2 (s41_5N0 a01 a02 a03) (s41_5N01 a01 a02 a03)
    (s41_5N02 a01 a02 a03) 1 a01
  let dd₁ := divLinearDeriv2 (s41_5N1 a01 a02 a03) (s41_5N11 a01 a02 a03)
    (s41_5N12 a01 a02 a03) (1 + 2 * a01) (-a01)
  have ⟨hd0_1, hd1_1⟩ : (1 + a01 * 1 : ℝ) = a01 + 1 ∧
      (1 + 2 * a01) + (-a01) * 1 = a01 + 1 := ⟨by ring, by ring⟩
  have hd1_2 : (1 + 2 * a01) + (-a01) * 2 = 1 := by ring
  have hdd1_eq : dd₀ 1 - dd₁ 1 =
      -2 * (9 * a01 ^ 2 + 6 * a01 * a02 + 4 * a01 * a03 + 22 * a01 + 10 * a02 +
        6 * a03 + 15) / (a01 + 1) ^ 2 := by
    simp only [dd₀, dd₁, divLinearDeriv2_def, s41_5N0, s41_5N01, s41_5N02, s41_5N1, s41_5N11,
      s41_5N12, poly4, poly4D1, poly4D2, hd0_1, hd1_1]
    rw [div_sub_div_same, div_eq_div_iff (pow_ne_zero 3 h1) (pow_ne_zero 2 h1)]; ring
  have hdd2_eq : dd₁ 2 = -2 * (a02 + 3) := by
    simp only [dd₁, divLinearDeriv2_def, s41_5N1, s41_5N11, s41_5N12, poly4, poly4D1, poly4D2,
      hd1_2]
    ring
  rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03), hp0, hp1]
  constructor
  · intro hc2
    obtain ⟨hdd1, hdd2⟩ := radialKernel_contDiff_two_conds (s41_5_deriv0 ha a02 a03)
      (s41_5_deriv1 ha a02 a03) (s41_5_dderiv0 ha a02 a03) (s41_5_dderiv1 ha a02 a03)
      h01 h12 hd0 hd1 hd2 hc2
    dsimp only [dd₀, dd₁] at hdd1_eq hdd2_eq; rw [hdd1, sub_self] at hdd1_eq; rw [hdd2] at hdd2_eq
    have ha02 : a02 = -3 := by linarith
    have heq2 : 9 * a01 ^ 2 + 6 * a01 * a02 + 4 * a01 * a03 + 22 * a01 + 10 * a02 +
        6 * a03 + 15 = 0 := by
      have h := (div_eq_zero_iff.mp hdd1_eq.symm).resolve_right (pow_ne_zero 2 h1); linarith
    refine ⟨ha02, (eq_div_iff (mul_ne_zero two_ne_zero h3)).mpr ?_⟩
    linear_combination heq2 - (6 * a01 + 10) * ha02
  · rintro ⟨rfl, ha03⟩
    have ha03_lin : 2 * (3 + 2 * a01) * a03 - (15 - 4 * a01 - 9 * a01 ^ 2) = 0 := by
      rw [ha03, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h3)]; ring
    have heq2 : 9 * a01 ^ 2 + 6 * a01 * (-3) + 4 * a01 * a03 + 22 * a01 + 10 * (-3) +
        6 * a03 + 15 = 0 := by
      linear_combination ha03_lin
    exact contDiff_two_radialKernel (s41_5_deriv0 ha (-3) a03) (s41_5_deriv1 ha (-3) a03)
      (s41_5_dderiv0 ha (-3) a03) (s41_5_dderiv1 ha (-3) a03)
      (continuousOn_divLinearDeriv2 (continuousOn_poly4 _ _ _ _ _ _)
        (continuousOn_poly4D1 _ _ _ _ _) (continuousOn_poly4D2 _ _ _ _) (s41_5_hd0_ne ha))
      (continuousOn_divLinearDeriv2 (continuousOn_poly4 _ _ _ _ _ _)
        (continuousOn_poly4D1 _ _ _ _ _) (continuousOn_poly4D2 _ _ _ _) (s41_5_hd1_ne ha))
      h01 h12 hd0 hd1 hd2 (by rw [heq2, mul_zero, zero_div] at hdd1_eq; linarith)
      (by dsimp only [dd₁] at hdd2_eq; rw [hdd2_eq]; ring)

/-- For every `-1 < a01` and all `(a02, a03)`, `S41_5 a01 a02 a03` is never globally
$C^3(\mathbb{R})$: under the unique $C^2$ constraints, the left third derivative at $t = 2$ equals
$9 (a_{01} + 1)^2 / (2 a_{01} + 3) > 0 \ne 0$. -/
theorem not_contDiff_three_S41_5 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ¬ ContDiff ℝ 3 (S41_5 a01 a02 a03) := by
  intro hc3
  obtain ⟨rfl, ha03⟩ := (contDiff_two_S41_5_iff ha a02 a03).mp (hc3.of_le (by norm_num))
  have ⟨h1, h3⟩ : a01 + 1 ≠ 0 ∧ 2 * a01 + 3 ≠ 0 := ⟨by linarith, by linarith⟩
  obtain ⟨hp0, hp1⟩ := s41_5_poly_eq a01 (-3) a03
  obtain ⟨_, h12, _, _, _, _⟩ := s41_5_deriv_match ha (-3) a03
  rw [show S41_5 a01 (-3) a03 = _ from funext (S41_5_def a01 _ _), hp0, hp1] at hc3
  refine not_contDiff_three_radialKernel_at_two (v := 9 * (a01 + 1) ^ 2 / (2 * a01 + 3))
    (s41_5_deriv1 ha (-3) a03) (s41_5_dderiv1 ha (-3) a03) h12 ?_
    (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1)) h3) hc3
  refine (divLinear_deriv2_hasDerivAt (hasDerivAt_poly4 _ _ _ _ _ 2)
    (hasDerivAt_poly4D1 _ _ _ _ 2) (hasDerivAt_poly4D2 _ _ _ 2)
    (s41_5_hd1_ne ha 2 ⟨by norm_num, le_rfl⟩)).hasDerivWithinAt.congr_deriv ?_
  have hd1_2 : (1 + 2 * a01) + (-a01) * 2 = 1 := by ring
  have ha03_lin : 2 * (2 * a01 + 3) * a03 - (15 - 4 * a01 - 9 * a01 ^ 2) = 0 := by
    rw [ha03, show 2 * (2 * a01 + 3) = 2 * (3 + 2 * a01) by ring,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (by linarith))]; ring
  simp only [divLinearDeriv3_def, poly4, poly4D1, poly4D2, poly4D3, hd1_2]
  rw [div_eq_div_iff (pow_ne_zero 4 one_ne_zero) h3]
  linear_combination 3 * ha03_lin

/-- `S41_5 a01 a02 a03` satisfies the pointwise partition of unity property for `-1 < a01`. -/
theorem hasPartitionOfUnity_S41_5 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasPartitionOfUnity (S41_5 a01 a02 a03) := by
  rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03)]
  refine hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t ht ↦ ?_
  have hd1 := (S41_5_inner_denom_pos ha ht.1 ht.2).ne'
  have hd2 := (S41_5_inner_denom_pos ha (r := 1 - t) (by linarith [ht.2]) (by linarith [ht.1])).ne'
  have hA : (1 - (t + 1)) * (2 - (t + 1)) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
      (1 + 3 * a01 + a02 + a03) * (t + 1)) / (1 + 2 * a01 - a01 * (t + 1)) +
      (1 - (1 - t)) * (1 + (1 + a01) * (1 - t) + (1 + a01 + a02) * (1 - t) ^ 2 +
        (1 + a01 + a02 + a03) * (1 - t) ^ 3) / (1 + a01 * (1 - t)) = t ^ 2 * (3 - 2 * t) := by
    rw [show 1 + 2 * a01 - a01 * (t + 1) = 1 + a01 * (1 - t) by ring, ← add_div,
      div_eq_iff hd2]; ring
  have hB : (1 - t) * (1 + (1 + a01) * t + (1 + a01 + a02) * t ^ 2 +
      (1 + a01 + a02 + a03) * t ^ 3) / (1 + a01 * t) +
      (1 - (2 - t)) * (2 - (2 - t)) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
        (1 + 3 * a01 + a02 + a03) * (2 - t)) / (1 + 2 * a01 - a01 * (2 - t)) =
      (1 - t) ^ 2 * (2 * t + 1) := by
    rw [show 1 + 2 * a01 - a01 * (2 - t) = 1 + a01 * t by ring, ← add_div,
      div_eq_iff hd1]; ring
  linear_combination hA + hB

/-- `S41_5 a01 a02 a03` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_{4/1}^5 = 1$
for `-1 < a01`. -/
theorem integrable_S41_5_and_integral_eq_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    Integrable (S41_5 a01 a02 a03) ∧ ∫ t : ℝ, S41_5 a01 a02 a03 t = 1 :=
  integral_radialKernel_eq_one_of_partition (contDiff_one_S41_5 ha a02 a03).continuous
    (hasPartitionOfUnity_S41_5 ha a02 a03)

private lemma s41_5_moment1_eq {a01 a02 a03 t : ℝ}
    (hd1 : 1 + a01 * t ≠ 0) (hd2 : 1 + a01 * (1 - t) ≠ 0) :
    let p₀ := fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r)
    let p₁ := fun r ↦ (1 - r) * (2 - r) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
      (1 + 3 * a01 + a02 + a03) * r) / (1 + 2 * a01 - a01 * r)
    let C0 := -(5 * a01 + 4 * a02 + 2 * a03 + 7)
    let C1 := a01 * (5 * a01 + 2 * a02 + 2 * a03 + 2)
    (t + 1) * p₁ (t + 1) + t * p₀ t + (t - 1) * p₀ (1 - t) + (t - 2) * p₁ (2 - t) =
      t * (t - 1) * (2 * t - 1) * (C0 + C1 * t * (t - 1)) /
        ((1 + a01 * t) * (1 + a01 * (1 - t))) := by
  intro p₀ p₁ C0 C1
  have hP : (t + 1) * p₁ (t + 1) + (t - 1) * p₀ (1 - t) =
      ((t + 1) * (1 - (t + 1)) * (2 - (t + 1)) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
          (1 + 3 * a01 + a02 + a03) * (t + 1)) +
        (t - 1) * (1 - (1 - t)) * (1 + (1 + a01) * (1 - t) + (1 + a01 + a02) * (1 - t) ^ 2 +
          (1 + a01 + a02 + a03) * (1 - t) ^ 3)) / (1 + a01 * (1 - t)) := by
    dsimp only [p₀, p₁]
    rw [show 1 + 2 * a01 - a01 * (t + 1) = 1 + a01 * (1 - t) by ring, mul_div_assoc',
      mul_div_assoc', ← add_div]
    ring_nf
  have hQ : t * p₀ t + (t - 2) * p₁ (2 - t) =
      (t * (1 - t) * (1 + (1 + a01) * t + (1 + a01 + a02) * t ^ 2 +
          (1 + a01 + a02 + a03) * t ^ 3) +
        (t - 2) * (1 - (2 - t)) * (2 - (2 - t)) ^ 2 * (5 + 6 * a01 + 3 * a02 + 2 * a03 -
          (1 + 3 * a01 + a02 + a03) * (2 - t))) / (1 + a01 * t) := by
    dsimp only [p₀, p₁]
    rw [show 1 + 2 * a01 - a01 * (2 - t) = 1 + a01 * t by ring, mul_div_assoc',
      mul_div_assoc', ← add_div]
    ring_nf
  have hre : (t + 1) * p₁ (t + 1) + t * p₀ t + (t - 1) * p₀ (1 - t) + (t - 2) * p₁ (2 - t) =
      (t * p₀ t + (t - 2) * p₁ (2 - t)) + ((t + 1) * p₁ (t + 1) + (t - 1) * p₀ (1 - t)) := by
    ring
  rw [hre, hP, hQ, div_add_div _ _ hd1 hd2]
  congr 1; dsimp only [C0, C1]; ring

/-- Characterization of approximation order `2` for `S41_5 a01 a02 a03` when `-1 < a01`:
either `a01 = 0` and $a_{03} = (-7 - 4 a_{02})/2$ (degenerating to `S4`), or
$(a_{02}, a_{03}) = (-5/2, 3/2 - 5 a_{01}/2)$ (degenerating to `S3 (-5 / 2)`). -/
theorem hasApproxOrder_two_S41_5_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasApproxOrder (S41_5 a01 a02 a03) 2 ↔
      (a01 = 0 ∧ a03 = (-7 - 4 * a02) / 2) ∨ (a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2) := by
  constructor
  · intro hao
    have hcont := (contDiff_one_S41_5 ha a02 a03).continuous
    rw [show S41_5 a01 a02 a03 = _ from funext (S41_5_def a01 a02 a03)] at hcont hao
    let C0 := -(5 * a01 + 4 * a02 + 2 * a03 + 7)
    let C1 := a01 * (5 * a01 + 2 * a02 + 2 * a03 + 2)
    have hpt : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ≠ 1 / 2 → C0 + C1 * t * (t - 1) = 0 := by
      intro t ht hhalf
      have hm := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont (by norm_num) (by ring)
        hao ht
      rw [radialKernel_moment_eq (by ring) (by ring) 1 ht.1.le ht.2.le] at hm
      simp only [pow_one] at hm
      have hda := (S41_5_inner_denom_pos ha (r := t) ht.1.le ht.2.le).ne'
      have hdb := (S41_5_inner_denom_pos ha (r := 1 - t) (by linarith [ht.2])
        (by linarith [ht.1])).ne'
      rw [s41_5_moment1_eq hda hdb] at hm
      have hn := (div_eq_zero_iff.mp hm).resolve_right (mul_ne_zero hda hdb)
      refine (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (mul_ne_zero ht.1.ne'
        (sub_ne_zero.mpr ht.2.ne)) (fun h ↦ hhalf (by linarith)))
    have hnum3 := hpt (t := 1 / 3) ⟨by norm_num, by norm_num⟩ (by norm_num)
    have hnum4 := hpt (t := 1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num)
    have ⟨hC0, hC1⟩ : C0 = 0 ∧ C1 = 0 := ⟨by linarith, by linarith⟩
    have hfac : a01 * (2 * a02 + 5) = 0 := by
      dsimp only [C0, C1] at hC0 hC1; linear_combination -hC1 - a01 * hC0
    rcases mul_eq_zero.mp hfac with rfl | h2a
    · left; refine ⟨rfl, ?_⟩; dsimp only [C0] at hC0; linarith
    · right; refine ⟨by linarith, ?_⟩; dsimp only [C0] at hC0; linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [S41_5_zero_eq_S4]; exact hasApproxOrder_two_S4 a02
    · rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
        S41_5_eq_S3 ha (-5 / 2)]
      exact hasApproxOrder_mono (by norm_num) hasApproxOrder_three_S3

/-- Characterization of approximation order `3` for `S41_5 a01 a02 a03` when `-1 < a01`:
it holds if and only if $a_{02} = -5/2$ and $a_{03} = 3/2 - 5 a_{01}/2$ (in which case `S41_5`
degenerates to Keys's cubic kernel `S3 (-5 / 2)`). -/
theorem hasApproxOrder_three_S41_5_iff {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    HasApproxOrder (S41_5 a01 a02 a03) 3 ↔ a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2 := by
  constructor
  · intro hao3
    rcases (hasApproxOrder_two_S41_5_iff ha a02 a03).mp (hasApproxOrder_mono (by norm_num) hao3)
      with ⟨rfl, _⟩ | h
    · rw [S41_5_zero_eq_S4] at hao3
      obtain ⟨rfl, rfl⟩ := (hasApproxOrder_three_S4_iff a02 a03).mp hao3; exact ⟨rfl, by norm_num⟩
    · exact h
  · rintro ⟨rfl, rfl⟩
    rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
      S41_5_eq_S3 ha (-5 / 2)]
    exact hasApproxOrder_three_S3

/-- No member `S41_5 a01 a02 a03` (`-1 < a01`) attains approximation order `4` (`3` is the highest
achievable order). -/
theorem not_hasApproxOrder_four_S41_5 {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    ¬ HasApproxOrder (S41_5 a01 a02 a03) 4 := by
  intro hao4
  obtain ⟨rfl, rfl⟩ :=
    (hasApproxOrder_three_S41_5_iff ha a02 a03).mp (hasApproxOrder_mono (by norm_num) hao4)
  rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring,
    S41_5_eq_S3 ha (-5 / 2)] at hao4
  exact not_hasApproxOrder_four_S3_neg_five_halves hao4

/-! ### 2. Complete Branch 2 Partition-of-Unity Classification -/

private noncomputable def b2c2 (a01 a02 a03 a10 a11 b11 : ℝ) : ℝ :=
  -6 * a01 ^ 2 * a10 * b11 - 3 * a01 ^ 2 * a10 - 2 * a01 ^ 2 * a11 * b11 - a01 ^ 2 * a11 +
    24 * a01 ^ 2 * b11 ^ 2 + 36 * a01 ^ 2 * b11 + 12 * a01 ^ 2 + 24 * a01 * a02 * b11 ^ 2 +
    36 * a01 * a02 * b11 + 12 * a01 * a02 + 8 * a01 * a03 * b11 ^ 2 + 12 * a01 * a03 * b11 +
    4 * a01 * a03 - 4 * a01 * a10 - a01 * a11 * b11 - 2 * a01 * a11 + 20 * a01 * b11 ^ 2 +
    12 * a01 * b11 + 4 * a01 - 8 * a02 * b11 ^ 2 - 24 * a02 * b11 - 8 * a02 -
    12 * a03 * b11 ^ 2 - 24 * a03 * b11 - 8 * a03 - 4 * a10 - a11 * b11 - 2 * a11 -
    24 * b11 - 8

private noncomputable def b2c3 (a01 a02 a03 a10 a11 b11 : ℝ) : ℝ :=
  -4 * a01 ^ 2 * a10 - a01 ^ 2 * a11 * b11 - 2 * a01 ^ 2 * a11 + 12 * a01 ^ 2 * b11 ^ 2 +
    12 * a01 * a02 * b11 ^ 2 + 4 * a01 * a03 * b11 ^ 2 + 4 * a01 * b11 ^ 2 - 8 * a02 * b11 ^ 2 -
    8 * a03 * b11 ^ 2 - 8 * b11 ^ 2

private lemma s41Branch2_pu_num_eq (a01 a02 a03 a10 a11 b11 t : ℝ)
    (hd1 : 1 + a01 * t ≠ 0) (hd2 : 1 + a01 * (1 - t) ≠ 0)
    (hd3 : 1 + b11 * (t + 1) ≠ 0) (hd4 : 1 + b11 * (2 - t) ≠ 0) :
    ((1 - (t + 1)) * (2 - (t + 1)) ^ 2 * (a10 + (2 * a10 + a11) * (t + 1)) /
          (4 * (1 + b11 * (t + 1))) +
        (1 - t) * (1 + (1 + a01) * t + (1 + a01 + a02) * t ^ 2 +
          (1 + a01 + a02 + a03) * t ^ 3) / (1 + a01 * t) +
        (1 - (1 - t)) * (1 + (1 + a01) * (1 - t) + (1 + a01 + a02) * (1 - t) ^ 2 +
          (1 + a01 + a02 + a03) * (1 - t) ^ 3) / (1 + a01 * (1 - t)) +
        (1 - (2 - t)) * (2 - (2 - t)) ^ 2 * (a10 + (2 * a10 + a11) * (2 - t)) /
          (4 * (1 + b11 * (2 - t))) - 1) *
      (4 * (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t))) =
      (-(2 * b11 + 1) * ((a01 + 1) * (3 * a10 + a11) -
          4 * (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11))) * (t * (1 - t)) +
        b2c2 a01 a02 a03 a10 a11 b11 * (t * (1 - t)) ^ 2 +
        b2c3 a01 a02 a03 a10 a11 b11 * (t * (1 - t)) ^ 3 := by
  set n0 := fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
    (1 + a01 + a02 + a03) * r ^ 3)
  set n1 := fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r)
  set D := 4 * (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t))
  have ht1 : n1 (t + 1) / (4 * (1 + b11 * (t + 1))) * D =
      n1 (t + 1) * (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (2 - t)) := by
    dsimp only [D]; rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd3)]; ring
  have ht2 : n0 t / (1 + a01 * t) * D =
      4 * n0 t * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t)) := by
    dsimp only [D]; rw [div_mul_eq_mul_div, div_eq_iff hd1]; ring
  have ht3 : n0 (1 - t) / (1 + a01 * (1 - t)) * D =
      4 * n0 (1 - t) * (1 + a01 * t) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t)) := by
    dsimp only [D]; rw [div_mul_eq_mul_div, div_eq_iff hd2]; ring
  have ht4 : n1 (2 - t) / (4 * (1 + b11 * (2 - t))) * D =
      n1 (2 - t) * (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) := by
    dsimp only [D]; rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd4)]; ring
  change (n1 (t + 1) / (4 * (1 + b11 * (t + 1))) + n0 t / (1 + a01 * t) +
    n0 (1 - t) / (1 + a01 * (1 - t)) + n1 (2 - t) / (4 * (1 + b11 * (2 - t))) - 1) * D = _
  rw [sub_mul, add_mul, add_mul, add_mul, ht1, ht2, ht3, ht4, one_mul]
  dsimp only [n0, n1, D, b2c2, b2c3]; ring

private lemma s41Branch2_pu_alg {a01 a02 a03 a10 a11 b11 : ℝ}
    (ha01 : 1 + a01 ≠ 0) (ha2 : a01 + 2 ≠ 0) (hb32 : 3 * b11 + 2 ≠ 0)
    (heqc1 : (a01 + 1) * (3 * a10 + a11) - 4 * (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) = 0)
    (hc2 : b2c2 a01 a02 a03 a10 a11 b11 = 0)
    (hc3 : b2c3 a01 a02 a03 a10 a11 b11 = 0) :
    (-1 + a01 ^ 2 ≠ 0 ∧
        a10 = 4 * (-5 + a01 + 3 * a01 ^ 2 - 3 * a02 + 3 * a01 * a02 - 2 * a03 +
          a01 * a03) / (-1 + a01 ^ 2) ∧
        a11 = 4 * (-11 + 6 * a01 + 9 * a01 ^ 2 - 7 * a02 + 9 * a01 * a02 - 5 * a03 +
          3 * a01 * a03) / (1 - a01 ^ 2)) ∨
      (1 + 2 * a01 ≠ 0 ∧
        a10 = 4 * (5 + 6 * a01 + 3 * a02 + 2 * a03) / (1 + 2 * a01) ∧
        a11 = -4 * (11 + 15 * a01 + 7 * a02 + 5 * a03) / (1 + 2 * a01)) ∨
      (a03 = -1 - a02 + a01 * a02 ∧ a10 = 4 * (3 + a02) ∧
        a11 = 4 * (3 + a02) * b11 - 8 * (3 + a02)) := by
  dsimp only [b2c2, b2c3] at hc2 hc3
  have ha1 : a01 + 1 ≠ 0 := fun h ↦ ha01 (by linarith)
  have hprod : 4 * (a01 + 2) * (a01 * b11 + a01 - b11) * (2 * a01 * b11 + a01 + b11) *
      (a01 * a02 - a02 - a03 - 1) = 0 := by
    linear_combination a01 ^ 4 * (2 * b11 + 1) * heqc1 + a01 ^ 2 * (a01 + 1) * hc2 -
      (a01 + 1) ^ 2 * hc3
  have he12 : (a01 + 1) * (-6 * a01 ^ 2 * a10 * b11 - 3 * a01 ^ 2 * a10 -
      2 * a01 ^ 2 * a11 * b11 - a01 ^ 2 * a11 + 24 * a01 ^ 2 * b11 ^ 2 + 36 * a01 ^ 2 * b11 +
      12 * a01 ^ 2 + 24 * a01 * a02 * b11 ^ 2 + 36 * a01 * a02 * b11 + 12 * a01 * a02 +
      8 * a01 * a03 * b11 ^ 2 + 12 * a01 * a03 * b11 + 4 * a01 * a03 - 4 * a01 * a10 -
      a01 * a11 * b11 - 2 * a01 * a11 + 20 * a01 * b11 ^ 2 + 12 * a01 * b11 + 4 * a01 -
      8 * a02 * b11 ^ 2 - 24 * a02 * b11 - 8 * a02 - 12 * a03 * b11 ^ 2 - 24 * a03 * b11 -
      8 * a03 - 4 * a10 - a11 * b11 - 2 * a11 - 24 * b11 - 8) -
      (-2 * a01 ^ 2 * b11 - a01 ^ 2 - a01 * b11 - 2 * a01 - b11 - 2) *
        ((a01 + 1) * (3 * a10 + a11) - 4 * (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11)) = 0 := by
    linear_combination (a01 + 1) * hc2 -
      (-2 * a01 ^ 2 * b11 - a01 ^ 2 - a01 * b11 - 2 * a01 - b11 - 2) * heqc1
  rcases mul_eq_zero.mp hprod with hleft | ha3
  · rcases mul_eq_zero.mp hleft with hleft2 | hb2
    · have hb1 : a01 * b11 + a01 - b11 = 0 :=
        (mul_eq_zero.mp hleft2).resolve_left (mul_ne_zero (by norm_num) ha2)
      have hsub : 1 - a01 ≠ 0 := fun h ↦ by
        have ha : a01 = 1 := by linarith
        rw [ha] at hb1; linarith
      have hsq : -1 + a01 ^ 2 ≠ 0 := by
        rw [show (-1 + a01 ^ 2 : ℝ) = -(1 + a01) * (1 - a01) by ring]
        exact mul_ne_zero (neg_ne_zero.mpr ha01) hsub
      have ha10_num : (-1 + a01 ^ 2) * a10 - 4 * (-5 + a01 + 3 * a01 ^ 2 - 3 * a02 +
          3 * a01 * a02 - 2 * a03 + a01 * a03) = 0 := by
        have hq : -(a01 + 1) * (a01 + 2) * ((-1 + a01 ^ 2) * a10 - 4 * (-5 + a01 + 3 * a01 ^ 2 -
            3 * a02 + 3 * a01 * a02 - 2 * a03 + a01 * a03)) = 0 := by
          linear_combination (1 - a01) ^ 2 * he12 -
            (8 * a01 ^ 3 * a02 * b11 + 4 * a01 ^ 3 * a02 + 3 * a01 ^ 3 * a10 - 36 * a01 ^ 3 -
              32 * a01 ^ 2 * a02 - 8 * a01 ^ 2 * a03 * b11 - 16 * a01 ^ 2 * a03 +
              3 * a01 ^ 2 * a10 - 8 * a01 ^ 2 * b11 - 52 * a01 ^ 2 - 24 * a01 * a02 * b11 -
              20 * a01 * a02 - 8 * a01 * a03 * b11 + 4 * a01 * a03 - 3 * a01 * a10 -
              8 * a01 * b11 + 40 * a01 + 16 * a02 * b11 + 48 * a02 + 16 * a03 * b11 +
              36 * a03 - 3 * a10 + 16 * b11 + 72) * hb1
        exact (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (neg_ne_zero.mpr ha1) ha2)
      have ha11_num : (-1 + a01 ^ 2) * a11 + 4 * (-11 + 6 * a01 + 9 * a01 ^ 2 - 7 * a02 +
          9 * a01 * a02 - 5 * a03 + 3 * a01 * a03) = 0 := by
        linear_combination -(1 - a01) * heqc1 + 4 * (4 + 3 * a01 + 2 * a02 + a03) * hb1 -
          3 * ha10_num
      left
      refine ⟨hsq, (eq_div_iff hsq).mpr (by linear_combination ha10_num), ?_⟩
      rw [eq_div_iff (show 1 - a01 ^ 2 ≠ 0 by intro h; apply hsq; linarith)]
      linear_combination -ha11_num
    · have hden : 1 + 2 * a01 ≠ 0 := fun h ↦ by
        have ha : a01 = -1 / 2 := by linarith
        rw [ha] at hb2; linarith
      have ha10_num : (1 + 2 * a01) * a10 - 4 * (5 + 6 * a01 + 3 * a02 + 2 * a03) = 0 := by
        have hq : (a01 + 1) ^ 2 * (a01 + 2) * ((1 + 2 * a01) * a10 -
            4 * (5 + 6 * a01 + 3 * a02 + 2 * a03)) = 0 := by
          linear_combination (1 + 2 * a01) ^ 2 * he12 -
            (16 * a01 ^ 3 * a02 * b11 + 16 * a01 ^ 3 * a02 + 6 * a01 ^ 3 * a10 - 72 * a01 ^ 3 +
              24 * a01 ^ 2 * a02 * b11 - 20 * a01 ^ 2 * a02 - 16 * a01 ^ 2 * a03 * b11 -
              40 * a01 ^ 2 * a03 + 15 * a01 ^ 2 * a10 - 16 * a01 ^ 2 * b11 - 220 * a01 ^ 2 -
              24 * a01 * a02 * b11 - 92 * a01 * a02 - 40 * a01 * a03 * b11 -
              80 * a01 * a03 + 12 * a01 * a10 - 40 * a01 * b11 - 224 * a01 -
              16 * a02 * b11 - 48 * a02 - 16 * a03 * b11 - 36 * a03 + 3 * a10 -
              16 * b11 - 72) * hb2
        exact (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (pow_ne_zero 2 ha1) ha2)
      have ha11_num : (1 + 2 * a01) * a11 + 4 * (11 + 15 * a01 + 7 * a02 + 5 * a03) = 0 := by
        have hq : (a01 + 1) * (3 * ((1 + 2 * a01) * a10 -
            4 * (5 + 6 * a01 + 3 * a02 + 2 * a03)) +
            ((1 + 2 * a01) * a11 + 4 * (11 + 15 * a01 + 7 * a02 + 5 * a03))) = 0 := by
          linear_combination (1 + 2 * a01) * heqc1 + 4 * (4 + 3 * a01 + 2 * a02 + a03) * hb2
        have hsum := (mul_eq_zero.mp hq).resolve_left ha1
        linear_combination hsum - 3 * ha10_num
      right; left
      exact ⟨hden, (eq_div_iff hden).mpr (by linear_combination ha10_num),
        (eq_div_iff hden).mpr (by linear_combination ha11_num)⟩
  · have ha03 : a03 = -1 - a02 + a01 * a02 := by linarith
    have ha10_fac : (a01 + 1) ^ 2 * (3 * b11 + 2) * (4 * a02 - a10 + 12) = 0 := by
      linear_combination -he12 + 4 * (2 * a01 * b11 ^ 2 + 6 * a01 * b11 + 3 * a01 +
        4 * b11 ^ 2 + 9 * b11 + 4) * ha3
    have ha10 : a10 = 4 * (3 + a02) := by
      have h := (mul_eq_zero.mp ha10_fac).resolve_left (mul_ne_zero (pow_ne_zero 2 ha1) hb32)
      linarith
    have ha11_fac : -(a01 + 1) * (4 * a02 * b11 - 8 * a02 - a11 + 12 * b11 - 24) = 0 := by
      rw [ha03, ha10] at heqc1; linear_combination heqc1
    have ha11 : a11 = 4 * (3 + a02) * b11 - 8 * (3 + a02) := by
      have h := (mul_eq_zero.mp ha11_fac).resolve_left (neg_ne_zero.mpr ha1)
      linarith
    right; right; exact ⟨ha03, ha10, ha11⟩

/-- Complete partition-of-unity classification for `S41Branch2`: under nonvanishing denominator
conditions on `[0, 1]` and `[1, 2]`, any `S41Branch2` kernel satisfying `HasPartitionOfUnity`
coincides with `S41_4`, `S41_5`, or the cubic kernel `S3 a02`. -/
theorem S41Branch2_partition_branches {a01 a02 a03 a10 a11 : ℝ}
    (hD : branch2Denom a01 a02 a03 ≠ 0) (ha01 : 1 + a01 ≠ 0)
    (hb11 : 1 + branch2B11 a01 a02 a03 a10 a11 ≠ 0)
    (hb11' : 1 + 2 * branch2B11 a01 a02 a03 a10 a11 ≠ 0)
    (hd₀ : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Ico (1 : ℝ) 2, 1 + branch2B11 a01 a02 a03 a10 a11 * r ≠ 0)
    (hpu : HasPartitionOfUnity (S41Branch2 a01 a02 a03 a10 a11)) :
    S41Branch2 a01 a02 a03 a10 a11 = S41_4 a01 a02 a03 ∨
      S41Branch2 a01 a02 a03 a10 a11 = S41_5 a01 a02 a03 ∨
      S41Branch2 a01 a02 a03 a10 a11 = S3 a02 := by
  set b11 := branch2B11 a01 a02 a03 a10 a11
  have heqc1 : (a01 + 1) * (3 * a10 + a11) -
      4 * (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) = 0 := by
    have h : b11 * (4 * branch2Denom a01 a02 a03) = -16 - 12 * a01 - 8 * a02 - 4 * a03 +
        3 * a10 + 3 * a01 * a10 + a11 + a01 * a11 := by
      dsimp only [b11]
      rw [branch2B11_def, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hD)]
    rw [branch2Denom_def] at h; linear_combination -h
  have hd0_Icc : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0 := fun r hr ↦
    hr.2.eq_or_lt.elim (fun h ↦ by simpa [h] using ha01) (fun h ↦ hd₀ r ⟨hr.1, h⟩)
  have hd1_Icc : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0 := fun r hr ↦
    hr.1.eq_or_lt.elim (fun h ↦ by simpa [← h] using hb11) fun h1lt ↦
      hr.2.eq_or_lt.elim (fun h2 ↦ by simpa [h2, mul_comm] using hb11')
        (fun hlt2 ↦ hd₁ r ⟨h1lt.le, hlt2⟩)
  let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
    (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r) /
    (4 * (1 + b11 * r))
  have hbr : S41Branch2 a01 a02 a03 a10 a11 = radialKernel p₀ p₁ :=
    funext (S41Branch2_def a01 a02 a03 a10 a11)
  have h01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁]; ring
  have h12 : p₁ 2 = 0 := by dsimp [p₁]; ring
  have hpu' : HasPartitionOfUnity (radialKernel p₀ p₁) := hbr ▸ hpu
  rw [hasPartitionOfUnity_def] at hpu'
  have hN : ∀ t ∈ Ioo (0 : ℝ) 1,
      b2c2 a01 a02 a03 a10 a11 b11 * (t * (1 - t)) ^ 2 +
      b2c3 a01 a02 a03 a10 a11 b11 * (t * (1 - t)) ^ 3 = 0 := by
    intro t ht
    have hs := hasSum_int_sub_of_support_two
      (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) t
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
    rw [hfl, Int.cast_zero, sub_zero] at hs
    have hsum1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 2, radialKernel p₀ p₁ (t - (m : ℝ)) = 1 :=
      ((hpu' t).unique hs).symm
    have hmom := radialKernel_moment_eq h01 h12 0 ht.1.le ht.2.le
    simp only [pow_zero, one_mul] at hmom
    have h1 : p₁ (t + 1) + p₀ t + p₀ (1 - t) + p₁ (2 - t) - 1 = 0 := by linarith
    have hnum := s41Branch2_pu_num_eq a01 a02 a03 a10 a11 b11 t
      (hd0_Icc t ⟨ht.1.le, ht.2.le⟩)
      (hd0_Icc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (hd1_Icc (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (hd1_Icc (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    dsimp only [p₀, p₁] at h1
    rw [h1, zero_mul, heqc1, mul_zero, zero_mul, zero_add] at hnum
    exact hnum.symm
  have h12' := hN (1 / 2) ⟨by norm_num, by norm_num⟩
  have h13' := hN (1 / 3) ⟨by norm_num, by norm_num⟩
  have hc2 : b2c2 a01 a02 a03 a10 a11 b11 = 0 := by linarith
  have hc3 : b2c3 a01 a02 a03 a10 a11 b11 = 0 := by linarith
  have ha2 : a01 + 2 ≠ 0 := fun h ↦ hd₀ (1 / 2) ⟨by norm_num, by norm_num⟩ (by linarith)
  have hb32 : 3 * b11 + 2 ≠ 0 := fun h ↦ hd₁ (3 / 2) ⟨by norm_num, by norm_num⟩ (by linarith)
  rcases s41Branch2_pu_alg ha01 ha2 hb32 heqc1 hc2 hc3 with
    ⟨hsq, ha10, ha11⟩ | ⟨hden, ha10, ha11⟩ | ⟨ha03, ha10, ha11⟩
  · exact Or.inl (S41Branch2_eq_S41_4 hsq hD ha10 ha11)
  · exact Or.inr (Or.inl (S41Branch2_eq_S41_5 hden hD ha10 ha11))
  · right; right
    ext t; rw [S41Branch2_def, S3_def]
    refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)) t
    · rw [div_eq_iff (hd₀ r hr), ha03]; ring
    · rw [div_eq_iff (mul_ne_zero (by norm_num) (hd₁ r hr)), ha10, ha11]; ring

/-! ### 3. Section 4.3 and Table 1 Consolidation Theorems -/

private lemma hasApproxOrder_one_of_pu {φ : ℝ → ℝ} (hint : Integrable φ ∧ ∫ t : ℝ, φ t = 1)
    (hpu : HasPartitionOfUnity φ) : HasApproxOrder φ 1 :=
  hasApproxOrder_one_of_aePartition hint.1 (by rw [hint.2]; norm_num) hpu.hasAePartitionOfUnity

/-- Support property from Table 1: `S41_1`, `S41_2`, `S41_3`, `S41_4`, `S41_5`, and `S4` all
vanish outside $(-2, 2)$ (`2 ≤ |t|`). -/
theorem quarticLinearKernels_support_two (a01 a02 a03 : ℝ) :
    (∀ t : ℝ, 2 ≤ |t| → S41_1 a01 a02 t = 0) ∧
    (∀ t : ℝ, 2 ≤ |t| → S41_2 a01 a02 t = 0) ∧
    (∀ t : ℝ, 2 ≤ |t| → S41_3 a02 t = 0) ∧
    (∀ t : ℝ, 2 ≤ |t| → S41_4 a01 a02 a03 t = 0) ∧
    (∀ t : ℝ, 2 ≤ |t| → S41_5 a01 a02 a03 t = 0) ∧
    (∀ t : ℝ, 2 ≤ |t| → S4 a02 a03 t = 0) :=
  ⟨fun _ ht ↦ by rw [S41_1_def]; exact radialKernel_eq_zero_of_two_le _ _ ht,
   fun _ ht ↦ by rw [S41_2_def]; exact radialKernel_eq_zero_of_two_le _ _ ht,
   fun _ ht ↦ by rw [S41_3_def]; exact radialKernel_eq_zero_of_two_le _ _ ht,
   fun _ ht ↦ by rw [S41_4_def]; exact radialKernel_eq_zero_of_two_le _ _ ht,
   fun _ ht ↦ by rw [S41_5_def]; exact radialKernel_eq_zero_of_two_le _ _ ht,
   fun _ ht ↦ by rw [S4_def]; exact radialKernel_eq_zero_of_two_le _ _ ht⟩

/-- Unified Table 1 verification for all five quartic/linear kernels $S_{4/1}^1$–$S_{4/1}^5$ when
`-1 < a01`: cardinal $\mathrm{sinc}$ interpolation, $C^1(\mathbb{R})$ regularity, pointwise
partition of unity, integrability, and $\int_{\mathbb{R}} \phi = 1$. -/
theorem quarticLinearKernels_integral_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    (HasSincInterp (S41_1 a01 a02) ∧ ContDiff ℝ 1 (S41_1 a01 a02) ∧
      HasPartitionOfUnity (S41_1 a01 a02) ∧
      Integrable (S41_1 a01 a02) ∧ ∫ t : ℝ, S41_1 a01 a02 t = 1) ∧
    (HasSincInterp (S41_2 a01 a02) ∧ ContDiff ℝ 1 (S41_2 a01 a02) ∧
      HasPartitionOfUnity (S41_2 a01 a02) ∧
      Integrable (S41_2 a01 a02) ∧ ∫ t : ℝ, S41_2 a01 a02 t = 1) ∧
    (HasSincInterp (S41_3 a02) ∧ ContDiff ℝ 1 (S41_3 a02) ∧
      HasPartitionOfUnity (S41_3 a02) ∧
      Integrable (S41_3 a02) ∧ ∫ t : ℝ, S41_3 a02 t = 1) ∧
    (HasSincInterp (S41_4 a01 a02 a03) ∧ ContDiff ℝ 1 (S41_4 a01 a02 a03) ∧
      HasPartitionOfUnity (S41_4 a01 a02 a03) ∧
      Integrable (S41_4 a01 a02 a03) ∧ ∫ t : ℝ, S41_4 a01 a02 a03 t = 1) ∧
    (HasSincInterp (S41_5 a01 a02 a03) ∧ ContDiff ℝ 1 (S41_5 a01 a02 a03) ∧
      HasPartitionOfUnity (S41_5 a01 a02 a03) ∧
      Integrable (S41_5 a01 a02 a03) ∧ ∫ t : ℝ, S41_5 a01 a02 a03 t = 1) :=
  ⟨⟨hasSincInterp_S41_1 a01 a02, contDiff_one_S41_1 ha a02, hasPartitionOfUnity_S41_1 ha a02,
      integrable_S41_1_and_integral_eq_one ha a02⟩,
   ⟨hasSincInterp_S41_2 a01 a02, contDiff_one_S41_2 ha a02,
      hasPartitionOfUnity_S41_2 ha.le a02, integrable_S41_2_and_integral_eq_one ha.le a02⟩,
   ⟨hasSincInterp_S41_3 a02, contDiff_one_S41_3 a02, hasPartitionOfUnity_S41_3 a02,
      integrable_S41_3_and_integral_eq_one a02⟩,
   ⟨hasSincInterp_S41_4 a01 a02 a03, contDiff_one_S41_4 ha a02 a03,
      hasPartitionOfUnity_S41_4 ha a02 a03, integrable_S41_4_and_integral_eq_one ha a02 a03⟩,
   ⟨hasSincInterp_S41_5 a01 a02 a03, contDiff_one_S41_5 ha a02 a03,
      hasPartitionOfUnity_S41_5 ha a02 a03, integrable_S41_5_and_integral_eq_one ha a02 a03⟩⟩

/-- Derivative at $t = 1$ from Table 1 and Section 4.3 (`-1 < a01`): `S41_1`, `S41_2`, `S41_3`
have slope `0`, while `S41_4` and `S41_5` have slope `-(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01)`.
-/
theorem quarticLinearKernels_deriv_one {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    deriv (S41_1 a01 a02) 1 = 0 ∧
    deriv (S41_2 a01 a02) 1 = 0 ∧
    deriv (S41_3 a02) 1 = 0 ∧
    deriv (S41_4 a01 a02 a03) 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) ∧
    deriv (S41_5 a01 a02 a03) 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) :=
  ⟨deriv_S41_1_one ha a02, deriv_S41_2_one ha a02, deriv_S41_3_one a02,
   deriv_S41_4_one ha a02 a03, deriv_S41_5_one ha a02 a03⟩

/-- Approximation order summary for genuinely rational forms (Section 4.3, line 1072): when
`-1 < a01`, `a01 ≠ 0`, and `¬ (a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2)`, all five kernels
$S_{4/1}^1$–$S_{4/1}^5$ have exact approximation order `1` (attaining order `1` and failing order
`2`). -/
theorem quarticLinearKernels_rational_approxOrder_one {a01 : ℝ} (ha : -1 < a01) (ha0 : a01 ≠ 0)
    (a02 a03 : ℝ) (hpoly : ¬ (a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2)) :
    (HasApproxOrder (S41_1 a01 a02) 1 ∧ ¬ HasApproxOrder (S41_1 a01 a02) 2) ∧
    (HasApproxOrder (S41_2 a01 a02) 1 ∧ ¬ HasApproxOrder (S41_2 a01 a02) 2) ∧
    (HasApproxOrder (S41_3 a02) 1 ∧ ¬ HasApproxOrder (S41_3 a02) 2) ∧
    (HasApproxOrder (S41_4 a01 a02 a03) 1 ∧ ¬ HasApproxOrder (S41_4 a01 a02 a03) 2) ∧
    (HasApproxOrder (S41_5 a01 a02 a03) 1 ∧ ¬ HasApproxOrder (S41_5 a01 a02 a03) 2) := by
  have hnot4 : ¬ HasApproxOrder (S41_4 a01 a02 a03) 2 := by
    rw [hasApproxOrder_two_S41_4_iff ha a02 a03]
    rintro (⟨h0, _⟩ | h)
    · exact ha0 h0
    · exact hpoly h
  have hnot5 : ¬ HasApproxOrder (S41_5 a01 a02 a03) 2 := by
    rw [hasApproxOrder_two_S41_5_iff ha a02 a03]
    rintro (⟨h0, _⟩ | h)
    · exact ha0 h0
    · exact hpoly h
  exact
    ⟨⟨hasApproxOrder_one_of_pu (integrable_S41_1_and_integral_eq_one ha a02)
        (hasPartitionOfUnity_S41_1 ha a02), not_hasApproxOrder_two_S41_1 ha a02⟩,
     ⟨hasApproxOrder_one_of_pu (integrable_S41_2_and_integral_eq_one ha.le a02)
        (hasPartitionOfUnity_S41_2 ha.le a02), not_hasApproxOrder_two_S41_2 ha a02⟩,
     ⟨hasApproxOrder_one_of_pu (integrable_S41_3_and_integral_eq_one a02)
        (hasPartitionOfUnity_S41_3 a02), not_hasApproxOrder_two_S41_3 a02⟩,
     ⟨hasApproxOrder_one_of_pu (integrable_S41_4_and_integral_eq_one ha a02 a03)
        (hasPartitionOfUnity_S41_4 ha a02 a03), hnot4⟩,
     ⟨hasApproxOrder_one_of_pu (integrable_S41_5_and_integral_eq_one ha a02 a03)
        (hasPartitionOfUnity_S41_5 ha a02 a03), hnot5⟩⟩

/-- Maximal approximation order `3` summary (Section 4.3, line 1072): `S41_1 (-1) (-5 / 2)`,
`S41_4 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2)`, `S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2)`, and
`S4 (-5 / 2) (3 / 2)` (`-1 < a01`) all degenerate to Keys's cubic kernel `S3 (-5 / 2)`, attain
approximation order `3`, and never attain approximation order `4`. -/
theorem quarticLinearKernels_max_approxOrder_three {a01 : ℝ} (ha : -1 < a01) :
    (S41_1 (-1) (-5 / 2) = S3 (-5 / 2) ∧ HasApproxOrder (S41_1 (-1) (-5 / 2)) 3 ∧
      ∀ a ≥ (-1 : ℝ), ∀ b : ℝ, ¬ HasApproxOrder (S41_1 a b) 4) ∧
    (S41_4 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) ∧
      HasApproxOrder (S41_4 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2)) 3 ∧
      ∀ b c : ℝ, ¬ HasApproxOrder (S41_4 a01 b c) 4) ∧
    (S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) ∧
      HasApproxOrder (S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2)) 3 ∧
      ∀ b c : ℝ, ¬ HasApproxOrder (S41_5 a01 b c) 4) ∧
    (S4 (-5 / 2) (3 / 2) = S3 (-5 / 2) ∧ HasApproxOrder (S4 (-5 / 2) (3 / 2)) 3 ∧
      ∀ b c : ℝ, ¬ HasApproxOrder (S4 b c) 4) := by
  have h4eq : S41_4 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) := by
    rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring]
    exact S41_4_eq_S3 ha (-5 / 2)
  have h5eq : S41_5 a01 (-5 / 2) (3 / 2 - 5 * a01 / 2) = S3 (-5 / 2) := by
    rw [show (3 / 2 - 5 * a01 / 2 : ℝ) = -1 - (-5 / 2) + a01 * (-5 / 2) by ring]
    exact S41_5_eq_S3 ha (-5 / 2)
  exact
    ⟨⟨S41_1_neg_one_eq_S3 (-5 / 2), hasApproxOrder_three_S41_1_neg_one,
        fun _ ha' b ↦ not_hasApproxOrder_four_S41_1 ha' b⟩,
     ⟨h4eq, (hasApproxOrder_three_S41_4_iff ha (-5 / 2) _).mpr ⟨rfl, rfl⟩,
        fun b c ↦ not_hasApproxOrder_four_S41_4 ha b c⟩,
     ⟨h5eq, (hasApproxOrder_three_S41_5_iff ha (-5 / 2) _).mpr ⟨rfl, rfl⟩,
        fun b c ↦ not_hasApproxOrder_four_S41_5 ha b c⟩,
     ⟨S4_neg_five_halves_eq_S3, (hasApproxOrder_three_S4_iff _ _).mpr ⟨rfl, rfl⟩,
        fun b c ↦ not_hasApproxOrder_four_S4 b c⟩⟩

/-- Maximal approximation order `2` summary for $S_{4/1}^2$ (Section 4.1.2, line 919; Table 1
line 1056; Section 4.3, line 1072): at $(a_{01}, a_{02}) = (-1, -4)$, `S41_2` degenerates to
`S3Alt (-4)` and attains approximation order `2`, and for all `-1 ≤ a01` and `a02 : ℝ`,
`S41_2 a01 a02` never attains approximation order `3`. -/
theorem quarticLinearKernels_S41_2_max_approxOrder_two :
    S41_2 (-1) (-4) = S3Alt (-4) ∧
      HasApproxOrder (S41_2 (-1) (-4)) 2 ∧
      ∀ a01 ≥ (-1 : ℝ), ∀ a02 : ℝ, ¬ HasApproxOrder (S41_2 a01 a02) 3 :=
  ⟨S41_2_neg_one_eq_S3Alt (-4),
   (hasApproxOrder_two_S41_2_iff le_rfl (-4)).mpr ⟨rfl, rfl⟩,
   fun _ ha a02 ↦ not_hasApproxOrder_three_S41_2 ha a02⟩

/-- Higher-regularity summary for Table 1 (`-1 < a01`): both `S41_4` and `S41_5` admit explicit
$C^2(\mathbb{R})$ specializations, while neither `S41_4`, `S41_5`, nor `S4` is ever globally
$C^3(\mathbb{R})$. -/
theorem quarticLinearKernels_regularity {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    let a02_4 := -6 * (3 + a01) / (6 + a01)
    let a03_4 := (-36 - 18 * a01 - 17 * a02_4) / 6
    let a03_5 := (15 - 4 * a01 - 9 * a01 ^ 2) / (2 * (3 + 2 * a01))
    ContDiff ℝ 2 (S41_4 a01 a02_4 a03_4) ∧
      ContDiff ℝ 2 (S41_5 a01 (-3) a03_5) ∧
      ¬ ContDiff ℝ 3 (S41_4 a01 a02 a03) ∧
      ¬ ContDiff ℝ 3 (S41_5 a01 a02 a03) ∧
      ¬ ContDiff ℝ 3 (S4 a02 a03) :=
  ⟨(contDiff_two_S41_4_iff ha _ _).mpr ⟨rfl, rfl⟩,
   (contDiff_two_S41_5_iff ha (-3) _).mpr ⟨rfl, rfl⟩,
   not_contDiff_three_S41_4 ha a02 a03,
   not_contDiff_three_S41_5 ha a02 a03,
   not_contDiff_three_S4 a02 a03⟩

/-- Special-case inclusions from Table 1 (line 1073) for `-1 < a01`: `S41_1` encompasses `S3`,
`S41_4` encompasses `S31`, `S4`, and `S3`, and `S41_5` encompasses `S4` and `S3`. -/
theorem quarticLinearKernels_special_cases {a01 : ℝ} (ha : -1 < a01) (a02 a03 : ℝ) :
    S41_1 (-1) a02 = S3 a02 ∧
      S41_4 a01 (-2 - a01) 1 = S31 a01 ∧
      S41_4 0 a02 a03 = S4 a02 a03 ∧
      S41_4 a01 a02 (-1 - a02 + a01 * a02) = S3 a02 ∧
      S41_5 0 a02 a03 = S4 a02 a03 ∧
      S41_5 a01 a02 (-1 - a02 + a01 * a02) = S3 a02 :=
  ⟨S41_1_neg_one_eq_S3 a02, S41_4_eq_S31 ha, S41_4_zero_eq_S4 a02 a03, S41_4_eq_S3 ha a02,
   S41_5_zero_eq_S4 a02 a03, S41_5_eq_S3 ha a02⟩

end

end Papers.arxiv_2511_17232
