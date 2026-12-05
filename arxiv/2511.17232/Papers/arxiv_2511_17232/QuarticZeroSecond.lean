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
public import Papers.arxiv_2511_17232.QuarticZeroDeriv

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Zero-Derivative Quartic/Linear Kernels $S_{4/1}^2$, $S_3^{\mathrm{alt}}$, and $S_{4/1}^3$

Formalization of Sections 4.1.2 and 4.1.3 of `arXiv:2511.17232v1` (lines 883–934):

1. **Second zero-derivative quartic/linear kernel (`S41_2`)**: specialization from `S41Branch1`,
   strict denominator signs (`S41_2_inner_denom_pos`, `S41_2_outer_denom_neg`) for `-1 < a01`,
   cardinal $\mathrm{sinc}$ interpolation, global $C^1(\mathbb{R})$ regularity with zero derivative
   at $t = 1$, pointwise partition of unity and $\int_{\mathbb{R}} S_{4/1}^2 = 1$ for `-1 ≤ a01`,
   exact characterization `hasApproxOrder_two_S41_2_iff`, and global failure of approximation order
   `3` across the entire valid range `-1 ≤ a01`.
2. **Alternative cubic kernel (`S3Alt`)**: boundary specialization `S41_2 (-1) a02 = S3Alt a02`,
   global continuity, $C^1(\mathbb{R})$ characterization (`a02 = -3`), pointwise partition of
   unity, unit integral, exact approximation order `2` iff `a02 = -4`, and global failure of
   approximation order `3`.
3. **Third zero-derivative quartic/linear kernel (`S41_3`)**: exact identification
   `S41_3 a02 = S41_2 (-1 / 2) a02` (with repaired `(2 * a02 + 4)` inner quadratic coefficient),
   cardinal interpolation, $C^1(\mathbb{R})$ with zero slope at `1`, partition of unity,
   $\int_{\mathbb{R}} S_{4/1}^3 = 1$, and failure of approximation order `2`.

## Main declarations

* `S41_2`, `S41Branch1_eq_S41_2`, `hasSincInterp_S41_2`, `S41_2_inner_denom_pos`,
  `S41_2_outer_denom_neg`, `contDiff_one_S41_2`, `deriv_S41_2_one`, `hasPartitionOfUnity_S41_2`,
  `integrable_S41_2_and_integral_eq_one`, `not_hasApproxOrder_two_S41_2`,
  `hasApproxOrder_two_S41_2_iff`, `not_hasApproxOrder_three_S41_2`
* `S3Alt`, `S41_2_neg_one_eq_S3Alt`, `hasSincInterp_S3Alt`, `continuous_S3Alt`,
  `contDiff_one_S3Alt_iff`, `hasPartitionOfUnity_S3Alt`, `integrable_S3Alt_and_integral_eq_one`,
  `hasApproxOrder_two_S3Alt_neg_four`, `hasApproxOrder_two_S3Alt_iff`,
  `not_hasApproxOrder_three_S3Alt_neg_four`, `not_hasApproxOrder_three_S3Alt`
* `S41_3`, `S41_3_eq_S41_2_neg_half`, `hasSincInterp_S41_3`, `contDiff_one_S41_3`,
  `deriv_S41_3_one`, `hasPartitionOfUnity_S41_3`, `integrable_S41_3_and_integral_eq_one`,
  `not_hasApproxOrder_two_S41_3`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 4.1.2 (lines 883–920): $S^2_{4/1}$ and
  `eqn:slightly different cubic interpolation kernel`.
* Section 4.1.3 (lines 921–934): $S^3_{4/1}$.

## Formalization Notes

* Line 929 writes `(2 a01 + 4)|t|^2` in `S^3_{4/1}`; `S41_3` uses the repaired `(2 * a02 + 4)`.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      (c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3) r := by
  have h01 := ((hasDerivAt_id' r).const_mul c1).const_add c0
  have h2 := (hasDerivAt_pow 2 r).const_mul c2
  have h3 := (hasDerivAt_pow 3 r).const_mul c3
  have h4 := (hasDerivAt_pow 4 r).const_mul c4
  refine (((h01.add h2).add h3).add h4).congr_deriv ?_
  simp only [Nat.add_one_sub_one]
  ring

private lemma radialKernel_deriv_one_eq {p₀ p₁ : ℝ → ℝ} {dL dR : ℝ}
    (hdiff : DifferentiableAt ℝ (radialKernel p₀ p₁) 1)
    (h01 : p₀ 1 = p₁ 1) (hp₀ : HasDerivAt p₀ dL 1) (hp₁ : HasDerivAt p₁ dR 1) :
    dL = dR := by
  have hL : HasDerivWithinAt (radialKernel p₀ p₁) dL (Iic 1) 1 := by
    refine hp₀.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (radialKernel_eq_inner_of_Icc h01 zero_le_one le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with r hr0 hr1
    exact radialKernel_eq_inner_of_Icc h01 (mem_Ioi.mp hr0).le (mem_Iic.mp hr1)
  have hR : HasDerivWithinAt (radialKernel p₀ p₁) dR (Ici 1) 1 := by
    refine hp₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      self_mem_nhdsWithin] with r hr2 hr1
    have hr0 : 0 ≤ r := by linarith [mem_Ici.mp hr1]
    rw [radialKernel_of_one_le_of_abs_lt_two p₀ p₁
      (by rw [abs_of_nonneg hr0]; exact mem_Ici.mp hr1)
      (by rw [abs_of_nonneg hr0]; exact hr2), abs_of_nonneg hr0]
  have eL := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  have eR := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  exact eL.symm.trans eR

private lemma one_add_mul_pos_of_neg_one_lt {a r : ℝ} (ha : -1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < 1 + a * r := by
  by_cases ha0 : 0 ≤ a <;> nlinarith

private lemma div_cancel_factor {a b c d : ℝ} (x : ℝ) (hx : x ≠ 0)
    (ha : a = c * x) (hb : b = d * x) : a / b = c / d := by
  rw [ha, hb, mul_div_mul_right c d hx]

private lemma s41_pair_cancel {a01 a02 n1 d1 t : ℝ} (hd : 1 + a01 * t ≠ 0)
    (hn1 : n1 = t ^ 2 * (1 - t) ^ 2 * (3 + a02)) (hd1 : d1 = -(1 + a01 * t)) :
    (1 - t) ^ 2 * (1 + (2 + a01) * t + (3 + 2 * a01 + a02) * t ^ 2) / (1 + a01 * t) +
      n1 / d1 = (1 - t) ^ 2 * (1 + 2 * t) := by
  rw [hn1, hd1, div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff hd]
  ring

private lemma s41_moment1_combine_2 {A B C D d1 d2 R : ℝ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (h : (A + B) * d2 + (C + D) * d1 = R) :
    A / d1 + B / d1 + C / d2 + D / d2 = R / (d1 * d2) := by
  rw [← add_div, add_assoc, ← add_div, div_add_div _ _ hd1 hd2]
  congr 1; linear_combination h

/-! ### 1. Second Zero-Derivative Kernel ($S_{4/1}^2$) and Alternative Cubic Degeneration -/

/-- The second 2-parameter $C^1$ quartic/linear interpolation kernel
$S_{4/1}^2(a_{01}, a_{02}, t)$ with zero derivative at $t = 1$ (equation (889) of the source). -/
noncomputable def S41_2 (a01 a02 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
    (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (-1 + a01 - a01 * r)) t

/-- Definitional unfolding of `S41_2`. -/
theorem S41_2_def (a01 a02 t : ℝ) :
    S41_2 a01 a02 t =
      radialKernel
        (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r +
          (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (-1 + a01 - a01 * r)) t :=
  by rfl

/-- Evenness of `S41_2`. -/
@[simp]
theorem S41_2_neg (a01 a02 t : ℝ) : S41_2 a01 a02 (-t) = S41_2 a01 a02 t := by
  simp [S41_2_def]

/-- Value of `S41_2` at `0`. -/
@[simp]
theorem S41_2_zero (a01 a02 : ℝ) : S41_2 a01 a02 0 = 1 := by
  simp [S41_2_def]

/-- Value of `S41_2` at `1`. -/
@[simp]
theorem S41_2_one (a01 a02 : ℝ) : S41_2 a01 a02 1 = 0 := by
  simp [S41_2_def]

/-- Value of `S41_2` at `2`. -/
@[simp]
theorem S41_2_two (a01 a02 : ℝ) : S41_2 a01 a02 2 = 0 := by
  simp [S41_2_def]

/-- Solution 2 of Branch 1 specializes `S41Branch1` to `S41_2`. -/
theorem S41Branch1_eq_S41_2 {a01 a02 a10 b11 : ℝ} (hden : 1 - a01 ≠ 0)
    (ha10 : a10 = -4 * (3 + a02) / (1 - a01)) (hb11 : b11 = a01 / (1 - a01)) :
    S41Branch1 a01 a02 a10 b11 = S41_2 a01 a02 := by
  ext t
  rw [S41Branch1_def, S41_2_def]
  congr 1
  ext r
  rw [ha10, hb11]
  refine div_cancel_factor (-4 / (1 - a01)) (div_ne_zero (by norm_num) hden) (by ring) ?_
  calc 4 * (1 + a01 / (1 - a01) * r)
      = 4 * ((1 - a01) / (1 - a01) + a01 * r / (1 - a01)) := by
          rw [div_self hden, div_mul_eq_mul_div]
    _ = (-1 + a01 - a01 * r) * (-4 / (1 - a01)) := by
          rw [← add_div]; ring

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S41_2`. -/
theorem hasSincInterp_S41_2 (a01 a02 : ℝ) : HasSincInterp (S41_2 a01 a02) := by
  rw [show S41_2 a01 a02 = _ from funext (S41_2_def a01 a02)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

/-- Strict positivity of the inner denominator `1 + a01 * r` on $[0, 1]$ for `-1 < a01`. -/
theorem S41_2_inner_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 + a01 * r :=
  one_add_mul_pos_of_neg_one_lt ha hr0 hr1

/-- Strict negativity of the outer denominator `-1 + a01 - a01 * r` on $[1, 2]$ for
`-1 < a01`. -/
theorem S41_2_outer_denom_neg {a01 r : ℝ} (ha : -1 < a01) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    -1 + a01 - a01 * r < 0 := by
  have h := one_add_mul_pos_of_neg_one_lt ha (by linarith : 0 ≤ r - 1) (by linarith : r - 1 ≤ 1)
  linarith

private lemma S41_2_eq_add_neg (a01 a02 : ℝ) :
    S41_2 a01 a02 = radialKernel
      (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
      (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (-1 + a01 + (-a01) * r)) := by
  ext t; rw [S41_2_def]; congr 1; ext r; congr 1; ring

/-- Global $C^1(\mathbb{R})$ regularity of `S41_2 a01 a02` for `-1 < a01`. -/
theorem contDiff_one_S41_2 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    ContDiff ℝ 1 (S41_2 a01 a02) := by
  rw [S41_2_eq_add_neg]
  exact (s41Family_contDiff_one_and_deriv_one a01 a02 (-1 + a01) (-a01)
    (fun r hr ↦ (S41_2_inner_denom_pos ha hr.1 hr.2).ne')
    (fun r hr h0 ↦ (S41_2_outer_denom_neg ha hr.1 hr.2).ne (by linarith))).1

/-- First derivative of `S41_2 a01 a02` at $t = 1$ equals `0` for `-1 < a01`. -/
theorem deriv_S41_2_one {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    deriv (S41_2 a01 a02) 1 = 0 := by
  rw [S41_2_eq_add_neg]
  exact (s41Family_contDiff_one_and_deriv_one a01 a02 (-1 + a01) (-a01)
    (fun r hr ↦ (S41_2_inner_denom_pos ha hr.1 hr.2).ne')
    (fun r hr h0 ↦ (S41_2_outer_denom_neg ha hr.1 hr.2).ne (by linarith))).2

/-- Alternative piecewise cubic kernel obtained from `S41_2 (-1) a02` after cancelling the common
factor $1 - |t|$ (equation (901) of the source). -/
noncomputable def S3Alt (a02 t : ℝ) : ℝ :=
  radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
    (fun r ↦ -(3 + a02) * (2 - r) * (1 - r) ^ 2) t

/-- Definitional unfolding of `S3Alt`. -/
theorem S3Alt_def (a02 t : ℝ) :
    S3Alt a02 t =
      radialKernel (fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2))
        (fun r ↦ -(3 + a02) * (2 - r) * (1 - r) ^ 2) t :=
  by rfl

/-- Evenness of `S3Alt`. -/
@[simp]
theorem S3Alt_neg (a02 t : ℝ) : S3Alt a02 (-t) = S3Alt a02 t := by
  simp [S3Alt_def]

/-- Value of `S3Alt` at `0`. -/
@[simp]
theorem S3Alt_zero (a02 : ℝ) : S3Alt a02 0 = 1 := by
  simp [S3Alt_def]

/-- Value of `S3Alt` at `1`. -/
@[simp]
theorem S3Alt_one (a02 : ℝ) : S3Alt a02 1 = 0 := by
  simp [S3Alt_def]

/-- Value of `S3Alt` at `2`. -/
@[simp]
theorem S3Alt_two (a02 : ℝ) : S3Alt a02 2 = 0 := by
  simp [S3Alt_def]

/-- At $a_{01} = -1$, `S41_2 (-1) a02` degenerates to `S3Alt a02`. -/
theorem S41_2_neg_one_eq_S3Alt (a02 : ℝ) : S41_2 (-1) a02 = S3Alt a02 := by
  ext t
  rw [S41_2_def, S3Alt_def]
  refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)) t
  · have hne : 1 - r ≠ 0 := by linarith [hr.2]
    have hden : 1 + (-1 : ℝ) * r = 1 - r := by ring
    rw [hden]
    field_simp [hne]
    ring
  · have hne : 2 - r ≠ 0 := by linarith [hr.2]
    have hden : -1 + (-1 : ℝ) - (-1) * r = -(2 - r) := by ring
    rw [hden]
    field_simp [hne]

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S3Alt a02`. -/
theorem hasSincInterp_S3Alt (a02 : ℝ) : HasSincInterp (S3Alt a02) := by
  rw [show S3Alt a02 = _ from funext (S3Alt_def a02)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

/-- Global continuity ($C^0$) of `S3Alt a02` for every `a02 : ℝ`. -/
theorem continuous_S3Alt (a02 : ℝ) : Continuous (S3Alt a02) := by
  rw [show S3Alt a02 = _ from funext (S3Alt_def a02)]
  exact continuous_radialKernel (by fun_prop) (by fun_prop) (by ring) (by ring)

/-- `S3Alt a02` is globally $C^1(\mathbb{R})$ if and only if $a_{02} = -3$ (in which case it
coincides with `S3 (-3)`). -/
theorem contDiff_one_S3Alt_iff (a02 : ℝ) : ContDiff ℝ 1 (S3Alt a02) ↔ a02 = -3 := by
  constructor
  · intro hc1
    let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + r + (1 + a02) * r ^ 2)
    let p₁ : ℝ → ℝ := fun r ↦ -(3 + a02) * (2 - r) * (1 - r) ^ 2
    have heq : S3Alt a02 = radialKernel p₀ p₁ := funext (S3Alt_def a02)
    rw [heq] at hc1
    have h01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁]; ring
    have hp₀ : HasDerivAt p₀ (-3 - a02) 1 := by
      have hfn : p₀ = fun x ↦ 1 + 0 * x + a02 * x ^ 2 + (-1 - a02) * x ^ 3 + 0 * x ^ 4 := by
        ext x; dsimp [p₀]; ring
      rw [hfn]
      convert hasDerivAt_poly4 1 0 a02 (-1 - a02) 0 1 using 1
      ring
    have hp₁ : HasDerivAt p₁ 0 1 := by
      have hfn : p₁ = fun x ↦ -2 * (3 + a02) + 5 * (3 + a02) * x + (-4 * (3 + a02)) * x ^ 2 +
          (3 + a02) * x ^ 3 + 0 * x ^ 4 := by
        ext x; dsimp [p₁]; ring
      rw [hfn]
      convert hasDerivAt_poly4 (-2 * (3 + a02)) (5 * (3 + a02)) (-4 * (3 + a02))
        (3 + a02) 0 1 using 1
      ring
    have hdiff := (hc1.differentiable one_ne_zero) 1
    have heq' := radialKernel_deriv_one_eq hdiff h01 hp₀ hp₁
    linarith
  · rintro rfl
    have heq : S3Alt (-3) = S3 (-3) := by
      ext t
      rw [S3Alt_def, S3_def]
      congr 1
      ext r; ring
    rw [heq]
    exact contDiff_one_S3 (-3)

/-- `S3Alt a02` satisfies the pointwise partition of unity property for every `a02 : ℝ`. -/
theorem hasPartitionOfUnity_S3Alt (a02 : ℝ) : HasPartitionOfUnity (S3Alt a02) := by
  rw [show S3Alt a02 = _ from funext (S3Alt_def a02)]
  exact hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t _ ↦ by ring

/-- `S3Alt a02` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_3^{\mathrm{alt}} = 1$
for every `a02 : ℝ`. -/
theorem integrable_S3Alt_and_integral_eq_one (a02 : ℝ) :
    Integrable (S3Alt a02) ∧ ∫ t : ℝ, S3Alt a02 t = 1 :=
  integral_radialKernel_eq_one_of_partition (continuous_S3Alt a02) (hasPartitionOfUnity_S3Alt a02)

/-- At $a_{02} = -4$, `S3Alt (-4)` attains approximation order `2`. -/
theorem hasApproxOrder_two_S3Alt_neg_four : HasApproxOrder (S3Alt (-4)) 2 := by
  obtain ⟨hint, hne⟩ := integrable_S3Alt_and_integral_eq_one (-4)
  rw [show S3Alt (-4) = _ from funext (S3Alt_def (-4))] at hint hne ⊢
  refine hasApproxOrder_radialKernel_of_moments hint (by rw [hne]; norm_num) fun k hk ↦ ?_
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · refine ⟨1, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by ring) (by ring) 0 ht.1 ht.2]
    ring
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by ring) (by ring) 1 ht.1 ht.2]
    ring

/-- Characterization of approximation order `2` for `S3Alt a02`: it holds if and only if
$a_{02} = -4$ (since the first shift moment at $t_0 = 1/4$ is `3 * (a02 + 4) / 32`). -/
theorem hasApproxOrder_two_S3Alt_iff (a02 : ℝ) :
    HasApproxOrder (S3Alt a02) 2 ↔ a02 = -4 := by
  constructor
  · intro hao
    have hcont := continuous_S3Alt a02
    rw [show S3Alt a02 = _ from funext (S3Alt_def a02)] at hcont hao
    have hm := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont (by norm_num) (by ring) hao
      (t := 1 / 4) ⟨by norm_num, by norm_num⟩
    rw [radialKernel_moment_eq (by ring) (by ring) 1 (by norm_num) (by norm_num)] at hm
    linarith
  · rintro rfl
    exact hasApproxOrder_two_S3Alt_neg_four

/-- At $a_{02} = -4$, `S3Alt (-4)` does not attain approximation order `3` (witnessed by
$t_0 = 1/2$, where the second moment equals $3/4 \ne 0$). -/
theorem not_hasApproxOrder_three_S3Alt_neg_four : ¬ HasApproxOrder (S3Alt (-4)) 3 := by
  have hcont := continuous_S3Alt (-4)
  rw [show S3Alt (-4) = _ from funext (S3Alt_def (-4))] at hcont ⊢
  refine not_hasApproxOrder_of_moment_ne (k := 2) (by norm_num) hcont (by norm_num) (by ring)
    (t₀ := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  rw [radialKernel_moment_eq (by ring) (by ring) 2 (by norm_num) (by norm_num)]
  norm_num

/-- No member `S3Alt a02` attains approximation order `3`. -/
theorem not_hasApproxOrder_three_S3Alt (a02 : ℝ) : ¬ HasApproxOrder (S3Alt a02) 3 := by
  intro hao3
  have ha : a02 = -4 :=
    (hasApproxOrder_two_S3Alt_iff a02).mp (hasApproxOrder_mono (by norm_num) hao3)
  exact not_hasApproxOrder_three_S3Alt_neg_four (ha ▸ hao3)

/-- `S41_2 a01 a02` satisfies the pointwise partition of unity property for all `-1 ≤ a01`. -/
theorem hasPartitionOfUnity_S41_2 {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    HasPartitionOfUnity (S41_2 a01 a02) := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_2_neg_one_eq_S3Alt]
    exact hasPartitionOfUnity_S3Alt a02
  · rw [show S41_2 a01 a02 = _ from funext (S41_2_def a01 a02)]
    refine hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t ht ↦ ?_
    have hd1 : 1 + a01 * t ≠ 0 := (S41_2_inner_denom_pos hgt ht.1 ht.2).ne'
    have hd2 : 1 + a01 * (1 - t) ≠ 0 :=
      (S41_2_inner_denom_pos hgt (by linarith [ht.2]) (by linarith [ht.1])).ne'
    have hA := s41_pair_cancel (a02 := a02) hd1 (n1 := (2 - (t + 1)) ^ 2 *
      (1 - (t + 1)) ^ 2 * (3 + a02)) (d1 := -1 + a01 - a01 * (t + 1)) (by ring) (by ring)
    have hB := s41_pair_cancel (a02 := a02) hd2 (n1 := (2 - (2 - t)) ^ 2 *
      (1 - (2 - t)) ^ 2 * (3 + a02)) (d1 := -1 + a01 - a01 * (2 - t)) (by ring) (by ring)
    linear_combination hA + hB

/-- `S41_2 a01 a02` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_{4/1}^2 = 1$
for all `-1 ≤ a01`. -/
theorem integrable_S41_2_and_integral_eq_one {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    Integrable (S41_2 a01 a02) ∧ ∫ t : ℝ, S41_2 a01 a02 t = 1 := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_2_neg_one_eq_S3Alt]
    exact integrable_S3Alt_and_integral_eq_one a02
  · exact integral_radialKernel_eq_one_of_partition (contDiff_one_S41_2 hgt a02).continuous
      (hasPartitionOfUnity_S41_2 ha a02)

/-- For `-1 < a01`, `S41_2 a01 a02` cannot attain approximation order `2`. -/
theorem not_hasApproxOrder_two_S41_2 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    ¬ HasApproxOrder (S41_2 a01 a02) 2 := by
  have hcont := (contDiff_one_S41_2 ha a02).continuous
  rw [show S41_2 a01 a02 = _ from funext (S41_2_def a01 a02)] at hcont ⊢
  refine not_hasApproxOrder_two_of_moment1 (C := a01 * (a01 - a02 - 3)) ha
    (by norm_num) (by ring) (by ring) (by ring) hcont fun t hd1 hd2 ↦ ?_
  have hd3 : -1 + a01 - a01 * (t + 1) = -(1 + a01 * t) := by ring
  have hd4 : -1 + a01 - a01 * (2 - t) = -(1 + a01 * (1 - t)) := by ring
  rw [hd3, hd4]
  simp only [div_neg, mul_neg, ← mul_div_assoc, ← neg_div]
  exact s41_moment1_combine_2 hd1 hd2 (by ring)

/-- Complete characterization of approximation order `2` for `S41_2 a01 a02` on `-1 ≤ a01`: it
holds if and only if $a_{01} = -1$ and $a_{02} = -4$ (`S3Alt (-4)`). -/
theorem hasApproxOrder_two_S41_2_iff {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    HasApproxOrder (S41_2 a01 a02) 2 ↔ a01 = -1 ∧ a02 = -4 := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_2_neg_one_eq_S3Alt, hasApproxOrder_two_S3Alt_iff]
    simp
  · constructor
    · intro hao; exact False.elim (not_hasApproxOrder_two_S41_2 hgt a02 hao)
    · rintro ⟨h, _⟩; linarith

/-- Across the entire domain `-1 ≤ a01`, `S41_2 a01 a02` never attains approximation order `3`
(`2` is its highest achievable order). -/
theorem not_hasApproxOrder_three_S41_2 {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    ¬ HasApproxOrder (S41_2 a01 a02) 3 := by
  intro hao3
  obtain ⟨rfl, rfl⟩ :=
    (hasApproxOrder_two_S41_2_iff ha a02).mp (hasApproxOrder_mono (by norm_num) hao3)
  rw [S41_2_neg_one_eq_S3Alt] at hao3
  exact not_hasApproxOrder_three_S3Alt (-4) hao3

/-! ### 2. Third Zero-Derivative Kernel ($S_{4/1}^3$) -/

/-- The third 1-parameter $C^1$ quartic/linear interpolation kernel $S_{4/1}^3(a_{02}, t)$ with
zero derivative at $t = 1$ (equation (928) of the source with the repaired `(2 * a02 + 4)`
inner quadratic coefficient). -/
noncomputable def S41_3 (a02 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) ^ 2 * (2 + 3 * r + (2 * a02 + 4) * r ^ 2) / (2 - r))
    (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (6 + 2 * a02) / (-3 + r)) t

/-- Definitional unfolding of `S41_3`. -/
theorem S41_3_def (a02 t : ℝ) :
    S41_3 a02 t =
      radialKernel
        (fun r ↦ (1 - r) ^ 2 * (2 + 3 * r + (2 * a02 + 4) * r ^ 2) / (2 - r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (6 + 2 * a02) / (-3 + r)) t :=
  by rfl

/-- Evenness of `S41_3`. -/
@[simp]
theorem S41_3_neg (a02 t : ℝ) : S41_3 a02 (-t) = S41_3 a02 t := by
  simp [S41_3_def]

/-- Value of `S41_3` at `0`. -/
@[simp]
theorem S41_3_zero (a02 : ℝ) : S41_3 a02 0 = 1 := by
  simp [S41_3_def]

/-- Value of `S41_3` at `1`. -/
@[simp]
theorem S41_3_one (a02 : ℝ) : S41_3 a02 1 = 0 := by
  simp [S41_3_def]

/-- Value of `S41_3` at `2`. -/
@[simp]
theorem S41_3_two (a02 : ℝ) : S41_3 a02 2 = 0 := by
  simp [S41_3_def]

/-- Exact identification of `S41_3 a02` as the $a_{01} = -1/2$ specialization of `S41_2`. -/
theorem S41_3_eq_S41_2_neg_half (a02 : ℝ) : S41_3 a02 = S41_2 (-1 / 2) a02 := by
  ext t
  rw [S41_3_def, S41_2_def]
  congr 1
  · ext r
    rw [show (1 + (-1 / 2 : ℝ) * r) = (2 - r) / 2 by ring, div_div_eq_mul_div]
    congr 1; ring
  · ext r
    rw [show (-1 + (-1 / 2 : ℝ) - (-1 / 2) * r) = (-3 + r) / 2 by ring, div_div_eq_mul_div]
    congr 1; ring

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S41_3 a02`. -/
theorem hasSincInterp_S41_3 (a02 : ℝ) : HasSincInterp (S41_3 a02) := by
  rw [S41_3_eq_S41_2_neg_half]
  exact hasSincInterp_S41_2 (-1 / 2) a02

/-- Global $C^1(\mathbb{R})$ regularity of `S41_3 a02`. -/
theorem contDiff_one_S41_3 (a02 : ℝ) : ContDiff ℝ 1 (S41_3 a02) := by
  rw [S41_3_eq_S41_2_neg_half]
  exact contDiff_one_S41_2 (by norm_num) a02

/-- First derivative of `S41_3 a02` at $t = 1$ equals `0`. -/
theorem deriv_S41_3_one (a02 : ℝ) : deriv (S41_3 a02) 1 = 0 := by
  rw [S41_3_eq_S41_2_neg_half]
  exact deriv_S41_2_one (by norm_num) a02

/-- `S41_3 a02` satisfies the pointwise partition of unity property. -/
theorem hasPartitionOfUnity_S41_3 (a02 : ℝ) : HasPartitionOfUnity (S41_3 a02) := by
  rw [S41_3_eq_S41_2_neg_half]
  exact hasPartitionOfUnity_S41_2 (by norm_num) a02

/-- `S41_3 a02` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_{4/1}^3 = 1$. -/
theorem integrable_S41_3_and_integral_eq_one (a02 : ℝ) :
    Integrable (S41_3 a02) ∧ ∫ t : ℝ, S41_3 a02 t = 1 := by
  rw [S41_3_eq_S41_2_neg_half]
  exact integrable_S41_2_and_integral_eq_one (by norm_num) a02

/-- `S41_3 a02` cannot attain approximation order `2` for any `a02 : ℝ`. -/
theorem not_hasApproxOrder_two_S41_3 (a02 : ℝ) : ¬ HasApproxOrder (S41_3 a02) 2 := by
  rw [S41_3_eq_S41_2_neg_half]
  exact not_hasApproxOrder_two_S41_2 (by norm_num) a02

end

end Papers.arxiv_2511_17232
