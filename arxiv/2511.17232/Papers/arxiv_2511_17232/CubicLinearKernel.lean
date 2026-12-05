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
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Rational Cubic/Linear Interpolation Kernel ($S_{3/1}$ and $S_2$)

Formalization of Section 3 of `arXiv:2511.17232v1`:

1. **Initial and interpolating ansätze (`S31Init`, `S31Interp`)**: reduction of the 10-parameter
   rational cubic/linear ansatz `S31Init` to the 6-parameter kernel `S31Interp` via cardinal
   interpolation at `0`, `1⁻`, `1`, and `2⁻`.
2. **Global $C^1$ family (`S31C1`)**: derivation of the 3-parameter $C^1$ kernel `S31C1` from
   `ContDiff ℝ 1`, global $C^1(\mathbb{R})$ sufficiency (`contDiff_one_S31C1`), slope at `t = 1`
   (`deriv_S31C1_one`), and specialization `S31C1 0 a13 0 = S3 (-3 - a13)`.
3. **Partition of unity classification (`S31PUSystem`)**: equivalence between
   `HasPartitionOfUnity (S31C1 a01 a13 b11)` and the 4-equation polynomial system `S31PUSystem`,
   classification into branches `(i)`, `(iii)`, `(v)`, and `(vi)` (showing `(ii)` and `(iv)` lie
   in `(v)`, while the kernels of `(i)`, `(iii)`, and `(v)` all collapse to `S3` and `(vi)` yields
   `S31`).
4. **The rational cubic/linear kernel `S31`**: direct verification for `a01 ≥ -1` (and `a01 > -1`
   for $C^1$): cardinal $\mathrm{sinc}$ interpolation, denominator positivity, $C^1(\mathbb{R})$
   and non-$C^2(\mathbb{R})$ regularity, slope `-1` at `t = 1` matching `deriv normSinc 1`,
   partition of unity, $\int_{\mathbb{R}} S_{3/1} = 1$, and exact approximation order `1` (failing
   order `2` for every `-1 < a01`).
5. **Special cases**: `S31 0 = S3 (-2)`, uniform convergence `S31 a01 → S1` as `a01 → +∞` with
   bound `|S31 a01 t - S1 t| ≤ a01⁻¹`, and `S31 (-1) = S2`, which is $C^0$, non-$C^1$, satisfies
   partition of unity, and has exact approximation order `2` (not `3`).

## Main declarations

* `S31Init`, `S31Interp`, `S31Init_eq_S31Interp`
* `S31C1`, `S31Interp_eq_S31C1_of_contDiff_one`, `S31C1_zero_eq_S3`, `contDiff_one_S31C1`,
  `deriv_S31C1_one`
* `S31PUSystem`, `S31C1_partition_iff_system`, `S31PUSystem_branches`,
  `S31C1_branch_i`, `S31C1_branch_iii`, `S31C1_branch_vi`, `S31C1_eq_S3_or_S31_of_partition`
* `S31`, `hasSincInterp_S31`, `S31_inner_den_pos`, `S31_outer_den_pos`, `contDiff_one_S31`,
  `deriv_S31_one`, `not_contDiff_two_S31`, `hasPartitionOfUnity_S31`,
  `integrable_S31_and_integral_eq_one`, `hasApproxOrder_one_S31`, `not_hasApproxOrder_two_S31`
* `S31_zero_eq_S3`, `abs_S31_sub_S1_le`, `tendstoUniformly_S31_S1`, `tendsto_S31_S1`
* `S2`, `S31_neg_one_eq_S2`, `hasSincInterp_S2`, `continuous_S2`, `not_differentiableAt_S2_one`,
  `hasPartitionOfUnity_S2`, `integrable_S2_and_integral_eq_one`, `hasApproxOrder_two_S2`,
  `not_hasApproxOrder_three_S2`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 3 (lines 446–733): `eqn:cubic/linear initial form`,
  `eqn:cubic/linear interpolation form`, `eqn: partition of unity property condition a1 e1 a2 e2`,
  `eqn:several conditions unity partition`, `eqn: 3/1 after partition with b Form`, and
  `eqn: S2 final form`.

## Formalization Notes

* In the partition of unity classification, branch (i) ($a_{03}=2, a_{13}=a_{01}=0$) leaves
  $b_{11}$ unconstrained (e.g. $(0, 2, 0, 1)$) and branch (iii) leaves $a_{01}$ unconstrained, so
  neither is a parameter-space subset of branch (v) ($a_{01}=b_{11}=0$), though their kernels
  agree with `S3 (-3)` and `S3 (-1)` respectively.
* For every `a01 > -1`, the first shift moment of `S31 a01` is nonzero at `t = 1/4`, so `S31 a01`
  has approximation order `1` rather than `2`; only the non-$C^1$ endpoint `S31 (-1) = S2` attains
  approximation order `2`.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology

/-! ### 1. Initial and Interpolating Rational Cubic/Linear Kernels (`S31Init`, `S31Interp`) -/

/-- The 10-parameter initial piecewise rational cubic/linear kernel $S_{3/1}^{\mathrm{init}}$
supported on $[-2, 2]$. -/
noncomputable def S31Init (a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3) / (1 + b01 * r))
    (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3) / (1 + b11 * r)) t

/-- Definitional unfolding of `S31Init`. -/
theorem S31Init_def (a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 t : ℝ) :
    S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 t =
      radialKernel
        (fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3) / (1 + b01 * r))
        (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3) / (1 + b11 * r)) t :=
  by rfl

/-- Evenness of `S31Init`. -/
@[simp]
theorem S31Init_neg (a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 t : ℝ) :
    S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 (-t) =
      S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 t := by
  simp [S31Init_def]

/-- The 6-parameter interpolating piecewise rational cubic/linear kernel `S31Interp` obtained
after imposing cardinal $\mathrm{sinc}$ interpolation at `0`, `1⁻`, `1`, and `2⁻`. -/
noncomputable def S31Interp (a01 a03 b01 a10 a13 b11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + b01 * r))
    (fun r ↦ (1 - r) * (2 - r) * (a10 + 2 * a13 * r) / (2 * (1 + b11 * r))) t

/-- Definitional unfolding of `S31Interp`. -/
theorem S31Interp_def (a01 a03 b01 a10 a13 b11 t : ℝ) :
    S31Interp a01 a03 b01 a10 a13 b11 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + b01 * r))
        (fun r ↦ (1 - r) * (2 - r) * (a10 + 2 * a13 * r) / (2 * (1 + b11 * r))) t :=
  by rfl

/-- Evenness of `S31Interp`. -/
@[simp]
theorem S31Interp_neg (a01 a03 b01 a10 a13 b11 t : ℝ) :
    S31Interp a01 a03 b01 a10 a13 b11 (-t) = S31Interp a01 a03 b01 a10 a13 b11 t := by
  simp [S31Interp_def]

/-- Reduction of `S31Init` to `S31Interp` from the interpolation conditions at `0`, `1⁻`, `1`, and
`2⁻` under the denominator conditions `1 + b01 ≠ 0`, `1 + b11 ≠ 0`, and `1 + 2 * b11 ≠ 0`. -/
theorem S31Init_eq_S31Interp {a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 : ℝ}
    (hb01 : 1 + b01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11' : 1 + 2 * b11 ≠ 0)
    (h0 : S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 0 = 1)
    (hlim1 : Tendsto (S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11)
      (𝓝[Iio (1 : ℝ)] 1) (𝓝 0))
    (h1 : S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 1 = 0)
    (hlim2 : Tendsto (S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11)
      (𝓝[Iio (2 : ℝ)] 2) (𝓝 0)) :
    a00 = 1 ∧ a02 = -1 - a01 - a03 ∧ a11 = 2 * a13 - 3 * a10 / 2 ∧
      a12 = -3 * a13 + a10 / 2 ∧
      S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 =
        S31Interp a01 a03 b01 a10 a13 b11 := by
  let p₀ : ℝ → ℝ := fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3) / (1 + b01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3) / (1 + b11 * r)
  let φ : ℝ → ℝ := S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11
  have hφ_def : φ = radialKernel p₀ p₁ :=
    funext (S31Init_def a00 a01 a02 a03 b01 a10 a11 a12 a13 b11)
  have ha00 : a00 = 1 := by
    simpa [φ, hφ_def, p₀] using h0
  have hp0_lim1 : Tendsto φ (𝓝[Iio (1 : ℝ)] 1) (𝓝 ((a00 + a01 + a02 + a03) / (1 + b01))) := by
    have hp0c : ContinuousAt p₀ 1 := by
      dsimp [p₀]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hb01)
    have ht : Tendsto p₀ (𝓝[Iio (1 : ℝ)] 1) (𝓝 ((a00 + a01 + a02 + a03) / (1 + b01))) := by
      convert hp0c.tendsto.mono_left nhdsWithin_le_nhds using 2
      dsimp [p₀]
      ring
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hφ_def, radialKernel_of_abs_lt_one p₀ p₁ (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩),
      abs_of_nonneg hr.1.le]
  have hp0_1 : a00 + a01 + a02 + a03 = 0 := by
    have _ : (𝓝[Iio (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hdiv : (a00 + a01 + a02 + a03) / (1 + b01) = 0 := tendsto_nhds_unique hp0_lim1 hlim1
    exact (div_eq_zero_iff.mp hdiv).resolve_right hb01
  have hp1_1 : a10 + a11 + a12 + a13 = 0 := by
    have h1' : (a10 + a11 + a12 + a13) / (1 + b11) = 0 := by
      simpa [φ, hφ_def, p₁] using h1
    exact (div_eq_zero_iff.mp h1').resolve_right hb11
  have hp1_lim2 : Tendsto φ (𝓝[Iio (2 : ℝ)] 2)
      (𝓝 ((a10 + 2 * a11 + 4 * a12 + 8 * a13) / (1 + 2 * b11))) := by
    have hp1c : ContinuousAt p₁ 2 := by
      dsimp [p₁]
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa [mul_comm] using hb11'
    have ht : Tendsto p₁ (𝓝[Iio (2 : ℝ)] 2)
        (𝓝 ((a10 + 2 * a11 + 4 * a12 + 8 * a13) / (1 + 2 * b11))) := by
      convert hp1c.tendsto.mono_left nhdsWithin_le_nhds using 2
      dsimp [p₁]
      ring
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    rw [hφ_def, radialKernel_of_one_le_of_abs_lt_two p₀ p₁
      (by rw [abs_of_nonneg hr0]; exact hr.1.le)
      (by rw [abs_of_nonneg hr0]; exact hr.2), abs_of_nonneg hr0]
  have hp1_2 : a10 + 2 * a11 + 4 * a12 + 8 * a13 = 0 := by
    have _ : (𝓝[Iio (2 : ℝ)] (2 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hdiv : (a10 + 2 * a11 + 4 * a12 + 8 * a13) / (1 + 2 * b11) = 0 :=
      tendsto_nhds_unique hp1_lim2 hlim2
    exact (div_eq_zero_iff.mp hdiv).resolve_right hb11'
  have ha02 : a02 = -1 - a01 - a03 := by linarith
  have ha11 : a11 = 2 * a13 - 3 * a10 / 2 := by linarith
  have ha12 : a12 = -3 * a13 + a10 / 2 := by linarith
  refine ⟨ha00, ha02, ha11, ha12, ?_⟩
  have hInterp : S31Interp a01 a03 b01 a10 a13 b11 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + b01 * r))
      (fun r ↦ (1 - r) * (2 - r) * (a10 + 2 * a13 * r) / (2 * (1 + b11 * r))) :=
    funext (S31Interp_def a01 a03 b01 a10 a13 b11)
  rw [show S31Init a00 a01 a02 a03 b01 a10 a11 a12 a13 b11 = radialKernel p₀ p₁ from hφ_def,
    hInterp]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · dsimp [p₀]
    rw [ha00, ha02]
    congr 1
    ring
  · dsimp [p₁]
    rw [ha11, ha12]
    by_cases hden : 1 + b11 * r = 0
    · simp [hden]
    · field_simp
      ring

/-! ### 2. $C^1$ Rational Cubic/Linear Family (`S31C1`) -/

/-- The 3-parameter $C^1$ rational cubic/linear interpolation kernel `S31C1 a01 a13 b11`, with
dependent coefficient $a_{03} = (2 + a_{13} + a_{01} + a_{13}a_{01} + 2b_{11} + a_{01}b_{11}) /
(1 + b_{11})$. -/
noncomputable def S31C1 (a01 a13 b11 t : ℝ) : ℝ :=
  let a03 := (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + a01 * r))
    (fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)) t

/-- Definitional unfolding of `S31C1`. -/
theorem S31C1_def (a01 a13 b11 t : ℝ) :
    S31C1 a01 a13 b11 t =
      let a03 := (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + a01 * r))
        (fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)) t :=
  by rfl

/-- Evenness of `S31C1`. -/
@[simp]
theorem S31C1_neg (a01 a13 b11 t : ℝ) : S31C1 a01 a13 b11 (-t) = S31C1 a01 a13 b11 t := by
  simp [S31C1_def]

/-- Derivation of `S31C1` from `S31Interp` via $C^1(\mathbb{R})$ regularity under
`1 + b01 ≠ 0`, `1 + b11 ≠ 0`, `1 + 2 * b11 ≠ 0`, and `1 + a01 ≠ 0`. -/
theorem S31Interp_eq_S31C1_of_contDiff_one {a01 a03 b01 a10 a13 b11 : ℝ}
    (hb01 : 1 + b01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11' : 1 + 2 * b11 ≠ 0) (ha01 : 1 + a01 ≠ 0)
    (hc1 : ContDiff ℝ 1 (S31Interp a01 a03 b01 a10 a13 b11)) :
    b01 = a01 ∧ a10 = -4 * a13 ∧
      a03 = (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11) ∧
      S31Interp a01 a03 b01 a10 a13 b11 = S31C1 a01 a13 b11 := by
  let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + b01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ (1 - r) * (2 - r) * (a10 + 2 * a13 * r) / (2 * (1 + b11 * r))
  let φ : ℝ → ℝ := S31Interp a01 a03 b01 a10 a13 b11
  have hφ_def : φ = radialKernel p₀ p₁ := funext (S31Interp_def a01 a03 b01 a10 a13 b11)
  have hp0_1 : p₀ 1 = 0 := by dsimp [p₀]; simp
  have hp1_1 : p₁ 1 = 0 := by dsimp [p₁]; simp
  have hp1_2 : p₁ 2 = 0 := by dsimp [p₁]; simp
  have h01 : p₀ 1 = p₁ 1 := hp0_1.trans hp1_1.symm
  have hdiff : Differentiable ℝ φ := hc1.differentiable one_ne_zero
  have hp0_num_deriv : ∀ r : ℝ, HasDerivAt
      (fun x : ℝ ↦ (1 - x) * (1 + (1 + a01) * x - a03 * x ^ 2))
      (a01 - 2 * (1 + a01 + a03) * r + 3 * a03 * r ^ 2) r := fun r ↦ by
    have h1 := ((hasDerivAt_id' r).const_mul a01).const_add (1 : ℝ)
    have h2 := ((hasDerivAt_pow 2 r).const_mul (1 + a01 + a03)).fun_sub
      ((hasDerivAt_pow 3 r).const_mul a03)
    have h12 := h1.fun_sub h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · ring
    · ring
  have hp1_num_deriv : ∀ r : ℝ, HasDerivAt
      (fun x : ℝ ↦ (1 - x) * (2 - x) * (a10 + 2 * a13 * x))
      ((-3 * a10 + 4 * a13) + 2 * (a10 - 6 * a13) * r + 6 * a13 * r ^ 2) r := fun r ↦ by
    have h1 := ((hasDerivAt_id' r).const_mul (-3 * a10 + 4 * a13)).const_add (2 * a10)
    have h2 := ((hasDerivAt_pow 2 r).const_mul (a10 - 6 * a13)).fun_add
      ((hasDerivAt_pow 3 r).const_mul (2 * a13))
    have h12 := h1.fun_add h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · ring
    · ring
  have hb01_eq : b01 = a01 := by
    have hden0 : HasDerivAt (fun x : ℝ ↦ 1 + b01 * x) b01 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul b01).const_add 1
    have hp0_0 : HasDerivAt p₀ (a01 - b01) 0 := by
      have hq := (hp0_num_deriv 0).div hden0 (by norm_num)
      refine hq.congr_deriv ?_
      norm_num
    have hR : HasDerivWithinAt φ (a01 - b01) (Ici 0) 0 := by
      refine hp0_0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [φ, hφ_def, p₀])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with r hr1 hr0
      rw [hφ_def, radialKernel_eq_inner_of_Icc h01 (mem_Ici.mp hr0) hr1.le]
    have hL : HasDerivWithinAt φ (-(a01 - b01)) (Iic 0) 0 := by
      have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ hs ↦
        mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
      have hR' : HasDerivWithinAt φ (a01 - b01) (Ici (0 : ℝ)) (-(0 : ℝ)) := by
        simpa only [neg_zero] using hR
      have hcomp := hR'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmap
      simpa [Function.comp_def, φ, S31Interp_neg] using hcomp
    have eR :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hdiff 0).hasDerivAt.hasDerivWithinAt hR
    have eL :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ (hdiff 0).hasDerivAt.hasDerivWithinAt hL
    linarith
  have hd1_eq : (-2 - a01 + a03) / (1 + b01) = -(2 * a13 + a10) / (2 + 2 * b11) := by
    have hden0 : HasDerivAt (fun x : ℝ ↦ 1 + b01 * x) b01 1 := by
      simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul b01).const_add 1
    have hp0_d1 : HasDerivAt p₀ ((-2 - a01 + a03) / (1 + b01)) 1 := by
      have hq := (hp0_num_deriv 1).div hden0 (by simpa using hb01)
      refine hq.congr_deriv ?_
      field_simp
      ring
    have hden1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + b11 * x)) (2 * b11) 1 := by
      have h := (((hasDerivAt_id' (1 : ℝ)).const_mul b11).const_add 1).const_mul 2
      simpa using h
    have hp1_d1 : HasDerivAt p₁ (-(2 * a13 + a10) / (2 + 2 * b11)) 1 := by
      have hne : 2 * (1 + b11 * 1) ≠ 0 := by
        rw [mul_one]
        exact mul_ne_zero two_ne_zero hb11
      have hq := (hp1_num_deriv 1).div hden1 hne
      refine hq.congr_deriv ?_
      have h2b : 2 + 2 * b11 ≠ 0 := by
        have : 2 + 2 * b11 = 2 * (1 + b11) := by ring
        rw [this]
        exact mul_ne_zero two_ne_zero hb11
      field_simp
      ring
    have hL : HasDerivWithinAt φ ((-2 - a01 + a03) / (1 + b01)) (Iic 1) 1 := by
      refine hp0_d1.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [hφ_def, radialKernel_one, hp1_1, hp0_1])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with r hr0 hr1
      rw [hφ_def, radialKernel_eq_inner_of_Icc h01 (mem_Ioi.mp hr0).le (mem_Iic.mp hr1)]
    have hR : HasDerivWithinAt φ (-(2 * a13 + a10) / (2 + 2 * b11)) (Ici 1) 1 := by
      refine hp1_d1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hφ_def, radialKernel_one])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with r hr2 hr1
      rw [hφ_def, radialKernel_eq_outer_of_Icc hp1_2 (mem_Ici.mp hr1) (mem_Iio.mp hr2).le]
    have eL :=
      (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ (hdiff 1).hasDerivAt.hasDerivWithinAt hL
    have eR :=
      (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ (hdiff 1).hasDerivAt.hasDerivWithinAt hR
    exact eL.symm.trans eR
  have ha10_eq : a10 = -4 * a13 := by
    have hden1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + b11 * x)) (2 * b11) 2 := by
      have h := (((hasDerivAt_id' (2 : ℝ)).const_mul b11).const_add 1).const_mul 2
      simpa using h
    have hp1_d2 : HasDerivAt p₁ ((a10 + 4 * a13) / (2 + 4 * b11)) 2 := by
      have hne : 2 * (1 + b11 * 2) ≠ 0 := by
        rw [show 2 * (1 + b11 * 2) = 2 * (1 + 2 * b11) by ring]
        exact mul_ne_zero two_ne_zero hb11'
      have hq := (hp1_num_deriv 2).div hden1 hne
      refine hq.congr_deriv ?_
      have h2b : 2 + 4 * b11 ≠ 0 := by
        rw [show 2 + 4 * b11 = 2 * (1 + 2 * b11) by ring]
        exact mul_ne_zero two_ne_zero hb11'
      field_simp
      ring
    have hL : HasDerivWithinAt φ ((a10 + 4 * a13) / (2 + 4 * b11)) (Iic 2) 2 := by
      refine hp1_d2.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (by rw [hφ_def, radialKernel_two, hp1_2])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        self_mem_nhdsWithin] with r hr1 hr2
      rw [hφ_def, radialKernel_eq_outer_of_Icc hp1_2 (mem_Ioi.mp hr1).le (mem_Iic.mp hr2)]
    have hR : HasDerivWithinAt φ (0 : ℝ) (Ici 2) 2 := by
      refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun r hr ↦ ?_)
        (by rw [hφ_def, radialKernel_two])
      rw [hφ_def, radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans (mem_Ici.mp hr) (le_abs_self r))]
    have eL :=
      (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _ (hdiff 2).hasDerivAt.hasDerivWithinAt hL
    have eR :=
      (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ (hdiff 2).hasDerivAt.hasDerivWithinAt hR
    have hzero : (a10 + 4 * a13) / (2 + 4 * b11) = 0 := eL.symm.trans eR
    have h2b : 2 + 4 * b11 ≠ 0 := by
      rw [show 2 + 4 * b11 = 2 * (1 + 2 * b11) by ring]
      exact mul_ne_zero two_ne_zero hb11'
    have hnum := (div_eq_zero_iff.mp hzero).resolve_right h2b
    linarith
  have ha03_eq : a03 = (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11) := by
    rw [hb01_eq, ha10_eq] at hd1_eq
    have h2b : 2 + 2 * b11 ≠ 0 := by
      rw [show 2 + 2 * b11 = 2 * (1 + b11) by ring]
      exact mul_ne_zero two_ne_zero hb11
    field_simp [ha01, h2b] at hd1_eq
    field_simp [hb11]
    linarith
  refine ⟨hb01_eq, ha10_eq, ha03_eq, ?_⟩
  have hC1 : S31C1 a01 a13 b11 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r -
        ((2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)) * r ^ 2) /
        (1 + a01 * r))
      (fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)) :=
    funext (S31C1_def a01 a13 b11)
  rw [show S31Interp a01 a03 b01 a10 a13 b11 = radialKernel p₀ p₁ from hφ_def, hC1]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · dsimp [p₀]
    rw [hb01_eq, ha03_eq]
  · dsimp [p₁]
    rw [ha10_eq]
    by_cases hden : 1 + b11 * r = 0
    · simp [hden]
    · field_simp
      ring

/-- At `a01 = 0` and `b11 = 0`, `S31C1 0 a13 0` degenerates to `S3 (-3 - a13)`. -/
theorem S31C1_zero_eq_S3 (a13 : ℝ) : S31C1 0 a13 0 = S3 (-3 - a13) := by
  have hC1 : S31C1 0 a13 0 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + 0) * r - ((2 + a13 + 0 + a13 * 0 + 2 * 0 + 0 * 0) /
        (1 + 0)) * r ^ 2) / (1 + 0 * r))
      (fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + 0 * r)) :=
    funext (S31C1_def 0 a13 0)
  have hS3 : S3 (-3 - a13) = radialKernel
      (fun r ↦ (1 - r) * (1 + r + (1 + (-3 - a13)) * r ^ 2))
      (fun r ↦ (3 + (-3 - a13)) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-3 - a13))
  rw [hC1, hS3]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_) <;> ring

private lemma s31C1_contDiff_one_and_deriv_one {a01 a13 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    ContDiff ℝ 1 (S31C1 a01 a13 b11) ∧ deriv (S31C1 a01 a13 b11) 1 = a13 / (1 + b11) := by
  have hb11 : 1 + b11 ≠ 0 := by simpa using hd₁ 1 ⟨le_rfl, by norm_num⟩
  let a03 : ℝ := (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)
  let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)
  let d₀ : ℝ → ℝ := fun r ↦
    ((a01 - 2 * (1 + a01 + a03) * r + 3 * a03 * r ^ 2) * (1 + a01 * r) -
      (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) * a01) / (1 + a01 * r) ^ 2
  let d₁ : ℝ → ℝ := fun r ↦
    (a13 * (8 - 10 * r + 3 * r ^ 2) * (1 + b11 * r) -
      a13 * (-1 + r) * (2 - r) ^ 2 * b11) / (1 + b11 * r) ^ 2
  have hp₀ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ r) r := by
    intro r hr
    have hnum : HasDerivAt (fun x ↦ (1 - x) * (1 + (1 + a01) * x - a03 * x ^ 2))
        (a01 - 2 * (1 + a01 + a03) * r + 3 * a03 * r ^ 2) r := by
      have h1 := ((hasDerivAt_id' r).const_mul a01).const_add (1 : ℝ)
      have h2 := ((hasDerivAt_pow 2 r).const_mul (1 + a01 + a03)).fun_sub
        ((hasDerivAt_pow 3 r).const_mul a03)
      refine ((h1.fun_sub h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_ <;> ring
    have hden : HasDerivAt (fun x ↦ 1 + a01 * x) a01 r := by
      simpa using ((hasDerivAt_id' r).const_mul a01).const_add 1
    exact hnum.div hden (hd₀ r hr)
  have hp₁ : ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ r) r := by
    intro r hr
    have hnum : HasDerivAt (fun x ↦ a13 * (-1 + x) * (2 - x) ^ 2)
        (a13 * (8 - 10 * r + 3 * r ^ 2)) r := by
      have h1 := ((hasDerivAt_id' r).const_mul (8 * a13)).const_add (-4 * a13)
      have h2 := ((hasDerivAt_pow 2 r).const_mul (-5 * a13)).fun_add
        ((hasDerivAt_pow 3 r).const_mul a13)
      refine ((h1.fun_add h2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_ <;> ring
    have hden : HasDerivAt (fun x ↦ 1 + b11 * x) b11 r := by
      simpa using ((hasDerivAt_id' r).const_mul b11).const_add 1
    exact hnum.div hden (hd₁ r hr)
  have hd0c : ContinuousOn d₀ (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₀ r hr)
  have hd1c : ContinuousOn d₁ (Icc 1 2) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₁ r hr)
  have ha01 : 1 + a01 ≠ 0 := by simpa using hd₀ 1 ⟨zero_le_one, le_rfl⟩
  have h01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁]; ring
  have h12 : p₁ 2 = 0 := by dsimp [p₁]; ring
  have hd0 : d₀ 0 = 0 := by dsimp [d₀]; ring
  have hd1 : d₀ 1 = d₁ 1 := by
    dsimp [d₀, d₁, a03]
    field_simp [ha01, hb11]
    ring
  have hd2 : d₁ 2 = 0 := by dsimp [d₁]; ring
  rw [show S31C1 a01 a13 b11 = radialKernel p₀ p₁ from funext (S31C1_def a01 a13 b11)]
  refine ⟨contDiff_one_radialKernel hp₀ hp₁ hd0c hd1c h01 h12 hd0 hd1 hd2, ?_⟩
  rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  dsimp [d₁]
  simp only [one_pow, mul_one]
  field_simp [hb11]
  ring

/-- Global $C^1(\mathbb{R})$ sufficiency for `S31C1 a01 a13 b11` whenever the denominators never
vanish on $[0, 1]$ and $[1, 2]$. -/
theorem contDiff_one_S31C1 {a01 a13 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    ContDiff ℝ 1 (S31C1 a01 a13 b11) :=
  (s31C1_contDiff_one_and_deriv_one hd₀ hd₁).1

/-- First derivative of `S31C1 a01 a13 b11` at $t = 1$ equals `a13 / (1 + b11)`. -/
theorem deriv_S31C1_one {a01 a13 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    deriv (S31C1 a01 a13 b11) 1 = a13 / (1 + b11) :=
  (s31C1_contDiff_one_and_deriv_one hd₀ hd₁).2

/-! ### 3. Partition of Unity System and Branch Classification (`S31PUSystem`) -/

/-- The four polynomial equations governing the partition of unity condition for `S31C1`. -/
def S31PUSystem (a01 a03 a13 b11 : ℝ) : Prop :=
  (2 * b11 + 1) * (a03 * b11 - a13 * a01 - a01 * b11 + a03 - a01 - a13 - 2 * b11 - 2) = 0 ∧
  (a13 * a01 ^ 2 + 2 * a13 * a01 ^ 2 * b11 - 4 * a03 * a01 * b11 ^ 2 - a13 * a01 -
    6 * a03 * a01 * b11 - 4 * a13 * a01 * b11 + a03 * b11 ^ 2 + 3 * a03 * b11 -
    a01 * b11 ^ 2 - 3 * a01 * b11 - 2 * a03 * a01 + a03 - a01 - 4 * a13 * b11 -
    a13 - 2 * b11 ^ 2 - 6 * b11 - 2 = 0) ∧
  (a13 * a01 ^ 2 + 8 * a13 * a01 ^ 2 * b11 + 2 * a03 * a01 * b11 ^ 2 -
    6 * a03 * a01 * b11 - 2 * a13 * a01 * b11 - a03 * b11 ^ 2 + a01 * b11 ^ 2 -
    2 * a03 * a01 - 2 * a13 * b11 + 2 * b11 ^ 2 = 0) ∧
  a01 * b11 * (a03 * b11 + a13 * a01) = 0

/-- Unfolding characterization of `S31PUSystem`. -/
theorem S31PUSystem_def (a01 a03 a13 b11 : ℝ) :
    S31PUSystem a01 a03 a13 b11 ↔
      (2 * b11 + 1) * (a03 * b11 - a13 * a01 - a01 * b11 + a03 - a01 - a13 - 2 * b11 - 2) = 0 ∧
      (a13 * a01 ^ 2 + 2 * a13 * a01 ^ 2 * b11 - 4 * a03 * a01 * b11 ^ 2 - a13 * a01 -
        6 * a03 * a01 * b11 - 4 * a13 * a01 * b11 + a03 * b11 ^ 2 + 3 * a03 * b11 -
        a01 * b11 ^ 2 - 3 * a01 * b11 - 2 * a03 * a01 + a03 - a01 - 4 * a13 * b11 -
        a13 - 2 * b11 ^ 2 - 6 * b11 - 2 = 0) ∧
      (a13 * a01 ^ 2 + 8 * a13 * a01 ^ 2 * b11 + 2 * a03 * a01 * b11 ^ 2 -
        6 * a03 * a01 * b11 - 2 * a13 * a01 * b11 - a03 * b11 ^ 2 + a01 * b11 ^ 2 -
        2 * a03 * a01 - 2 * a13 * b11 + 2 * b11 ^ 2 = 0) ∧
      a01 * b11 * (a03 * b11 + a13 * a01) = 0 := by
  exact Iff.rfl

private lemma sum_four_div_mul_sub_one {n1 d1 n2 d2 n3 d3 n4 d4 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0) :
    (n3 / d3 + n1 / d1 + n2 / d2 + n4 / d4 - 1) * (d1 * d2 * d3 * d4) =
      n1 * (d2 * d3 * d4) + n2 * (d1 * d3 * d4) + n3 * (d1 * d2 * d4) +
        n4 * (d1 * d2 * d3) - d1 * d2 * d3 * d4 := by
  have h1 : (n1 / d1) * (d1 * d2 * d3 * d4) = n1 * (d2 * d3 * d4) := by
    calc (n1 / d1) * (d1 * d2 * d3 * d4) = ((n1 / d1) * d1) * (d2 * d3 * d4) := by ring
      _ = n1 * (d2 * d3 * d4) := by rw [div_mul_cancel₀ _ hd1]
  have h2 : (n2 / d2) * (d1 * d2 * d3 * d4) = n2 * (d1 * d3 * d4) := by
    calc (n2 / d2) * (d1 * d2 * d3 * d4) = ((n2 / d2) * d2) * (d1 * d3 * d4) := by ring
      _ = n2 * (d1 * d3 * d4) := by rw [div_mul_cancel₀ _ hd2]
  have h3 : (n3 / d3) * (d1 * d2 * d3 * d4) = n3 * (d1 * d2 * d4) := by
    calc (n3 / d3) * (d1 * d2 * d3 * d4) = ((n3 / d3) * d3) * (d1 * d2 * d4) := by ring
      _ = n3 * (d1 * d2 * d4) := by rw [div_mul_cancel₀ _ hd3]
  have h4 : (n4 / d4) * (d1 * d2 * d3 * d4) = n4 * (d1 * d2 * d3) := by
    calc (n4 / d4) * (d1 * d2 * d3 * d4) = ((n4 / d4) * d4) * (d1 * d2 * d3) := by ring
      _ = n4 * (d1 * d2 * d3) := by rw [div_mul_cancel₀ _ hd4]
  have hdist : (n3 / d3 + n1 / d1 + n2 / d2 + n4 / d4 - 1) * (d1 * d2 * d3 * d4) =
      (n3 / d3) * (d1 * d2 * d3 * d4) + (n1 / d1) * (d1 * d2 * d3 * d4) +
      (n2 / d2) * (d1 * d2 * d3 * d4) + (n4 / d4) * (d1 * d2 * d3 * d4) - d1 * d2 * d3 * d4 := by
    ring
  rw [hdist, h1, h2, h3, h4]
  ring

private lemma s31C1_pu_num_eq (a01 a03 a13 b11 t : ℝ)
    (hd1 : 1 + a01 * t ≠ 0) (hd2 : 1 + a01 * (1 - t) ≠ 0)
    (hd3 : 1 + b11 * (t + 1) ≠ 0) (hd4 : 1 + b11 * (2 - t) ≠ 0) :
    (a13 * (-1 + (t + 1)) * (2 - (t + 1)) ^ 2 / (1 + b11 * (t + 1)) +
      (1 - t) * (1 + (1 + a01) * t - a03 * t ^ 2) / (1 + a01 * t) +
      (1 - (1 - t)) * (1 + (1 + a01) * (1 - t) - a03 * (1 - t) ^ 2) / (1 + a01 * (1 - t)) +
      a13 * (-1 + (2 - t)) * (2 - (2 - t)) ^ 2 / (1 + b11 * (2 - t)) - 1) *
      ((1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t))) =
    ((2 * b11 + 1) * (a01 * a13 + a01 * b11 + a01 - a03 * b11 - a03 + a13 + 2 * b11 + 2)) *
      (t * (1 - t)) +
    (2 * a01 ^ 2 * a13 * b11 + a01 ^ 2 * a13 - 4 * a01 * a03 * b11 ^ 2 -
      6 * a01 * a03 * b11 - 2 * a01 * a03 - 2 * a01 * a13 * b11 + a01 * b11 ^ 2 -
      a03 * b11 ^ 2 - 2 * a13 * b11 + 2 * b11 ^ 2) * (t * (1 - t)) ^ 2 +
    (-2 * a01 * b11 * (a01 * a13 + a03 * b11)) * (t * (1 - t)) ^ 3 := by
  rw [sum_four_div_mul_sub_one hd1 hd2 hd3 hd4]
  ring

/-- Characterization of `HasPartitionOfUnity (S31C1 a01 a13 b11)` via `S31PUSystem` under
denominator nonvanishing on `[0, 1]` and `[1, 2]`. -/
theorem S31C1_partition_iff_system {a01 a13 b11 : ℝ}
    (ha01 : 1 + a01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11' : 1 + 2 * b11 ≠ 0)
    (hd₀ : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Ico (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    HasPartitionOfUnity (S31C1 a01 a13 b11) ↔
      S31PUSystem a01
        ((2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)) a13 b11 := by
  set a03 := (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)
  let p₀ : ℝ → ℝ := fun r ↦ (1 - r) * (1 + (1 + a01) * r - a03 * r ^ 2) / (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ a13 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)
  have hC1 : S31C1 a01 a13 b11 = radialKernel p₀ p₁ := funext (S31C1_def a01 a13 b11)
  have hp0_1 : p₀ 1 = 0 := by dsimp [p₀]; simp
  have hp1_1 : p₁ 1 = 0 := by dsimp [p₁]; simp
  have hp1_2 : p₁ 2 = 0 := by dsimp [p₁]; simp
  have h01 : p₀ 1 = p₁ 1 := hp0_1.trans hp1_1.symm
  have hd0_Icc : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0 := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hlt
    · simpa using ha01
    · exact hd₀ r ⟨hr.1, hlt⟩
  have hd1_Icc : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0 := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | h1lt
    · simpa using hb11
    · rcases hr.2.eq_or_lt with rfl | hlt2
      · simpa [mul_comm] using hb11'
      · exact hd₁ r ⟨h1lt.le, hlt2⟩
  let A := (2 * b11 + 1) * (a01 * a13 + a01 * b11 + a01 - a03 * b11 - a03 + a13 + 2 * b11 + 2)
  let B := 2 * a01 ^ 2 * a13 * b11 + a01 ^ 2 * a13 - 4 * a01 * a03 * b11 ^ 2 -
    6 * a01 * a03 * b11 - 2 * a01 * a03 - 2 * a01 * a13 * b11 + a01 * b11 ^ 2 -
    a03 * b11 ^ 2 - 2 * a13 * b11 + 2 * b11 ^ 2
  let C := -2 * a01 * b11 * (a01 * a13 + a03 * b11)
  constructor
  · intro hpu
    have hpu' : HasPartitionOfUnity (radialKernel p₀ p₁) := hC1 ▸ hpu
    rw [hasPartitionOfUnity_def] at hpu'
    have hstencil : ∀ t ∈ Ioo (0 : ℝ) 1,
        A * (t * (1 - t)) + B * (t * (1 - t)) ^ 2 + C * (t * (1 - t)) ^ 3 = 0 := by
      intro t ht
      have hs := hasSum_int_sub_of_support_two
        (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) t
      have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
      rw [hfl, Int.cast_zero, sub_zero] at hs
      have hsum1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 2, radialKernel p₀ p₁ (t - (m : ℝ)) = 1 :=
        ((hpu' t).unique hs).symm
      have hmom := radialKernel_moment_eq h01 hp1_2 0 ht.1.le ht.2.le
      simp only [pow_zero, one_mul] at hmom
      have h1 : p₁ (t + 1) + p₀ t + p₀ (1 - t) + p₁ (2 - t) - 1 = 0 := by linarith
      have hd1 := hd0_Icc t ⟨ht.1.le, ht.2.le⟩
      have hd2 := hd0_Icc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd3 := hd1_Icc (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd4 := hd1_Icc (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hnum := s31C1_pu_num_eq a01 a03 a13 b11 t hd1 hd2 hd3 hd4
      dsimp only [p₀, p₁] at h1
      rw [h1, zero_mul] at hnum
      exact hnum.symm
    have hhalf := hstencil (1 / 2) (by constructor <;> norm_num)
    have hthird := hstencil (1 / 3) (by constructor <;> norm_num)
    have hquarter := hstencil (1 / 4) (by constructor <;> norm_num)
    have hA : A = 0 := by linarith
    have hB : B = 0 := by linarith
    have hC : C = 0 := by linarith
    rw [S31PUSystem_def]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hsys
    rw [S31PUSystem_def] at hsys
    have hA : A = 0 := by dsimp [A]; linarith [hsys.1]
    have hB : B = 0 := by dsimp [B]; linarith [hsys.1, hsys.2.1]
    have hC : C = 0 := by dsimp [C]; linarith [hsys.2.2.2]
    rw [hC1]
    refine hasPartitionOfUnity_radialKernel h01 hp1_2 fun t ht ↦ ?_
    have hd1 := hd0_Icc t ht
    have hd2 := hd0_Icc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd3 := hd1_Icc (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd4 := hd1_Icc (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnum := s31C1_pu_num_eq a01 a03 a13 b11 t hd1 hd2 hd3 hd4
    change _ * ((1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) *
      (1 + b11 * (2 - t))) = A * (t * (1 - t)) + B * (t * (1 - t)) ^ 2 + C * (t * (1 - t)) ^ 3
      at hnum
    rw [hA, hB, hC] at hnum
    have hprod_eq : (p₁ (t + 1) + p₀ t + p₀ (1 - t) + p₁ (2 - t) - 1) *
        ((1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) *
          (1 + b11 * (2 - t))) = 0 := by
      simpa only [p₀, p₁, zero_mul, add_zero] using hnum
    have hden_ne : (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) *
        (1 + b11 * (2 - t)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4
    have hsub := (mul_eq_zero.mp hprod_eq).resolve_right hden_ne
    linarith

/-- Branch classification for `S31PUSystem` under `1 + b11 ≠ 0`, the $C^1$ relation for `a03`,
and denominator nonvanishing on `[0, 1)` and `[1, 2)`: every solution lies in branch `(i)`,
`(iii)`, `(v)`, or `(vi)`. -/
theorem S31PUSystem_branches {a01 a03 a13 b11 : ℝ} (hb11 : 1 + b11 ≠ 0)
    (ha03 : a03 * (1 + b11) = 2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11)
    (hd₀ : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Ico (1 : ℝ) 2, 1 + b11 * r ≠ 0)
    (hsys : S31PUSystem a01 a03 a13 b11) :
    (a03 = 2 ∧ a13 = 0 ∧ a01 = 0) ∨
      (a03 = -a01 ∧ a13 = -2 ∧ b11 = 0) ∨
      (a03 = 2 + a13 ∧ a01 = 0 ∧ b11 = 0) ∨
      (a03 = 1 ∧ a13 = -1 - b11 ∧ a01 = b11 / (1 + b11)) := by
  rw [S31PUSystem_def] at hsys
  have ha01_ne : a01 + 2 ≠ 0 := by
    have h := hd₀ (1 / 2) ⟨by norm_num, by norm_num⟩
    intro h2
    apply h
    linarith
  have hb11_ne : 3 * b11 + 2 ≠ 0 := by
    have h := hd₁ (3 / 2) ⟨by norm_num, by norm_num⟩
    intro h2
    apply h
    linarith
  let Bnum := -2 * a01 ^ 2 * a13 * b11 ^ 2 - 3 * a01 ^ 2 * a13 * b11 - a01 ^ 2 * a13 -
    4 * a01 ^ 2 * b11 ^ 3 - 10 * a01 ^ 2 * b11 ^ 2 - 8 * a01 ^ 2 * b11 - 2 * a01 ^ 2 -
    7 * a01 * a13 * b11 ^ 2 - 8 * a01 * a13 * b11 - 2 * a01 * a13 - 8 * a01 * b11 ^ 3 -
    20 * a01 * b11 ^ 2 - 16 * a01 * b11 - 4 * a01 - 3 * a13 * b11 ^ 2 - 2 * a13 * b11
  have hBnum : Bnum = 0 := by
    dsimp [Bnum]
    linear_combination (1 + b11) * hsys.2.1 +
      (4 * a01 * b11 ^ 2 + 6 * a01 * b11 + 2 * a01 - b11 ^ 2 - 3 * b11 - 1) * ha03
  let FC := 2 * a01 * a13 * b11 + a01 * a13 + a01 * b11 ^ 2 + a01 * b11 + a13 * b11 +
    2 * b11 ^ 2 + 2 * b11
  have hCnum : a01 * b11 * FC = 0 := by
    dsimp [FC]
    linear_combination (1 + b11) * hsys.2.2.2 - a01 * b11 ^ 2 * ha03
  rcases mul_eq_zero.mp hCnum with h0b | hFC
  · rcases mul_eq_zero.mp h0b with rfl | rfl
    · have hfac : -a13 * b11 * (3 * b11 + 2) = 0 := by
        dsimp [Bnum] at hBnum
        linarith
      rcases mul_eq_zero.mp hfac with h13b | h3b
      · rcases mul_eq_zero.mp h13b with h13 | rfl
        · have rfl13 : a13 = 0 := by linarith
          subst rfl13
          have ha03' : a03 = 2 := by
            have heq : (a03 - 2) * (1 + b11) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hb11)
          exact Or.inl ⟨ha03', rfl, rfl⟩
        · have ha03' : a03 = 2 + a13 := by linarith
          exact Or.inr (Or.inr (Or.inl ⟨ha03', rfl, rfl⟩))
      · exact False.elim (hb11_ne h3b)
    · have hfac : -a01 * (a01 + 2) * (a13 + 2) = 0 := by
        dsimp [Bnum] at hBnum
        linarith
      rcases mul_eq_zero.mp hfac with h02 | h13
      · rcases mul_eq_zero.mp h02 with h0' | h2'
        · have ha01' : a01 = 0 := by linarith
          subst ha01'
          have ha03' : a03 = 2 + a13 := by linarith
          exact Or.inr (Or.inr (Or.inl ⟨ha03', rfl, rfl⟩))
        · exact False.elim (ha01_ne h2')
      · have ha13' : a13 = -2 := by linarith
        have ha03' : a03 = -a01 := by
          rw [ha13'] at ha03
          linarith
        exact Or.inr (Or.inl ⟨ha03', ha13', rfl⟩)
  · have helim : -(a01 + 2) * (b11 + 1) * (3 * b11 + 2) * (a01 * b11 + a01 - b11) = 0 := by
      dsimp [Bnum, FC] at hBnum hFC ⊢
      linear_combination hBnum + (a01 * b11 + a01 + 3 * b11 + 2) * hFC
    have hb11'1 : b11 + 1 ≠ 0 := by intro h; apply hb11; linarith
    have hfront : -(a01 + 2) * (b11 + 1) * (3 * b11 + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha01_ne) hb11'1) hb11_ne
    have ha01_rel : a01 * b11 + a01 - b11 = 0 := (mul_eq_zero.mp helim).resolve_left hfront
    have ha01_val : a01 = b11 / (1 + b11) := by
      rw [eq_div_iff hb11]
      linarith
    have hFC' : b11 * (3 * b11 + 2) * (a13 + b11 + 1) = 0 := by
      dsimp [FC] at hFC
      linear_combination (1 + b11) * hFC - (2 * a13 * b11 + a13 + b11 ^ 2 + b11) * ha01_rel
    by_cases hb0 : b11 = 0
    · subst hb0
      have ha01_0 : a01 = 0 := by linarith
      subst ha01_0
      have ha03' : a03 = 2 + a13 := by linarith
      exact Or.inr (Or.inr (Or.inl ⟨ha03', rfl, rfl⟩))
    · have ha13_val : a13 = -1 - b11 := by
        have h := (mul_eq_zero.mp hFC').resolve_left (mul_ne_zero hb0 hb11_ne)
        linarith
      have ha03_val : a03 = 1 := by
        have hmul : (a03 - 1) * (1 + b11) = 0 := by
          rw [ha13_val] at ha03
          linear_combination ha03
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hb11)
      exact Or.inr (Or.inr (Or.inr ⟨ha03_val, ha13_val, ha01_val⟩))

/-- Parameter-space inclusion: branch `(ii)` lies in branch `(v)`. -/
theorem S31PUSystem_branch_ii_mem_v {a01 a03 a13 b11 : ℝ}
    (h : a03 = 2 ∧ a13 = 0 ∧ a01 = 0 ∧ b11 = 0) :
    a03 = 2 + a13 ∧ a01 = 0 ∧ b11 = 0 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, h3, h4⟩

/-- Parameter-space inclusion: branch `(iv)` lies in branch `(v)`. -/
theorem S31PUSystem_branch_iv_mem_v {a01 a03 a13 b11 : ℝ}
    (h : a03 = 1 ∧ a13 = -1 ∧ a01 = 0 ∧ b11 = 0) :
    a03 = 2 + a13 ∧ a01 = 0 ∧ b11 = 0 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, h3, h4⟩

/-- Kernel degeneration for branch `(i)`: `S31C1 0 0 b11 = S3 (-3)` when `1 + b11 ≠ 0`. -/
theorem S31C1_branch_i {b11 : ℝ} (hb11 : 1 + b11 ≠ 0) : S31C1 0 0 b11 = S3 (-3) := by
  have hC1 : S31C1 0 0 b11 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + 0) * r - ((2 + 0 + 0 + 0 * 0 + 2 * b11 + 0 * b11) /
        (1 + b11)) * r ^ 2) / (1 + 0 * r))
      (fun r ↦ 0 * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)) :=
    funext (S31C1_def 0 0 b11)
  have hS3 : S3 (-3) = radialKernel
      (fun r ↦ (1 - r) * (1 + r + (1 + (-3 : ℝ)) * r ^ 2))
      (fun r ↦ (3 + (-3 : ℝ)) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-3))
  rw [hC1, hS3]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · have h2 : (2 + 0 + 0 + 0 * 0 + 2 * b11 + 0 * b11) / (1 + b11) = 2 := by
      field_simp [hb11]
      ring
    rw [h2]
    ring
  · simp

/-- Kernel degeneration for branch `(iii)`: when `1 + a01 * r ≠ 0` on `[0, 1)`, the factor
`1 + a01 * r` cancels and `S31C1 a01 (-2) 0 = S3 (-1)`. -/
theorem S31C1_branch_iii {a01 : ℝ} (hd₀ : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0) :
    S31C1 a01 (-2) 0 = S3 (-1) := by
  have hC1 : S31C1 a01 (-2) 0 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r -
        ((2 + -2 + a01 + -2 * a01 + 2 * 0 + a01 * 0) / (1 + 0)) * r ^ 2) / (1 + a01 * r))
      (fun r ↦ -2 * (-1 + r) * (2 - r) ^ 2 / (1 + 0 * r)) :=
    funext (S31C1_def a01 (-2) 0)
  have hS3 : S3 (-1) = radialKernel
      (fun r ↦ (1 - r) * (1 + r + (1 + (-1 : ℝ)) * r ^ 2))
      (fun r ↦ (3 + (-1 : ℝ)) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-1))
  rw [hC1, hS3]
  refine radialKernel_congr (fun r hr ↦ ?_) (fun r _ ↦ ?_)
  · have hden : 1 + a01 * r ≠ 0 := hd₀ r hr
    have ha03 : (2 + -2 + a01 + -2 * a01 + 2 * 0 + a01 * 0) / (1 + 0 : ℝ) = -a01 := by ring
    rw [ha03]
    calc (1 - r) * (1 + (1 + a01) * r - -a01 * r ^ 2) / (1 + a01 * r)
        = (1 - r ^ 2) * (1 + a01 * r) / (1 + a01 * r) := by congr 1; ring
      _ = 1 - r ^ 2 := mul_div_cancel_right₀ _ hden
      _ = (1 - r) * (1 + r + (1 + (-1 : ℝ)) * r ^ 2) := by ring
  · ring

/-! ### 4. The Rational Cubic/Linear Kernel `S31` -/

/-- The 1-parameter $C^1$ rational cubic/linear interpolation kernel $S_{3/1}(a_{01}, t)$
supported on $[-2, 2]$. -/
noncomputable def S31 (a01 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) t

/-- Definitional unfolding of `S31`. -/
theorem S31_def (a01 t : ℝ) :
    S31 a01 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) t :=
  by rfl

/-- Evenness of `S31`. -/
@[simp]
theorem S31_neg (a01 t : ℝ) : S31 a01 (-t) = S31 a01 t := by
  simp [S31_def]

/-- Value of `S31` at `0`. -/
@[simp]
theorem S31_zero (a01 : ℝ) : S31 a01 0 = 1 := by
  simp [S31_def]

/-- Value of `S31` at `1`. -/
@[simp]
theorem S31_one (a01 : ℝ) : S31 a01 1 = 0 := by
  simp [S31_def]

/-- Value of `S31` at `2`. -/
@[simp]
theorem S31_two (a01 : ℝ) : S31 a01 2 = 0 := by
  simp [S31_def]

/-- Kernel identification for branch `(vi)`: when `1 + b11 ≠ 0`, `S31C1` specializes to
`S31 (b11 / (1 + b11))`. -/
theorem S31C1_branch_vi {b11 : ℝ} (hb11 : 1 + b11 ≠ 0) :
    S31C1 (b11 / (1 + b11)) (-1 - b11) b11 = S31 (b11 / (1 + b11)) := by
  let a01 := b11 / (1 + b11)
  have hC1 : S31C1 a01 (-1 - b11) b11 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r -
        ((2 + (-1 - b11) + a01 + (-1 - b11) * a01 + 2 * b11 + a01 * b11) / (1 + b11)) * r ^ 2) /
        (1 + a01 * r))
      (fun r ↦ (-1 - b11) * (-1 + r) * (2 - r) ^ 2 / (1 + b11 * r)) :=
    funext (S31C1_def a01 (-1 - b11) b11)
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  rw [hC1, hS31]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_)
  · have ha03 : (2 + (-1 - b11) + a01 + (-1 - b11) * a01 + 2 * b11 + a01 * b11) /
        (1 + b11) = 1 := by
      field_simp
      ring
    rw [ha03, one_mul]
  · have hden : 1 - a01 + a01 * r = (1 + b11 * r) / (1 + b11) := by
      dsimp [a01]
      field_simp
      ring
    rw [hden]
    by_cases h0 : 1 + b11 * r = 0
    · simp [h0]
    · field_simp
      ring

/-- Kernel-level summary of the partition of unity classification for `S31C1`: any parameter tuple
satisfying `HasPartitionOfUnity (S31C1 a01 a13 b11)` yields either a cubic kernel `S3 (-3 - a13)`
(branches `(i)`, `(ii)`, `(iii)`, `(iv)`, `(v)`) or `S31 a01` (branch `(vi)`). -/
theorem S31C1_eq_S3_or_S31_of_partition {a01 a13 b11 : ℝ}
    (ha01 : 1 + a01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11' : 1 + 2 * b11 ≠ 0)
    (hd₀ : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Ico (1 : ℝ) 2, 1 + b11 * r ≠ 0)
    (hpu : HasPartitionOfUnity (S31C1 a01 a13 b11)) :
    S31C1 a01 a13 b11 = S3 (-3 - a13) ∨
      (a13 = -1 - b11 ∧ a01 = b11 / (1 + b11) ∧ S31C1 a01 a13 b11 = S31 a01) := by
  set a03 := (2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11) / (1 + b11)
  have hsys := (S31C1_partition_iff_system ha01 hb11 hb11' hd₀ hd₁).mp hpu
  have ha03 : a03 * (1 + b11) = 2 + a13 + a01 + a13 * a01 + 2 * b11 + a01 * b11 :=
    div_mul_cancel₀ _ hb11
  rcases S31PUSystem_branches hb11 ha03 hd₀ hd₁ hsys with
    ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · left
    simpa using S31C1_branch_i hb11
  · left
    rw [show (-3 : ℝ) - (-2) = -1 by norm_num]
    exact S31C1_branch_iii hd₀
  · left
    exact S31C1_zero_eq_S3 a13
  · right
    exact ⟨rfl, rfl, S31C1_branch_vi hb11⟩

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S31 a01`. -/
theorem hasSincInterp_S31 (a01 : ℝ) : HasSincInterp (S31 a01) :=
  hasSincInterp_radialKernel (by norm_num) (by norm_num)

/-- Positivity of the inner denominator `1 + a01 * r` on `[0, 1]` when `-1 < a01`. -/
theorem S31_inner_den_pos {a01 : ℝ} (ha : -1 < a01) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < 1 + a01 * r := by
  rcases hr.1.eq_or_lt with rfl | hpos
  · norm_num
  · have : 0 < (a01 + 1) * r := mul_pos (by linarith) hpos
    linarith [hr.2]

/-- Positivity of the outer denominator `1 - a01 + a01 * r` on `[1, 2]` when `-1 < a01`. -/
theorem S31_outer_den_pos {a01 : ℝ} (ha : -1 < a01) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    0 < 1 - a01 + a01 * r := by
  rcases hr.2.eq_or_lt with rfl | hlt
  · linarith
  · have : 0 ≤ (a01 + 1) * (r - 1) := mul_nonneg (by linarith) (by linarith [hr.1])
    linarith

private noncomputable def s31InnerDeriv (a01 r : ℝ) : ℝ :=
  r * (-a01 ^ 2 * r + 2 * a01 * r ^ 2 - 2 * a01 * r - 2 * a01 + 3 * r - 4) / (1 + a01 * r) ^ 2

private noncomputable def s31OuterDeriv (a01 r : ℝ) : ℝ :=
  -(r - 2) * (2 * a01 * r ^ 2 - 4 * a01 * r + 2 * a01 + 3 * r - 4) / (1 - a01 + a01 * r) ^ 2

private lemma hasDerivAt_s31_inner {a01 : ℝ} (ha : -1 < a01) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ (1 - x) * (1 + (1 + a01) * x - x ^ 2) / (1 + a01 * x))
      (s31InnerDeriv a01 r) r := by
  have hden_pos : 0 < 1 + a01 * r := S31_inner_den_pos ha hr
  have hnum : HasDerivAt (fun x ↦ (1 - x) * (1 + (1 + a01) * x - x ^ 2))
      (a01 - 2 * (2 + a01) * r + 3 * r ^ 2) r := by
    have h1 := ((hasDerivAt_id' r).const_mul a01).const_add (1 : ℝ)
    have h2 := ((hasDerivAt_pow 2 r).const_mul (2 + a01)).fun_sub (hasDerivAt_pow 3 r)
    have h12 := h1.fun_sub h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · ring
    · ring
  have hden : HasDerivAt (fun x ↦ 1 + a01 * x) a01 r := by
    simpa using ((hasDerivAt_id' r).const_mul a01).const_add 1
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  dsimp [s31InnerDeriv]
  field_simp [hden_pos.ne']
  ring

private lemma hasDerivAt_s31_outer {a01 : ℝ} (ha : -1 < a01) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    HasDerivAt (fun x ↦ (1 - x) * (2 - x) ^ 2 / (1 - a01 + a01 * x))
      (s31OuterDeriv a01 r) r := by
  have hden_pos : 0 < 1 - a01 + a01 * r := S31_outer_den_pos ha hr
  have hnum : HasDerivAt (fun x ↦ (1 - x) * (2 - x) ^ 2) (-8 + 10 * r - 3 * r ^ 2) r := by
    have h1 := ((hasDerivAt_id' r).const_mul (-8 : ℝ)).const_add 4
    have h2 := ((hasDerivAt_pow 2 r).const_mul (5 : ℝ)).fun_sub (hasDerivAt_pow 3 r)
    have h12 := h1.fun_add h2
    refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · ring
    · ring
  have hden : HasDerivAt (fun x ↦ 1 - a01 + a01 * x) a01 r := by
    simpa using ((hasDerivAt_id' r).const_mul a01).const_add (1 - a01)
  refine (hnum.div hden hden_pos.ne').congr_deriv ?_
  dsimp [s31OuterDeriv]
  field_simp [hden_pos.ne']
  ring

/-- Global $C^1(\mathbb{R})$ regularity of `S31 a01` for `-1 < a01`. -/
theorem contDiff_one_S31 {a01 : ℝ} (ha : -1 < a01) : ContDiff ℝ 1 (S31 a01) := by
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  rw [hS31]
  have hd₀_cont : ContinuousOn (s31InnerDeriv a01) (Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    exact pow_ne_zero 2 (S31_inner_den_pos ha hr).ne'
  have hd₁_cont : ContinuousOn (s31OuterDeriv a01) (Icc 1 2) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ ?_
    exact pow_ne_zero 2 (S31_outer_den_pos ha hr).ne'
  have hd0 : s31InnerDeriv a01 0 = 0 := by simp [s31InnerDeriv]
  have hd1 : s31InnerDeriv a01 1 = s31OuterDeriv a01 1 := by
    have h1 : 1 + a01 ≠ 0 := by linarith
    dsimp [s31InnerDeriv, s31OuterDeriv]
    field_simp [h1]
    ring
  have hd2 : s31OuterDeriv a01 2 = 0 := by simp [s31OuterDeriv]
  exact contDiff_one_radialKernel (fun _ hr ↦ hasDerivAt_s31_inner ha hr)
    (fun _ hr ↦ hasDerivAt_s31_outer ha hr) hd₀_cont hd₁_cont (by norm_num) (by norm_num)
    hd0 hd1 hd2

/-- The derivative of `S31 a01` at `t = 1` equals `-1` for every `-1 < a01`. -/
theorem deriv_S31_one {a01 : ℝ} (ha : -1 < a01) : deriv (S31 a01) 1 = -1 := by
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  rw [hS31]
  have hd0 : s31InnerDeriv a01 0 = 0 := by simp [s31InnerDeriv]
  have hd1 : s31InnerDeriv a01 1 = s31OuterDeriv a01 1 := by
    have h1 : 1 + a01 ≠ 0 := by linarith
    dsimp [s31InnerDeriv, s31OuterDeriv]
    field_simp [h1]
    ring
  have hd2 : s31OuterDeriv a01 2 = 0 := by simp [s31OuterDeriv]
  rw [deriv_radialKernel (fun _ hr ↦ hasDerivAt_s31_inner ha hr)
    (fun _ hr ↦ hasDerivAt_s31_outer ha hr) (by norm_num) (by norm_num) hd0 hd1 hd2 1,
    radialDeriv_one]
  dsimp [s31OuterDeriv]
  ring

/-- The derivative of `S31 a01` at `t = 1` matches `deriv normSinc 1` for every `-1 < a01`. -/
theorem deriv_S31_one_eq_normSinc {a01 : ℝ} (ha : -1 < a01) :
    deriv (S31 a01) 1 = deriv normSinc 1 := by
  rw [deriv_S31_one ha, deriv_normSinc_one]

/-- Failure of $C^2(\mathbb{R})$ regularity for `S31 a01` when `-1 < a01`, due to the second
derivative jump at `t = 2` (`-2 / (1 + a01)` from the left versus `0` from the right). -/
theorem not_contDiff_two_S31 {a01 : ℝ} (ha : -1 < a01) : ¬ ContDiff ℝ 2 (S31 a01) := by
  have h1 : 1 + a01 ≠ 0 := by linarith
  have hcont1 : ContinuousAt (deriv (S31 a01)) 2 :=
    ((contDiff_one_S31 ha).continuous_deriv le_rfl).continuousAt
  have hd0 : s31InnerDeriv a01 0 = 0 := by simp [s31InnerDeriv]
  have hd1 : s31InnerDeriv a01 1 = s31OuterDeriv a01 1 := by
    dsimp [s31InnerDeriv, s31OuterDeriv]
    field_simp [h1]
    ring
  have hd2 : s31OuterDeriv a01 2 = 0 := by simp [s31OuterDeriv]
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  have hderiv_outer_2 : HasDerivAt (s31OuterDeriv a01) (-2 / (1 + a01)) 2 := by
    have hf1 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) 2 := by
      simpa using (hasDerivAt_id' (2 : ℝ)).const_sub 2
    have hf2 : HasDerivAt (fun x : ℝ ↦ 2 * a01 * x ^ 2 - 4 * a01 * x + 2 * a01 + 3 * x - 4)
        (4 * a01 + 3) 2 := by
      have hsq := (hasDerivAt_pow 2 (2 : ℝ)).const_mul (2 * a01)
      have hlin := ((hasDerivAt_id' (2 : ℝ)).const_mul (-4 * a01 + 3)).const_add (2 * a01 - 4)
      have hsum := hsq.fun_add hlin
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · ring
      · ring
    have hnum := hf1.fun_mul hf2
    have hden : HasDerivAt (fun x : ℝ ↦ (1 - a01 + a01 * x) ^ 2)
        (2 * (1 - a01 + a01 * 2) * a01) 2 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - a01 + a01 * x) a01 2 := by
        simpa using ((hasDerivAt_id' (2 : ℝ)).const_mul a01).const_add (1 - a01)
      simpa [mul_comm, mul_assoc] using hlin.fun_pow 2
    have hden_ne : (1 - a01 + a01 * (2 : ℝ)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (S31_outer_den_pos ha ⟨by norm_num, le_rfl⟩).ne'
    have hq := hnum.fun_div hden hden_ne
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · dsimp [s31OuterDeriv]
      congr 1
      ring
    · have h21 : 1 - a01 + a01 * (2 : ℝ) = 1 + a01 := by ring
      rw [h21]
      field_simp [h1]
      ring
  have hL : HasDerivWithinAt (deriv (S31 a01)) (-2 / (1 + a01)) (Iic 2) 2 := by
    refine hasDerivWithinAt_deriv_Iic (by norm_num : (1 : ℝ) < 2) hcont1
      (fun x hx ↦ ?_) (fun x hx ↦ hasDerivAt_s31_outer ha ⟨hx.1.le, hx.2.le⟩)
      hderiv_outer_2.hasDerivWithinAt
    rw [S31_def, radialKernel_eq_outer_of_Icc (by norm_num) hx.1.le hx.2.le]
  have hR : HasDerivWithinAt (deriv (S31 a01)) 0 (Ici 2) 2 := by
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
    · rw [hS31, deriv_radialKernel (fun _ hr ↦ hasDerivAt_s31_inner ha hr)
        (fun _ hr ↦ hasDerivAt_s31_outer ha hr) (by norm_num) (by norm_num) hd0 hd1 hd2 x,
        radialDeriv_eq_zero_of_two_le _ _ (le_trans (mem_Ici.mp hx) (le_abs_self x))]
    · rw [hS31, deriv_radialKernel (fun _ hr ↦ hasDerivAt_s31_inner ha hr)
        (fun _ hr ↦ hasDerivAt_s31_outer ha hr) (by norm_num) (by norm_num) hd0 hd1 hd2 2,
        radialDeriv_two]
  exact not_contDiff_two_of_secondDeriv_jump hL hR (div_ne_zero (by norm_num) h1)

private lemma s31_neg_one_inner {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) * (1 + (1 + (-1 : ℝ)) * r - r ^ 2) / (1 + (-1 : ℝ) * r) = 1 - r ^ 2 := by
  rcases hr.2.eq_or_lt with rfl | hlt
  · norm_num
  · have hden : 1 - r ≠ 0 := by linarith
    have heq : 1 + (-1 : ℝ) * r = 1 - r := by ring
    rw [heq]
    calc (1 - r) * (1 + (1 + (-1 : ℝ)) * r - r ^ 2) / (1 - r)
        = ((1 - r ^ 2) * (1 - r)) / (1 - r) := by congr 1; ring
      _ = 1 - r ^ 2 := mul_div_cancel_right₀ _ hden

private lemma s31_neg_one_outer {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    (1 - r) * (2 - r) ^ 2 / (1 - (-1 : ℝ) + (-1 : ℝ) * r) = (1 - r) * (2 - r) := by
  rcases hr.2.eq_or_lt with rfl | hlt
  · norm_num
  · have hden : 2 - r ≠ 0 := by linarith
    have heq : 1 - (-1 : ℝ) + (-1 : ℝ) * r = 2 - r := by ring
    rw [heq]
    calc (1 - r) * (2 - r) ^ 2 / (2 - r)
        = (((1 - r) * (2 - r)) * (2 - r)) / (2 - r) := by congr 1; ring
      _ = (1 - r) * (2 - r) := mul_div_cancel_right₀ _ hden

/-- Global continuity of `S31 a01` for every `a01 ≥ -1`. -/
theorem continuous_S31 {a01 : ℝ} (ha : -1 ≤ a01) : Continuous (S31 a01) := by
  rcases ha.eq_or_lt with rfl | hlt
  · have hS31 : S31 (-1) = radialKernel (fun r ↦ 1 - r ^ 2) (fun r ↦ (1 - r) * (2 - r)) := by
      rw [funext (S31_def (-1))]
      refine radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)
      · exact s31_neg_one_inner ⟨hr.1, hr.2.le⟩
      · exact s31_neg_one_outer ⟨hr.1, hr.2.le⟩
    rw [hS31]
    exact continuous_radialKernel (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  · exact (contDiff_one_S31 hlt).continuous

/-- `S31 a01` satisfies the pointwise partition of unity property for every `a01 ≥ -1`. -/
theorem hasPartitionOfUnity_S31 {a01 : ℝ} (ha : -1 ≤ a01) : HasPartitionOfUnity (S31 a01) := by
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  rw [hS31]
  refine hasPartitionOfUnity_radialKernel (by norm_num) (by norm_num) fun t ht ↦ ?_
  rcases ha.eq_or_lt with rfl | hlt
  · rw [s31_neg_one_outer ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      s31_neg_one_inner ht,
      s31_neg_one_inner ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      s31_neg_one_outer ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ring
  · set d1 := 1 + a01 * t
    set d2 := 1 + a01 * (1 - t)
    set d3 := 1 - a01 + a01 * (t + 1)
    set d4 := 1 - a01 + a01 * (2 - t)
    have hd1 : d1 ≠ 0 := (S31_inner_den_pos hlt ht).ne'
    have hd2 : d2 ≠ 0 := (S31_inner_den_pos hlt ⟨by linarith [ht.2], by linarith [ht.1]⟩).ne'
    have hd3 : d3 ≠ 0 := (S31_outer_den_pos hlt ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne'
    have hd4 : d4 ≠ 0 := (S31_outer_den_pos hlt ⟨by linarith [ht.2], by linarith [ht.1]⟩).ne'
    have hden_ne : d1 * d2 * d3 * d4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4
    set n1 := (1 - t) * (1 + (1 + a01) * t - t ^ 2)
    set n2 := (1 - (1 - t)) * (1 + (1 + a01) * (1 - t) - (1 - t) ^ 2)
    set n3 := (1 - (t + 1)) * (2 - (t + 1)) ^ 2
    set n4 := (1 - (2 - t)) * (2 - (2 - t)) ^ 2
    have hprod : (n3 / d3 + n1 / d1 + n2 / d2 + n4 / d4 - 1) * (d1 * d2 * d3 * d4) = 0 := by
      rw [sum_four_div_mul_sub_one hd1 hd2 hd3 hd4]
      dsimp only [n1, n2, n3, n4, d1, d2, d3, d4]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hden_ne)

/-- `S31 a01` is integrable on $\mathbb{R}$ with
$\int_{\mathbb{R}} S_{3/1}(a_{01}, t)\,\mathrm{d}t = 1$ for every `a01 ≥ -1`. -/
theorem integrable_S31_and_integral_eq_one {a01 : ℝ} (ha : -1 ≤ a01) :
    Integrable (S31 a01) ∧ ∫ t : ℝ, S31 a01 t = 1 :=
  integral_radialKernel_eq_one_of_partition (continuous_S31 ha) (hasPartitionOfUnity_S31 ha)

/-- `S31 a01` has approximation order `1` for every `a01 ≥ -1`. -/
theorem hasApproxOrder_one_S31 {a01 : ℝ} (ha : -1 ≤ a01) : HasApproxOrder (S31 a01) 1 :=
  hasApproxOrder_one_of_aePartition (integrable_S31_and_integral_eq_one ha).1
    (by rw [(integrable_S31_and_integral_eq_one ha).2]; norm_num)
    (hasPartitionOfUnity_S31 ha).hasAePartitionOfUnity

/-- For every `-1 < a01`, `S31 a01` does not have approximation order `2` (refuted at `t₀ = 1/4`,
where the first shift moment equals `-3 * (a01 + 1) / (2 * (a01 + 4) * (3 * a01 + 4)) ≠ 0`). -/
theorem not_hasApproxOrder_two_S31 {a01 : ℝ} (ha : -1 < a01) :
    ¬ HasApproxOrder (S31 a01) 2 := by
  have hcont := continuous_S31 ha.le
  have hS31 : S31 a01 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + a01) * r - r ^ 2) / (1 + a01 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - a01 + a01 * r)) :=
    funext (S31_def a01)
  rw [hS31] at hcont ⊢
  refine not_hasApproxOrder_of_moment_ne (k := 1) le_rfl hcont (by norm_num) (by norm_num)
    (t₀ := 1 / 4) (by constructor <;> norm_num) ?_
  rw [radialKernel_moment_eq (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)]
  have h4 : a01 + 4 ≠ 0 := by linarith
  have h34 : 3 * a01 + 4 ≠ 0 := by linarith
  have h1 : a01 + 1 ≠ 0 := by linarith
  have hnum : -3 * (a01 + 1) ≠ 0 := mul_ne_zero (by norm_num) h1
  have hden : 2 * (a01 + 4) * (3 * a01 + 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero h4) h34
  have ht1 : (1 / 4 + 1 : ℝ) ^ 1 *
      ((1 - (1 / 4 + 1)) * (2 - (1 / 4 + 1)) ^ 2 / (1 - a01 + a01 * (1 / 4 + 1))) =
      -45 / (64 * (a01 + 4)) := by
    have hd : 1 - a01 + a01 * (1 / 4 + 1 : ℝ) = (a01 + 4) / 4 := by ring
    rw [hd]
    field_simp [h4]
    ring
  have ht2 : (1 / 4 : ℝ) ^ 1 * ((1 - 1 / 4) * (1 + (1 + a01) * (1 / 4) - (1 / 4 : ℝ) ^ 2) /
      (1 + a01 * (1 / 4))) = 3 * (4 * a01 + 19) / (64 * (a01 + 4)) := by
    have hd : 1 + a01 * (1 / 4 : ℝ) = (a01 + 4) / 4 := by ring
    rw [hd]
    field_simp [h4]
    ring
  have ht3 : (1 / 4 - 1 : ℝ) ^ 1 * ((1 - (1 - 1 / 4)) * (1 + (1 + a01) * (1 - 1 / 4) -
      (1 - 1 / 4 : ℝ) ^ 2) / (1 + a01 * (1 - 1 / 4))) =
      -3 * (12 * a01 + 19) / (64 * (3 * a01 + 4)) := by
    have hd : 1 + a01 * (1 - 1 / 4 : ℝ) = (3 * a01 + 4) / 4 := by ring
    rw [hd]
    field_simp [h34]
    ring
  have ht4 : (1 / 4 - 2 : ℝ) ^ 1 * ((1 - (2 - 1 / 4)) * (2 - (2 - 1 / 4)) ^ 2 /
      (1 - a01 + a01 * (2 - 1 / 4))) = 21 / (64 * (3 * a01 + 4)) := by
    have hd : 1 - a01 + a01 * (2 - 1 / 4 : ℝ) = (3 * a01 + 4) / 4 := by ring
    rw [hd]
    field_simp [h34]
    ring
  rw [ht1, ht2, ht3, ht4]
  have hcomb : -45 / (64 * (a01 + 4)) + 3 * (4 * a01 + 19) / (64 * (a01 + 4)) +
      -3 * (12 * a01 + 19) / (64 * (3 * a01 + 4)) + 21 / (64 * (3 * a01 + 4)) =
      -3 * (a01 + 1) / (2 * (a01 + 4) * (3 * a01 + 4)) := by
    have h12 : -45 / (64 * (a01 + 4)) + 3 * (4 * a01 + 19) / (64 * (a01 + 4)) =
        3 * (a01 + 1) / (16 * (a01 + 4)) := by
      rw [← add_div, div_eq_div_iff (mul_ne_zero (by norm_num) h4)
        (mul_ne_zero (by norm_num) h4)]
      ring
    have h34' : -3 * (12 * a01 + 19) / (64 * (3 * a01 + 4)) + 21 / (64 * (3 * a01 + 4)) =
        -9 * (a01 + 1) / (16 * (3 * a01 + 4)) := by
      rw [← add_div, div_eq_div_iff (mul_ne_zero (by norm_num) h34)
        (mul_ne_zero (by norm_num) h34)]
      ring
    rw [h12, add_assoc, h34',
      div_add_div _ _ (mul_ne_zero (by norm_num) h4) (mul_ne_zero (by norm_num) h34),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) h4)
        (mul_ne_zero (by norm_num) h34)) hden]
    ring
  rw [hcomb]
  exact div_ne_zero hnum hden

/-! ### 5. Special Cases of `S31` (`S3 (-2)`, Uniform Limit `S1`, and `S2`) -/

/-- Special case (a): `S31 0` coincides with the cubic kernel `S3 (-2)`. -/
theorem S31_zero_eq_S3 : S31 0 = S3 (-2) := by
  have hS31 : S31 0 = radialKernel
      (fun r ↦ (1 - r) * (1 + (1 + 0) * r - r ^ 2) / (1 + 0 * r))
      (fun r ↦ (1 - r) * (2 - r) ^ 2 / (1 - 0 + 0 * r)) :=
    funext (S31_def 0)
  have hS3 : S3 (-2) = radialKernel
      (fun r ↦ (1 - r) * (1 + r + (1 + (-2 : ℝ)) * r ^ 2))
      (fun r ↦ (3 + (-2 : ℝ)) * (2 - r) ^ 2 * (1 - r)) :=
    funext (S3_def (-2))
  rw [hS31, hS3]
  refine radialKernel_congr (fun r _ ↦ ?_) (fun r _ ↦ ?_) <;> ring

/-- Uniform error bound between `S31 a01` and the linear kernel `S1`: for all `0 < a01` and
all `t : ℝ`, `|S31 a01 t - S1 t| ≤ a01⁻¹`. -/
theorem abs_S31_sub_S1_le {a01 : ℝ} (ha : 0 < a01) (t : ℝ) :
    |S31 a01 t - S1 t| ≤ a01⁻¹ := by
  rw [S31_def, S1_def, radialKernel_def, radialKernel_def]
  split_ifs with h1 h2
  · have hr0 : 0 ≤ |t| := abs_nonneg t
    have hr1 : |t| < 1 := h1
    have hden_pos : 0 < 1 + a01 * |t| := by nlinarith
    have hdiff : (1 - |t|) * (1 + (1 + a01) * |t| - |t| ^ 2) / (1 + a01 * |t|) - (1 - |t|) =
        |t| * (1 - |t|) ^ 2 / (1 + a01 * |t|) := by
      field_simp [hden_pos.ne']
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg hr0 (sq_nonneg _)) hden_pos.le)]
    rw [div_le_iff₀ hden_pos, le_inv_mul_iff₀ ha]
    have hsq : (1 - |t|) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · have hr1 : 1 ≤ |t| := not_lt.mp h1
    have hr2 : |t| < 2 := h2
    have hden_pos : 0 < 1 - a01 + a01 * |t| := by nlinarith
    rw [sub_zero, abs_div, abs_of_pos hden_pos]
    have hnum_nonpos : (1 - |t|) * (2 - |t|) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [abs_of_nonpos hnum_nonpos, div_le_iff₀ hden_pos, le_inv_mul_iff₀ ha]
    have hsq : (2 - |t|) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · simp only [sub_self, abs_zero, inv_nonneg]
    exact ha.le

/-- Special case (b): `S31 a01` converges uniformly on $\mathbb{R}$ to `S1` as
`a01 → +∞`. -/
theorem tendstoUniformly_S31_S1 : TendstoUniformly S31 S1 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (2 / ε)] with a ha t
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [Real.dist_eq, abs_sub_comm]
  have hle := abs_S31_sub_S1_le ha_pos t
  have hinv : a⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ ha_pos (by positivity)]
    linarith [show (ε / 2)⁻¹ = 2 / ε by field_simp]
  linarith

/-- Pointwise convergence `S31 a01 t → S1 t` as `a01 → +∞`. -/
theorem tendsto_S31_S1 (t : ℝ) : Tendsto (fun a01 ↦ S31 a01 t) atTop (𝓝 (S1 t)) :=
  tendstoUniformly_S31_S1.tendsto_at t

/-- The piecewise quadratic kernel $S_2$ obtained at the degenerate endpoint $a_{01} = -1$. -/
noncomputable def S2 (t : ℝ) : ℝ :=
  radialKernel (fun r ↦ 1 - r ^ 2) (fun r ↦ (1 - r) * (2 - r)) t

/-- Definitional unfolding of `S2`. -/
theorem S2_def (t : ℝ) :
    S2 t = radialKernel (fun r ↦ 1 - r ^ 2) (fun r ↦ (1 - r) * (2 - r)) t :=
  by rfl

/-- Evenness of `S2`. -/
@[simp]
theorem S2_neg (t : ℝ) : S2 (-t) = S2 t := by
  simp [S2_def]

/-- Value of `S2` at `0`. -/
@[simp]
theorem S2_zero : S2 0 = 1 := by
  simp [S2_def]

/-- Value of `S2` at `1`. -/
@[simp]
theorem S2_one : S2 1 = 0 := by
  simp [S2_def]

/-- Value of `S2` at `2`. -/
@[simp]
theorem S2_two : S2 2 = 0 := by
  simp [S2_def]

/-- Special case (c): `S31 (-1)` coincides with `S2` everywhere on $\mathbb{R}$. -/
theorem S31_neg_one_eq_S2 : S31 (-1) = S2 := by
  rw [funext (S31_def (-1)), funext S2_def]
  exact radialKernel_congr (fun r hr ↦ s31_neg_one_inner ⟨hr.1, hr.2.le⟩)
    (fun r hr ↦ s31_neg_one_outer ⟨hr.1, hr.2.le⟩)

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S2`. -/
theorem hasSincInterp_S2 : HasSincInterp S2 :=
  hasSincInterp_radialKernel (by norm_num) (by norm_num)

/-- Global continuity ($C^0$) of `S2`. -/
theorem continuous_S2 : Continuous S2 :=
  continuous_radialKernel (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

/-- `S2` is not differentiable at `t = 1` (left derivative `-2`, right derivative `-1`). -/
theorem not_differentiableAt_S2_one : ¬ DifferentiableAt ℝ S2 1 := by
  have hp₀ : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2) 1 := by
    have h := (hasDerivAt_pow 2 (1 : ℝ)).const_sub 1
    simpa using h
  have hp₁ : HasDerivAt (fun r : ℝ ↦ (1 - r) * (2 - r)) (-1) 1 := by
    have h1 := ((hasDerivAt_id' (1 : ℝ)).const_sub 1)
    have h2 := ((hasDerivAt_id' (1 : ℝ)).const_sub 2)
    exact (h1.fun_mul h2).congr_deriv (by norm_num)
  rw [funext S2_def]
  exact not_differentiableAt_radialKernel_one_of_deriv_ne (by norm_num) (by norm_num) hp₀ hp₁
    (by norm_num)

/-- `S2` is not $C^1(\mathbb{R})$. -/
theorem not_contDiff_one_S2 : ¬ ContDiff ℝ 1 S2 := fun h1 ↦
  not_differentiableAt_S2_one ((h1.differentiable one_ne_zero) 1)

/-- `S2` satisfies the pointwise partition of unity property. -/
theorem hasPartitionOfUnity_S2 : HasPartitionOfUnity S2 :=
  hasPartitionOfUnity_radialKernel (by norm_num) (by norm_num) fun t _ ↦ by ring

/-- `S2` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_2(t)\,\mathrm{d}t = 1$. -/
theorem integrable_S2_and_integral_eq_one : Integrable S2 ∧ ∫ t : ℝ, S2 t = 1 :=
  integral_radialKernel_eq_one_of_partition continuous_S2 hasPartitionOfUnity_S2

/-- `S2` has approximation order `2`. -/
theorem hasApproxOrder_two_S2 : HasApproxOrder S2 2 := by
  have ⟨hint, hne⟩ := integrable_S2_and_integral_eq_one
  have hS2 : S2 = radialKernel (fun r ↦ 1 - r ^ 2) (fun r ↦ (1 - r) * (2 - r)) := funext S2_def
  rw [hS2] at hint hne ⊢
  refine hasApproxOrder_radialKernel_of_moments hint (by rw [hne]; norm_num) fun k hk ↦ ?_
  have hk2 : k = 0 ∨ k = 1 := by omega
  rcases hk2 with rfl | rfl
  · refine ⟨1, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) (by norm_num) 0 ht.1 ht.2]
    ring
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [radialKernel_moment_eq (by norm_num) (by norm_num) 1 ht.1 ht.2]
    ring

/-- `S2` does not have approximation order `3` (refuted at `k = 2`, `t₀ = 1/2`, where the second
shift moment equals `-3/4 ≠ 0`). -/
theorem not_hasApproxOrder_three_S2 : ¬ HasApproxOrder S2 3 := by
  have hcont := continuous_S2
  have hS2 : S2 = radialKernel (fun r ↦ 1 - r ^ 2) (fun r ↦ (1 - r) * (2 - r)) := funext S2_def
  rw [hS2] at hcont ⊢
  refine not_hasApproxOrder_of_moment_ne (k := 2) (by norm_num) hcont (by norm_num) (by norm_num)
    (t₀ := 1 / 2) (by constructor <;> norm_num) ?_
  rw [radialKernel_moment_eq (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)]
  norm_num

end

end Papers.arxiv_2511_17232
