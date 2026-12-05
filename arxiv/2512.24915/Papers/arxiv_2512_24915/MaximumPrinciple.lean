module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.LessStiffCore

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Positivity and Maximum Principle for the Nonlocal Fourth-Order Melan Operator

This module establishes under standard Lean axioms the uniform sign-preservation and maximum
principle for the linearized nonlocal fourth-order suspension-bridge operator
`(G w)(x) = w''''(x) - M w''(x) + N ∫₀^L w(t) dt` on `D(G) = InDomainDK L` in `arXiv:2512.24915v1`
under the sharp hyperbolic threshold `0 ≤ N ≤ (4 M / L³) σ(√M L)`.

## Main declarations

* `Papers.arxiv_2512_24915.lessStiff_deriv2_nonpos_iff_kernel_ineq`,
  `Papers.arxiv_2512_24915.rhs_kernel_decomp`, `Papers.arxiv_2512_24915.lhs_kernel_decomp`,
  `Papers.arxiv_2512_24915.kernel_half_ineq_left`,
  `Papers.arxiv_2512_24915.kernel_half_ineq_right`: integral kernel decompositions on `[0, x]`
  and `[x, L]` and half-interval hyperbolic kernel inequalities under
  `0 ≤ N ≤ (4 M / L³) σ(√M L)`.
* `Papers.arxiv_2512_24915.theorem_3_1_nonneg`,
  `Papers.arxiv_2512_24915.theorem_3_1_nonneg_of_forall`,
  `Papers.arxiv_2512_24915.theorem_3_1_nonpos`,
  `Papers.arxiv_2512_24915.theorem_3_1_nonpos_of_forall`: uniform nonnegativity of `y` and
  nonpositivity of `y''` on `[0, L]` for nonnegative `L¹` loads (and the dual inequalities for
  nonpositive loads).
* `Papers.arxiv_2512_24915.not_ae_eq_zero_iff_integral_pos`,
  `Papers.arxiv_2512_24915.lessStiffAnalyticSol_strict_pos_of_nonneg`,
  `Papers.arxiv_2512_24915.lessStiffAnalyticSol_strict_neg_of_nonpos`: strict interior
  positivity `0 < y(x)` and strict concavity `y''(x) < 0` on `(0, L)` whenever `p ≥ 0` almost
  everywhere and `p` is not almost everywhere zero on `(0, L)` (with the nonpositive dual).
* `Papers.arxiv_2512_24915.MemW41Icc.integrableOn_opG`,
  `Papers.arxiv_2512_24915.InDomainDK.integrableOn_opG`,
  `Papers.arxiv_2512_24915.opG_maximum_principle_nonneg`,
  `Papers.arxiv_2512_24915.opG_maximum_principle_nonpos`,
  `Papers.arxiv_2512_24915.opG_strict_maximum_principle_pos`,
  `Papers.arxiv_2512_24915.opG_strict_maximum_principle_neg`: weak and strict maximum principles
  for `opG M N L` on `InDomainDK L`.
* `Papers.arxiv_2512_24915.remark_3_1_sigma_cond_iff`,
  `Papers.arxiv_2512_24915.remark_3_2_const_load_pos_without_sigma_cond`: dimensionless
  rescaling of the `σ(√M L)` threshold and unconditional interior positivity under positive
  constant loads for arbitrary `N ≥ 0`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 3: operator `(3.1)`, Theorem 3.1
  (`(3.2)`–`(3.22)`), Remark 3.1 (`(3.23)`), and Remark 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Private Auxiliary Kernel Weights and Subinterval Integral Estimates -/

section PrivateKernelHelpers

private lemma one_add_mul_melanZeta_pos {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N) :
    0 < 1 + N * melanZeta M L := by
  have hz : 0 < melanZeta M L := melanZeta_pos hM hL
  linarith [mul_nonneg hN0 hz.le]

private lemma ae_Ioc_nonneg_of_ae_Ioo {a b L : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
    {p : ℝ → ℝ} (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ p s := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h_ae := (ae_restrict_iff' measurableSet_Ioo).mp hp_nn
  filter_upwards [h_ae, volume.ae_ne L] with s hs hsL hsIoc
  exact hs ⟨lt_of_le_of_lt ha.1 hsIoc.1, lt_of_le_of_ne (hsIoc.2.trans hb.2) hsL⟩

private lemma subinterval_weighted_nonneg {a b L : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
    (hab : a ≤ b) {w p : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc 0 L, 0 ≤ w s)
    (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    0 ≤ ∫ s in a..b, w s * p s := by
  rw [intervalIntegral.integral_of_le hab]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_Ioc_nonneg_of_ae_Ioo ha hb hp_nn, ae_restrict_mem measurableSet_Ioc]
    with s hps hs
  exact mul_nonneg (hw_nn s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩) hps

private lemma subinterval_weighted_mono {a b L : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L)
    (hab : a ≤ b) {w₁ w₂ p : ℝ → ℝ} (hw₁ : ContinuousOn w₁ (Icc 0 L))
    (hw₂ : ContinuousOn w₂ (Icc 0 L)) (hw_le : ∀ s ∈ Icc 0 L, w₁ s ≤ w₂ s)
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    ∫ s in a..b, w₁ s * p s ≤ ∫ s in a..b, w₂ s * p s := by
  have hsub : Ioc a b ⊆ Icc 0 L := fun s hs ↦ ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
  have hi₁ : IntegrableOn (fun s ↦ w₁ s * p s) (Ioc a b) :=
    (hp.continuousOn_mul hw₁ isCompact_Icc).mono_set hsub
  have hi₂ : IntegrableOn (fun s ↦ w₂ s * p s) (Ioc a b) :=
    (hp.continuousOn_mul hw₂ isCompact_Icc).mono_set hsub
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine integral_mono_ae hi₁ hi₂ ?_
  filter_upwards [ae_Ioc_nonneg_of_ae_Ioo ha hb hp_nn, ae_restrict_mem measurableSet_Ioc]
    with s hps hs
  exact mul_le_mul_of_nonneg_right (hw_le s (hsub hs)) hps

private def kernelWeight (M L s : ℝ) : ℝ :=
  1 / 2 * s * (L - s) - melanTheta M L s / (M * Real.sinh (√M * L))

private lemma continuous_melanTheta (M L : ℝ) : Continuous (melanTheta M L) := by
  rw [funext (melanTheta_def M L)]
  exact (continuous_const.sub (Real.continuous_sinh.comp
    (continuous_const.mul (continuous_const.sub continuous_id)))).sub
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id))

private lemma continuousOn_kernelWeight (M L : ℝ) :
    ContinuousOn (kernelWeight M L) (Icc 0 L) := by
  refine Continuous.continuousOn ?_
  unfold kernelWeight
  exact (((continuous_const.mul continuous_id).mul
    (continuous_const.sub continuous_id)).sub
    ((continuous_melanTheta M L).div_const _))

private lemma kernelWeight_eq_mul_integral_greenK {M L s : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hs : s ∈ Icc 0 L) :
    kernelWeight M L s = M * ∫ u in 0..L, greenK M L s u := by
  have hsh : Real.sinh (√M * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)).ne'
  rw [kernelWeight, integral_greenK_right hM hL hs]
  field_simp [hM.ne', hsh]

private lemma kernelWeight_nonneg {M L s : ℝ} (hM : 0 < M) (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    0 ≤ kernelWeight M L s := by
  rw [kernelWeight_eq_mul_integral_greenK hM hL hs]
  exact mul_nonneg hM.le
    (intervalIntegral.integral_nonneg hL.le fun u hu ↦ greenK_nonneg hM hL hs hu)

private lemma kernelWeight_le_left {M L s : ℝ} (hM : 0 < M) (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    kernelWeight M L s ≤ melanXi M L / (M * Real.sinh (√M * L)) * Real.sinh (√M * s) := by
  have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)
  have hd : 0 < M * Real.sinh (√M * L) := mul_pos hM hsh
  have hge := melanXi_mul_sinh_ge hM hL hs
  have h1 : kernelWeight M L s =
      (1 / 2 * s * (L - s) * M * Real.sinh (√M * L) - melanTheta M L s) /
        (M * Real.sinh (√M * L)) := by
    unfold kernelWeight
    field_simp [hd.ne']
  rw [h1, show melanXi M L / (M * Real.sinh (√M * L)) * Real.sinh (√M * s) =
    melanXi M L * Real.sinh (√M * s) / (M * Real.sinh (√M * L)) by ring]
  exact div_le_div_of_nonneg_right hge hd.le

private lemma kernelWeight_le_right {M L s : ℝ} (hM : 0 < M) (hL : 0 < L) (hs : s ∈ Icc 0 L) :
    kernelWeight M L s ≤ melanXi M L / (M * Real.sinh (√M * L)) * Real.sinh (√M * (L - s)) := by
  have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)
  have hd : 0 < M * Real.sinh (√M * L) := mul_pos hM hsh
  have hge := melanXi_mul_sinh_sub_ge hM hL hs
  have h1 : kernelWeight M L s =
      (1 / 2 * s * (L - s) * M * Real.sinh (√M * L) - melanTheta M L s) /
        (M * Real.sinh (√M * L)) := by
    unfold kernelWeight
    field_simp [hd.ne']
  rw [h1, show melanXi M L / (M * Real.sinh (√M * L)) * Real.sinh (√M * (L - s)) =
    melanXi M L * Real.sinh (√M * (L - s)) / (M * Real.sinh (√M * L)) by ring]
  exact div_le_div_of_nonneg_right hge hd.le

private lemma kernelWeight_integral_le_left {M L x : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    ∫ s in 0..x, kernelWeight M L s * p s ≤
      (melanXi M L / (M * Real.sinh (√M * L))) * ∫ s in 0..x, Real.sinh (√M * s) * p s := by
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hsh_cont : ContinuousOn (fun s ↦
      (melanXi M L / (M * Real.sinh (√M * L))) * Real.sinh (√M * s)) (Icc 0 L) :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn.const_mul _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  exact subinterval_weighted_mono h0_mem hx hx.1 (continuousOn_kernelWeight M L) hsh_cont
    (fun s hs ↦ kernelWeight_le_left hM hL hs) hp hp_nn

private lemma kernelWeight_integral_le_right {M L x : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hx : x ∈ Icc 0 L) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    ∫ s in x..L, kernelWeight M L s * p s ≤
      (melanXi M L / (M * Real.sinh (√M * L))) * ∫ s in x..L, Real.sinh (√M * (L - s)) * p s := by
  have hL_mem : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  have hsh_cont : ContinuousOn (fun s ↦
      (melanXi M L / (M * Real.sinh (√M * L))) * Real.sinh (√M * (L - s))) (Icc 0 L) :=
    (Real.continuous_sinh.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.const_mul _
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [← mul_assoc]
  exact subinterval_weighted_mono hx hL_mem hx.2 (continuousOn_kernelWeight M L) hsh_cont
    (fun s hs ↦ kernelWeight_le_right hM hL hs) hp hp_nn

private lemma melan_coeff_strict_ineq_left {M N L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) (hx : x ∈ Ioo 0 L) :
    N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L)) <
      (N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (melanXi M L * √M) := by
  set z := √M * L
  set u := √M * (L - x)
  have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
  have hz : 0 < z := mul_pos hsqrt hL
  have hu : 0 < u := mul_pos hsqrt (sub_pos.mpr hx.2)
  have hsz : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hxi : 0 < melanXi M L := melanXi_pos hM hL
  rcases hN0.eq_or_lt with rfl | hNpos
  · simp only [zero_mul, zero_div, zero_add, one_mul]
    exact div_pos hsu (mul_pos hxi hsqrt)
  · have hcu : 0 < Real.cosh u - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hu.ne')
    have hphi_lt : melanPhi M L x < Real.sinh z * melanSigmaDenom z * Real.sinh u := by
      rw [melanPhi_decomp]
      have hterm : 0 < 12 * melanXi M L * Real.sinh z * (Real.cosh u - 1) := by positivity
      linarith
    have hden_sigma : 0 < melanSigmaDenom z := melanSigmaDenom_pos hz
    have hN_denom : N * melanSigmaDenom z ≤ 12 * M ^ 2 * √M := by
      have hsigma_eq : 4 * M / L ^ 3 * melanSigma z = 12 * M ^ 2 * √M / melanSigmaDenom z := by
        rw [melanSigma_def]
        change 4 * M / L ^ 3 * (3 * (√M * L) ^ 3 / melanSigmaDenom z) = _
        rw [show (√M * L) ^ 3 = √M ^ 2 * √M * L ^ 3 by ring, Real.sq_sqrt hM.le]
        field_simp [hL.ne', hden_sigma.ne']
        ring
      rwa [hsigma_eq, le_div_iff₀ hden_sigma] at hN
    have hphi_bound : N * (melanPhi M L x / (12 * M ^ 2 * √M * Real.sinh z)) < Real.sinh u := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      calc
        N * melanPhi M L x < N * (Real.sinh z * melanSigmaDenom z * Real.sinh u) :=
          mul_lt_mul_of_pos_left hphi_lt hNpos
        _ = (N * melanSigmaDenom z) * (Real.sinh z * Real.sinh u) := by ring
        _ ≤ (12 * M ^ 2 * √M) * (Real.sinh z * Real.sinh u) :=
          mul_le_mul_of_nonneg_right hN_denom (mul_pos hsz hsu).le
        _ = Real.sinh u * (12 * M ^ 2 * √M * Real.sinh z) := by ring
    have hmain : N * (melanTheta M L x * melanXi M L / (M ^ 2 * √M * Real.sinh z)) <
        (N * melanZeta M L + 1) * Real.sinh u := by
      have hrew := congrArg (N * ·) (melan_phi_identity hM hL (x := x))
      linarith
    have hd1 : 0 < M ^ 3 * Real.sinh z := by positivity
    rw [div_lt_div_iff₀ hd1 (mul_pos hxi hsqrt)]
    have hscale : N * melanTheta M L x * (melanXi M L * √M) =
        N * (melanTheta M L x * melanXi M L / (M ^ 2 * √M * Real.sinh z)) *
          (M ^ 3 * Real.sinh z) := by
      rw [show M ^ 3 = M ^ 2 * √M ^ 2 by rw [Real.sq_sqrt hM.le]; ring]
      field_simp [hM.ne', hsqrt.ne', hsz.ne']
    rw [hscale]
    exact mul_lt_mul_of_pos_right hmain hd1

private lemma melan_coeff_strict_ineq_right {M N L x : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) (hx : x ∈ Ioo 0 L) :
    N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L)) <
      (N * melanZeta M L + 1) * Real.sinh (√M * x) / (melanXi M L * √M) := by
  have h := melan_coeff_strict_ineq_left hM hL hN0 hN ⟨sub_pos.mpr hx.2, sub_lt_self L hx.1⟩
  simpa only [melanTheta_symm, sub_sub_cancel] using h

private lemma lessStiff_deriv2_neg_iff_kernel_ineq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x < 0 ↔
      N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) <
        (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) * greenMOp M L p x := by
  rw [iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hp hx]
  set D : ℝ := 1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s
  have hD_pos : 0 < D := by
    dsimp only [D]
    rw [double_integral_greenK hM hL]
    exact one_add_mul_melanZeta_pos hM hL hN0
  rw [div_mul_eq_mul_div]
  constructor
  · intro h
    have hlt : N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) / D <
        greenMOp M L p x := by linarith
    rw [div_lt_iff₀ hD_pos] at hlt
    linarith
  · intro h
    have hlt : N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) / D <
        greenMOp M L p x := (div_lt_iff₀ hD_pos).mpr (by linarith)
    linarith

end PrivateKernelHelpers

/-! ### Kernel Decompositions and Half-Interval Inequalities -/

section KernelDecompositions

/-- For `0 < M`, `0 < L`, `0 ≤ N`, `p ∈ L¹[0, L]`, and `x ∈ [0, L]`, nonpositivity of the second
derivative `y''(x) ≤ 0` of `lessStiffAnalyticSol M N L p` is equivalent to the nonlocal-vs-local
Green-kernel inequality
`N (∫₀^L (G p)(u) du) (∫₀^L G_M(x, s) ds) ≤ (1 + N ∫₀^L ∫₀^L G(u, s) ds du) (G_M p)(x)`. -/
theorem lessStiff_deriv2_nonpos_iff_kernel_ineq {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) {p : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x ≤ 0 ↔
      N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) ≤
        (1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s) * greenMOp M L p x := by
  rw [iteratedDerivWithin_two_lessStiffAnalyticSol hM hL hp hx]
  set D : ℝ := 1 + N * ∫ u in 0..L, ∫ s in 0..L, greenK M L u s
  have hD_pos : 0 < D := by
    dsimp only [D]
    rw [double_integral_greenK hM hL]
    exact one_add_mul_melanZeta_pos hM hL hN0
  rw [div_mul_eq_mul_div]
  constructor
  · intro h
    have hle : N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) / D ≤
        greenMOp M L p x := by linarith
    rw [div_le_iff₀ hD_pos] at hle
    linarith
  · intro h
    have hle : N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) / D ≤
        greenMOp M L p x := (div_le_iff₀ hD_pos).mpr (by linarith)
    linarith

/-- Decomposition of `(1 + N * melanZeta M L) * greenMOp M L p x` into `[0, x]` and `[x, L]`
hyperbolic integral terms for `0 < L`, `p ∈ L¹[0, L]`, and `x ∈ [0, L]`. -/
theorem rhs_kernel_decomp {M N L : ℝ} (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (1 + N * melanZeta M L) * greenMOp M L p x =
      ((N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (√M * Real.sinh (√M * L))) *
        (∫ s in 0..x, Real.sinh (√M * s) * p s) +
      ((N * melanZeta M L + 1) * Real.sinh (√M * x) / (√M * Real.sinh (√M * L))) *
        (∫ s in x..L, Real.sinh (√M * (L - s)) * p s) := by
  have hg_cont : ContinuousOn (fun s ↦ greenM M L x s) (Icc 0 L) :=
    ((continuous_uncurry_greenM M L).comp (Continuous.prodMk_right x)).continuousOn
  have hii : IntervalIntegrable (fun s ↦ greenM M L x s * p s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul hg_cont isCompact_Icc)
  have h1 : ∫ s in (0 : ℝ)..x, greenM M L x s * p s =
      (Real.sinh (√M * (L - x)) / (√M * Real.sinh (√M * L))) *
        ∫ s in (0 : ℝ)..x, Real.sinh (√M * s) * p s := by
    have heq1 : EqOn (fun s ↦ greenM M L x s * p s)
        (fun s ↦ (Real.sinh (√M * (L - x)) / (√M * Real.sinh (√M * L))) *
          (Real.sinh (√M * s) * p s)) (uIcc 0 x) := fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      dsimp only
      rw [greenM_symm, greenM_def]
      split_ifs with h
      · ring
      · exact absurd hs.2 h
    rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const_mul]
  have h2 : ∫ s in x..L, greenM M L x s * p s =
      (Real.sinh (√M * x) / (√M * Real.sinh (√M * L))) *
        ∫ s in x..L, Real.sinh (√M * (L - s)) * p s := by
    have heq2 : EqOn (fun s ↦ greenM M L x s * p s)
        (fun s ↦ (Real.sinh (√M * x) / (√M * Real.sinh (√M * L))) *
          (Real.sinh (√M * (L - s)) * p s)) (uIcc x L) := fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs
      dsimp only
      rw [greenM_def]
      split_ifs with h
      · ring
      · exact absurd hs.1 h
    rw [intervalIntegral.integral_congr heq2, intervalIntegral.integral_const_mul]
  rw [greenMOp_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hx)))
    (hii.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hx))), h1, h2]
  ring

/-- Decomposition of `N * (∫₀^L (G p)(u) du) * (∫₀^L G_M(x, s) ds)` into `[0, x]` and `[x, L]`
weighted integral terms for `0 < M`, `0 < L`, `p ∈ L¹[0, L]`, and `x ∈ [0, L]`. -/
theorem lhs_kernel_decomp {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) {x : ℝ} (hx : x ∈ Icc 0 L) :
    N * (∫ u in 0..L, greenKOp M L p u) * (∫ s in 0..L, greenM M L x s) =
      (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in 0..x,
          (1 / 2 * s * (L - s) - melanTheta M L s / (M * Real.sinh (√M * L))) * p s) +
      (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in x..L,
          (1 / 2 * s * (L - s) - melanTheta M L s / (M * Real.sinh (√M * L))) * p s) := by
  have hsh : Real.sinh (√M * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)).ne'
  rw [integral_greenKOp hM hL hp, integral_greenM_right hL hM hx, ← melanTheta_def]
  have hi1 : IntervalIntegrable (fun s ↦ s * (L - s) * p s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
        isCompact_Icc)
  have hi2 : IntervalIntegrable (fun s ↦ melanTheta M L s * p s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul (continuous_melanTheta M L).continuousOn isCompact_Icc)
  have hii_w : IntervalIntegrable (fun s ↦ kernelWeight M L s * p s) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (hp.continuousOn_mul (continuousOn_kernelWeight M L) isCompact_Icc)
  have hw_int : ∫ s in 0..L, kernelWeight M L s * p s =
      1 / 2 * (∫ s in 0..L, s * (L - s) * p s) -
        1 / (M * Real.sinh (√M * L)) * (∫ s in 0..L, melanTheta M L s * p s) := by
    have heq : EqOn (fun s ↦ kernelWeight M L s * p s)
        (fun s ↦ 1 / 2 * (s * (L - s) * p s) -
          1 / (M * Real.sinh (√M * L)) * (melanTheta M L s * p s)) (uIcc 0 L) := fun s _ ↦ by
      dsimp only [kernelWeight]
      ring
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hii_w.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hx)))
    (hii_w.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc hx)))
  dsimp only [kernelWeight] at hsplit hw_int
  rw [← left_distrib, hsplit, hw_int]
  field_simp [hM.ne', hsh]

/-- Left subinterval `[0, x]` kernel comparison inequality under `0 ≤ N ≤ (4 M / L³) σ(√M L)`
and `p ≥ 0` almost everywhere on `(0, L)`. -/
theorem kernel_half_ineq_left {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in 0..x,
          (1 / 2 * s * (L - s) - melanTheta M L s / (M * Real.sinh (√M * L))) * p s) ≤
      ((N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (√M * Real.sinh (√M * L))) *
        (∫ s in 0..x, Real.sinh (√M * s) * p s) := by
  have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
  have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos hsqrt hL)
  have hxi : 0 < melanXi M L := melanXi_pos hM hL
  have hθ : 0 ≤ melanTheta M L x := melanTheta_nonneg hx
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hint_mono := kernelWeight_integral_le_left hM hL hx hp hp_nn
  have hint_sh_nn : 0 ≤ ∫ s in 0..x, Real.sinh (√M * s) * p s :=
    subinterval_weighted_nonneg h0_mem hx hx.1
      (fun s hs ↦ Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt.le hs.1)) hp_nn
  have hc_ineq := melan_coeff_ineq_left hM hL hN0 hN hx
  calc
    (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in 0..x, kernelWeight M L s * p s)
      ≤ (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
          ((melanXi M L / (M * Real.sinh (√M * L))) * ∫ s in 0..x, Real.sinh (√M * s) * p s) :=
      mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L))) *
          ((melanXi M L / Real.sinh (√M * L)) * ∫ s in 0..x, Real.sinh (√M * s) * p s) := by
      field_simp [hM.ne', hsh.ne']
    _ ≤ ((N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (melanXi M L * √M)) *
          ((melanXi M L / Real.sinh (√M * L)) * ∫ s in 0..x, Real.sinh (√M * s) * p s) :=
      mul_le_mul_of_nonneg_right hc_ineq (mul_nonneg (div_pos hxi hsh).le hint_sh_nn)
    _ = ((N * melanZeta M L + 1) * Real.sinh (√M * (L - x)) / (√M * Real.sinh (√M * L))) *
          (∫ s in 0..x, Real.sinh (√M * s) * p s) := by
      field_simp [hsqrt.ne', hsh.ne', hxi.ne']

/-- Right subinterval `[x, L]` kernel comparison inequality under `0 ≤ N ≤ (4 M / L³) σ(√M L)`
and `p ≥ 0` almost everywhere on `(0, L)`. -/
theorem kernel_half_ineq_right {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in x..L,
          (1 / 2 * s * (L - s) - melanTheta M L s / (M * Real.sinh (√M * L))) * p s) ≤
      ((N * melanZeta M L + 1) * Real.sinh (√M * x) / (√M * Real.sinh (√M * L))) *
        (∫ s in x..L, Real.sinh (√M * (L - s)) * p s) := by
  have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
  have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos hsqrt hL)
  have hxi : 0 < melanXi M L := melanXi_pos hM hL
  have hθ : 0 ≤ melanTheta M L x := melanTheta_nonneg hx
  have hL_mem : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  have hint_mono := kernelWeight_integral_le_right hM hL hx hp hp_nn
  have hint_sh_nn : 0 ≤ ∫ s in x..L, Real.sinh (√M * (L - s)) * p s :=
    subinterval_weighted_nonneg hx hL_mem hx.2
      (fun s hs ↦ Real.sinh_nonneg_iff.mpr (mul_nonneg hsqrt.le (sub_nonneg.mpr hs.2))) hp_nn
  have hc_ineq := melan_coeff_ineq_right hM hL hN0 hN hx
  calc
    (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
        (∫ s in x..L, kernelWeight M L s * p s)
      ≤ (N * melanTheta M L x / (M ^ 2 * Real.sinh (√M * L))) *
          ((melanXi M L / (M * Real.sinh (√M * L))) *
            ∫ s in x..L, Real.sinh (√M * (L - s)) * p s) :=
      mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (N * melanTheta M L x / (M ^ 3 * Real.sinh (√M * L))) *
          ((melanXi M L / Real.sinh (√M * L)) *
            ∫ s in x..L, Real.sinh (√M * (L - s)) * p s) := by
      field_simp [hM.ne', hsh.ne']
    _ ≤ ((N * melanZeta M L + 1) * Real.sinh (√M * x) / (melanXi M L * √M)) *
          ((melanXi M L / Real.sinh (√M * L)) *
            ∫ s in x..L, Real.sinh (√M * (L - s)) * p s) :=
      mul_le_mul_of_nonneg_right hc_ineq (mul_nonneg (div_pos hxi hsh).le hint_sh_nn)
    _ = ((N * melanZeta M L + 1) * Real.sinh (√M * x) / (√M * Real.sinh (√M * L))) *
          (∫ s in x..L, Real.sinh (√M * (L - s)) * p s) := by
      field_simp [hsqrt.ne', hsh.ne', hxi.ne']

end KernelDecompositions

/-! ### Uniform Sign Preservation of the Analytical Solution -/

section AnalyticSolSignPreservation

/-- Under `0 < M`, `0 < L`, and `0 ≤ N ≤ (4 M / L³) σ(√M L)`, for every `p ∈ L¹[0, L]` with
`0 ≤ p` almost everywhere on `(0, L)`, the analytical solution `y = lessStiffAnalyticSol M N L p`
satisfies `0 ≤ y(x)` and `y''(x) ≤ 0` for all `x ∈ [0, L]`. -/
theorem theorem_3_1_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ lessStiffAnalyticSol M N L p x ∧
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x ≤ 0 := by
  have hd2 : ∀ z ∈ Icc 0 L,
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) z ≤ 0 := fun z hz ↦ by
    rw [lessStiff_deriv2_nonpos_iff_kernel_ineq hM hL hN0 hp hz, double_integral_greenK hM hL,
      lhs_kernel_decomp hM hL hp hz, rhs_kernel_decomp hL hp hz]
    exact add_le_add (kernel_half_ineq_left hM hL hN0 hN hp hp_nn hz)
      (kernel_half_ineq_right hM hL hN0 hN hp hp_nn hz)
  refine ⟨?_, hd2 x hx⟩
  have hy_d0 : InDomainD0 L (lessStiffAnalyticSol M N L p) :=
    (lessStiffAnalyticSol_inDomainDK hM hL hp).inDomainD0 hL.le
  rw [eq_green0Op_opK0 hL hy_d0 hx]
  exact green0Op_nonneg_of_nonneg hL (fun s hs ↦ by rw [opK0_apply]; linarith [hd2 s hs]) hx

/-- Pointwise-hypothesis version: if `0 ≤ p(s)` for all `s ∈ [0, L]` under
`0 ≤ N ≤ (4 M / L³) σ(√M L)`, then `0 ≤ y(x)` and `y''(x) ≤ 0` for all `x ∈ [0, L]`. -/
theorem theorem_3_1_nonneg_of_forall {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ s ∈ Icc 0 L, 0 ≤ p s)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ lessStiffAnalyticSol M N L p x ∧
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x ≤ 0 := by
  refine theorem_3_1_nonneg hM hL hN0 hN hp ?_ hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hp_nn s (Ioo_subset_Icc_self hs)

/-- Dual nonpositivity theorem: under `0 < M`, `0 < L`, and `0 ≤ N ≤ (4 M / L³) σ(√M L)`, for
every `p ∈ L¹[0, L]` with `p ≤ 0` almost everywhere on `(0, L)`, the analytical solution
`y = lessStiffAnalyticSol M N L p` satisfies `y(x) ≤ 0` and `0 ≤ y''(x)` for all `x ∈ [0, L]`. -/
theorem theorem_3_1_nonpos {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_np : ∀ᵐ s ∂volume.restrict (Ioo 0 L), p s ≤ 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    lessStiffAnalyticSol M N L p x ≤ 0 ∧
      0 ≤ iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x := by
  have hq : IntegrableOn (fun s ↦ -p s) (Icc 0 L) := hp.neg
  have hq_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ -p s := by
    filter_upwards [hp_np] with s hs
    linarith
  obtain ⟨h1, h2⟩ := theorem_3_1_nonneg hM hL hN0 hN hq hq_nn hx
  have hfun_neg : lessStiffAnalyticSol M N L (fun s ↦ -p s) =
      fun z ↦ -lessStiffAnalyticSol M N L p z :=
    funext (lessStiffAnalyticSol_neg M N L p)
  rw [hfun_neg] at h1 h2
  rw [iteratedDerivWithin_neg_Icc] at h2
  exact ⟨by linarith, by linarith⟩

/-- Pointwise-hypothesis version: if `p(s) ≤ 0` for all `s ∈ [0, L]` under
`0 ≤ N ≤ (4 M / L³) σ(√M L)`, then `y(x) ≤ 0` and `0 ≤ y''(x)` for all `x ∈ [0, L]`. -/
theorem theorem_3_1_nonpos_of_forall {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_np : ∀ s ∈ Icc 0 L, p s ≤ 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    lessStiffAnalyticSol M N L p x ≤ 0 ∧
      0 ≤ iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x := by
  refine theorem_3_1_nonpos hM hL hN0 hN hp ?_ hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hp_np s (Ioo_subset_Icc_self hs)

end AnalyticSolSignPreservation

/-! ### Strict Interior Positivity for Nonzero Nonnegative Loads -/

section StrictInteriorPositivity

/-- For `0 < L` and `p ∈ L¹[0, L]` with `0 ≤ p` almost everywhere on `(0, L)`, `p` is not almost
everywhere zero on `(0, L)` if and only if `0 < ∫₀^L p(s) ds`. -/
theorem not_ae_eq_zero_iff_integral_pos {L : ℝ} (hL : 0 < L) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s) :
    ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0) ↔ 0 < ∫ s in 0..L, p s := by
  have hres : volume.restrict (Ioc 0 L) = volume.restrict (Ioo 0 L) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hp_oo : IntegrableOn p (Ioo 0 L) := hp.mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hL.le, hres]
  have hnn : 0 ≤ ∫ s in Ioo 0 L, p s := integral_nonneg_of_ae hp_nn
  rw [lt_iff_le_and_ne, and_iff_right hnn, ne_comm, Ne,
    integral_eq_zero_iff_of_nonneg_ae hp_nn hp_oo]

/-- Strict interior positivity and strict concavity: under `0 < M`, `0 < L`,
`0 ≤ N ≤ (4 M / L³) σ(√M L)`, `p ∈ L¹[0, L]`, `0 ≤ p` almost everywhere on `(0, L)`, and
`¬ (p =ᵐ 0)` on `(0, L)`, the analytical solution `y = lessStiffAnalyticSol M N L p` satisfies
`0 < y(x)` and `y''(x) < 0` for every interior point `x ∈ (0, L)`. -/
theorem lessStiffAnalyticSol_strict_pos_of_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ p s)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < lessStiffAnalyticSol M N L p x ∧
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x < 0 := by
  have hint_pos : 0 < ∫ s in 0..L, p s :=
    (not_ae_eq_zero_iff_integral_pos hL hp hp_nn).mp hp_ne
  let p_pos : ℝ → ℝ := fun s ↦ max (p s) 0
  have hp_pos_int : IntegrableOn p_pos (Icc 0 L) := hp.sup continuousOn_const.integrableOn_Icc
  have hp_pos_ae : p_pos =ᵐ[volume.restrict (Ioo 0 L)] p := by
    filter_upwards [hp_nn] with s hs
    exact max_eq_left hs
  have hp_pos_int_pos : 0 < ∫ s in 0..L, p_pos s := by
    have heq : ∫ s in 0..L, p_pos s = ∫ s in 0..L, p s := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integral_congr_ae hp_pos_ae
    rwa [heq]
  have hd2_neg : ∀ z ∈ Ioo 0 L,
      iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) z < 0 := fun z hz ↦ by
    have hzIcc : z ∈ Icc 0 L := Ioo_subset_Icc_self hz
    have hsqrt : 0 < √M := Real.sqrt_pos.mpr hM
    have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos hsqrt hL)
    have hxi : 0 < melanXi M L := melanXi_pos hM hL
    have hθ : 0 ≤ melanTheta M L z := melanTheta_nonneg hzIcc
    have hden_pos : 0 < 1 + N * melanZeta M L := one_add_mul_melanZeta_pos hM hL hN0
    have hgm_eq : greenMOp M L p_pos z = greenMOp M L p z := by
      rw [greenMOp_apply, greenMOp_apply, intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_of_le hL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [hp_pos_ae] with s hs
      rw [hs]
    have hgm_pos : 0 < greenMOp M L p z := by
      rw [← hgm_eq]
      exact greenMOp_pos_of_nonneg hL hM hp_pos_int (fun s _ ↦ le_max_right _ _) hp_pos_int_pos hz
    have hrhs_pos : 0 < (1 + N * melanZeta M L) * greenMOp M L p z := mul_pos hden_pos hgm_pos
    rw [rhs_kernel_decomp hL hp hzIcc] at hrhs_pos
    rw [lessStiff_deriv2_neg_iff_kernel_ineq hM hL hN0 hp hzIcc, double_integral_greenK hM hL,
      lhs_kernel_decomp hM hL hp hzIcc, rhs_kernel_decomp hL hp hzIcc]
    have hle_l := kernel_half_ineq_left hM hL hN0 hN hp hp_nn hzIcc
    have hle_r := kernel_half_ineq_right hM hL hN0 hN hp hp_nn hzIcc
    have hc1_pos : 0 < (N * melanZeta M L + 1) * Real.sinh (√M * (L - z)) /
        (√M * Real.sinh (√M * L)) :=
      div_pos (mul_pos (by linarith) (Real.sinh_pos_iff.mpr (mul_pos hsqrt (sub_pos.mpr hz.2))))
        (mul_pos hsqrt hsh)
    have hc2_pos : 0 < (N * melanZeta M L + 1) * Real.sinh (√M * z) /
        (√M * Real.sinh (√M * L)) :=
      div_pos (mul_pos (by linarith) (Real.sinh_pos_iff.mpr (mul_pos hsqrt hz.1)))
        (mul_pos hsqrt hsh)
    rcases lt_or_ge 0 (∫ s in 0..z, Real.sinh (√M * s) * p s) with hI1_pos | hI1_np
    · have hlt_l : (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
          (∫ s in 0..z, kernelWeight M L s * p s) <
          ((N * melanZeta M L + 1) * Real.sinh (√M * (L - z)) / (√M * Real.sinh (√M * L))) *
            (∫ s in 0..z, Real.sinh (√M * s) * p s) := by
        have hint_mono := kernelWeight_integral_le_left hM hL hzIcc hp hp_nn
        calc
          (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
              (∫ s in 0..z, kernelWeight M L s * p s)
            ≤ (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
                ((melanXi M L / (M * Real.sinh (√M * L))) *
                  ∫ s in 0..z, Real.sinh (√M * s) * p s) :=
            mul_le_mul_of_nonneg_left hint_mono (by positivity)
          _ = (N * melanTheta M L z / (M ^ 3 * Real.sinh (√M * L))) *
                ((melanXi M L / Real.sinh (√M * L)) *
                  ∫ s in 0..z, Real.sinh (√M * s) * p s) := by
            field_simp [hM.ne', hsh.ne']
          _ < ((N * melanZeta M L + 1) * Real.sinh (√M * (L - z)) / (melanXi M L * √M)) *
                ((melanXi M L / Real.sinh (√M * L)) *
                  ∫ s in 0..z, Real.sinh (√M * s) * p s) :=
            mul_lt_mul_of_pos_right (melan_coeff_strict_ineq_left hM hL hN0 hN hz)
              (mul_pos (div_pos hxi hsh) hI1_pos)
          _ = ((N * melanZeta M L + 1) * Real.sinh (√M * (L - z)) / (√M * Real.sinh (√M * L))) *
                (∫ s in 0..z, Real.sinh (√M * s) * p s) := by
            field_simp [hsqrt.ne', hsh.ne', hxi.ne']
      exact add_lt_add_of_lt_of_le hlt_l hle_r
    · have hterm1_np : ((N * melanZeta M L + 1) * Real.sinh (√M * (L - z)) /
          (√M * Real.sinh (√M * L))) * (∫ s in 0..z, Real.sinh (√M * s) * p s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc1_pos.le hI1_np
      have hterm2_pos : 0 < ((N * melanZeta M L + 1) * Real.sinh (√M * z) /
          (√M * Real.sinh (√M * L))) * (∫ s in z..L, Real.sinh (√M * (L - s)) * p s) := by
        linarith
      have hI2_pos : 0 < ∫ s in z..L, Real.sinh (√M * (L - s)) * p s :=
        pos_of_mul_pos_right hterm2_pos hc2_pos.le
      have hlt_r : (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
          (∫ s in z..L, kernelWeight M L s * p s) <
          ((N * melanZeta M L + 1) * Real.sinh (√M * z) / (√M * Real.sinh (√M * L))) *
            (∫ s in z..L, Real.sinh (√M * (L - s)) * p s) := by
        have hint_mono := kernelWeight_integral_le_right hM hL hzIcc hp hp_nn
        calc
          (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
              (∫ s in z..L, kernelWeight M L s * p s)
            ≤ (N * melanTheta M L z / (M ^ 2 * Real.sinh (√M * L))) *
                ((melanXi M L / (M * Real.sinh (√M * L))) *
                  ∫ s in z..L, Real.sinh (√M * (L - s)) * p s) :=
            mul_le_mul_of_nonneg_left hint_mono (by positivity)
          _ = (N * melanTheta M L z / (M ^ 3 * Real.sinh (√M * L))) *
                ((melanXi M L / Real.sinh (√M * L)) *
                  ∫ s in z..L, Real.sinh (√M * (L - s)) * p s) := by
            field_simp [hM.ne', hsh.ne']
          _ < ((N * melanZeta M L + 1) * Real.sinh (√M * z) / (melanXi M L * √M)) *
                ((melanXi M L / Real.sinh (√M * L)) *
                  ∫ s in z..L, Real.sinh (√M * (L - s)) * p s) :=
            mul_lt_mul_of_pos_right (melan_coeff_strict_ineq_right hM hL hN0 hN hz)
              (mul_pos (div_pos hxi hsh) hI2_pos)
          _ = ((N * melanZeta M L + 1) * Real.sinh (√M * z) / (√M * Real.sinh (√M * L))) *
                (∫ s in z..L, Real.sinh (√M * (L - s)) * p s) := by
            field_simp [hsqrt.ne', hsh.ne', hxi.ne']
      exact add_lt_add_of_le_of_lt hle_l hlt_r
  refine ⟨?_, hd2_neg x hx⟩
  let y := lessStiffAnalyticSol M N L p
  have hy_dk : InDomainDK L y := lessStiffAnalyticSol_inDomainDK hM hL hp
  have hf_cont : ContinuousOn (opK0 L y) (Icc 0 L) := by
    rw [opK0_def]
    exact (memW21Icc_iff.mp (inDomainD0_iff.mp (hy_dk.inDomainD0_deriv2 hL)).1).1.continuousOn.neg
  have hf_nn : ∀ s ∈ Icc 0 L, 0 ≤ opK0 L y s := fun s hs ↦ by
    rw [opK0_apply]
    linarith [(theorem_3_1_nonneg hM hL hN0 hN hp hp_nn hs).2]
  have hf_int_pos : 0 < ∫ s in 0..L, opK0 L y s :=
    intervalIntegral.integral_pos hL hf_cont (fun s hs ↦ hf_nn s (Ioc_subset_Icc_self hs))
      ⟨L / 2, ⟨by linarith, by linarith⟩, by
        rw [opK0_apply]; linarith [hd2_neg (L / 2) ⟨by linarith, by linarith⟩]⟩
  rw [show lessStiffAnalyticSol M N L p x = y x from rfl,
    eq_green0Op_opK0 hL (hy_dk.inDomainD0 hL.le) (Ioo_subset_Icc_self hx)]
  exact green0Op_pos_of_nonneg hL hf_cont.integrableOn_Icc hf_nn hf_int_pos hx

/-- Dual strict interior negativity: under `0 < M`, `0 < L`, `0 ≤ N ≤ (4 M / L³) σ(√M L)`,
`p ∈ L¹[0, L]`, `p ≤ 0` almost everywhere on `(0, L)`, and `¬ (p =ᵐ 0)` on `(0, L)`, the
analytical solution `y = lessStiffAnalyticSol M N L p` satisfies `y(x) < 0` and `0 < y''(x)` for
every interior point `x ∈ (0, L)`. -/
theorem lessStiffAnalyticSol_strict_neg_of_nonpos {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hN0 : 0 ≤ N) (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {p : ℝ → ℝ}
    (hp : IntegrableOn p (Icc 0 L)) (hp_np : ∀ᵐ s ∂volume.restrict (Ioo 0 L), p s ≤ 0)
    (hp_ne : ¬ (p =ᵐ[volume.restrict (Ioo 0 L)] 0)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    lessStiffAnalyticSol M N L p x < 0 ∧
      0 < iteratedDerivWithin 2 (lessStiffAnalyticSol M N L p) (Icc 0 L) x := by
  have hq : IntegrableOn (fun s ↦ -p s) (Icc 0 L) := hp.neg
  have hq_nn : ∀ᵐ s ∂volume.restrict (Ioo 0 L), 0 ≤ -p s := by
    filter_upwards [hp_np] with s hs
    linarith
  have hq_ne : ¬ ((fun s ↦ -p s) =ᵐ[volume.restrict (Ioo 0 L)] 0) := fun h0 ↦
    hp_ne (by
      filter_upwards [h0] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      linarith)
  obtain ⟨h1, h2⟩ := lessStiffAnalyticSol_strict_pos_of_nonneg hM hL hN0 hN hq hq_nn hq_ne hx
  have hfun_neg : lessStiffAnalyticSol M N L (fun s ↦ -p s) =
      fun z ↦ -lessStiffAnalyticSol M N L p z :=
    funext (lessStiffAnalyticSol_neg M N L p)
  rw [hfun_neg] at h1 h2
  rw [iteratedDerivWithin_neg_Icc] at h2
  exact ⟨by linarith, by linarith⟩

end StrictInteriorPositivity

/-! ### Maximum Principles for the Operator `opG` -/

section OperatorMaximumPrinciple

/-- For `w ∈ MemW41Icc L` (`0 < L`), `opG M N L w` is integrable on `[0, L]`. -/
theorem MemW41Icc.integrableOn_opG {M N L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : MemW41Icc L w) :
    IntegrableOn (opG M N L w) (Icc 0 L) := by
  have h4 : IntegrableOn (iteratedDerivWithin 4 w (Icc 0 L)) (Icc 0 L) :=
    hw.integrableOn_deriv4 hL.le
  have hd2_cont : ContinuousOn (iteratedDerivWithin 2 w (Icc 0 L)) (Icc 0 L) :=
    (memW21Icc_iff.mp (hw.memW21Icc_deriv2 hL)).1.continuousOn
  have h2 : IntegrableOn (fun x ↦ M * iteratedDerivWithin 2 w (Icc 0 L) x) (Icc 0 L) :=
    (hd2_cont.const_mul M).integrableOn_Icc
  have h0 : IntegrableOn (fun _ : ℝ ↦ N * ∫ t in 0..L, w t) (Icc 0 L) :=
    continuousOn_const.integrableOn_Icc
  exact ((h4.sub h2).add h0).congr_fun (fun x _ ↦ (opG_apply M N L w x).symm) measurableSet_Icc

/-- For `w ∈ InDomainDK L` (`0 < L`), `opG M N L w` is integrable on `[0, L]`. -/
theorem InDomainDK.integrableOn_opG {M N L : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : InDomainDK L w) :
    IntegrableOn (opG M N L w) (Icc 0 L) :=
  (inDomainDK_iff.mp hw).1.integrableOn_opG hL

/-- Left inversion on `InDomainDK L`: whenever `0 < M`, `0 < L`, `1 + N * melanZeta M L ≠ 0`,
and `w ∈ InDomainDK L`, `w` agrees on `[0, L]` with `lessStiffAnalyticSol M N L (opG M N L w)`. -/
theorem eqOn_lessStiffAnalyticSol_opG {M N L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hden : 1 + N * melanZeta M L ≠ 0) {w : ℝ → ℝ} (hw : InDomainDK L w) :
    EqOn w (lessStiffAnalyticSol M N L (opG M N L w)) (Icc 0 L) :=
  eqOn_lessStiffAnalyticSol_of_isLessStiffSol hM hL hden (hw.integrableOn_opG hL)
    (isLessStiffSol_iff.mpr ⟨hw, Eventually.of_forall fun _ ↦ rfl⟩)

/-- Maximum principle for `opG M N L` on `InDomainDK L`: under `0 < M`, `0 < L`, and
`0 ≤ N ≤ (4 M / L³) σ(√M L)`, if `w ∈ InDomainDK L` satisfies `0 ≤ (G w)(x)` almost everywhere on
`(0, L)`, then `0 ≤ w(x)` and `w''(x) ≤ 0` for all `x ∈ [0, L]`. -/
theorem opG_maximum_principle_nonneg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {w : ℝ → ℝ} (hw : InDomainDK L w)
    (hop : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ opG M N L w x) {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 ≤ w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x ≤ 0 := by
  have heq := eqOn_lessStiffAnalyticSol_opG hM hL (one_add_mul_melanZeta_pos hM hL hN0).ne' hw
  rw [heq hx, iteratedDerivWithin_congr heq hx]
  exact theorem_3_1_nonneg hM hL hN0 hN (hw.integrableOn_opG hL) hop hx

/-- Dual minimum principle for `opG M N L` on `InDomainDK L`: under `0 < M`, `0 < L`, and
`0 ≤ N ≤ (4 M / L³) σ(√M L)`, if `w ∈ InDomainDK L` satisfies `(G w)(x) ≤ 0` almost everywhere on
`(0, L)`, then `w(x) ≤ 0` and `0 ≤ w''(x)` for all `x ∈ [0, L]`. -/
theorem opG_maximum_principle_nonpos {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {w : ℝ → ℝ} (hw : InDomainDK L w)
    (hop : ∀ᵐ x ∂volume.restrict (Ioo 0 L), opG M N L w x ≤ 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    w x ≤ 0 ∧ 0 ≤ iteratedDerivWithin 2 w (Icc 0 L) x := by
  have heq := eqOn_lessStiffAnalyticSol_opG hM hL (one_add_mul_melanZeta_pos hM hL hN0).ne' hw
  rw [heq hx, iteratedDerivWithin_congr heq hx]
  exact theorem_3_1_nonpos hM hL hN0 hN (hw.integrableOn_opG hL) hop hx

/-- Strict interior maximum principle for `opG M N L` on `InDomainDK L`: under `0 < M`, `0 < L`,
and `0 ≤ N ≤ (4 M / L³) σ(√M L)`, if `w ∈ InDomainDK L` satisfies `0 ≤ (G w)(x)` almost
everywhere on `(0, L)` and `G w` is not almost everywhere zero on `(0, L)`, then `0 < w(x)` and
`w''(x) < 0` for all `x ∈ (0, L)`. -/
theorem opG_strict_maximum_principle_pos {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {w : ℝ → ℝ} (hw : InDomainDK L w)
    (hop : ∀ᵐ x ∂volume.restrict (Ioo 0 L), 0 ≤ opG M N L w x)
    (hop_ne : ¬ (opG M N L w =ᵐ[volume.restrict (Ioo 0 L)] 0)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    0 < w x ∧ iteratedDerivWithin 2 w (Icc 0 L) x < 0 := by
  have heq := eqOn_lessStiffAnalyticSol_opG hM hL (one_add_mul_melanZeta_pos hM hL hN0).ne' hw
  rw [heq (Ioo_subset_Icc_self hx), iteratedDerivWithin_congr heq (Ioo_subset_Icc_self hx)]
  exact lessStiffAnalyticSol_strict_pos_of_nonneg hM hL hN0 hN (hw.integrableOn_opG hL) hop
    hop_ne hx

/-- Dual strict interior minimum principle for `opG M N L` on `InDomainDK L`: under `0 < M`,
`0 < L`, and `0 ≤ N ≤ (4 M / L³) σ(√M L)`, if `w ∈ InDomainDK L` satisfies `(G w)(x) ≤ 0` almost
everywhere on `(0, L)` and `G w` is not almost everywhere zero on `(0, L)`, then `w(x) < 0` and
`0 < w''(x)` for all `x ∈ (0, L)`. -/
theorem opG_strict_maximum_principle_neg {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N)
    (hN : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) {w : ℝ → ℝ} (hw : InDomainDK L w)
    (hop : ∀ᵐ x ∂volume.restrict (Ioo 0 L), opG M N L w x ≤ 0)
    (hop_ne : ¬ (opG M N L w =ᵐ[volume.restrict (Ioo 0 L)] 0)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    w x < 0 ∧ 0 < iteratedDerivWithin 2 w (Icc 0 L) x := by
  have heq := eqOn_lessStiffAnalyticSol_opG hM hL (one_add_mul_melanZeta_pos hM hL hN0).ne' hw
  rw [heq (Ioo_subset_Icc_self hx), iteratedDerivWithin_congr heq (Ioo_subset_Icc_self hx)]
  exact lessStiffAnalyticSol_strict_neg_of_nonpos hM hL hN0 hN (hw.integrableOn_opG hL) hop
    hop_ne hx

end OperatorMaximumPrinciple

/-! ### Dimensionless Threshold Equivalence and Unconditional Constant-Load Positivity -/

section ThresholdRemarks

/-- For `0 < M` and `0 < L`, the uniform maximum-principle condition
`0 ≤ N ∧ N ≤ (4 M / L³) σ(√M L)` is equivalent to the dimensionless form
`0 ≤ N ∧ N ≤ (4 / L⁵) (√M L)² σ(√M L)`. -/
theorem remark_3_1_sigma_cond_iff {M N L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    (0 ≤ N ∧ N ≤ 4 * M / L ^ 3 * melanSigma (√M * L)) ↔
      (0 ≤ N ∧ N ≤ 4 / L ^ 5 * (√M * L) ^ 2 * melanSigma (√M * L)) := by
  rw [four_mul_div_cube_melanSigma hM.le hL.ne', mul_assoc]

/-- Under any uniform positive constant live load `c₀ > 0` (`0 < M`, `0 < L`, `0 ≤ N`, without
requiring `N ≤ (4 M / L³) σ(√M L)`), `lessStiffAnalyticSol M N L (fun _ ↦ c₀)` solves the
linearized nonlocal problem and satisfies `0 ≤ y(x)`, `y''(x) ≤ 0` on `[0, L]` as well as strict
interior positivity `0 < y(x)` and strict concavity `y''(x) < 0` on `(0, L)`. -/
theorem remark_3_2_const_load_pos_without_sigma_cond {M N L c₀ : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hN0 : 0 ≤ N) (hc₀ : 0 < c₀) :
    IsLessStiffSol M N L (fun _ ↦ c₀) (lessStiffAnalyticSol M N L (fun _ ↦ c₀)) ∧
      (∀ x ∈ Icc 0 L,
        0 ≤ lessStiffAnalyticSol M N L (fun _ ↦ c₀) x ∧
          iteratedDerivWithin 2 (lessStiffAnalyticSol M N L (fun _ ↦ c₀)) (Icc 0 L) x ≤ 0) ∧
      (∀ x ∈ Ioo 0 L,
        0 < lessStiffAnalyticSol M N L (fun _ ↦ c₀) x ∧
          iteratedDerivWithin 2 (lessStiffAnalyticSol M N L (fun _ ↦ c₀)) (Icc 0 L) x < 0) := by
  have hden_pos : 0 < 1 + N * melanZeta M L := one_add_mul_melanZeta_pos hM hL hN0
  have hc_pos : 0 < c₀ / (1 + N * melanZeta M L) := div_pos hc₀ hden_pos
  have hsh : 0 < Real.sinh (√M * L) := Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hM) hL)
  have hp_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Icc 0 L) := continuousOn_const.integrableOn_Icc
  refine ⟨isLessStiffSol_lessStiffAnalyticSol hM hL hden_pos.ne' hp_int, ?_, ?_⟩
  · intro x hx
    constructor
    · rw [lessStiffAnalyticSol_const hM hL hden_pos.ne' c₀ x]
      exact mul_nonneg hc_pos.le
        (intervalIntegral.integral_nonneg hL.le fun s hs ↦ greenK_nonneg hM hL hx hs)
    · rw [iteratedDerivWithin_two_lessStiffAnalyticSol_const hM hL hden_pos.ne' c₀ hx,
        integral_greenM_right hL hM hx, ← melanTheta_def]
      have hgm_nn : 0 ≤ melanTheta M L x / (M * Real.sinh (√M * L)) :=
        div_nonneg (melanTheta_nonneg hx) (mul_pos hM hsh).le
      nlinarith
  · intro x hx
    have hxIcc : x ∈ Icc 0 L := Ioo_subset_Icc_self hx
    constructor
    · rw [lessStiffAnalyticSol_const hM hL hden_pos.ne' c₀ x]
      have hgk_cont : ContinuousOn (greenK M L x) (Icc 0 L) :=
        ((continuous_uncurry_greenK M L).comp (Continuous.prodMk_right x)).continuousOn
      have hgk_pos : 0 < ∫ s in 0..L, greenK M L x s :=
        intervalIntegral.integral_pos hL hgk_cont
          (fun s hs ↦ greenK_nonneg hM hL hxIcc (Ioc_subset_Icc_self hs))
          ⟨L / 2, ⟨by linarith, by linarith⟩, greenK_pos hM hL hx ⟨by linarith, by linarith⟩⟩
      exact mul_pos hc_pos hgk_pos
    · rw [iteratedDerivWithin_two_lessStiffAnalyticSol_const hM hL hden_pos.ne' c₀ hxIcc,
        integral_greenM_right hL hM hxIcc, ← melanTheta_def]
      have hgm_pos : 0 < melanTheta M L x / (M * Real.sinh (√M * L)) :=
        div_pos (melanTheta_pos hM hx) (mul_pos hM hsh)
      nlinarith

end ThresholdRemarks

end Papers.arxiv_2512_24915

end
