module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.BallisticKernel
public import Papers.arxiv_2501_02240.LaplaceFourierODE
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Ballistic Laplace–Fourier Asymptotics (`\gamma > 1/2`, `\mu = 0`)

Establishes the small-`\epsilon` convergence in the slow-adaptation ballistic regime
(`\gamma > 1/2`, `\mu = 0`) for the transfer kernel `tildeHatKernel` and the macroscopic
Laplace–Fourier density `tildeHatRhoEps` to `2 \hat{\rho}_{\mathrm{in}}(\xi) s^{-1}`
`H(s^{-1} \xi)` (Theorem 3.1(a), `\S4.2.1`).

## Main declarations

- `Papers.«arxiv-2501.02240».tendsto_tildeHatKernel_ballistic`: convergence of `tildeHatKernel`
  as `\epsilon \to 0^+` for `\gamma > 1/2`, `\mu = 0` (`\eqref{transportasy}`, `\eqref{Hrho}`).
- `Papers.«arxiv-2501.02240».tendsto_tildeHatRhoEps_ballistic`: convergence of `tildeHatRhoEps`
  as `\epsilon \to 0^+` for `\gamma > 1/2`, `\mu = 0`.

## Source correspondence

In `main.tex`:
- Theorem 3.1(a), `\S4.2.1`, `\eqref{transportasy}`, `\eqref{Hrho}`:
  `tendsto_tildeHatKernel_ballistic`, `tendsto_tildeHatRhoEps_ballistic`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma freqParam_ballistic_eq {d : ℕ} {eps s : ℝ}
    (xi : Vec d) (v : VelocitySpace d) :
    freqParam eps 0 s xi v = (eps : ℂ) * ((s : ℂ) + Complex.I * ⟪xi, (v : Vec d)⟫) := by
  rw [freqParam_def, add_zero, Real.rpow_one]; push_cast; ring

private lemma nuRoot_rescaled {d : ℕ} {eps gamma s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) (xi : Vec d) (v : Vec d) :
    let r : ℝ := Real.sqrt eps
    let u : ℝ := eps ^ (gamma - 1 / 2)
    let w₀ : ℂ := (s : ℂ) + Complex.I * ⟪xi, v⟫
    nuRoot eps gamma ((eps : ℂ) * w₀) =
      (r : ℂ) * (((u : ℂ) + Complex.sqrt ((u : ℂ) ^ 2 + 4 * w₀)) / 2) := by
  intro r u w₀
  have hr : 0 < r := Real.sqrt_pos.mpr heps
  have hr2 : r ^ 2 = eps := Real.sq_sqrt heps.le
  have hpu : eps ^ gamma = r * u := by
    dsimp [r, u]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add heps]; ring_nf
  have harg : (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * ((eps : ℂ) * w₀) =
      ((r ^ 2 : ℝ) : ℂ) * ((u : ℂ) ^ 2 + 4 * w₀) := by
    rw [hpu, mul_pow, ← hr2]; push_cast; ring
  have hre : 0 < ((u : ℂ) ^ 2 + 4 * w₀).re := by
    simp only [w₀, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg u]
  rw [nuRoot_def, harg, sqrt_mul_of_pos (pow_pos hr 2) hre, Real.sqrt_sq hr.le, hpu]
  push_cast; ring

private lemma sqrt_four_add_re_ge {s : ℝ} (hs : 0 < s) (w₀ : ℂ) (hw₀ : w₀.re = s) (u : ℝ) :
    2 * Real.sqrt s ≤ (Complex.sqrt ((u : ℂ) ^ 2 + 4 * w₀)).re := by
  set w : ℂ := Complex.sqrt ((u : ℂ) ^ 2 + 4 * w₀)
  have hw_sq : w ^ 2 = (u : ℂ) ^ 2 + 4 * w₀ := Complex.sq_sqrt _
  have hre : w.re ^ 2 - w.im ^ 2 = u ^ 2 + 4 * s := by
    have h := congrArg Complex.re hw_sq
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, hw₀] at h
    linarith
  have hsq : (2 * Real.sqrt s) ^ 2 ≤ w.re ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hs.le]; nlinarith [sq_nonneg u, sq_nonneg w.im]
  nlinarith [Complex.sqrt_re_nonneg ((u : ℂ) ^ 2 + 4 * w₀), Real.sqrt_nonneg s]

private lemma diff_re_ge_half {eps gamma : ℝ} (heps : 0 < eps) (hp : eps ^ gamma ≤ 1)
    {z : ℂ} (hz : 0 < z.re) :
    (1 / 2 : ℝ) ≤
      (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)).re := by
  set w1 := Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))
  have hw1_sq : w1 ^ 2 = ((eps ^ gamma : ℝ) : ℂ) ^ 2 + 4 * (1 + z) := by
    dsimp [w1]; rw [Complex.sq_sqrt]; push_cast; rfl
  have hre : w1.re ^ 2 - w1.im ^ 2 = (eps ^ gamma) ^ 2 + 4 * (1 + z.re) := by
    have h := congrArg Complex.re hw1_sq
    simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re] at h
    linarith
  have hw1_ge : 2 ≤ w1.re := by
    have h4 : (2 : ℝ) ^ 2 ≤ w1.re ^ 2 := by nlinarith [sq_nonneg (eps ^ gamma), sq_nonneg w1.im]
    nlinarith [Complex.sqrt_re_nonneg ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + z))]
  have hnu := nuRoot_re_gt_eps_rpow (eps := eps) (gamma := gamma) heps hz
  have hlam : -(lambdaRoot eps gamma z).re = (eps ^ gamma + w1.re) / 2 := by
    rw [lambdaRoot_def]
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    change -(-(eps ^ gamma + w1.re) / 2) = _
    ring
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  linarith

private lemma norm_csqrt_le {w : ℂ} {M : ℝ} (hM : 0 ≤ M) (hw : ‖w‖ ≤ M) :
    ‖Complex.sqrt w‖ ≤ Real.sqrt M := by
  have hsq : ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by rw [← norm_pow, Complex.sq_sqrt]
  nlinarith [norm_nonneg (Complex.sqrt w), Real.sqrt_nonneg M, Real.sq_sqrt hM]

private lemma tendsto_rpow_pos_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun eps : ℝ ↦ eps ^ a) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using
    (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds

/-- Convergence of the Laplace–Fourier transfer kernel `tildeHatKernel` in the ballistic regime
`\gamma > 1/2`, `\mu = 0` (`\eqref{transportasy}`, `\eqref{Hrho}`). -/
theorem tendsto_tildeHatKernel_ballistic {d : ℕ} [NeZero d] {gamma s : ℝ}
    (hgamma : 1 / 2 < gamma) (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ tildeHatKernel eps gamma 0 s xi) (𝓝[>] 0)
      (𝓝 (2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi))) := by
  let w₀ : VelocitySpace d → ℂ := fun v ↦ (s : ℂ) + Complex.I * ⟪xi, (v : Vec d)⟫
  let g₁ : ℝ → VelocitySpace d → ℂ := fun eps v ↦
    (-lambdaRoot eps gamma (freqParam eps 0 s xi v) *
      (nuRoot eps gamma (freqParam eps 0 s xi v) -
        lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  let g₂ : ℝ → VelocitySpace d → ℂ := fun eps v ↦
    (nuRoot eps gamma (freqParam eps 0 s xi v) *
      (nuRoot eps gamma (freqParam eps 0 s xi v) -
        lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  let nuS : ℝ → VelocitySpace d → ℂ := fun eps v ↦
    (((eps ^ (gamma - 1 / 2) : ℝ) : ℂ) +
      Complex.sqrt ((((eps ^ (gamma - 1 / 2)) : ℝ) : ℂ) ^ 2 + 4 * w₀ v)) / 2
  have hw₀_re : ∀ v, (w₀ v).re = s := fun v ↦ by simp [w₀]
  have hw₀_norm : ∀ v : VelocitySpace d, ‖w₀ v‖ ≤ s + ‖xi‖ := fun v ↦ by
    have hv1 : ‖(v : Vec d)‖ = 1 := by simp
    have hin : |⟪xi, (v : Vec d)⟫| ≤ ‖xi‖ := by
      simpa [hv1] using abs_real_inner_le_norm xi (v : Vec d)
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, norm_mul, Complex.norm_I,
      one_mul]
    linarith
  have hnuS_re : ∀ {eps : ℝ}, 0 < eps → ∀ v, Real.sqrt s ≤ (nuS eps v).re :=
    fun {eps} heps v ↦ by
      dsimp [nuS]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
      have hp : 0 ≤ eps ^ (gamma - 1 / 2) := rpow_nonneg heps.le _
      linarith [sqrt_four_add_re_ge hs (w₀ v) (hw₀_re v) (eps ^ (gamma - 1 / 2))]
  have hnu_eq : ∀ {eps : ℝ}, 0 < eps → ∀ v : VelocitySpace d,
      nuRoot eps gamma (freqParam eps 0 s xi v) = (Real.sqrt eps : ℂ) * nuS eps v :=
    fun heps v ↦ by
      rw [freqParam_ballistic_eq xi v]; exact nuRoot_rescaled heps hs xi (v : Vec d)
  have hnum_meas : ∀ᶠ eps in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun v : VelocitySpace d ↦
      (Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v)) (velocityMeasure d) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact (continuous_const.mul ((continuous_inv_neg_lambdaRoot_mul_diff heps hs xi).add
      (continuous_inv_nuRoot_mul_diff heps hs xi))).aestronglyMeasurable
  have hden_meas : ∀ᶠ eps in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun v : VelocitySpace d ↦
      (1 - g₁ eps v) / (Real.sqrt eps : ℂ)) (velocityMeasure d) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact ((continuous_const.sub
      (continuous_inv_neg_lambdaRoot_mul_diff heps hs xi)).div_const _).aestronglyMeasurable
  set C_num : ℝ := 1 + 2 * (Real.sqrt s)⁻¹
  have hnum_bound : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂velocityMeasure d,
      ‖(Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v)‖ ≤ C_num := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps ⟨heps, heps1⟩
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have hg1 : ‖g₁ eps v‖ ≤ 1 :=
      (norm_inv_neg_lambdaRoot_mul_diff_lt_one heps (freqParam_re_pos heps hs xi v)).le
    have hr_le : Real.sqrt eps ≤ 1 := Real.sqrt_le_one.mpr heps1.le
    have hr1 : ‖(Real.sqrt eps : ℂ) * g₁ eps v‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hr_le hg1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hnuS_norm : Real.sqrt s ≤ ‖nuS eps v‖ :=
      (hnuS_re heps v).trans (Complex.re_le_norm _)
    have hp_le : eps ^ gamma ≤ 1 := Real.rpow_le_one heps.le heps1.le (by linarith)
    have hdiff_norm : (1 / 2 : ℝ) ≤ ‖nuRoot eps gamma (freqParam eps 0 s xi v) -
        lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)‖ :=
      (diff_re_ge_half heps hp_le (freqParam_re_pos heps hs xi v)).trans (Complex.re_le_norm _)
    have hnu_pos : Real.sqrt s / 2 ≤ ‖nuS eps v‖ *
        ‖nuRoot eps gamma (freqParam eps 0 s xi v) -
          lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)‖ := by
      nlinarith [Real.sqrt_nonneg s]
    have hr2 : ‖(Real.sqrt eps : ℂ) * g₂ eps v‖ ≤ 2 * (Real.sqrt s)⁻¹ := by
      have hrg2 : (Real.sqrt eps : ℂ) * g₂ eps v = (nuS eps v *
          (nuRoot eps gamma (freqParam eps 0 s xi v) -
            lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ := by
        dsimp [g₂]; rw [hnu_eq heps v]
        have hrn : (Real.sqrt eps : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heps).ne'
        have hns : nuS eps v ≠ 0 := fun h0 ↦ by
          have := hnuS_re heps v; rw [h0, Complex.zero_re] at this; linarith [Real.sqrt_pos.mpr hs]
        have hd : nuRoot eps gamma (freqParam eps 0 s xi v) -
            lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ) ≠ 0 :=
          nuRoot_sub_lambdaRoot_sub_ne_zero heps (freqParam_re_pos heps hs xi v)
        field_simp [hrn, hns, hd]
      rw [hrg2, norm_inv, norm_mul]
      exact (inv_anti₀ (half_pos (Real.sqrt_pos.mpr hs)) hnu_pos).trans_eq (by ring)
    rw [mul_add]; exact (norm_add_le _ _).trans (by linarith)
  have hid_sub : ∀ {eps : ℝ}, 0 < eps → ∀ v : VelocitySpace d,
      (1 - g₁ eps v) / (Real.sqrt eps : ℂ) =
        g₁ eps v * (nuRoot eps gamma (freqParam eps 0 s xi v) -
          lambdaRoot eps gamma (freqParam eps 0 s xi v)) * w₀ v / nuS eps v := fun {eps} heps v ↦ by
    have hz : 0 < (freqParam eps 0 s xi v).re := freqParam_re_pos heps hs xi v
    set z := freqParam eps 0 s xi v
    set q := (nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z
    have h1qz_ne : 1 + q * z ≠ 0 := by
      dsimp [q, z]; rw [← neg_lambdaRoot_mul_diff_eq heps hz]
      exact mul_ne_zero (neg_ne_zero.mpr (lambdaRoot_ne_zero heps hz))
        (nuRoot_sub_lambdaRoot_sub_ne_zero heps hz)
    have hg1_eq : g₁ eps v = (1 + q * z)⁻¹ := inv_neg_lambdaRoot_mul_diff_eq heps hz
    have h1_eq : 1 - g₁ eps v = g₁ eps v * q * z := by
      rw [hg1_eq]; field_simp [h1qz_ne]; ring
    have hrn : (Real.sqrt eps : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heps).ne'
    have hns : nuS eps v ≠ 0 := fun h0 ↦ by
      have := hnuS_re heps v; rw [h0, Complex.zero_re] at this; linarith [Real.sqrt_pos.mpr hs]
    have hfac : z / (nuRoot eps gamma z * (Real.sqrt eps : ℂ)) = w₀ v / nuS eps v := by
      rw [hnu_eq heps v]
      have hz_eq : z = (Real.sqrt eps : ℂ) ^ 2 * w₀ v := by
        dsimp [z, w₀]; rw [freqParam_ballistic_eq xi v, ← Complex.ofReal_pow, Real.sq_sqrt heps.le]
      rw [hz_eq]; field_simp [hrn, hns]
    calc (1 - g₁ eps v) / (Real.sqrt eps : ℂ)
        = g₁ eps v * (nuRoot eps gamma z - lambdaRoot eps gamma z) *
            (z / (nuRoot eps gamma z * (Real.sqrt eps : ℂ))) := by
          rw [h1_eq]; dsimp [q]; ring
      _ = g₁ eps v * (nuRoot eps gamma z - lambdaRoot eps gamma z) * (w₀ v / nuS eps v) := by
          rw [hfac]
      _ = g₁ eps v * (nuRoot eps gamma z - lambdaRoot eps gamma z) * w₀ v / nuS eps v := by ring
  set C_den : ℝ :=
    (1 + (Real.sqrt (1 + 4 * (1 + s + ‖xi‖)) + Real.sqrt (1 + 4 * (s + ‖xi‖))) / 2) *
      (s + ‖xi‖) / Real.sqrt s
  have hden_bound : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂velocityMeasure d,
      ‖(1 - g₁ eps v) / (Real.sqrt eps : ℂ)‖ ≤ C_den := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with eps ⟨heps, heps1⟩
    refine Filter.Eventually.of_forall fun v ↦ ?_
    have hz : 0 < (freqParam eps 0 s xi v).re := freqParam_re_pos heps hs xi v
    have hp_le : eps ^ gamma ≤ 1 := Real.rpow_le_one heps.le heps1.le (by linarith)
    have hzn : ‖freqParam eps 0 s xi v‖ ≤ s + ‖xi‖ := by
      rw [freqParam_ballistic_eq xi v, norm_mul, Complex.norm_real, Real.norm_of_nonneg heps.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) heps1.le).trans (hw₀_norm v)
    have hnd : ‖nuRoot eps gamma (freqParam eps 0 s xi v) -
        lambdaRoot eps gamma (freqParam eps 0 s xi v)‖ ≤
        1 + (Real.sqrt (1 + 4 * (1 + s + ‖xi‖)) + Real.sqrt (1 + 4 * (s + ‖xi‖))) / 2 := by
      rw [nuRoot_def, lambdaRoot_def, show
        (((eps ^ gamma : ℝ) : ℂ) +
            Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps 0 s xi v)) / 2 -
          (-(((eps ^ gamma : ℝ) : ℂ) +
            Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps 0 s xi v))) / 2) =
        ((eps ^ gamma : ℝ) : ℂ) +
          (Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps 0 s xi v)) +
            Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps 0 s xi v)) / 2 by
        ring]
      have hp_norm : ‖((eps ^ gamma : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (rpow_nonneg heps.le _)]; exact hp_le
      have hp2_norm : ‖(((eps ^ gamma) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [rpow_nonneg heps.le gamma]
      have hs1 : ‖Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps 0 s xi v))‖ ≤
          Real.sqrt (1 + 4 * (1 + s + ‖xi‖)) := by
        refine norm_csqrt_le (by positivity) ((norm_add_le _ _).trans ?_)
        rw [norm_mul, Complex.norm_ofNat]
        have h1z : ‖(1 : ℂ) + freqParam eps 0 s xi v‖ ≤ 1 + s + ‖xi‖ :=
          (norm_add_le (1 : ℂ) (freqParam eps 0 s xi v)).trans (by rw [norm_one]; linarith)
        linarith
      have hs2 : ‖Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps 0 s xi v)‖ ≤
          Real.sqrt (1 + 4 * (s + ‖xi‖)) := by
        refine norm_csqrt_le (by positivity) ((norm_add_le _ _).trans ?_)
        rw [norm_mul, Complex.norm_ofNat]; linarith
      have hdiv :
          ‖(Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps 0 s xi v)) +
            Complex.sqrt ((((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * freqParam eps 0 s xi v)) / 2‖ ≤
          (Real.sqrt (1 + 4 * (1 + s + ‖xi‖)) + Real.sqrt (1 + 4 * (s + ‖xi‖))) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right
          ((norm_add_le _ _).trans (add_le_add hs1 hs2)) (by norm_num)
      exact (norm_add_le _ _).trans (add_le_add hp_norm hdiv)
    have hg1 : ‖g₁ eps v‖ ≤ 1 := (norm_inv_neg_lambdaRoot_mul_diff_lt_one heps hz).le
    rw [hid_sub heps v, norm_div, norm_mul, norm_mul]
    refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr hs)
      ((hnuS_re heps v).trans (Complex.re_le_norm _))
    exact mul_le_mul ((mul_le_mul hg1 hnd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (hw₀_norm v) (norm_nonneg _) (by positivity)
  have hpt_lam : ∀ v : VelocitySpace d,
      Tendsto (fun eps ↦ lambdaRoot eps gamma (freqParam eps 0 s xi v)) (𝓝[>] 0) (𝓝 (-1)) := by
    intro v
    have hp0 : Tendsto (fun eps : ℝ ↦ ((eps ^ gamma : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rpow_pos_of_pos (by linarith))
    have hfp0 : Tendsto (fun eps : ℝ ↦ freqParam eps 0 s xi v) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun eps : ℝ ↦ (eps : ℂ) * w₀ v := by fun_prop
      have ht : Tendsto (fun eps : ℝ ↦ (eps : ℂ) * w₀ v) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with eps (_ : 0 < eps)
      exact (freqParam_ballistic_eq xi v).symm
    have harg : Tendsto (fun eps : ℝ ↦
        (((eps ^ gamma) ^ 2 : ℝ) : ℂ) + 4 * (1 + freqParam eps 0 s xi v)) (𝓝[>] 0) (𝓝 4) := by
      have hp2 : Tendsto (fun eps : ℝ ↦ (((eps ^ gamma) ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using hp0.pow 2
      simpa using hp2.add ((tendsto_const_nhds (x := (4 : ℂ))).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).add hfp0))
    have hsqrt := (Complex.continuousAt_sqrt
      (Or.inl (by norm_num : (0 : ℝ) ≤ (4 : ℂ).re))).tendsto.comp harg
    rw [show Complex.sqrt (4 : ℂ) = 2 by
      have hsq : Complex.sqrt (4 : ℂ) ^ 2 = 2 ^ 2 := by rw [Complex.sq_sqrt]; norm_num
      have hre : 0 ≤ (Complex.sqrt (4 : ℂ)).re := Complex.sqrt_re_nonneg 4
      have hmul : (Complex.sqrt (4 : ℂ) - 2) * (Complex.sqrt (4 : ℂ) + 2) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hmul with h | h
      · exact sub_eq_zero.mp h
      · exfalso
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at this
        linarith] at hsqrt
    have hres := ((hp0.add hsqrt).neg).div_const (2 : ℂ)
    rw [show -(0 + (2 : ℂ)) / 2 = -1 by ring] at hres
    refine hres.congr fun eps ↦ (lambdaRoot_def _ _ _).symm
  have hpt_nuS : ∀ v : VelocitySpace d,
      Tendsto (fun eps ↦ nuS eps v) (𝓝[>] 0) (𝓝 (Complex.sqrt (w₀ v))) := by
    intro v
    have hu0 : Tendsto (fun eps : ℝ ↦ ((eps ^ (gamma - 1 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_rpow_pos_of_pos (sub_pos.mpr hgamma))
    have harg : Tendsto (fun eps : ℝ ↦
        ((eps ^ (gamma - 1 / 2) : ℝ) : ℂ) ^ 2 + 4 * w₀ v) (𝓝[>] 0) (𝓝 (4 * w₀ v)) := by
      simpa using (hu0.pow 2).add tendsto_const_nhds
    have h4re : 0 < (4 * w₀ v).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, hw₀_re, zero_mul, sub_zero]
      linarith
    have hsqrt := (Complex.continuousAt_sqrt (Or.inl h4re.le)).tendsto.comp harg
    have hsqrt4 : Complex.sqrt (4 * w₀ v) = 2 * Complex.sqrt (w₀ v) := by
      rw [show (4 : ℂ) * w₀ v = ((4 : ℝ) : ℂ) * w₀ v by norm_num,
        sqrt_mul_of_pos (by norm_num) (by simp [w₀, hs]),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      push_cast; rfl
    rw [hsqrt4] at hsqrt
    have hres := (hu0.add hsqrt).div_const (2 : ℂ)
    rwa [zero_add, mul_div_cancel_left₀ _ two_ne_zero] at hres
  have hpt_nu0 : ∀ v : VelocitySpace d,
      Tendsto (fun eps ↦ nuRoot eps gamma (freqParam eps 0 s xi v)) (𝓝[>] 0) (𝓝 0) := by
    intro v
    have hr0 : Tendsto (fun eps : ℝ ↦ (Real.sqrt eps : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hmul := hr0.mul (hpt_nuS v)
    rw [zero_mul] at hmul
    refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact (hnu_eq heps v).symm
  have hp0 : Tendsto (fun eps : ℝ ↦ ((eps ^ gamma : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_rpow_pos_of_pos (by linarith))
  have hpt_g1 : ∀ v : VelocitySpace d, Tendsto (fun eps ↦ g₁ eps v) (𝓝[>] 0) (𝓝 1) := by
    intro v
    have hlim := (((hpt_lam v).neg).mul
      (((hpt_nu0 v).sub (hpt_lam v)).sub ((tendsto_const_nhds (x := (2 : ℂ))).mul hp0))).inv₀
      (by norm_num)
    simpa [g₁] using hlim
  have hpt_num : ∀ v : VelocitySpace d, Tendsto (fun eps ↦
      (Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v))
      (𝓝[>] 0) (𝓝 (Complex.sqrt (w₀ v))⁻¹) := by
    intro v
    have hr0 : Tendsto (fun eps : ℝ ↦ (Real.sqrt eps : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    have ht1 : Tendsto (fun eps ↦ (Real.sqrt eps : ℂ) * g₁ eps v) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr0.mul (hpt_g1 v)
    have hsw : Complex.sqrt (w₀ v) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have := (Complex.sqrt_re_pos_iff (w₀ v)).mpr
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w₀, hs])))
      rw [hre] at this; exact lt_irrefl _ this
    have ht2 : Tendsto (fun eps ↦ (Real.sqrt eps : ℂ) * g₂ eps v)
        (𝓝[>] 0) (𝓝 (Complex.sqrt (w₀ v))⁻¹) := by
      have hlim := ((hpt_nuS v).mul
        (((hpt_nu0 v).sub (hpt_lam v)).sub ((tendsto_const_nhds (x := (2 : ℂ))).mul hp0))).inv₀
        (by simp [hsw])
      rw [show (Complex.sqrt (w₀ v) * (0 - -1 - 2 * 0))⁻¹ = (Complex.sqrt (w₀ v))⁻¹ by ring] at hlim
      refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
      dsimp [g₂]; rw [hnu_eq heps v]
      have hrn : (Real.sqrt eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heps).ne'
      have hns : nuS eps v ≠ 0 := fun h0 ↦ by
        have := hnuS_re heps v; rw [h0, Complex.zero_re] at this; linarith [Real.sqrt_pos.mpr hs]
      have hd : nuRoot eps gamma (freqParam eps 0 s xi v) -
          lambdaRoot eps gamma (freqParam eps 0 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ) ≠ 0 :=
        nuRoot_sub_lambdaRoot_sub_ne_zero heps (freqParam_re_pos (mu := 0) heps hs xi v)
      field_simp [hrn, hns, hd]
    simpa [mul_add] using ht1.add ht2
  have hpt_den : ∀ v : VelocitySpace d, Tendsto (fun eps ↦
      (1 - g₁ eps v) / (Real.sqrt eps : ℂ)) (𝓝[>] 0) (𝓝 (Complex.sqrt (w₀ v))) := by
    intro v
    have hsw : Complex.sqrt (w₀ v) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have := (Complex.sqrt_re_pos_iff (w₀ v)).mpr
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [w₀, hs])))
      rw [hre] at this; exact lt_irrefl _ this
    have hlim := ((((hpt_g1 v).mul ((hpt_nu0 v).sub (hpt_lam v))).mul
      (tendsto_const_nhds (x := w₀ v))).div (hpt_nuS v) hsw)
    have hval : 1 * (0 - (-1 : ℂ)) * w₀ v / Complex.sqrt (w₀ v) = Complex.sqrt (w₀ v) := by
      have hsq : Complex.sqrt (w₀ v) ^ 2 = w₀ v := Complex.sq_sqrt _
      field_simp [hsw]; linear_combination -hsq
    rw [hval] at hlim
    refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    exact (hid_sub heps v).symm
  have hlim_num := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_num)
    hnum_meas hnum_bound (integrable_const _) (Filter.Eventually.of_forall hpt_num)
  have hlim_den := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_den)
    hden_meas hden_bound (integrable_const _) (Filter.Eventually.of_forall hpt_den)
  have hw0_fac : ∀ v : VelocitySpace d,
      Complex.sqrt (w₀ v) = (Real.sqrt s : ℂ) *
        Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫) := fun v ↦ by
    rw [show w₀ v = (s : ℂ) * (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫) by
      simp [w₀, real_inner_smul_left]; field_simp [hs.ne']]
    exact sqrt_mul_of_pos hs (by simp)
  have hden_ne : ∫ v : VelocitySpace d, Complex.sqrt (w₀ v) ∂velocityMeasure d ≠ 0 := by
    simp_rw [hw0_fac, integral_const_mul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne') fun h0 ↦ ?_
    have := ballisticH_denom_re_pos (s⁻¹ • xi); rw [h0, Complex.zero_re] at this; linarith
  have hquot := hlim_num.div hlim_den hden_ne
  have hev : (fun eps : ℝ ↦ tildeHatKernel eps gamma 0 s xi) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ ↦
        (∫ v : VelocitySpace d, (Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v) ∂velocityMeasure d) /
          (∫ v : VelocitySpace d, (1 - g₁ eps v) / (Real.sqrt eps : ℂ) ∂velocityMeasure d)) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    have hrn : (Real.sqrt eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr heps).ne'
    have hg1_int : Integrable (g₁ eps) (velocityMeasure d) :=
      integrable_inv_neg_lambdaRoot_mul_diff (gamma := gamma) (mu := 0) heps hs xi
    rw [tildeHatKernel_def, renewalDenom_def, add_zero, Real.rpow_one,
      show (eps : ℂ) = (Real.sqrt eps : ℂ) * (Real.sqrt eps : ℂ) by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt heps.le]]
    change _ = (∫ v, (Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v) ∂velocityMeasure d) / _
    have hnum_eq : (Real.sqrt eps : ℂ) * (Real.sqrt eps : ℂ) *
        ∫ v : VelocitySpace d, (g₁ eps v + g₂ eps v) ∂velocityMeasure d =
        (Real.sqrt eps : ℂ) *
          ∫ v : VelocitySpace d,
            (Real.sqrt eps : ℂ) * (g₁ eps v + g₂ eps v) ∂velocityMeasure d := by
      rw [integral_const_mul, mul_assoc]
    have hden_eq : (1 : ℂ) - ∫ v : VelocitySpace d, g₁ eps v ∂velocityMeasure d =
        (Real.sqrt eps : ℂ) *
          ∫ v : VelocitySpace d, (1 - g₁ eps v) / (Real.sqrt eps : ℂ) ∂velocityMeasure d := by
      rw [integral_div, mul_div_cancel₀ _ hrn,
        integral_sub (integrable_const (1 : ℂ)) hg1_int, integral_const, probReal_univ, one_smul]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hrn]
  have hval : (∫ v : VelocitySpace d, (Complex.sqrt (w₀ v))⁻¹ ∂velocityMeasure d) /
      (∫ v : VelocitySpace d, Complex.sqrt (w₀ v) ∂velocityMeasure d) =
      2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) := by
    simp_rw [hw0_fac, mul_inv, integral_const_mul]
    rw [ballisticH_def]
    have hrs : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]
    have hD_ne : ∫ v : VelocitySpace d,
        Complex.sqrt (1 + Complex.I * ⟪s⁻¹ • xi, (v : Vec d)⟫) ∂velocityMeasure d ≠ 0 := by
      intro h0
      have := ballisticH_denom_re_pos (s⁻¹ • xi); rw [h0, Complex.zero_re] at this; linarith
    field_simp [hrs, hs_ne, hD_ne]; rw [hsq]; ring
  rw [← hval]; exact hquot.congr' hev.symm

/-- Convergence of the macroscopic Laplace–Fourier density `tildeHatRhoEps` in the ballistic
regime `\gamma > 1/2`, `\mu = 0` as `\epsilon \to 0^+` (Theorem 3.1(a), `\eqref{transportasy}`).
-/
theorem tendsto_tildeHatRhoEps_ballistic {d : ℕ} [NeZero d] {gamma s : ℝ}
    (hgamma : 1 / 2 < gamma) (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ tildeHatRhoEps eps gamma 0 s hatRhoIn xi) (𝓝[>] 0)
      (𝓝 (2 * hatRhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi))) := by
  have h := (tendsto_const_nhds (x := hatRhoIn xi)).mul
    (tendsto_tildeHatKernel_ballistic hgamma hs xi)
  rw [show hatRhoIn xi * (2 * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi)) =
      2 * hatRhoIn xi * ((s : ℂ))⁻¹ * ballisticH d (s⁻¹ • xi) by ring] at h
  exact h.congr fun eps ↦ (tildeHatRhoEps_def eps gamma 0 s hatRhoIn xi).symm

end

end Papers.arxiv_2501_02240
