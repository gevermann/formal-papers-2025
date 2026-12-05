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

public import Papers.arxiv_2501_02240.DiffusionKernel
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Probability.ParabolicSPDE.BesselCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Normal Diffusion Asymptotics in the Fast-Adaptation Regime (`\gamma \le 0`, `\mu = 1`)

Establishes the macroscopic diffusion limit (`\S4.3`, Theorem 3.1(b)) of `tildeHatRhoEps` as
`\epsilon \to 0^+` when `\gamma \le 0`, `\mu = 1`, together with the heat-equation,
Laplace–Fourier representation, and Lerch–Fourier uniqueness properties of `rhoDiffusion`.

## Main declarations

- `Papers.«arxiv-2501.02240».tendsto_tildeHatRhoEps_diffusion`: unified limit
  `\tilde{\hat{\rho}}_\epsilon(s, \xi) \to \hat{\rho}_{\mathrm{in}}(\xi) /`
  `(s + C(\gamma, d) \|\xi\|^2)` for `\gamma \le 0`, `\mu = 1`.
- `Papers.«arxiv-2501.02240».tendsto_tildeHatRhoEps_gamma_zero`,
  `Papers.«arxiv-2501.02240».tendsto_tildeHatRhoEps_gamma_neg`: `\gamma = 0` (`\S4.3.1`) and
  `\gamma < 0` (`\S4.3.2`) specializations.
- `Papers.«arxiv-2501.02240».rhoDiffusion_hasDerivAt_heat`,
  `Papers.«arxiv-2501.02240».fourier_rhoDiffusion`,
  `Papers.«arxiv-2501.02240».laplace_fourier_rhoDiffusion`,
  `Papers.«arxiv-2501.02240».eq_rhoDiffusion_of_laplace_fourier_eq`: heat equation, Fourier and
  Laplace–Fourier identities, and Lerch–Fourier uniqueness for `rhoDiffusion`.

## Source correspondence

In `main.tex`:
- `\S4.3`, `\S4.3.1`, `\S4.3.2`: `tendsto_tildeHatRhoEps_diffusion`,
  `tendsto_tildeHatRhoEps_gamma_zero`, `tendsto_tildeHatRhoEps_gamma_neg`
- Theorem 3.1(b), `\eqref{thmdiffusion}`: `rhoDiffusion_hasDerivAt_heat`,
  `eq_rhoDiffusion_of_laplace_fourier_eq`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology Set InnerProductSpace Laplacian
open scoped RealInnerProductSpace Convolution FourierTransform

noncomputable section

/-! ### Renewal denominator Taylor expansion and normal diffusion limit (`\S4.3`) -/

private lemma norm_inv_neg_lambdaRoot_mul_diff_taylor {eps gamma : ℝ} (heps : 0 < eps)
    (hu_le : eps ^ (-gamma) ≤ 1) {z : ℂ} (hz : 0 < z.re) (hz_le : ‖z‖ ≤ 1) :
    let u : ℝ := eps ^ (-gamma)
    let r₀ : ℝ := Real.sqrt (1 + 4 * u ^ 2)
    let q₀ : ℂ := (3 + (r₀ : ℂ)) / 2
    let b : ℂ := ((u ^ 2 : ℝ) : ℂ) * ((r₀ : ℂ) ^ 2 + (r₀ : ℂ) - 2) / (2 * (r₀ : ℂ))
    ‖1 - (-lambdaRoot eps gamma z *
        (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ -
        (q₀ * z - (b + q₀ ^ 2) * z ^ 2)‖ ≤ 4000 * ‖z‖ ^ 3 := by
  intro u r₀ q₀ b
  have hu_nn : 0 ≤ u := rpow_nonneg heps.le _
  have hu2_le : u ^ 2 ≤ 1 := by nlinarith [hu_le]
  set a₀ : ℝ := 1 + 4 * u ^ 2; have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have hr₀_ge : 1 ≤ r₀ := Real.one_le_sqrt.mpr (by nlinarith)
  have hr₀_le : r₀ ≤ 3 := (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith) |>.le
  have hr₀_sq : r₀ ^ 2 = a₀ := Real.sq_sqrt ha₀_pos.le
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set s1 := Complex.sqrt (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * (1 + z)))
  set s2 := Complex.sqrt (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * z))
  set g : ℂ := (-lambdaRoot eps gamma z *
    (nuRoot eps gamma z - lambdaRoot eps gamma z - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
  have hg_norm : ‖g‖ ≤ 1 := (norm_inv_neg_lambdaRoot_mul_diff_lt_one heps hz).le
  set q : ℂ := (nuRoot eps gamma z - lambdaRoot eps gamma z) / nuRoot eps gamma z
  obtain ⟨_, _, hq_eq⟩ := scaledRoots (gamma := gamma) heps hz
  have hs2_norm : 1 ≤ ‖1 + s2‖ :=
    (by simp only [Complex.add_re, Complex.one_re]
        linarith [Complex.sqrt_re_nonneg (1 + 4 * (((u ^ 2 : ℝ) : ℂ) * z))] : 1 ≤ (1 + s2).re).trans
      (Complex.re_le_norm _)
  have hs2_ne : 1 + s2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hs2_norm; linarith
  have h1_sub_g : 1 - g = q * z - (q * z) ^ 2 + (q * z) ^ 3 * g := by
    have h1qz_ne : 1 + q * z ≠ 0 := by
      rw [← neg_lambdaRoot_mul_diff_eq heps hz]
      exact mul_ne_zero (neg_ne_zero.mpr (lambdaRoot_ne_zero heps hz))
        (nuRoot_sub_lambdaRoot_sub_ne_zero heps hz)
    rw [show g = (1 + q * z)⁻¹ from inv_neg_lambdaRoot_mul_diff_eq heps hz]
    field_simp [h1qz_ne]; ring
  have hu2_norm : ‖(((u ^ 2 : ℝ) : ℂ) * z)‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
    nlinarith [norm_nonneg z]
  have hs1_arg : (1 : ℂ) + 4 * (((u ^ 2 : ℝ) : ℂ) * (1 + z)) =
      (a₀ : ℂ) + 4 * (((u ^ 2 : ℝ) : ℂ) * z) := by dsimp [a₀]; push_cast; ring
  have hs1_lin : ‖s1 - (r₀ : ℂ)‖ ≤ 4 * ‖z‖ := by
    have h := (norm_sqrt_sub_le ha₀_pos (((u ^ 2 : ℝ) : ℂ) * z)).2.1
    rw [← hs1_arg] at h; exact h.trans ((div_le_self (by positivity) hr₀_ge).trans (by linarith))
  have hs2_lin : ‖s2 - 1‖ ≤ 4 * ‖z‖ := by
    have h := (norm_sqrt_sub_le zero_lt_one (((u ^ 2 : ℝ) : ℂ) * z)).2.1
    rw [Real.sqrt_one, Complex.ofReal_one, div_one] at h; linarith
  have hs1_quad : ‖s1 - (r₀ : ℂ) - 2 * (((u ^ 2 : ℝ) : ℂ) * z) / (r₀ : ℂ)‖ ≤ 8 * ‖z‖ ^ 2 := by
    have h := (norm_sqrt_sub_le ha₀_pos (((u ^ 2 : ℝ) : ℂ) * z)).2.2
    rw [← hs1_arg] at h
    exact h.trans ((div_le_self (by positivity) (one_le_pow₀ hr₀_ge)).trans
      (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu2_norm 2]))
  have hs2_quad : ‖s2 - 1 - 2 * (((u ^ 2 : ℝ) : ℂ) * z)‖ ≤ 8 * ‖z‖ ^ 2 := by
    have h := (norm_sqrt_sub_le zero_lt_one (((u ^ 2 : ℝ) : ℂ) * z)).2.2
    rw [Real.sqrt_one, Complex.ofReal_one, div_one, one_pow, div_one] at h
    exact h.trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu2_norm 2])
  have hc_le : ‖(1 + (r₀ : ℂ)) / 2‖ ≤ 2 := by
    rw [show (1 + (r₀ : ℂ)) / 2 = (((1 + r₀) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hb_le : ‖b‖ ≤ 3 := by
    have heq : b = ((u ^ 2 * (r₀ ^ 2 + r₀ - 2) / (2 * r₀) : ℝ) : ℂ) := by dsimp [b]; push_cast; ring
    have hnum_nn : 0 ≤ u ^ 2 * (r₀ ^ 2 + r₀ - 2) := mul_nonneg (sq_nonneg u) (by nlinarith)
    have hnum_le : u ^ 2 * (r₀ ^ 2 + r₀ - 2) ≤ 6 := by
      have : r₀ ^ 2 + r₀ - 2 ≤ 6 := by dsimp [a₀] at hr₀_sq; nlinarith
      nlinarith [sq_nonneg u]
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hnum_nn (by positivity))]
    exact (div_le_div₀ (by positivity) hnum_le (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * r₀)
      ).trans_eq (by norm_num)
  have hq_sub : ‖q - q₀‖ ≤ 12 * ‖z‖ := by
    have hq_eq' : q = (2 + s1 + s2) / (1 + s2) := hq_eq
    rw [show q - q₀ = ((s1 - (r₀ : ℂ)) - ((1 + (r₀ : ℂ)) / 2) * (s2 - 1)) / (1 + s2) by
      rw [hq_eq']; dsimp [q₀]; field_simp [hs2_ne]; ring, norm_div]
    have hm : ‖((1 + (r₀ : ℂ)) / 2) * (s2 - 1)‖ ≤ 8 * ‖z‖ := by
      rw [norm_mul]
      exact (mul_le_mul hc_le hs2_lin (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith)) zero_lt_one
      hs2_norm).trans_eq (div_one _)
  have hq_quad : ‖q - (q₀ - b * z)‖ ≤ 36 * ‖z‖ ^ 2 := by
    have hq_eq' : q = (2 + s1 + s2) / (1 + s2) := hq_eq
    rw [show q - (q₀ - b * z) =
      ((s1 - (r₀ : ℂ) - 2 * (((u ^ 2 : ℝ) : ℂ) * z) / (r₀ : ℂ)) -
        ((1 + (r₀ : ℂ)) / 2) * (s2 - 1 - 2 * (((u ^ 2 : ℝ) : ℂ) * z)) + b * z * (s2 - 1)) /
      (1 + s2) by
      rw [hq_eq']; dsimp [q₀, b]; field_simp [hr₀_ne, hs2_ne]; ring, norm_div]
    have ht2 : ‖((1 + (r₀ : ℂ)) / 2) * (s2 - 1 - 2 * (((u ^ 2 : ℝ) : ℂ) * z))‖ ≤ 16 * ‖z‖ ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul hc_le hs2_quad (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have ht3 : ‖b * z * (s2 - 1)‖ ≤ 12 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_mul]
      calc ‖b‖ * ‖z‖ * ‖s2 - 1‖ ≤ (3 * ‖z‖) * (4 * ‖z‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb_le (norm_nonneg z)) hs2_lin
              (norm_nonneg _) (by positivity)
        _ = 12 * ‖z‖ ^ 2 := by ring
    have hnum : ‖(s1 - (r₀ : ℂ) - 2 * (((u ^ 2 : ℝ) : ℂ) * z) / (r₀ : ℂ)) -
        ((1 + (r₀ : ℂ)) / 2) * (s2 - 1 - 2 * (((u ^ 2 : ℝ) : ℂ) * z)) + b * z * (s2 - 1)‖ ≤
        36 * ‖z‖ ^ 2 :=
      (norm_add_le _ _).trans (by
        linarith [norm_sub_le (s1 - (r₀ : ℂ) - 2 * (((u ^ 2 : ℝ) : ℂ) * z) / (r₀ : ℂ))
          (((1 + (r₀ : ℂ)) / 2) * (s2 - 1 - 2 * (((u ^ 2 : ℝ) : ℂ) * z)))])
    exact (div_le_div₀ (by positivity) hnum zero_lt_one hs2_norm).trans_eq (div_one _)
  have hq₀_le : ‖q₀‖ ≤ 3 := by
    rw [show q₀ = (((3 + r₀) / 2 : ℝ) : ℂ) by dsimp [q₀]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have hq_le : ‖q‖ ≤ 15 := by
    have htri := norm_add_le (q - q₀) q₀; rw [sub_add_cancel] at htri; nlinarith [norm_nonneg z]
  rw [show 1 - g - (q₀ * z - (b + q₀ ^ 2) * z ^ 2) =
    (q - (q₀ - b * z)) * z - (q - q₀) * (q + q₀) * z ^ 2 + (q * z) ^ 3 * g by rw [h1_sub_g]; ring]
  have hp1 : ‖(q - (q₀ - b * z)) * z‖ ≤ 36 * ‖z‖ ^ 3 := by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hq_quad (norm_nonneg z)).trans_eq (by ring)
  have hp2 : ‖(q - q₀) * (q + q₀) * z ^ 2‖ ≤ 216 * ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow]
    have hqq0 : ‖q + q₀‖ ≤ 18 := (norm_add_le _ _).trans (by linarith)
    calc ‖q - q₀‖ * ‖q + q₀‖ * ‖z‖ ^ 2 ≤ (12 * ‖z‖) * 18 * ‖z‖ ^ 2 := by gcongr
      _ = 216 * ‖z‖ ^ 3 := by ring
  have hp3 : ‖(q * z) ^ 3 * g‖ ≤ 3375 * ‖z‖ ^ 3 := by
    rw [norm_mul, norm_pow, norm_mul, mul_pow]
    have hq3 : ‖q‖ ^ 3 * ‖z‖ ^ 3 ≤ 3375 * ‖z‖ ^ 3 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq_le 3)
        (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hq3 hg_norm (by positivity) (by positivity)).trans_eq (mul_one _)
  have htri1 := norm_add_le ((q - (q₀ - b * z)) * z - (q - q₀) * (q + q₀) * z ^ 2) ((q * z) ^ 3 * g)
  have htri2 := norm_sub_le ((q - (q₀ - b * z)) * z) ((q - q₀) * (q + q₀) * z ^ 2)
  nlinarith [pow_nonneg (norm_nonneg z) 3]

private lemma tendsto_renewalDenom_div_eps_sq_of_le_zero {d : ℕ} [NeZero d] {gamma s : ℝ}
    (hgamma : gamma ≤ 0) (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    let u₀ : ℝ := if gamma = 0 then 1 else 0
    let r_lim : ℝ := Real.sqrt (1 + 4 * u₀ ^ 2)
    let c₁ : ℝ := (3 + r_lim) / 2
    let c₂ : ℝ := u₀ ^ 2 * (r_lim ^ 2 + r_lim - 2) / (2 * r_lim) + c₁ ^ 2
    Tendsto (fun eps : ℝ ↦ renewalDenom eps gamma 1 s xi / ((eps ^ (2 : ℕ) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((c₁ : ℂ) * (s : ℂ) + (c₂ : ℂ) * (((‖xi‖ ^ 2 / (d : ℝ) : ℝ) : ℂ)))) := by
  intro u₀ r_lim c₁ c₂
  set u : ℝ → ℝ := fun eps ↦ eps ^ (-gamma)
  have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 u₀) := tendsto_rpow_neg_of_le_zero hgamma
  set r₀ : ℝ → ℝ := fun eps ↦ Real.sqrt (1 + 4 * (u eps) ^ 2)
  set q₀ : ℝ → ℂ := fun eps ↦ (3 + (r₀ eps : ℂ)) / 2
  set b : ℝ → ℂ := fun eps ↦
    (((u eps) ^ 2 : ℝ) : ℂ) * ((r₀ eps : ℂ) ^ 2 + (r₀ eps : ℂ) - 2) / (2 * (r₀ eps : ℂ))
  set q₁ : ℝ → ℂ := fun eps ↦ b eps + (q₀ eps) ^ 2
  set L : ℝ → ℂ := fun eps ↦ q₀ eps * (s : ℂ) + q₁ eps * (((‖xi‖ ^ 2 / (d : ℝ) : ℝ) : ℂ))
  have hr₀_c : Tendsto (fun eps ↦ (r₀ eps : ℂ)) (𝓝[>] 0) (𝓝 (r_lim : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((Real.continuous_sqrt.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + 4 * x ^ 2)).tendsto
        u₀).comp hu_lim)
  have hq₀_lim : Tendsto q₀ (𝓝[>] 0) (𝓝 (c₁ : ℂ)) := by
    have hq0 := ((tendsto_const_nhds (x := (3 : ℂ))).add hr₀_c).div_const (2 : ℂ)
    rw [show ((3 : ℂ) + (r_lim : ℂ)) / 2 = (c₁ : ℂ) by dsimp [c₁]; push_cast; ring] at hq0
    exact hq0
  have hq₁_lim : Tendsto q₁ (𝓝[>] 0) (𝓝 (c₂ : ℂ)) := by
    have hu2_c : Tendsto (fun eps ↦ (((u eps) ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((u₀ ^ 2 : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hu_lim.pow 2)
    have hr_ne : (2 : ℂ) * (r_lim : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * r_lim := by positivity
      exact_mod_cast this.ne'
    have hb_lim := (hu2_c.mul (((hr₀_c.pow 2).add hr₀_c).sub (tendsto_const_nhds (x := (2 : ℂ))))
      ).div ((tendsto_const_nhds (x := (2 : ℂ))).mul hr₀_c) hr_ne
    have hsum := hb_lim.add (hq₀_lim.pow 2)
    rw [show (((u₀ ^ 2 : ℝ) : ℂ) * ((r_lim : ℂ) ^ 2 + (r_lim : ℂ) - 2) / (2 * (r_lim : ℂ)) +
        (c₁ : ℂ) ^ 2) = (c₂ : ℂ) by dsimp [c₂]; push_cast; ring] at hsum
    exact hsum
  have hL_lim : Tendsto L (𝓝[>] 0)
      (𝓝 ((c₁ : ℂ) * (s : ℂ) + (c₂ : ℂ) * (((‖xi‖ ^ 2 / (d : ℝ) : ℝ) : ℂ)))) :=
    (hq₀_lim.mul tendsto_const_nhds).add (hq₁_lim.mul tendsto_const_nhds)
  have hdiff_lim : Tendsto (fun eps : ℝ ↦
      renewalDenom eps gamma 1 s xi / ((eps ^ (2 : ℕ) : ℝ) : ℂ) - L eps) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    have htail_lim : Tendsto (fun eps : ℝ ↦ q₁ eps * (((eps ^ 2 * s ^ 2 : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun eps : ℝ ↦ (((eps ^ 2 * s ^ 2 : ℝ) : ℂ))) := by fun_prop
      have he2 : Tendsto (fun eps : ℝ ↦ (((eps ^ 2 * s ^ 2 : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using hq₁_lim.mul he2
    have herr_lim : Tendsto (fun eps : ℝ ↦ eps * (4000 * (s + ‖xi‖) ^ 3)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun eps : ℝ ↦ eps * (4000 * (s + ‖xi‖) ^ 3)) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hsum_zero : Tendsto (fun eps ↦ eps * (4000 * (s + ‖xi‖) ^ 3) +
        ‖q₁ eps * (((eps ^ 2 * s ^ 2 : ℝ) : ℂ))‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using herr_lim.add (tendsto_zero_iff_norm_tendsto_zero.mp htail_lim)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_zero
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (1 + s + ‖xi‖)⁻¹)]
      with eps ⟨heps, heps_lt⟩
    have hu_le : eps ^ (-gamma) ≤ 1 := Real.rpow_le_one heps.le
      (heps_lt.le.trans (inv_le_one_of_one_le₀ (by linarith [norm_nonneg xi])))
      (neg_nonneg.mpr hgamma)
    set g : VelocitySpace d → ℂ := fun v ↦
      (-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
        (nuRoot eps gamma (freqParam eps 1 s xi v) -
          lambdaRoot eps gamma (freqParam eps 1 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹
    set P : VelocitySpace d → ℂ := fun v ↦
      q₀ eps * freqParam eps 1 s xi v - q₁ eps * (freqParam eps 1 s xi v) ^ 2
    have hP_int : Integrable P (velocityMeasure d) :=
      ((continuous_const.mul (continuous_freqParam _ _ _ _)).sub
        (continuous_const.mul ((continuous_freqParam _ _ _ _).pow 2))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg_int : Integrable g (velocityMeasure d) :=
      integrable_inv_neg_lambdaRoot_mul_diff heps hs xi
    have h1gP_int : Integrable (fun v ↦ 1 - g v - P v) (velocityMeasure d) :=
      ((integrable_const (1 : ℂ)).sub hg_int).sub hP_int
    have hpt_err : ∀ v : VelocitySpace d,
        ‖1 - g v - P v‖ ≤ eps ^ 2 * (eps * (4000 * (s + ‖xi‖) ^ 3)) := fun v ↦ by
      obtain ⟨hzn, hz_le⟩ := freqParam_bounds_of_lt xi heps heps_lt hs v
      have ht := norm_inv_neg_lambdaRoot_mul_diff_taylor heps hu_le
        (freqParam_re_pos heps hs xi v) hz_le
      have hz3 := pow_le_pow_left₀ (norm_nonneg _) hzn 3
      dsimp only [g, P, q₁, q₀, b, r₀, u] at ht ⊢
      linarith [show 4000 * (eps * (s + ‖xi‖)) ^ 3 =
        eps ^ 2 * (eps * (4000 * (s + ‖xi‖) ^ 3)) by ring]
    have hrem_int : ‖∫ v : VelocitySpace d, (1 - g v - P v) ∂velocityMeasure d‖ ≤
        eps ^ 2 * (eps * (4000 * (s + ‖xi‖) ^ 3)) :=
      (norm_integral_le_integral_norm _).trans ((integral_mono h1gP_int.norm (integrable_const _)
        hpt_err).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
    have heps2_ne : ((eps ^ (2 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 heps.ne')
    have hsplit : renewalDenom eps gamma 1 s xi / ((eps ^ (2 : ℕ) : ℝ) : ℂ) - L eps =
        (∫ v : VelocitySpace d, (1 - g v - P v) ∂velocityMeasure d) /
          ((eps ^ (2 : ℕ) : ℝ) : ℂ) - q₁ eps * (((eps ^ 2 * s ^ 2 : ℝ) : ℂ)) := by
      have h1g : (1 : ℂ) - ∫ v : VelocitySpace d, g v ∂velocityMeasure d =
          ∫ v : VelocitySpace d, (1 - g v) ∂velocityMeasure d := by
        rw [integral_sub (integrable_const (1 : ℂ)) hg_int, integral_const, probReal_univ, one_smul]
      have hint_sub : ∫ v : VelocitySpace d, (1 - g v) ∂velocityMeasure d =
          (∫ v : VelocitySpace d, (1 - g v - P v) ∂velocityMeasure d) +
            ∫ v : VelocitySpace d, P v ∂velocityMeasure d := by
        rw [← integral_add (f := fun v ↦ 1 - g v - P v) (g := P) h1gP_int hP_int]
        congr 1 with v; ring
      rw [renewalDenom_def]
      change ((1 : ℂ) - ∫ v : VelocitySpace d, g v ∂velocityMeasure d) /
        ((eps ^ (2 : ℕ) : ℝ) : ℂ) - L eps = _
      rw [h1g, hint_sub, integral_quadratic_freqParam eps s xi (q₀ eps) (q₁ eps)]
      dsimp [L]; field_simp [heps2_ne]; push_cast; ring
    rw [hsplit]
    have h1 : ‖(∫ v : VelocitySpace d, (1 - g v - P v) ∂velocityMeasure d) /
        ((eps ^ (2 : ℕ) : ℝ) : ℂ)‖ ≤ eps * (4000 * (s + ‖xi‖) ^ 3) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos heps 2)]
      exact (div_le_div_of_nonneg_right hrem_int (sq_nonneg eps)).trans_eq
        (by field_simp [heps.ne'])
    exact (norm_sub_le _ _).trans (by linarith)
  simpa using hdiff_lim.add hL_lim

/-- Unified normal diffusion limit of `tildeHatRhoEps` for all `\gamma \le 0` and `\mu = 1`
as `\epsilon \to 0^+` (Theorem 3.1(b)). -/
theorem tendsto_tildeHatRhoEps_diffusion {d : ℕ} [NeZero d] {gamma s : ℝ} (hgamma : gamma ≤ 0)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ tildeHatRhoEps eps gamma 1 s hatRhoIn xi) (𝓝[>] 0)
      (𝓝 (hatRhoIn xi / ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ)))) := by
  set u₀ : ℝ := if gamma = 0 then 1 else 0; set r_lim : ℝ := Real.sqrt (1 + 4 * u₀ ^ 2)
  set c₁ : ℝ := (3 + r_lim) / 2
  set c₂ : ℝ := u₀ ^ 2 * (r_lim ^ 2 + r_lim - 2) / (2 * r_lim) + c₁ ^ 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hr_ge : 1 ≤ r_lim := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg u₀])
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ u₀ ^ 2 * (r_lim ^ 2 + r_lim - 2) / (2 * r_lim) :=
      div_nonneg (mul_nonneg (sq_nonneg u₀) (by nlinarith)) (by positivity)
    dsimp [c₂]; positivity
  have hdiff : diffusionCoeff gamma d = c₂ / (c₁ * d) := by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    rcases eq_or_lt_of_le hgamma with rfl | hlt
    · have hu0 : u₀ = 1 := by simp [u₀]
      have hr : r_lim = Real.sqrt 5 := by dsimp [r_lim]; rw [hu0]; norm_num
      have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hr5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [diffusionCoeff_zero]; dsimp [c₂, c₁]; rw [hu0, hr, h5]
      field_simp [hd_ne, hr5_ne]; linear_combination (4 * Real.sqrt 5 + 12) * h5
    · have hu0 : u₀ = 0 := by simp [u₀, hlt.ne]
      have hr : r_lim = 1 := by dsimp [r_lim]; rw [hu0]; norm_num
      rw [diffusionCoeff_neg hlt]; dsimp [c₂, c₁]; rw [hu0, hr]; field_simp [hd_ne]; norm_num
  have hnum' : Tendsto (fun eps : ℝ ↦ ∫ v : VelocitySpace d,
      ((-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
        (nuRoot eps gamma (freqParam eps 1 s xi v) *
          (nuRoot eps gamma (freqParam eps 1 s xi v) -
            lambdaRoot eps gamma (freqParam eps 1 s xi v) -
            2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹) ∂velocityMeasure d) (𝓝[>] 0) (𝓝 (c₁ : ℂ)) := by
    simpa [c₁, r_lim, u₀] using tendsto_numerator_of_le_zero (d := d) hgamma hs xi
  set L : ℂ := (c₁ : ℂ) * (s : ℂ) + (c₂ : ℂ) * (((‖xi‖ ^ 2 / (d : ℝ) : ℝ) : ℂ))
  have hc₁_ne : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₁.ne'
  have hL_re_pos : 0 < L.re := by
    rw [show L = ((c₁ * s + c₂ * (‖xi‖ ^ 2 / (d : ℝ)) : ℝ) : ℂ) by dsimp [L]; push_cast; ring,
      Complex.ofReal_re]; positivity
  have hL_ne : L ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hL_re_pos; linarith
  have hquot := ((tendsto_const_nhds (x := hatRhoIn xi)).mul hnum').div
    (tendsto_renewalDenom_div_eps_sq_of_le_zero (d := d) hgamma hs xi) hL_ne
  have hev : (fun eps : ℝ ↦ tildeHatRhoEps eps gamma 1 s hatRhoIn xi) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ ↦ (hatRhoIn xi * ∫ v : VelocitySpace d,
          ((-lambdaRoot eps gamma (freqParam eps 1 s xi v) *
              (nuRoot eps gamma (freqParam eps 1 s xi v) -
                lambdaRoot eps gamma (freqParam eps 1 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹ +
            (nuRoot eps gamma (freqParam eps 1 s xi v) *
              (nuRoot eps gamma (freqParam eps 1 s xi v) -
                lambdaRoot eps gamma (freqParam eps 1 s xi v) - 2 * ((eps ^ gamma : ℝ) : ℂ)))⁻¹)
          ∂velocityMeasure d) / (renewalDenom eps gamma 1 s xi / ((eps ^ (2 : ℕ) : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [tildeHatRhoEps_def, tildeHatKernel_def, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    have he2 : ((eps ^ (2 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 heps.ne')
    field_simp [he2]
  have hlim_eq : (hatRhoIn xi * (c₁ : ℂ)) / L =
      hatRhoIn xi / ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ)) := by
    have hd_ne : ((d : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne d))
    have hL_fac : L = (c₁ : ℂ) * ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hdiff]; dsimp [L]; push_cast; field_simp [hc₁_ne, hd_ne]
    rw [hL_fac]
    have hden2_ne : (s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hL_fac; exact hL_ne hL_fac
    field_simp [hc₁_ne, hden2_ne]
  rw [← hlim_eq]; exact hquot.congr' hev.symm

/-- Convergence of the Laplace–Fourier macroscopic density `tildeHatRhoEps` at `\gamma = 0` and
`\mu = 1` as `\epsilon \to 0^+` (`\S4.3.1`, Theorem 3.1(b)). -/
theorem tendsto_tildeHatRhoEps_gamma_zero {d : ℕ} [NeZero d] {s : ℝ} (hs : 0 < s)
    (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ tildeHatRhoEps eps 0 1 s hatRhoIn xi) (𝓝[>] 0)
      (𝓝 (hatRhoIn xi / ((s : ℂ) + ((diffusionCoeff 0 d * ‖xi‖ ^ 2 : ℝ) : ℂ)))) :=
  tendsto_tildeHatRhoEps_diffusion le_rfl hs hatRhoIn xi

/-- Convergence of the Laplace–Fourier macroscopic density `tildeHatRhoEps` for any `\gamma < 0`
and `\mu = 1` as `\epsilon \to 0^+` (`\S4.3.2`, Theorem 3.1(b)). -/
theorem tendsto_tildeHatRhoEps_gamma_neg {d : ℕ} [NeZero d] {gamma s : ℝ} (hgamma : gamma < 0)
    (hs : 0 < s) (hatRhoIn : EuclideanSpace ℝ (Fin d) → ℂ) (xi : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun eps ↦ tildeHatRhoEps eps gamma 1 s hatRhoIn xi) (𝓝[>] 0)
      (𝓝 (hatRhoIn xi / ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ)))) :=
  tendsto_tildeHatRhoEps_diffusion hgamma.le hs hatRhoIn xi

/-! ### Heat equation, Laplace–Fourier representation, and Lerch uniqueness -/

/-- `rhoDiffusion` satisfies the macroscopic heat equation `\partial_t \rho = C \Delta_x \rho`
for every `t > 0` (`\eqref{thmdiffusion}`). -/
theorem rhoDiffusion_hasDerivAt_heat {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hg : AEStronglyMeasurable rhoIn)
    {M : ℝ} (hM : ∀ᵐ y, ‖rhoIn y‖ ≤ M) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ rhoDiffusion gamma rhoIn τ x)
      (diffusionCoeff gamma d * Δ (rhoDiffusion gamma rhoIn t) x) t := by
  let _ := hg
  have hheat : HasDerivAt (fun τ ↦ TauCeti.heatCauchyPotential rhoIn τ x)
      (Δ (TauCeti.heatCauchyPotential rhoIn (diffusionCoeff gamma d * t)) x)
      (diffusionCoeff gamma d * t) :=
    TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
      hM (mul_pos (diffusionCoeff_pos gamma d) ht) x
  have hlin : HasDerivAt (fun τ ↦ diffusionCoeff gamma d * τ) (diffusionCoeff gamma d) t := by
    simpa using (hasDerivAt_id t).const_mul (diffusionCoeff gamma d)
  have heq : (fun τ ↦ rhoDiffusion gamma rhoIn τ x) =
      (fun s ↦ TauCeti.heatCauchyPotential rhoIn s x) ∘
        (fun τ ↦ diffusionCoeff gamma d * τ) :=
    funext fun τ ↦ rhoDiffusion_def gamma rhoIn τ x
  have hr : rhoDiffusion gamma rhoIn t =
      TauCeti.heatCauchyPotential rhoIn (diffusionCoeff gamma d * t) :=
    funext fun y ↦ rhoDiffusion_def gamma rhoIn t y
  rw [heq, hr]
  have hc := hheat.comp t hlin; rw [mul_comm] at hc; exact hc

/-- Spatial Fourier transform of `rhoDiffusion` at angular frequency `\xi` for all `t \ge 0`. -/
theorem fourier_rhoDiffusion {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    {t : ℝ} (ht : 0 ≤ t) (xi : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) *
        Complex.exp (-(((diffusionCoeff gamma d * ‖xi‖ ^ 2 * t : ℝ) : ℂ))) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · set C : ℝ := diffusionCoeff gamma d
    have hτ : 0 < C * t := mul_pos (diffusionCoeff_pos gamma d) hpos
    have hr : rhoDiffusion gamma rhoIn t =
        TauCeti.heatCauchyPotential rhoIn (C * t) :=
      funext fun y ↦ rhoDiffusion_def gamma rhoIn t y
    have hconv : rhoDiffusion gamma rhoIn t = TauCeti.heatKernel (C * t) ⋆ rhoIn :=
      hr.trans (TauCeti.heatCauchyPotential_eq_convolution_fun rhoIn hτ)
    rw [hconv, ProbabilityTheory.fourier_convolution_real (TauCeti.integrable_heatKernel hτ) hrho,
      TauCeti.fourier_heatKernel hτ, mul_comm]
    congr 2
    have hnorm : ‖(2 * Real.pi)⁻¹ • xi‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖xi‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [show -(4 * Real.pi ^ 2 * (C * t) * ‖(2 * Real.pi)⁻¹ • xi‖ ^ 2) = -(C * ‖xi‖ ^ 2 * t) by
      rw [hnorm]; field_simp [hpi]; ring, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Laplace–Fourier transform of `rhoDiffusion` on `(0, \infty)` for `s > 0`, matching the
asymptotic limit `\hat{\rho}_{\mathrm{in}}(\xi) / (s + C \|\xi\|^2)`. -/
theorem laplace_fourier_rhoDiffusion {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    {s : ℝ} (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
        𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) /
        ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ)) := by
  set C : ℝ := diffusionCoeff gamma d; have hC : 0 < C := diffusionCoeff_pos gamma d
  set a : ℂ := -(((s + C * ‖xi‖ ^ 2 : ℝ) : ℂ))
  have ha_re : a.re < 0 := by change -(s + C * ‖xi‖ ^ 2) < 0; nlinarith [sq_nonneg ‖xi‖]
  have hint_eq : ∀ t ∈ Ioi (0 : ℝ), Real.exp (-(s * t)) *
        𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) * Complex.exp (a * (t : ℂ)) := fun t ht ↦ by
    rw [fourier_rhoDiffusion gamma hrho (le_of_lt ht), Complex.ofReal_exp, ← mul_assoc,
      mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [a]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul,
    integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden_eq : (s : ℂ) + ((C * ‖xi‖ ^ 2 : ℝ) : ℂ) = -a := by dsimp [a]; push_cast; ring
  change 𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) * (-(1 : ℂ) / a) =
    𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) / ((s : ℂ) + ((C * ‖xi‖ ^ 2 : ℝ) : ℂ))
  rw [hden_eq, div_neg, neg_div, mul_neg, mul_neg, neg_neg, mul_one_div]; dsimp [a]; rw [neg_neg]

/-- Lerch–Fourier uniqueness: any continuous, spatially integrable family `\rho(t, x)` whose
Laplace–Fourier transform on `(0, \infty)` agrees with `\hat{\rho}_{\mathrm{in}}(\xi) /
(s + C \|\xi\|^2)` for all `s \ge s_0 > 0` equals `rhoDiffusion` everywhere for `t > 0`. -/
theorem eq_rhoDiffusion_of_laplace_fourier_eq {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrhoIn : Integrable rhoIn volume)
    {rho : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho_cont : ∀ {t : ℝ}, 0 < t → Continuous (rho t))
    (hrho_int : ∀ {t : ℝ}, 0 < t → Integrable (rho t) volume)
    {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hlap_cont : ∀ xi : EuclideanSpace ℝ (Fin d),
      ContinuousOn (fun t ↦ 𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) (Ioi 0))
    (hlap_int : ∀ xi : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) *
        𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) (Ioi 0))
    (hlap_eq : ∀ (xi : EuclideanSpace ℝ (Fin d)) {s : ℝ}, s₀ ≤ s →
      ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
        𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) /
        ((s : ℂ) + ((diffusionCoeff gamma d * ‖xi‖ ^ 2 : ℝ) : ℂ))) :
    ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin d), rho t x = rhoDiffusion gamma rhoIn t x := by
  set C : ℝ := diffusionCoeff gamma d; have hC : 0 < C := diffusionCoeff_pos gamma d
  have hfourier_eq : ∀ {t : ℝ}, 0 < t → ∀ xi : EuclideanSpace ℝ (Fin d),
      𝓕 (fun x ↦ (rho t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) =
        𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi) := by
    intro t ht xi
    set F : ℝ → ℂ := fun τ ↦ 𝓕 (fun x ↦ (rho τ x : ℂ)) ((2 * Real.pi)⁻¹ • xi)
    set G : ℝ → ℂ := fun τ ↦ 𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) *
      Complex.exp (-(((C * ‖xi‖ ^ 2 * τ : ℝ) : ℂ)))
    have hG_cont : Continuous G := by dsimp [G]; fun_prop
    have hiF : ∀ {s : ℝ}, s₀ ≤ s → IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * F τ) (Ioi 0) := by
      intro s hs
      have hmeas : AEStronglyMeasurable (fun τ ↦ ((Real.exp (-s * τ) : ℝ) : ℂ) * F τ)
          (volume.restrict (Ioi 0)) := (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
        ((hlap_cont xi).aestronglyMeasurable measurableSet_Ioi)
      refine (hlap_int xi).norm.mono' ?_ ?_
      · refine hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        dsimp only; rw [neg_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have hiG : ∀ {s : ℝ}, 0 < s → IntegrableOn (fun τ ↦ Real.exp (-(s * τ)) * G τ) (Ioi 0) := by
      intro s hs
      have hdom : IntegrableOn (fun τ ↦
          ‖𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi)‖ * Real.exp (-s * τ)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul _
      have hmeas : AEStronglyMeasurable (fun τ ↦ ((Real.exp (-s * τ) : ℝ) : ℂ) * G τ)
          (volume.restrict (Ioi 0)) := ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      ).mul hG_cont).aestronglyMeasurable
      refine hdom.mono' ?_ ?_
      · refine hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun τ _ ↦ ?_)
        dsimp only; rw [neg_mul]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        dsimp [G]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        have hexp_le : Real.exp (-(C * ‖xi‖ ^ 2 * τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖xi‖, mul_nonneg hC.le (sq_nonneg ‖xi‖)])
        calc Real.exp (-(s * τ)) * (‖𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi)‖ *
                Real.exp (-(C * ‖xi‖ ^ 2 * τ)))
            ≤ Real.exp (-(s * τ)) *
                (‖𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi)‖ * 1) := by gcongr
          _ = ‖𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi)‖ * Real.exp (-s * τ) := by
            rw [neg_mul]; ring
    have hFG_lap : ∀ s ≥ s₀, ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * F τ =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-(s * τ)) * G τ := fun s hs ↦ by
      rw [hlap_eq xi hs, ← laplace_fourier_rhoDiffusion gamma hrhoIn (lt_of_lt_of_le hs₀ hs) xi]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
        rw [fourier_rhoDiffusion gamma hrhoIn hτ.le xi]
    have hre_eq : (F t).re = (G t).re := by
      refine eq_of_laplace_eq_of_continuousOn (f := fun τ ↦ (F τ).re) (g := fun τ ↦ (G τ).re)
        (Complex.continuous_re.comp_continuousOn (hlap_cont xi))
        (Complex.continuous_re.comp hG_cont).continuousOn
        (by simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] using (hiF le_rfl).re)
        (by simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] using (hiG hs₀).re) ?_ ht
      intro s hs; have h := congrArg RCLike.re (hFG_lap s hs)
      rw [← integral_re (hiF hs), ← integral_re (hiG (lt_of_lt_of_le hs₀ hs))] at h
      simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] using h
    have him_eq : (F t).im = (G t).im := by
      refine eq_of_laplace_eq_of_continuousOn (f := fun τ ↦ (F τ).im) (g := fun τ ↦ (G τ).im)
        (Complex.continuous_im.comp_continuousOn (hlap_cont xi))
        (Complex.continuous_im.comp hG_cont).continuousOn
        (by simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero] using (hiF le_rfl).im)
        (by simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero] using (hiG hs₀).im) ?_ ht
      intro s hs; have h := congrArg RCLike.im (hFG_lap s hs)
      rw [← integral_im (hiF hs), ← integral_im (hiG (lt_of_lt_of_le hs₀ hs))] at h
      simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] using h
    rw [fourier_rhoDiffusion gamma hrhoIn ht.le xi]; exact Complex.ext hre_eq him_eq
  intro t ht x
  have hτ : 0 < C * t := mul_pos hC ht
  have hr : rhoDiffusion gamma rhoIn t =
      TauCeti.heatCauchyPotential rhoIn (C * t) :=
    funext fun y ↦ rhoDiffusion_def gamma rhoIn t y
  have hdiff_conv : rhoDiffusion gamma rhoIn t = TauCeti.heatKernel (C * t) ⋆ rhoIn :=
    hr.trans (TauCeti.heatCauchyPotential_eq_convolution_fun rhoIn hτ)
  have hdiff_cont : Continuous (rhoDiffusion gamma rhoIn t) := by
    rw [hdiff_conv]
    exact ProbabilityTheory.continuous_heatKernel_convolution_of_integrable hτ hrhoIn
  have hdiff_int : Integrable (rhoDiffusion gamma rhoIn t) volume := by
    rw [hdiff_conv]
    exact ProbabilityTheory.integrable_convolution_real (TauCeti.integrable_heatKernel hτ) hrhoIn
  set diff : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun y ↦ ((rho t y - rhoDiffusion gamma rhoIn t y : ℝ) : ℂ)
  have hF_zero : 𝓕 diff = 0 := by
    ext η
    have hη : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η) = η := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hlin : diff = (fun y ↦ (rho t y : ℂ)) - (fun y ↦ (rhoDiffusion gamma rhoIn t y : ℂ)) := by
      ext y; simp [diff]
    have hi_char : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable f volume →
        Integrable (fun y ↦ 𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ((2 * Real.pi) • η)⟫) • (f y : ℂ))
          volume := fun hf ↦ by
      refine (Complex.ofRealCLM.integrable_comp hf).norm.mono'
        ((Real.continuous_fourierChar.comp ((continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable.smul
          (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable) ?_
      filter_upwards with y; simp [Circle.norm_smul]
    rw [Pi.zero_apply, ← hη, hlin, Real.fourier_eq]
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hi_char (hrho_int ht)) (hi_char hdiff_int),
      ← Real.fourier_eq, ← Real.fourier_eq, hfourier_eq ht, sub_self]
  have hzero := congrFun
    ((Complex.continuous_ofReal.comp ((hrho_cont ht).sub hdiff_cont)).eq_zero_of_fourier_eq_zero
      (Complex.ofRealCLM.integrable_comp ((hrho_int ht).sub hdiff_int)) hF_zero) x
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hzero)

/-- Spatial `L^1` integrability of `rhoDiffusion gamma rhoIn t` for `t > 0`. -/
theorem integrable_rhoDiffusion {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    {t : ℝ} (ht : 0 < t) : Integrable (rhoDiffusion gamma rhoIn t) volume := by
  have hτ : 0 < diffusionCoeff gamma d * t := mul_pos (diffusionCoeff_pos gamma d) ht
  have hr : rhoDiffusion gamma rhoIn t =
      TauCeti.heatCauchyPotential rhoIn (diffusionCoeff gamma d * t) :=
    funext fun y ↦ rhoDiffusion_def gamma rhoIn t y
  rw [hr, TauCeti.heatCauchyPotential_eq_convolution_fun rhoIn hτ]
  exact ProbabilityTheory.integrable_convolution_real (TauCeti.integrable_heatKernel hτ) hrho

/-- Uniform `L^1` contraction `\int |rhoDiffusion gamma rhoIn t x| dx \le \int |rhoIn x| dx`
for `t > 0`. -/
theorem integral_abs_rhoDiffusion_le {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), |rhoDiffusion gamma rhoIn t x| ≤
      ∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x| := by
  set τ : ℝ := diffusionCoeff gamma d * t
  have hτ : 0 < τ := mul_pos (diffusionCoeff_pos gamma d) ht
  have hr : rhoDiffusion gamma rhoIn t = TauCeti.heatKernel τ ⋆ rhoIn :=
    (funext fun y ↦ rhoDiffusion_def gamma rhoIn t y).trans
      (TauCeti.heatCauchyPotential_eq_convolution_fun rhoIn hτ)
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel τ p.1 * |rhoIn (p.2 - p.1)|) (volume.prod volume) := by
    have hmeas : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2 - p.1).measurable
    have hmp : MeasurePreserving
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product hmeas
        (Filter.Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).map_eq)
    have hmul : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel τ q.1 * |rhoIn q.2|) (volume.prod volume) :=
      (TauCeti.integrable_heatKernel hτ).mul_prod hrho.abs
    exact hmp.integrable_comp_of_integrable hmul
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |rhoDiffusion gamma rhoIn t x| ≤
        ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel τ y * |rhoIn (x - y)| := fun x ↦ by
    rw [hr, ← Real.norm_eq_abs]
    change ‖∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel τ y * rhoIn (x - y)‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ y)]
  calc ∫ x : EuclideanSpace ℝ (Fin d), |rhoDiffusion gamma rhoIn t x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel τ y * |rhoIn (x - y)| :=
        integral_mono (integrable_rhoDiffusion gamma hrho ht).abs hprod.integral_prod_right hpt
    _ = ∫ y : EuclideanSpace ℝ (Fin d),
          ∫ x : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel τ y * |rhoIn (x - y)| :=
        MeasureTheory.integral_integral_swap hprod.swap
    _ = ∫ y : EuclideanSpace ℝ (Fin d),
          TauCeti.heatKernel τ y * ∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x| := by
        congr 1 with y
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦ |rhoIn z|) y
    _ = ∫ x : EuclideanSpace ℝ (Fin d), |rhoIn x| := by
        rw [integral_mul_const, TauCeti.integral_heatKernel hτ, one_mul]

/-- Continuity in `t \ge 0` of the spatial Fourier transform of `rhoDiffusion gamma rhoIn t`. -/
theorem continuousOn_fourier_rhoDiffusion {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ ↦
      𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn t x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) (Ici 0) := by
  refine ContinuousOn.congr (f := fun t : ℝ ↦
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) *
        Complex.exp (-(((diffusionCoeff gamma d * ‖xi‖ ^ 2 * t : ℝ) : ℂ))))
    (by fun_prop : Continuous fun t : ℝ ↦
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi) *
        Complex.exp (-(((diffusionCoeff gamma d * ‖xi‖ ^ 2 * t : ℝ) : ℂ)))).continuousOn ?_
  intro t ht; exact fourier_rhoDiffusion gamma hrho ht xi

/-- Joint continuity on `[0, \infty) \times \mathbb{R}^d` of the spatial Fourier transform of
`rhoDiffusion gamma rhoIn`. -/
theorem continuousOn_fourier_rhoDiffusion_joint {d : ℕ} [NeZero d] (gamma : ℝ)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : Integrable rhoIn volume) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      𝓕 (fun x ↦ (rhoDiffusion gamma rhoIn p.1 x : ℂ)) ((2 * Real.pi)⁻¹ • p.2))
      (Ici 0 ×ˢ univ) := by
  have hf_cont : Continuous (fun xi : EuclideanSpace ℝ (Fin d) ↦
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • xi)) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (Complex.ofRealCLM.integrable_comp hrho)).comp
      (continuous_const_smul _)
  refine ContinuousOn.congr (f := fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      𝓕 (fun x ↦ (rhoIn x : ℂ)) ((2 * Real.pi)⁻¹ • p.2) *
        Complex.exp (-(((diffusionCoeff gamma d * ‖p.2‖ ^ 2 * p.1 : ℝ) : ℂ))))
    ((hf_cont.comp continuous_snd).mul (by fun_prop)).continuousOn ?_
  intro p hp; exact fourier_rhoDiffusion gamma hrho hp.1 p.2

end

end Papers.arxiv_2501_02240
