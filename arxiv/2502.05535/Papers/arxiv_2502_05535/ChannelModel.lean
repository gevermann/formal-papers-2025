module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Multibeam LEO Satellite Channel Model

Formalization of the physical multibeam low-Earth-orbit (LEO) satellite downlink channel model
from Jaehyup Seong, Juha Park, Juhwan Lee, Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, and H. Vincent
Poor, *Rate-Matching Framework for RSMA-Enabled Multibeam LEO Satellite Communications*
(`arXiv:2502.05535v1`, <https://arxiv.org/abs/2502.05535v1>, Section II-A, dedicated to the public
domain under CC0 1.0, <https://creativecommons.org/publicdomain/zero/1.0/>).

The channel coefficient between the $n_{\mathrm{t}}$-th satellite antenna feed and the $k$-th
single-antenna user combines the satellite spot-beam radiation pattern (expressed via first-kind
Bessel functions $J_1$ and $J_3$ of the off-axis angle parameter $\mu_{n_{\mathrm{t}}, k}$,
continuously extended by $1$ at the beam center $\mu = 0$), user terminal antenna gain
$G_{\mathrm{R}}$, free-space path loss across slant range $d_k$ and carrier wavelength $\lambda$,
thermal noise normalization $\sqrt{\kappa T_{\mathrm{sys}} B}$, rain attenuation
$\chi_{n_{\mathrm{t}}, k} = 10^{\chi_{n_{\mathrm{t}}, k}^{\mathrm{dB}} / 10}$, and signal phase
$\phi_{n_{\mathrm{t}}, k}$.

## Main declarations

* `Papers.arxiv_2502_05535.offAxisAngleParam`: off-axis angle parameter
  $\mu_{n_{\mathrm{t}}, k} = 2.07123 \sin(\theta_{n_{\mathrm{t}}, k}) /
  \sin(\theta_{3\,\mathrm{dB}})$, with unfolding `offAxisAngleParam_def` and `@[simp]`
  identities.
* `Papers.arxiv_2502_05535.beamGainFactor`: normalized spot-beam radiation factor
  $J_1(\mu)/(2\mu) + 36 J_3(\mu)/\mu^3$ extended by $1$ at $\mu = 0$, with unfolding
  `beamGainFactor_def`, symmetry `beamGainFactor_neg`, evenness `even_beamGainFactor`, global
  continuity `continuous_beamGainFactor`, and beam-center limit `tendsto_beamGainFactor_zero`.
* `Papers.arxiv_2502_05535.beamGain`: directional satellite spot-beam gain
  $G_{n_{\mathrm{t}}, k} = G_{\max} [\mathrm{beamGainFactor}(\mu)]^2$, with unfolding
  `beamGain_def`, global continuity `continuous_beamGain`, beam-center limit
  `tendsto_beamGain_zero`, and nonnegativity `beamGain_nonneg`.
* `Papers.arxiv_2502_05535.rainAttenuationLinear`: linear rain attenuation factor
  $\chi = 10^{\chi^{\mathrm{dB}} / 10}$, with unfolding `rainAttenuationLinear_def`, positivity
  `rainAttenuationLinear_pos`, and decibel recovery `ten_mul_log10_rainAttenuationLinear`.
* `Papers.arxiv_2502_05535.channelCoeff`: complex baseband channel coefficient
  $h_{k, n_{\mathrm{t}}}$, with unfolding `channelCoeff_def` and phase-independent modulus formula
  `norm_channelCoeff`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`, Section II-A,
`\subsection{Channel Model}`, lines 351–370):

* `\label{channel_Eq1}` (lines 356–359): `channelCoeff`, `norm_channelCoeff`.
* `\label{channelEq_2}` (lines 362–365): `offAxisAngleParam`, `beamGainFactor`, `beamGain`,
  `tendsto_beamGainFactor_zero`, `continuous_beamGainFactor`, `tendsto_beamGain_zero`,
  `continuous_beamGain`, `beamGain_nonneg`.
* Rain attenuation decibel conversion (line 369): `rainAttenuationLinear`,
  `rainAttenuationLinear_pos`, `ten_mul_log10_rainAttenuationLinear`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2502_05535

/-! ### Off-axis angle parameter and Bessel spot-beam radiation pattern -/

/-- Off-axis angle parameter
$\mu_{n_{\mathrm{t}}, k} = 2.07123 \sin(\theta_{n_{\mathrm{t}}, k}) /
\sin(\theta_{3\,\mathrm{dB}})$ relating the off-axis angle $\theta$ and $3\,\mathrm{dB}$ loss
angle $\theta_{3\,\mathrm{dB}}$. -/
def offAxisAngleParam (θ θ3dB : ℝ) : ℝ :=
  2.07123 * Real.sin θ / Real.sin θ3dB

/-- Unfolds `offAxisAngleParam` to its defining trigonometric ratio. -/
theorem offAxisAngleParam_def (θ θ3dB : ℝ) :
    offAxisAngleParam θ θ3dB = 2.07123 * Real.sin θ / Real.sin θ3dB := rfl

/-- At the beam center ($\theta = 0$), the off-axis angle parameter vanishes. -/
@[simp, grind =]
theorem offAxisAngleParam_zero_left (θ3dB : ℝ) : offAxisAngleParam 0 θ3dB = 0 := by
  simp [offAxisAngleParam_def]

/-- When $\theta_{3\,\mathrm{dB}} = 0$, `offAxisAngleParam θ 0` vanishes. -/
@[simp, grind =]
theorem offAxisAngleParam_zero_right (θ : ℝ) : offAxisAngleParam θ 0 = 0 := by
  simp [offAxisAngleParam_def]

/-- Negating the off-axis angle $\theta$ negates `offAxisAngleParam θ θ3dB`. -/
@[simp, grind =]
theorem offAxisAngleParam_neg_left (θ θ3dB : ℝ) :
    offAxisAngleParam (-θ) θ3dB = -offAxisAngleParam θ θ3dB := by
  simp [offAxisAngleParam_def, neg_div]

/-- Negating the $3\,\mathrm{dB}$ loss angle $\theta_{3\,\mathrm{dB}}$ negates
`offAxisAngleParam θ θ3dB`. -/
@[simp, grind =]
theorem offAxisAngleParam_neg_right (θ θ3dB : ℝ) :
    offAxisAngleParam θ (-θ3dB) = -offAxisAngleParam θ θ3dB := by
  simp [offAxisAngleParam_def, div_neg]

/-- Normalized satellite spot-beam radiation factor
$J_1(\mu)/(2\mu) + 36 J_3(\mu)/\mu^3$ for $\mu \ne 0$, extended continuously by its
beam-center limit $1/4 + 36/48 = 1$ at $\mu = 0$. -/
def beamGainFactor (μ : ℝ) : ℝ :=
  if μ = 0 then 1 else Real.besselJ 1 μ / (2 * μ) + 36 * Real.besselJ 3 μ / μ ^ 3

/-- Unfolds `beamGainFactor` to its piecewise Bessel-function formula. -/
theorem beamGainFactor_def (μ : ℝ) :
    beamGainFactor μ =
      if μ = 0 then 1 else Real.besselJ 1 μ / (2 * μ) + 36 * Real.besselJ 3 μ / μ ^ 3 := rfl

/-- At the beam center ($\mu = 0$), `beamGainFactor` takes the value $1$. -/
@[simp, grind =]
theorem beamGainFactor_zero : beamGainFactor 0 = 1 := by
  simp [beamGainFactor_def]

/-- Away from the beam center ($\mu \ne 0$), `beamGainFactor μ` equals
$J_1(\mu)/(2\mu) + 36 J_3(\mu)/\mu^3$. -/
theorem beamGainFactor_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) :
    beamGainFactor μ = Real.besselJ 1 μ / (2 * μ) + 36 * Real.besselJ 3 μ / μ ^ 3 := by
  simp [beamGainFactor_def, hμ]

/-- Symmetry of the normalized radiation factor under sign reversal of $\mu$. -/
@[simp, grind =]
theorem beamGainFactor_neg (μ : ℝ) : beamGainFactor (-μ) = beamGainFactor μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · have hneg : -μ ≠ 0 := neg_ne_zero.mpr hμ
    rw [beamGainFactor_of_ne_zero hneg, beamGainFactor_of_ne_zero hμ]
    have h1 : Real.besselJ 1 (-μ) = -Real.besselJ 1 μ := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Real.besselJ_int_neg]
      norm_num
    have h3 : Real.besselJ 3 (-μ) = -Real.besselJ 3 μ := by
      rw [show (3 : ℝ) = ((3 : ℤ) : ℝ) by norm_num, Real.besselJ_int_neg]
      norm_num
    rw [h1, h3]
    ring

/-- Evenness of `beamGainFactor` on `ℝ`. -/
theorem even_beamGainFactor : Function.Even beamGainFactor :=
  beamGainFactor_neg

private def besselSeriesQuot (n : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ,
    (-1 : ℂ) ^ j / (2 ^ (2 * j + n) * (j.factorial : ℂ) * ((j + n).factorial : ℂ)) *
      z ^ (2 * j)

private theorem besselSeriesQuot_zero (n : ℕ) :
    besselSeriesQuot n 0 = 1 / ((2 ^ n * n.factorial : ℕ) : ℂ) := by
  rw [besselSeriesQuot, tsum_eq_single 0]
  · simp
  · intro j hj
    have h2j : 2 * j ≠ 0 := by omega
    simp [zero_pow h2j]

private theorem norm_besselSeriesQuot_term_le (n j : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖(-1 : ℂ) ^ j / (2 ^ (2 * j + n) * (j.factorial : ℂ) * ((j + n).factorial : ℂ)) *
      z ^ (2 * j)‖ ≤ (R ^ 2) ^ j / (j.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_mul,
    norm_pow, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * j + n) := by
    exact_mod_cast Nat.one_le_pow (2 * j + n) 2 (by omega)
  have hfac : (1 : ℝ) ≤ ((j + n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (j + n)
  have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hden : (j.factorial : ℝ) ≤
      (2 : ℝ) ^ (2 * j + n) * (j.factorial : ℝ) * ((j + n).factorial : ℝ) := by
    calc (j.factorial : ℝ)
        = 1 * (j.factorial : ℝ) * 1 := by ring
      _ ≤ (2 : ℝ) ^ (2 * j + n) * (j.factorial : ℝ) * ((j + n).factorial : ℝ) := by
        gcongr
  have hnum : ‖z‖ ^ (2 * j) ≤ (R ^ 2) ^ j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg ‖z‖) (pow_le_pow_left₀ (norm_nonneg z) hz 2) j
  calc (1 : ℝ) / ((2 : ℝ) ^ (2 * j + n) * (j.factorial : ℝ) * ((j + n).factorial : ℝ)) *
        ‖z‖ ^ (2 * j)
      = ‖z‖ ^ (2 * j) / ((2 : ℝ) ^ (2 * j + n) * (j.factorial : ℝ) * ((j + n).factorial : ℝ)) := by
        rw [one_div_mul_eq_div]
    _ ≤ (R ^ 2) ^ j / (j.factorial : ℝ) := by
        gcongr

private theorem summable_besselSeriesQuot (n : ℕ) (z : ℂ) :
    Summable (fun j : ℕ ↦
      (-1 : ℂ) ^ j / (2 ^ (2 * j + n) * (j.factorial : ℂ) * ((j + n).factorial : ℂ)) *
        z ^ (2 * j)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (‖z‖ ^ 2))
    fun j ↦ norm_besselSeriesQuot_term_le n j le_rfl

private theorem complex_besselJ_eq_pow_mul (n : ℕ) (z : ℂ) :
    Complex.besselJ n z = z ^ n * besselSeriesQuot n z := by
  have hsum : HasSum (fun j : ℕ ↦
      z ^ n * ((-1 : ℂ) ^ j /
        (2 ^ (2 * j + n) * (j.factorial : ℂ) * ((j + n).factorial : ℂ)) * z ^ (2 * j)))
      (z ^ n * besselSeriesQuot n z) :=
    (summable_besselSeriesQuot n z).hasSum.mul_left (z ^ n)
  refine (Complex.hasSum_besselJ_natCast n z).unique (hsum.congr_fun fun j ↦ ?_)
  have h2 : (2 : ℂ) ^ (2 * j + n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hjn : ((j + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + n))
  rw [div_pow, pow_add]
  field_simp

private theorem real_besselJ_eq_pow_mul (n : ℕ) (μ : ℝ) :
    Real.besselJ n μ = μ ^ n * (besselSeriesQuot n μ).re := by
  rw [Real.besselJ_eq_re]
  simp only [Complex.ofReal_natCast]
  rw [complex_besselJ_eq_pow_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private theorem continuous_besselSeriesQuot (n : ℕ) : Continuous (besselSeriesQuot n) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hcont : ContinuousOn (besselSeriesQuot n) (Metric.ball (0 : ℂ) R) := by
    refine continuousOn_tsum (fun j ↦ by fun_prop)
      (Real.summable_pow_div_factorial (R ^ 2)) fun j z hz ↦ ?_
    have hzR : ‖z‖ ≤ R := (by simpa [dist_zero_right] using Metric.mem_ball.mp hz : ‖z‖ < R).le
    exact norm_besselSeriesQuot_term_le n j hzR
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_add_one ‖z₀‖
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds hz₀)

private theorem beamGainFactor_eq_series (μ : ℝ) :
    beamGainFactor μ =
      (1 / 2 : ℝ) * (besselSeriesQuot 1 μ).re + 36 * (besselSeriesQuot 3 μ).re := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [beamGainFactor_zero, Complex.ofReal_zero, besselSeriesQuot_zero 1,
      besselSeriesQuot_zero 3]
    norm_num
  · have h1 := real_besselJ_eq_pow_mul 1 μ
    have h3 := real_besselJ_eq_pow_mul 3 μ
    norm_num at h1 h3
    rw [beamGainFactor_of_ne_zero hμ, h1, h3]
    field_simp

/-- The normalized spot-beam radiation factor `beamGainFactor` is continuous on all of `ℝ`,
including across the removable singularity at $\mu = 0$. -/
@[fun_prop]
theorem continuous_beamGainFactor : Continuous beamGainFactor := by
  have hfun : beamGainFactor = fun μ : ℝ ↦
      (1 / 2 : ℝ) * (besselSeriesQuot 1 μ).re + 36 * (besselSeriesQuot 3 μ).re :=
    funext beamGainFactor_eq_series
  rw [hfun]
  exact (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_besselSeriesQuot 1).comp Complex.continuous_ofReal))).add
    (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_besselSeriesQuot 3).comp Complex.continuous_ofReal)))

/-- Removable-singularity limit of the normalized spot-beam radiation factor at the beam center:
`beamGainFactor μ → 1` as `μ → 0`. -/
theorem tendsto_beamGainFactor_zero : Filter.Tendsto beamGainFactor (𝓝 0) (𝓝 1) := by
  simpa using (continuous_beamGainFactor.continuousAt (x := 0)).tendsto

/-! ### Directional satellite spot-beam gain -/

/-- Directional satellite spot-beam gain
$G_{n_{\mathrm{t}}, k} = G_{\max} [J_1(\mu)/(2\mu) + 36 J_3(\mu)/\mu^3]^2$, where $G_{\max}$ is
the maximum beam gain at the beam center ($\mu = 0$). -/
def beamGain (gMax μ : ℝ) : ℝ :=
  gMax * (beamGainFactor μ) ^ 2

/-- Unfolds `beamGain` to $G_{\max} \cdot [\mathrm{beamGainFactor}(\mu)]^2$. -/
theorem beamGain_def (gMax μ : ℝ) :
    beamGain gMax μ = gMax * (beamGainFactor μ) ^ 2 := rfl

/-- When the beam-center maximum gain $G_{\max}$ vanishes, `beamGain 0 μ` vanishes. -/
@[simp, grind =]
theorem beamGain_zero_left (μ : ℝ) : beamGain 0 μ = 0 := by
  simp [beamGain_def]

/-- At the beam center ($\mu = 0$), `beamGain gMax 0` equals $G_{\max}$. -/
@[simp, grind =]
theorem beamGain_zero_right (gMax : ℝ) : beamGain gMax 0 = gMax := by
  simp [beamGain_def]

/-- Away from the beam center ($\mu \ne 0$), `beamGain gMax μ` equals
$G_{\max} [J_1(\mu)/(2\mu) + 36 J_3(\mu)/\mu^3]^2$. -/
theorem beamGain_of_ne_zero (gMax : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    beamGain gMax μ =
      gMax * (Real.besselJ 1 μ / (2 * μ) + 36 * Real.besselJ 3 μ / μ ^ 3) ^ 2 := by
  simp [beamGain_def, beamGainFactor_of_ne_zero hμ]

/-- Symmetry of `beamGain gMax` under sign reversal of $\mu$. -/
@[simp, grind =]
theorem beamGain_neg (gMax μ : ℝ) : beamGain gMax (-μ) = beamGain gMax μ := by
  simp [beamGain_def]

/-- Evenness of `beamGain gMax` on `ℝ`. -/
theorem even_beamGain (gMax : ℝ) : Function.Even (beamGain gMax) :=
  beamGain_neg gMax

/-- For any maximum beam gain $G_{\max}$, `beamGain gMax` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_beamGain (gMax : ℝ) : Continuous (beamGain gMax) := by
  have hfun : beamGain gMax = fun μ ↦ gMax * beamGainFactor μ ^ 2 :=
    funext (beamGain_def gMax)
  rw [hfun]
  exact continuous_const.mul (continuous_beamGainFactor.pow 2)

/-- As $\mu \to 0$, `beamGain gMax μ` converges to the beam-center maximum gain $G_{\max}$. -/
theorem tendsto_beamGain_zero (gMax : ℝ) :
    Filter.Tendsto (beamGain gMax) (𝓝 0) (𝓝 gMax) := by
  simpa using ((continuous_beamGain gMax).continuousAt (x := 0)).tendsto

/-- For nonnegative maximum beam gain $0 \le G_{\max}$, `beamGain gMax μ` is nonnegative for every
$\mu \in \mathbb{R}$. -/
theorem beamGain_nonneg {gMax : ℝ} (hgMax : 0 ≤ gMax) (μ : ℝ) :
    0 ≤ beamGain gMax μ := by
  rw [beamGain_def]
  exact mul_nonneg hgMax (sq_nonneg _)

/-- At the beam center ($\theta = 0$), the directional spot-beam gain evaluated at
`offAxisAngleParam 0 θ3dB` equals $G_{\max}$. -/
theorem beamGain_offAxisAngleParam_zero_left (gMax θ3dB : ℝ) :
    beamGain gMax (offAxisAngleParam 0 θ3dB) = gMax := by
  simp

/-! ### Rain attenuation and complex channel coefficient -/

/-- Linear rain attenuation factor $\chi = 10^{\chi^{\mathrm{dB}} / 10}$ corresponding to
decibel rain attenuation $\chi^{\mathrm{dB}} = 10 \log_{10}(\chi)$. -/
def rainAttenuationLinear (χdB : ℝ) : ℝ :=
  (10 : ℝ) ^ (χdB / 10)

/-- Unfolds `rainAttenuationLinear` to $10^{\chi^{\mathrm{dB}} / 10}$. -/
theorem rainAttenuationLinear_def (χdB : ℝ) :
    rainAttenuationLinear χdB = (10 : ℝ) ^ (χdB / 10) := rfl

/-- Zero decibel rain attenuation gives unit linear attenuation factor $1$. -/
@[simp, grind =]
theorem rainAttenuationLinear_zero : rainAttenuationLinear 0 = 1 := by
  simp [rainAttenuationLinear_def]

/-- Negating decibel rain attenuation inverts the linear attenuation factor. -/
@[simp, grind =]
theorem rainAttenuationLinear_neg (χdB : ℝ) :
    rainAttenuationLinear (-χdB) = (rainAttenuationLinear χdB)⁻¹ := by
  rw [rainAttenuationLinear_def, rainAttenuationLinear_def, neg_div,
    Real.rpow_neg (by norm_num)]

/-- Addition of decibel rain attenuations corresponds to multiplication of linear factors. -/
theorem rainAttenuationLinear_add (χdB₁ χdB₂ : ℝ) :
    rainAttenuationLinear (χdB₁ + χdB₂) =
      rainAttenuationLinear χdB₁ * rainAttenuationLinear χdB₂ := by
  rw [rainAttenuationLinear_def, rainAttenuationLinear_def, rainAttenuationLinear_def, add_div,
    Real.rpow_add (by norm_num)]

/-- The linear rain attenuation factor $10^{\chi^{\mathrm{dB}} / 10}$ is strictly positive for all
$\chi^{\mathrm{dB}} \in \mathbb{R}$. -/
theorem rainAttenuationLinear_pos (χdB : ℝ) : 0 < rainAttenuationLinear χdB := by
  rw [rainAttenuationLinear_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- The linear rain attenuation factor is nonnegative. -/
theorem rainAttenuationLinear_nonneg (χdB : ℝ) : 0 ≤ rainAttenuationLinear χdB :=
  (rainAttenuationLinear_pos χdB).le

/-- Decibel recovery identity $10 \log_{10}(10^{\chi^{\mathrm{dB}} / 10}) = \chi^{\mathrm{dB}}$. -/
@[simp, grind =]
theorem ten_mul_log10_rainAttenuationLinear (χdB : ℝ) :
    10 * Real.logb 10 (rainAttenuationLinear χdB) = χdB := by
  rw [rainAttenuationLinear_def, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Linear recovery identity $10^{(10 \log_{10} \chi) / 10} = \chi$ for strictly positive linear
attenuation $0 < \chi$. -/
theorem rainAttenuationLinear_ten_mul_log10 {χ : ℝ} (hχ : 0 < χ) :
    rainAttenuationLinear (10 * Real.logb 10 χ) = χ := by
  rw [rainAttenuationLinear_def, mul_div_cancel_left₀ _ (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hχ]

/-- Complex baseband channel coefficient
$h_{k, n_{\mathrm{t}}} = \frac{\sqrt{G_{n_{\mathrm{t}}, k} G_{\mathrm{R}}}}
{4\pi (d_k / \lambda) \sqrt{\kappa T_{\mathrm{sys}} B}} \chi_{n_{\mathrm{t}}, k}^{-1/2}
e^{-j \phi_{n_{\mathrm{t}}, k}}$ between the $n_{\mathrm{t}}$-th satellite feed and $k$-th user. -/
def channelCoeff (gGain gR d wavelength kappa tSys bandwidth χ ϕ : ℝ) : ℂ :=
  ((Real.sqrt (gGain * gR) /
    (4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth)) *
    χ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (ϕ : ℂ))

/-- Unfolds `channelCoeff` to its complex baseband channel formula. -/
theorem channelCoeff_def (gGain gR d wavelength kappa tSys bandwidth χ ϕ : ℝ) :
    channelCoeff gGain gR d wavelength kappa tSys bandwidth χ ϕ =
      ((Real.sqrt (gGain * gR) /
        (4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth)) *
        χ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ϕ : ℂ)) := rfl

/-- At zero signal phase ($\phi = 0$), `channelCoeff` reduces to its real amplitude embedded in
`ℂ`. -/
@[simp, grind =]
theorem channelCoeff_zero_phase (gGain gR d wavelength kappa tSys bandwidth χ : ℝ) :
    channelCoeff gGain gR d wavelength kappa tSys bandwidth χ 0 =
      ((Real.sqrt (gGain * gR) /
        (4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth)) *
        χ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  simp [channelCoeff_def]

/-- When the satellite beam gain $G_{n_{\mathrm{t}}, k}$ vanishes, `channelCoeff` vanishes. -/
@[simp, grind =]
theorem channelCoeff_zero_gGain (gR d wavelength kappa tSys bandwidth χ ϕ : ℝ) :
    channelCoeff 0 gR d wavelength kappa tSys bandwidth χ ϕ = 0 := by
  simp [channelCoeff_def]

/-- When the user terminal antenna gain $G_{\mathrm{R}}$ vanishes, `channelCoeff` vanishes. -/
@[simp, grind =]
theorem channelCoeff_zero_gR (gGain d wavelength kappa tSys bandwidth χ ϕ : ℝ) :
    channelCoeff gGain 0 d wavelength kappa tSys bandwidth χ ϕ = 0 := by
  simp [channelCoeff_def]

/-- When the linear rain attenuation factor $\chi$ vanishes, `channelCoeff` vanishes under totalized
real power. -/
@[simp, grind =]
theorem channelCoeff_zero_chi (gGain gR d wavelength kappa tSys bandwidth ϕ : ℝ) :
    channelCoeff gGain gR d wavelength kappa tSys bandwidth 0 ϕ = 0 := by
  simp [channelCoeff_def]

/-- Shifting the signal phase by $\Delta\phi$ multiplies `channelCoeff` by
$\exp(-i\,\Delta\phi)$. -/
theorem channelCoeff_phase_add (gGain gR d wavelength kappa tSys bandwidth χ ϕ Δϕ : ℝ) :
    channelCoeff gGain gR d wavelength kappa tSys bandwidth χ (ϕ + Δϕ) =
      channelCoeff gGain gR d wavelength kappa tSys bandwidth χ ϕ *
        Complex.exp (-Complex.I * (Δϕ : ℂ)) := by
  simp only [channelCoeff_def, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- For nonnegative physical parameters, the modulus of `channelCoeff` equals its real amplitude
factor and is independent of the signal phase $\phi$. -/
theorem norm_channelCoeff {gGain gR d wavelength kappa tSys bandwidth χ : ℝ}
    (hgGain : 0 ≤ gGain) (hgR : 0 ≤ gR) (hd : 0 ≤ d) (hwavelength : 0 ≤ wavelength)
    (hkappa : 0 ≤ kappa) (htSys : 0 ≤ tSys) (hbandwidth : 0 ≤ bandwidth) (hχ : 0 ≤ χ)
    (ϕ : ℝ) :
    ‖channelCoeff gGain gR d wavelength kappa tSys bandwidth χ ϕ‖ =
      Real.sqrt (gGain * gR) /
        (4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth)) *
        χ ^ (-(1 / 2 : ℝ)) := by
  have hgProd : 0 ≤ gGain * gR := mul_nonneg hgGain hgR
  have hsqrtG : 0 ≤ Real.sqrt (gGain * gR) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_nonneg hgProd _
  have hdw : 0 ≤ d / wavelength := div_nonneg hd hwavelength
  have hnoise : 0 ≤ kappa * tSys * bandwidth := mul_nonneg (mul_nonneg hkappa htSys) hbandwidth
  have hsqrtNoise : 0 ≤ Real.sqrt (kappa * tSys * bandwidth) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_nonneg hnoise _
  have hden : 0 ≤ 4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth) :=
    mul_nonneg (mul_nonneg (by positivity) hdw) hsqrtNoise
  have hamp : 0 ≤ Real.sqrt (gGain * gR) /
      (4 * Real.pi * (d / wavelength) * Real.sqrt (kappa * tSys * bandwidth)) *
      χ ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (div_nonneg hsqrtG hden) (Real.rpow_nonneg hχ _)
  have hexp : ‖Complex.exp (-Complex.I * (ϕ : ℂ))‖ = 1 := by
    rw [show -Complex.I * (ϕ : ℂ) = (((-ϕ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [channelCoeff_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp,
    hexp, mul_one]

/-- Phase invariance of the channel modulus for arbitrary real parameters. -/
theorem norm_channelCoeff_eq_of_phase (gGain gR d wavelength kappa tSys bandwidth χ ϕ₁ ϕ₂ : ℝ) :
    ‖channelCoeff gGain gR d wavelength kappa tSys bandwidth χ ϕ₁‖ =
      ‖channelCoeff gGain gR d wavelength kappa tSys bandwidth χ ϕ₂‖ := by
  simp only [channelCoeff_def, norm_mul]
  congr 1
  rw [show -Complex.I * (ϕ₁ : ℂ) = (((-ϕ₁ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    show -Complex.I * (ϕ₂ : ℂ) = (((-ϕ₂ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

end Papers.arxiv_2502_05535

end
