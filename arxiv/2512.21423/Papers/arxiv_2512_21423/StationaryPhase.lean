module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.DiracCauchy
public import Papers.arxiv_2512_21423.TransportReduction

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stationary Phase Approximation for 1D Free Dirac Wave Packets

Stationary phase approximation and spinor wave-packet decomposition for the 1D free Dirac equation
(`arXiv:2512.21423v2`, §3.2 & Appendix A) under standard Lean axioms: exact 1D Fourier dispersion
propagator `diracFourierSol` and agreement with `psiMinus`/`psiPlus` on $t \ge 0$ via Dirac Cauchy
uniqueness; global uniform $O(1 / w)$ stationary phase error bounds on $\mathbb{R}_{\ge 0} \times
\mathbb{R}$; semiclassical remainder estimates on $[|v_0| T / 2, T] \times \mathbb{R}$ activating
$j_0 E_0 < w t$ via `spaThreshold` with threshold $\Omega(p_0, T, \sigma)$ independent of
$\varepsilon$; chiral parity and full complex two-component decompositions (`spaUComplex`,
`spaUMixed`) specialized to $\vartheta = 0$ (`spaUPos`), `energyPacketPos` (only `phiMinusPacket`
survives), and `energyPacketNeg` (only `phiPlusPacket` survives).

## Main declarations

- `Papers.arxiv_2512_21423.fourierGaussianHat`, `Papers.arxiv_2512_21423.diracFourierSol`,
  `Papers.arxiv_2512_21423.isMacroDiracSolution_diracFourierSol`,
  `Papers.arxiv_2512_21423.psiMinus_eq_diracFourierSol`,
  `Papers.arxiv_2512_21423.psiPlus_eq_diracFourierSol`
- `Papers.arxiv_2512_21423.spaU1_eq_fourier`,
  `Papers.arxiv_2512_21423.norm_psiMinus_sub_spaU1Minus_le`,
  `Papers.arxiv_2512_21423.norm_psiPlus_sub_spaU1Plus_le`,
  `Papers.arxiv_2512_21423.stationary_phase_approx`, `Papers.arxiv_2512_21423.spaThreshold`,
  `Papers.arxiv_2512_21423.stationary_phase_approx_eps`
- `Papers.arxiv_2512_21423.diracBesselSol_psiComplexInit_eq`,
  `Papers.arxiv_2512_21423.spaUComplex_eq_packets`,
  `Papers.arxiv_2512_21423.spaUMixed_eq_spaUComplex`,
  `Papers.arxiv_2512_21423.norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le`,
  `Papers.arxiv_2512_21423.norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two`,
  `Papers.arxiv_2512_21423.stationary_phase_approx_complex`,
  `Papers.arxiv_2512_21423.stationary_phase_approx_complex_eps`,
  `Papers.arxiv_2512_21423.spaUMixed_eq_packets`,
  `Papers.arxiv_2512_21423.stationary_phase_approx_mixed`,
  `Papers.arxiv_2512_21423.spaUPos_eq_thetaPos`,
  `Papers.arxiv_2512_21423.psiMixedInit_thetaPos_eq_energyPacketPos`,
  `Papers.arxiv_2512_21423.spaUMixed_thetaPos_eq_phiMinusPacket`,
  `Papers.arxiv_2512_21423.psiComplexInit_energyPacketNeg_eq`,
  `Papers.arxiv_2512_21423.spaUComplex_energyPacketNeg_eq`

## Source correspondence

- `nptz_arxiv.tex` (`arXiv:2512.21423v2`): §3.2 `\label{thm:SPA}`, `\label{UpmSPA}`
  (lines 439–516) and Appendix A threshold `\Omega_0` (lines 830–836).
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Real Topology

/-! ### 1. Exact Fourier Dispersion Propagator and Bridge to `diracBesselSol` -/

private lemma energy0_def (p : ℝ) : energy0 p = Real.sqrt (1 + p ^ 2) := rfl
private lemma vel0_def (p : ℝ) : vel0 p = p / Real.sqrt (1 + p ^ 2) := rfl
private lemma phiPlusPacket_def (w p σ t s : ℝ) : phiPlusPacket w p σ t s =
    (gaussianAmp σ (s + vel0 p * t) : ℂ) * exp (I * (w : ℂ) * ((p * s + energy0 p * t : ℝ) : ℂ)) :=
  rfl
private lemma phiMinusPacket_def (w p σ t s : ℝ) : phiMinusPacket w p σ t s =
    (gaussianAmp σ (s - vel0 p * t) : ℂ) * exp (I * (w : ℂ) * ((p * s - energy0 p * t : ℝ) : ℂ)) :=
  rfl
private lemma spaU1Minus_def (w p σ t s : ℝ) : spaU1Minus w p σ t s =
    (1 / (2 * (energy0 p : ℂ))) * (phiMinusPacket w p σ t s - phiPlusPacket w p σ t s) := rfl
private lemma spaU1Plus_def (w p σ t s : ℝ) : spaU1Plus w p σ t s = (1 / (2 * (energy0 p : ℂ))) *
    (phiMinusPacket w p σ t s * ((energy0 p - p : ℝ) : ℂ) +
      phiPlusPacket w p σ t s * ((energy0 p + p : ℝ) : ℂ)) := rfl
private lemma spaU2Minus_def (w p σ t s : ℝ) : spaU2Minus w p σ t s = (1 / (2 * (energy0 p : ℂ))) *
    (phiPlusPacket w p σ t s * ((energy0 p - p : ℝ) : ℂ) +
      phiMinusPacket w p σ t s * ((energy0 p + p : ℝ) : ℂ)) := rfl
private lemma spaU2Plus_def (w p σ t s : ℝ) : spaU2Plus w p σ t s =
    (1 / (2 * (energy0 p : ℂ))) * (-phiPlusPacket w p σ t s + phiMinusPacket w p σ t s) := rfl
@[simp, grind =] lemma spaUMixed_zero (ϑ w p₀ σ t s : ℝ) : spaUMixed ϑ w p₀ σ t s 0 =
    (Real.sin (ϑ / 2) : ℂ) * spaU1Minus w p₀ σ t s +
      (Real.cos (ϑ / 2) : ℂ) * spaU2Minus w p₀ σ t s := rfl
@[simp, grind =] lemma spaUMixed_one (ϑ w p₀ σ t s : ℝ) : spaUMixed ϑ w p₀ σ t s 1 =
    (Real.sin (ϑ / 2) : ℂ) * spaU1Plus w p₀ σ t s +
      (Real.cos (ϑ / 2) : ℂ) * spaU2Plus w p₀ σ t s := rfl
private lemma spaUPos_def (w p σ t s : ℝ) : spaUPos w p σ t s = spaUMixed 0 w p σ t s := rfl
private abbrev cis (x : ℝ) : ℂ := exp (I * (x : ℂ))
private lemma cis_neg (x : ℝ) : cis (-x) = exp (-I * (x : ℂ)) := by
  simp only [cis, ofReal_neg, mul_neg, neg_mul]
private lemma norm_cis (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, mul_comm I, norm_exp_ofReal_mul_I]
private lemma cis_eq_cos_add_sin (x : ℝ) : cis x = (Real.cos x : ℂ) + I * (Real.sin x : ℂ) := by
  rw [cis, mul_comm I, exp_mul_I, ofReal_cos, ofReal_sin]; ring
private lemma cis_neg_eq_cos_sub_sin (x : ℝ) :
    exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - I * (Real.sin x : ℂ) := by
  rw [← cis_neg, cis_eq_cos_add_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]; ring
private lemma exp_I_mul₂ (a b : ℝ) : exp (I * (a : ℂ) * (b : ℂ)) = cis (a * b) := by
  simp only [cis, ofReal_mul, mul_assoc]
private lemma exp_I_mul₃ (a b c : ℝ) : exp (I * (a : ℂ) * (b : ℂ) * (c : ℂ)) = cis (a * b * c) := by
  simp only [cis, ofReal_mul]; ring_nf
/-- Lower bound $1 \le E_0(p)$ on dimensionless energy `energy0`. -/
lemma one_le_energy0 (p : ℝ) : 1 ≤ energy0 p := by
  rw [energy0_def]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p])
/-- Strict positivity of `energy0`. -/
lemma energy0_pos (p : ℝ) : 0 < energy0 p := lt_of_lt_of_le zero_lt_one (one_le_energy0 p)
/-- Mass-shell identity $E_0(p)^2 = 1 + p^2$. -/
lemma energy0_sq (p : ℝ) : energy0 p ^ 2 = 1 + p ^ 2 := by
  rw [energy0_def, Real.sq_sqrt (by positivity)]
/-- Sublinear bound $|p| \le E_0(p)$. -/
lemma abs_le_energy0 (p : ℝ) : |p| ≤ energy0 p := by
  rw [energy0_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
/-- Strict subluminal bound $|v_0(p)| < 1$ on dimensionless group velocity `vel0`. -/
lemma abs_vel0_lt_one (p : ℝ) : |vel0 p| < 1 := by
  rw [vel0_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    div_lt_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
/-- Momentum-space Gaussian profile
$\hat{f}_\sigma(\eta) = (8\pi\sigma^2)^{1/4} e^{-\sigma^2\eta^2}$ for `gaussianAmp σ`. -/
@[expose] def fourierGaussianHat (σ η : ℝ) : ℝ :=
  (8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4) * Real.exp (-σ ^ 2 * η ^ 2)
lemma fourierGaussianHat_def (σ η : ℝ) : fourierGaussianHat σ η =
    (8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4) * Real.exp (-σ ^ 2 * η ^ 2) := rfl
/-- Nonnegativity of `fourierGaussianHat`. -/
lemma fourierGaussianHat_nonneg (σ η : ℝ) : 0 ≤ fourierGaussianHat σ η := by
  rw [fourierGaussianHat_def]; positivity
private lemma continuous_fourierGaussianHat (σ : ℝ) : Continuous (fourierGaussianHat σ) := by
  rw [funext (fourierGaussianHat_def σ)]; fun_prop
private lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma rpow_neg_quarter_pow_four {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 : ℝ) / 4)) ^ 4 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show (-(1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
private lemma fourier_real_gaussian_eval {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (∫ x : ℝ, exp (I * (t : ℂ) * (x : ℂ)) * exp (-(b : ℂ) * (x : ℂ) ^ 2)) =
      ((Real.sqrt (Real.pi / b) * Real.exp (-t ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have hfg := fourierIntegral_gaussian (b := (b : ℂ)) (by rw [ofReal_re]; exact hb) (t : ℂ)
  have hcp : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← ofReal_div, ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
    push_cast; rfl
  rw [hfg, hcp, ofReal_mul, ofReal_exp]; push_cast; rfl
/-- Forward 1D Fourier integral of `gaussianAmp σ` for $\sigma > 0$. -/
theorem fourier_integral_gaussianAmp {σ : ℝ} (hσ : 0 < σ) (η : ℝ) :
    (∫ s : ℝ, exp (-I * (η : ℂ) * (s : ℂ)) * (gaussianAmp σ s : ℂ)) = fourierGaussianHat σ η := by
  let b : ℝ := (4 * σ ^ 2)⁻¹; have hb : 0 < b := by positivity
  have hint : (fun s : ℝ ↦ exp (-I * (η : ℂ) * (s : ℂ)) * (gaussianAmp σ s : ℂ)) =
      fun s : ℝ ↦ (((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
        (exp (I * ((-η : ℝ) : ℂ) * (s : ℂ)) * exp (-(b : ℂ) * (s : ℂ) ^ 2)) := by
    ext s; rw [gaussianAmp_def, show -s ^ 2 / (4 * σ ^ 2) = -b * s ^ 2 by dsimp [b]; ring]
    push_cast; rw [show -I * (η : ℂ) * (s : ℂ) = I * -(η : ℂ) * (s : ℂ) by ring]; ring
  have hpre := (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp <|
    show ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.sqrt (Real.pi / b)) ^ 4 =
        ((8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4)) ^ 4 by
      rw [mul_pow, rpow_neg_quarter_pow_four (by positivity), rpow_quarter_pow_four (by positivity),
        show Real.sqrt (Real.pi / b) ^ 4 = (Real.sqrt (Real.pi / b) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)]
      dsimp [b]; field_simp [Real.pi_ne_zero, hσ.ne']; ring
  rw [hint, integral_const_mul, fourier_real_gaussian_eval hb (-η),
    show -(-η) ^ 2 / (4 * b) = -σ ^ 2 * η ^ 2 by dsimp [b]; field_simp [hσ.ne'],
    fourierGaussianHat_def, ← hpre]; push_cast; ring
/-- Inverse 1D Fourier integral recovering `gaussianAmp σ` from `fourierGaussianHat σ`. -/
theorem inv_fourier_integral_fourierGaussianHat {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ((2 * Real.pi)⁻¹ : ℂ) * (∫ η : ℝ, exp (I * (x : ℂ) * (η : ℂ)) * (fourierGaussianHat σ η : ℂ)) =
      gaussianAmp σ x := by
  let b : ℝ := σ ^ 2; have hb : 0 < b := sq_pos_of_pos hσ
  have hint : (fun η : ℝ ↦ exp (I * (x : ℂ) * (η : ℂ)) * (fourierGaussianHat σ η : ℂ)) =
      fun η : ℝ ↦ (((8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        (exp (I * (x : ℂ) * (η : ℂ)) * exp (-(b : ℂ) * (η : ℂ) ^ 2)) := by
    ext η; rw [fourierGaussianHat_def, show -σ ^ 2 * η ^ 2 = -b * η ^ 2 from rfl]; push_cast; ring
  have hpre := (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp <|
    show ((2 * Real.pi)⁻¹ * (8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.pi / b)) ^ 4 =
        ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4)) ^ 4 by
      rw [mul_pow, mul_pow, rpow_quarter_pow_four (by positivity),
        rpow_neg_quarter_pow_four (by positivity),
        show Real.sqrt (Real.pi / b) ^ 4 = (Real.sqrt (Real.pi / b) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (div_nonneg Real.pi_pos.le hb.le)]
      dsimp [b]; field_simp [Real.pi_ne_zero, hσ.ne']; ring
  rw [hint, integral_const_mul, fourier_real_gaussian_eval hb x, gaussianAmp_def, ← hpre]
  dsimp [b]; push_cast; ring
/-- Momentum-space Dirac symbol $\begin{pmatrix} p & 1 \\ 1 & -p \end{pmatrix}$. -/
@[expose] def diracMomMat (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -(p : ℂ)
/-- Momentum-space 1D Dirac dispersion propagator
$\cos(w t E(p)) I - i \frac{\sin(w t E(p))}{E(p)} \begin{pmatrix} p & 1 \\ 1 & -p \end{pmatrix}$. -/
@[expose] def diracDispersionProp (w t p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (w * t * energy0 p) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (I * ((Real.sin (w * t * energy0 p) / energy0 p : ℝ) : ℂ)) • diracMomMat p
/-- Exact 1D Fourier integral solution for Gaussian initial data
$s \mapsto (c_0, c_1)^T f_\sigma(s) e^{i w p_0 s}$. -/
@[expose] def diracFourierSol (w c₀ c₁ p₀ σ t s : ℝ) : Fin 2 → ℂ :=
  fun i ↦ ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) *
    ∫ η : ℝ, (fourierGaussianHat σ η : ℂ) * exp (I * (η : ℂ) * (s : ℂ)) *
      (diracDispersionProp w t (p₀ + η / w)).mulVec ![(c₀ : ℂ), (c₁ : ℂ)] i
@[simp, grind =] lemma diracFourierSol_apply (w c₀ c₁ p₀ σ t s : ℝ) (i : Fin 2) :
    diracFourierSol w c₀ c₁ p₀ σ t s i =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) *
        ∫ η : ℝ, (fourierGaussianHat σ η : ℂ) * exp (I * (η : ℂ) * (s : ℂ)) *
          (diracDispersionProp w t (p₀ + η / w)).mulVec ![(c₀ : ℂ), (c₁ : ℂ)] i := rfl
/-- Positive-energy ($e^{-i w t E(p)}$) spectral projection components for `(c₀, c₁)`. -/
@[expose] def modeCoeffMinus (c₀ c₁ p : ℝ) : Fin 2 → ℝ
  | 0 => ((energy0 p + p) * c₀ + c₁) / (2 * energy0 p)
  | 1 => (c₀ + (energy0 p - p) * c₁) / (2 * energy0 p)
/-- Negative-energy ($e^{i w t E(p)}$) spectral projection components for `(c₀, c₁)`. -/
@[expose] def modeCoeffPlus (c₀ c₁ p : ℝ) : Fin 2 → ℝ
  | 0 => ((energy0 p - p) * c₀ - c₁) / (2 * energy0 p)
  | 1 => (-c₀ + (energy0 p + p) * c₁) / (2 * energy0 p)
private lemma continuous_energy0 : Continuous energy0 := by rw [funext energy0_def]; fun_prop
private lemma continuous_modeCoeff (c₀ c₁ : ℝ) (i : Fin 2) :
    Continuous (modeCoeffMinus c₀ c₁ · i) ∧ Continuous (modeCoeffPlus c₀ c₁ · i) := by
  have hcE := continuous_energy0; have h2E : Continuous (2 * energy0 ·) := continuous_const.mul hcE
  have hne (p : ℝ) : 2 * energy0 p ≠ 0 := by linarith [energy0_pos p]
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> dsimp [modeCoeffMinus, modeCoeffPlus] <;>
    exact ⟨(by fun_prop : Continuous _).div h2E hne, (by fun_prop : Continuous _).div h2E hne⟩
private lemma diracDispersionProp_mulVec_eq_modes (w t p c₀ c₁ : ℝ) (i : Fin 2) :
    (diracDispersionProp w t p).mulVec ![(c₀ : ℂ), (c₁ : ℂ)] i =
      (modeCoeffMinus c₀ c₁ p i : ℂ) * exp (-I * ((w * t * energy0 p : ℝ) : ℂ)) +
        (modeCoeffPlus c₀ c₁ p i : ℂ) * exp (I * ((w * t * energy0 p : ℝ) : ℂ)) := by
  have hE : (energy0 p : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy0_pos p).ne'
  rw [cis_neg_eq_cos_sub_sin (w * t * energy0 p)]
  change _ = _ + (modeCoeffPlus c₀ c₁ p i : ℂ) * cis (w * t * energy0 p)
  rw [cis_eq_cos_add_sin (w * t * energy0 p)]; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    (simp only [diracDispersionProp, diracMomMat, modeCoeffMinus, modeCoeffPlus, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; push_cast; field_simp [hE]; ring)
private lemma abs_modeCoeff_le (c₀ c₁ p : ℝ) (i : Fin 2) :
    |modeCoeffMinus c₀ c₁ p i| ≤ |c₀| + |c₁| ∧ |modeCoeffPlus c₀ c₁ p i| ≤ |c₀| + |c₁| := by
  have hp := abs_le.mp (abs_le_energy0 p); have hE1 := one_le_energy0 p
  have h2E : 0 < 2 * energy0 p := by linarith
  have hp1 : 0 ≤ energy0 p + p := by linarith
  have hp2 : 0 ≤ energy0 p - p := by linarith
  have hm0a := mul_nonneg hp2 (abs_nonneg c₀); have hm0b := mul_nonneg hp1 (abs_nonneg c₀)
  have hm1a := mul_nonneg hp2 (abs_nonneg c₁); have hm1b := mul_nonneg hp1 (abs_nonneg c₁)
  have hmE0 := mul_nonneg (show 0 ≤ 2 * energy0 p - 1 by linarith) (abs_nonneg c₀)
  have hmE1 := mul_nonneg (show 0 ≤ 2 * energy0 p - 1 by linarith) (abs_nonneg c₁)
  revert i; refine Fin.forall_fin_two.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [modeCoeffMinus, modeCoeffPlus, abs_div, abs_of_pos h2E, div_le_iff₀ h2E]
  · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg hp1]; linarith)
  · exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hp2]; linarith)
  · exact (abs_add_le _ _).trans (by rw [abs_mul (energy0 p - p), abs_of_nonneg hp2]; linarith)
  · exact (abs_add_le _ _).trans
      (by rw [abs_neg, abs_mul (energy0 p + p), abs_of_nonneg hp1]; linarith)
private lemma modeCoeff_null (c₀ c₁ p : ℝ) :
    ((energy0 p - p) * modeCoeffMinus c₀ c₁ p 0 = modeCoeffMinus c₀ c₁ p 1 ∧
      -(energy0 p + p) * modeCoeffPlus c₀ c₁ p 0 = modeCoeffPlus c₀ c₁ p 1) ∧
    ((energy0 p + p) * modeCoeffMinus c₀ c₁ p 1 = modeCoeffMinus c₀ c₁ p 0 ∧
      -(energy0 p - p) * modeCoeffPlus c₀ c₁ p 1 = modeCoeffPlus c₀ c₁ p 0) := by
  have hE : energy0 p ≠ 0 := (energy0_pos p).ne'; have hsq := energy0_sq p
  dsimp [modeCoeffMinus, modeCoeffPlus]
  exact ⟨⟨by field_simp [hE]; linear_combination c₀ * hsq,
      by field_simp [hE]; linear_combination -c₀ * hsq⟩,
    ⟨by field_simp [hE]; linear_combination c₁ * hsq,
      by field_simp [hE]; linear_combination -c₁ * hsq⟩⟩
private lemma integrable_fourierGaussianHat_mul_abs_pow {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fourierGaussianHat σ) volume ∧
      Integrable (fun η : ℝ ↦ fourierGaussianHat σ η * |η|) volume ∧
      Integrable (fun η : ℝ ↦ fourierGaussianHat σ η * η ^ 2) volume := by
  have hb : 0 < σ ^ 2 := sq_pos_of_pos hσ; let C := (8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4)
  have h0 := (integrable_exp_neg_mul_sq hb).const_mul C
  have h1 := (integrable_mul_exp_neg_mul_sq hb).norm.const_mul C
  have h2 := (integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)).const_mul C
  exact ⟨h0.congr (Eventually.of_forall fun η ↦ by dsimp [C]; rw [fourierGaussianHat_def]),
    h1.congr (Eventually.of_forall fun η ↦ by
      dsimp [C]; rw [abs_mul, abs_of_pos (Real.exp_pos _), fourierGaussianHat_def]; ring),
    h2.congr (Eventually.of_forall fun η ↦ by
      dsimp [C]; rw [Real.rpow_two, fourierGaussianHat_def]; ring)⟩
private lemma integrable_hat_mul_bounded {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℂ} (hf : Continuous f)
    {B : ℝ} (hle : ∀ η, ‖f η‖ ≤ B) :
    Integrable (fun η : ℝ ↦ (fourierGaussianHat σ η : ℂ) * f η) volume :=
  ((integrable_fourierGaussianHat_mul_abs_pow hσ).1.const_mul B).mono'
    ((continuous_ofReal.comp (continuous_fourierGaussianHat σ)).mul hf).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (fourierGaussianHat_nonneg σ η),
        mul_comm B]
      exact mul_le_mul_of_nonneg_left (hle η) (fourierGaussianHat_nonneg σ η))
private def oscLin (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
private lemma oscLin_apply (a b : ℝ) (p : ℝ × ℝ) : oscLin a b p = a * p.1 + b * p.2 := by
  simp [oscLin]
private def oscCLM (a b : ℝ) : ℝ × ℝ →L[ℝ] ℂ := ofRealCLM.comp (oscLin a b)
private lemma norm_oscCLM_le (a b : ℝ) : ‖oscCLM a b‖ ≤ |a| + |b| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    simp only [oscCLM, ContinuousLinearMap.comp_apply, ofRealCLM_apply, oscLin_apply, norm_real,
      Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul a, abs_mul b, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.norm_eq_abs v.1 ▸ norm_fst_le v)
      (abs_nonneg a)) (mul_le_mul_of_nonneg_left (Real.norm_eq_abs v.2 ▸ norm_snd_le v)
      (abs_nonneg b))
private def modeOscInt (w p₀ σ : ℝ) (u : ℝ → ℝ) (sgn : ℝ) (p : ℝ × ℝ) : ℂ :=
  ∫ η : ℝ, (((2 * Real.pi)⁻¹ * fourierGaussianHat σ η * u (p₀ + η / w) : ℝ) : ℂ) *
    cis (oscLin (sgn * w * energy0 (p₀ + η / w)) (w * p₀ + η) p)
private lemma mode_oscIntegral_bundle {w : ℝ} (hw : w ≠ 0) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u : ℝ → ℝ} (hu_cont : Continuous u) {M : ℝ} (hM : 0 ≤ M) (hu_le : ∀ p, |u p| ≤ M)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    ContDiff ℝ 1 (modeOscInt w p₀ σ u sgn) ∧ ∀ t s : ℝ,
      Integrable (fun η ↦ (((2 * Real.pi)⁻¹ * fourierGaussianHat σ η * u (p₀ + η / w) : ℝ) : ℂ) *
        cis (oscLin (sgn * w * energy0 (p₀ + η / w)) (w * p₀ + η) (t, s))) volume ∧
      ∀ (ε : ℝ) {v : ℝ → ℝ},
        (∀ p, (sgn * w * energy0 p + ε * (w * p)) * u p = -w * v p) →
        deriv (fun τ ↦ modeOscInt w p₀ σ u sgn (τ, s)) t +
            (ε : ℂ) * deriv (fun s' ↦ modeOscInt w p₀ σ u sgn (t, s')) s =
          -I * (w : ℂ) * modeOscInt w p₀ σ v sgn (t, s) := by
  let p_eta (η : ℝ) := p₀ + η / w; let a (η : ℝ) := sgn * w * energy0 (p_eta η)
  let b (η : ℝ) := w * p₀ + η; let G := modeOscInt w p₀ σ u sgn
  let g (η : ℝ) : ℝ := (2 * Real.pi)⁻¹ * fourierGaussianHat σ η * u (p_eta η)
  have hmom := integrable_fourierGaussianHat_mul_abs_pow hσ
  have hp_cont : Continuous p_eta := continuous_const.add (continuous_id.div_const w)
  have hg : Continuous g :=
    (continuous_const.mul (continuous_fourierGaussianHat σ)).mul (hu_cont.comp hp_cont)
  have ha : Continuous a := continuous_const.mul (continuous_energy0.comp hp_cont)
  have hb : Continuous b := continuous_const.add continuous_id
  let C₀ : ℝ := (2 * Real.pi)⁻¹ * M; have hC₀ : 0 ≤ C₀ := by positivity
  have hg_le (η : ℝ) : |g η| ≤ C₀ * fourierGaussianHat σ η := by
    dsimp [g]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹),
      abs_of_nonneg (fourierGaussianHat_nonneg σ η),
      show C₀ * fourierGaussianHat σ η = (2 * Real.pi)⁻¹ * fourierGaussianHat σ η * M by
        dsimp [C₀]; ring]
    exact mul_le_mul_of_nonneg_left (hu_le _)
      (mul_nonneg (by positivity) (fourierGaussianHat_nonneg σ η))
  have ha_le (η : ℝ) : |a η| ≤ |w| * (1 + |p₀|) + |η| := by
    dsimp [a, p_eta]; rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (energy0_pos _)]
    have hE : energy0 (p₀ + η / w) ≤ 1 + |p₀| + |η| / |w| := by
      rw [energy0_def]
      exact (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (p₀ + η / w), sq_abs (p₀ + η / w)] :
        1 + (p₀ + η / w) ^ 2 ≤ (1 + |p₀ + η / w|) ^ 2)).trans
        (by rw [Real.sqrt_sq (by positivity)]; linarith [abs_add_le p₀ (η / w), abs_div η w])
    exact (mul_le_mul_of_nonneg_left hE (abs_nonneg w)).trans_eq
      (by field_simp [abs_ne_zero.mpr hw])
  let bnd (η : ℝ) : ℝ := C₀ * fourierGaussianHat σ η * (|w| * (1 + |p₀|) + |w * p₀| + 2 * |η|)
  have hbnd_int : Integrable bnd volume := by
    rw [show bnd = fun η ↦ (C₀ * (|w| * (1 + |p₀|) + |w * p₀|)) * fourierGaussianHat σ η +
        (2 * C₀) * (fourierGaussianHat σ η * |η|) from funext fun η ↦ by dsimp [bnd]; ring]
    exact (hmom.1.const_mul _).add (hmom.2.1.const_mul _)
  let F (p : ℝ × ℝ) (η : ℝ) : ℂ := (g η : ℂ) * cis (oscLin (a η) (b η) p)
  let F' (p : ℝ × ℝ) (η : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
    ((g η : ℂ) * I * cis (oscLin (a η) (b η) p)) • oscCLM (a η) (b η)
  have hF_cont (p : ℝ × ℝ) : Continuous (F p) := (continuous_ofReal.comp hg).mul
    (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp
      ((ha.mul continuous_const).add (hb.mul continuous_const)))))
  have hF_int (p : ℝ × ℝ) : Integrable (F p) volume :=
    (hmom.1.const_mul C₀).mono' (hF_cont p).aestronglyMeasurable (Eventually.of_forall fun η ↦ by
      dsimp [F]; rw [norm_mul, norm_real, Real.norm_eq_abs, norm_cis, mul_one]; exact hg_le η)
  have hF'_cont (p : ℝ × ℝ) : Continuous (F' p) :=
    (((continuous_ofReal.comp hg).mul continuous_const).mul (continuous_exp.comp
      (continuous_const.mul (continuous_ofReal.comp ((ha.mul continuous_const).add
        (hb.mul continuous_const)))))).smul
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℂ ofRealCLM).continuous.comp
        ((ha.smul continuous_const).add (hb.smul continuous_const)))
  have hF'_le (p : ℝ × ℝ) (η : ℝ) : ‖F' p η‖ ≤ bnd η := by
    have hab : |a η| + |b η| ≤ |w| * (1 + |p₀|) + |w * p₀| + 2 * |η| := by
      dsimp [b]; linarith [ha_le η, abs_add_le (w * p₀) η]
    dsimp [F']; rw [norm_smul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one,
      norm_cis, mul_one]
    exact mul_le_mul (hg_le η) ((norm_oscCLM_le _ _).trans hab) (norm_nonneg _)
      (mul_nonneg hC₀ (fourierGaussianHat_nonneg σ η))
  have hF'_int (p : ℝ × ℝ) : Integrable (F' p) volume :=
    hbnd_int.mono' (hF'_cont p).aestronglyMeasurable (Eventually.of_forall (hF'_le p))
  have hFD (p : ℝ × ℝ) : HasFDerivAt G (∫ η : ℝ, F' p η) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun q ↦ (hF_cont q).aestronglyMeasurable) (hF_int p)
      (hF'_cont p).aestronglyMeasurable (Eventually.of_forall fun η q _ ↦ hF'_le q η) hbnd_int
      (Eventually.of_forall fun η q _ ↦ by
        have hl := (oscCLM (a η) (b η)).hasFDerivAt (x := q) |>.const_mul I
        refine ((Complex.hasDerivAt_exp _).comp_hasFDerivAt q hl).const_mul (g η : ℂ)
          |>.congr_fderiv ?_
        ext <;> simp [F', oscCLM, cis, oscLin] <;> ring)
  have hfderiv_cont : Continuous (fderiv ℝ G) := by
    rw [show fderiv ℝ G = fun p ↦ ∫ η : ℝ, F' p η from funext fun p ↦ (hFD p).fderiv]
    exact MeasureTheory.continuous_of_dominated (fun p ↦ (hF'_cont p).aestronglyMeasurable)
      (fun p ↦ Eventually.of_forall (hF'_le p)) hbnd_int (Eventually.of_forall fun η ↦
        (continuous_const.mul (continuous_exp.comp (continuous_const.mul
          (continuous_ofReal.comp (oscLin (a η) (b η)).continuous)))).smul continuous_const)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun p ↦ (hFD p).differentiableAt, hfderiv_cont⟩,
    fun t s ↦ ⟨hF_int (t, s), fun ε {v} hrel ↦ ?_⟩⟩
  have hdt : deriv (fun τ ↦ G (τ, s)) t = (∫ η : ℝ, F' (t, s) η) (1, 0) := by
    change deriv (G ∘ fun τ ↦ (τ, s)) t = _
    exact ((HasFDerivAt.comp t (hFD (t, s))
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t s)).hasDerivAt.congr_deriv (by simp)).deriv
  have hds : deriv (fun s' ↦ G (t, s')) s = (∫ η : ℝ, F' (t, s) η) (0, 1) := by
    change deriv (G ∘ Prod.mk t) s = _
    exact ((HasFDerivAt.comp s (hFD (t, s))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t s)).hasDerivAt.congr_deriv (by simp)).deriv
  rw [hdt, hds, ← real_smul, ← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add,
    show ((1 : ℝ), (0 : ℝ)) + ε • ((0 : ℝ), (1 : ℝ)) = (1, ε) by simp,
    ContinuousLinearMap.integral_apply (hF'_int (t, s)) (1, ε)]
  dsimp [modeOscInt]; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  have hbK : b η = w * p_eta η := by dsimp [b, p_eta]; field_simp [hw]
  have hc : ((a η + b η * ε : ℝ) : ℂ) * (u (p_eta η) : ℂ) = -(w : ℂ) * (v (p_eta η) : ℂ) := by
    exact_mod_cast (show (a η + b η * ε) * u (p_eta η) = -w * v (p_eta η) by
      rw [mul_comm (b η) ε]; dsimp [a]; rw [hbK]; exact hrel (p_eta η))
  simp only [F', oscCLM, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, oscLin_apply,
    smul_eq_mul, mul_one, g, ofReal_mul]
  linear_combination I * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (fourierGaussianHat σ η : ℂ) *
    cis (a η * t + b η * s) * hc
/-- At $t = 0$, `diracFourierSol` recovers the initial Gaussian wave packet for $\sigma > 0$. -/
theorem diracFourierSol_zero_time (w c₀ c₁ p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    diracFourierSol w c₀ c₁ p₀ σ 0 s =
      fun i ↦ ![(c₀ : ℂ), (c₁ : ℂ)] i * (gaussianAmp σ s : ℂ) *
        exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) := by
  refine funext fun i ↦ ?_
  have hprop (η : ℝ) : (diracDispersionProp w 0 (p₀ + η / w)).mulVec ![(c₀ : ℂ), (c₁ : ℂ)] i =
      ![(c₀ : ℂ), (c₁ : ℂ)] i := by
    revert i; exact Fin.forall_fin_two.mpr
      ⟨by simp [diracDispersionProp, diracMomMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
       by simp [diracDispersionProp, diracMomMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hint : (∫ η : ℝ, (fourierGaussianHat σ η : ℂ) * exp (I * (η : ℂ) * (s : ℂ)) *
        (diracDispersionProp w 0 (p₀ + η / w)).mulVec ![(c₀ : ℂ), (c₁ : ℂ)] i) =
      ![(c₀ : ℂ), (c₁ : ℂ)] i *
        ∫ η : ℝ, exp (I * (s : ℂ) * (η : ℂ)) * (fourierGaussianHat σ η : ℂ) := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun η ↦ by
      dsimp only; rw [hprop η, show I * (η : ℂ) * (s : ℂ) = I * (s : ℂ) * (η : ℂ) by ring]; ring)
  rw [diracFourierSol_apply, hint]
  linear_combination ![(c₀ : ℂ), (c₁ : ℂ)] i * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) *
    inv_fourier_integral_fourierGaussianHat hσ s
/-- For $w \ne 0$ and $\sigma > 0$, `diracFourierSol w c₀ c₁ p₀ σ` solves
`IsMacroDiracSolution w`. -/
theorem isMacroDiracSolution_diracFourierSol {w : ℝ} (hw : w ≠ 0) (c₀ c₁ p₀ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) : IsMacroDiracSolution w (diracFourierSol w c₀ c₁ p₀ σ) := by
  have hM (i : Fin 2) := mode_oscIntegral_bundle hw p₀ hσ (continuous_modeCoeff c₀ c₁ i).1
    (by positivity : 0 ≤ |c₀| + |c₁|) (fun p ↦ (abs_modeCoeff_le c₀ c₁ p i).1) (-1) (by norm_num)
  have hP (i : Fin 2) := mode_oscIntegral_bundle hw p₀ hσ (continuous_modeCoeff c₀ c₁ i).2
    (by positivity : 0 ≤ |c₀| + |c₁|) (fun p ↦ (abs_modeCoeff_le c₀ c₁ p i).2) 1 (by norm_num)
  let GM (i : Fin 2) := modeOscInt w p₀ σ (modeCoeffMinus c₀ c₁ · i) (-1)
  let GP (i : Fin 2) := modeOscInt w p₀ σ (modeCoeffPlus c₀ c₁ · i) 1
  have hdecomp (t s : ℝ) (i : Fin 2) :
      diracFourierSol w c₀ c₁ p₀ σ t s i = GM i (t, s) + GP i (t, s) := by
    rw [diracFourierSol_apply, ← integral_const_mul]; dsimp only [GM, GP, modeOscInt]
    rw [← integral_add ((hM i).2 t s).1 ((hP i).2 t s).1]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    dsimp only; rw [diracDispersionProp_mulVec_eq_modes]
    simp only [oscLin_apply, neg_one_mul, one_mul, ofReal_mul, ofReal_inv, ofReal_ofNat]
    have hexp (sgn : ℝ) : exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * exp (I * (η : ℂ) * (s : ℂ)) *
        exp ((sgn : ℂ) * I * ((w * t * energy0 (p₀ + η / w) : ℝ) : ℂ)) =
        cis ((sgn * w * energy0 (p₀ + η / w)) * t + (w * p₀ + η) * s) := by
      rw [← exp_add, ← exp_add]; dsimp [cis]; congr 1; push_cast; ring
    have h1 := hexp (-1); have h2 := hexp 1
    simp only [ofReal_neg, ofReal_one, neg_one_mul, one_mul, ofReal_mul, mul_assoc] at h1 h2 ⊢
    linear_combination ((2 * Real.pi)⁻¹ : ℂ) * (fourierGaussianHat σ η : ℂ) *
      ((modeCoeffMinus c₀ c₁ (p₀ + η / w) i : ℂ) * h1 +
        (modeCoeffPlus c₀ c₁ (p₀ + η / w) i : ℂ) * h2)
  rw [isMacroDiracSolution_iff_components]
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, fun t s ↦ ?_⟩
  · rw [show (fun x : ℝ × ℝ ↦ Function.uncurry (diracFourierSol w c₀ c₁ p₀ σ) x i) =
      fun p ↦ GM i p + GP i p from funext fun ⟨t, s⟩ ↦ hdecomp t s i]
    exact (hM i).1.add (hP i).1
  have hnull (i j : Fin 2) (ε : ℝ)
      (hrelM : ∀ p, (-1 * w * energy0 p + ε * (w * p)) * modeCoeffMinus c₀ c₁ p i =
        -w * modeCoeffMinus c₀ c₁ p j)
      (hrelP : ∀ p, (1 * w * energy0 p + ε * (w * p)) * modeCoeffPlus c₀ c₁ p i =
        -w * modeCoeffPlus c₀ c₁ p j) :
      deriv (fun τ ↦ diracFourierSol w c₀ c₁ p₀ σ τ s i) t +
          (ε : ℂ) * deriv (fun s' ↦ diracFourierSol w c₀ c₁ p₀ σ t s' i) s =
        -I * (w : ℂ) * diracFourierSol w c₀ c₁ p₀ σ t s j := by
    have hdt : deriv (fun τ ↦ diracFourierSol w c₀ c₁ p₀ σ τ s i) t =
        deriv (fun τ ↦ GM i (τ, s)) t + deriv (fun τ ↦ GP i (τ, s)) t := by
      simp_rw [fun τ ↦ hdecomp τ s i]
      exact ((((hM i).1.comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero t).hasDerivAt.add (((hP i).1.comp
          (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero t).hasDerivAt).deriv
    have hds : deriv (fun s' ↦ diracFourierSol w c₀ c₁ p₀ σ t s' i) s =
        deriv (fun s' ↦ GM i (t, s')) s + deriv (fun s' ↦ GP i (t, s')) s := by
      simp_rw [fun s' ↦ hdecomp t s' i]
      exact ((((hM i).1.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero s).hasDerivAt.add (((hP i).1.comp
          (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero s).hasDerivAt).deriv
    rw [hdt, hds, show (deriv (fun τ ↦ GM i (τ, s)) t + deriv (fun τ ↦ GP i (τ, s)) t) +
          (ε : ℂ) * (deriv (fun s' ↦ GM i (t, s')) s + deriv (fun s' ↦ GP i (t, s')) s) =
        (deriv (fun τ ↦ GM i (τ, s)) t + (ε : ℂ) * deriv (fun s' ↦ GM i (t, s')) s) +
          (deriv (fun τ ↦ GP i (τ, s)) t + (ε : ℂ) * deriv (fun s' ↦ GP i (t, s')) s) by ring,
      ((hM i).2 t s).2 ε hrelM, ((hP i).2 t s).2 ε hrelP, hdecomp t s j]; dsimp [GM, GP]; ring
  exact ⟨by simpa using (hnull 0 1 1
      (fun p ↦ by linear_combination -w * (modeCoeff_null c₀ c₁ p).1.1)
      (fun p ↦ by linear_combination -w * (modeCoeff_null c₀ c₁ p).1.2)),
    by simpa [sub_eq_add_neg] using (hnull 1 0 (-1)
      (fun p ↦ by linear_combination -w * (modeCoeff_null c₀ c₁ p).2.1)
      (fun p ↦ by linear_combination -w * (modeCoeff_null c₀ c₁ p).2.2))⟩
/-- Exact equality between `diracBesselSol` and `diracFourierSol` on $t \ge 0$. -/
theorem diracFourierSol_eq_diracBesselSol {w : ℝ} (hw : w ≠ 0) (c₀ c₁ p₀ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    diracFourierSol w c₀ c₁ p₀ σ t s =
      diracBesselSol w (fun x i ↦ ![(c₀ : ℂ), (c₁ : ℂ)] i * (gaussianAmp σ x : ℂ) *
        exp (I * (w : ℂ) * (p₀ : ℂ) * (x : ℂ))) t s := by
  rw [eq_diracBesselSol_of_isMacroDiracSolution
    (isMacroDiracSolution_diracFourierSol hw c₀ c₁ p₀ hσ) ht s]
  congr 1; exact funext fun x ↦ diracFourierSol_zero_time w c₀ c₁ p₀ hσ x
private lemma psiSingleInit_eq_vec (w p₀ σ : ℝ) :
    (fun x (i : Fin 2) ↦ ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] i * (gaussianAmp σ x : ℂ) *
      exp (I * (w : ℂ) * (p₀ : ℂ) * (x : ℂ))) = psiSingleInit w p₀ σ :=
  funext fun _ ↦ funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
/-- Exact Fourier integral representation of `psiMinus` for $w > 0$, $\sigma > 0$, and $t \ge 0$. -/
theorem psiMinus_eq_diracFourierSol {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    psiMinus w p₀ σ t s = diracFourierSol w 0 1 p₀ σ t s 0 := by
  rw [diracFourierSol_eq_diracBesselSol hw.ne' 0 1 p₀ hσ ht s, psiSingleInit_eq_vec,
    diracBesselSol_psiSingleInit_zero]
/-- Exact Fourier integral representation of `psiPlus` for $w > 0$, $\sigma > 0$, and $t \ge 0$. -/
theorem psiPlus_eq_diracFourierSol {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    psiPlus w p₀ σ t s = diracFourierSol w 0 1 p₀ σ t s 1 := by
  rw [diracFourierSol_eq_diracBesselSol hw.ne' 0 1 p₀ hσ ht s, psiSingleInit_eq_vec,
    diracBesselSol_psiSingleInit_one]

/-! ### 2. Global Uniform $O(1 / w)$ Stationary Phase Error Bound -/

/-- Global Lipschitz bound $|E_0(p_0 + \delta)^{-1} - E_0(p_0)^{-1}| \le |\delta|$. -/
theorem abs_inv_energy0_sub_le (p₀ δ : ℝ) : |(energy0 (p₀ + δ))⁻¹ - (energy0 p₀)⁻¹| ≤ |δ| := by
  set a := p₀ + δ; set Ea := energy0 a; set Eb := energy0 p₀
  have hEa := one_le_energy0 a; have hEb := one_le_energy0 p₀
  have hEa_pos : 0 < Ea := by linarith
  have hEb_pos : 0 < Eb := by linarith
  have hdiff : Ea⁻¹ - Eb⁻¹ = -δ * (a + p₀) / (Ea * Eb * (Ea + Eb)) := by
    have hsq : Eb ^ 2 - Ea ^ 2 = -δ * (a + p₀) := by
      dsimp [Ea, Eb, a]; rw [energy0_sq, energy0_sq]; ring
    field_simp [hEa_pos.ne', hEb_pos.ne', (show Ea + Eb ≠ 0 by linarith)]; linear_combination hsq
  rw [hdiff, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Ea * Eb * (Ea + Eb)),
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (((abs_add_le a p₀).trans
    (add_le_add (abs_le_energy0 a) (abs_le_energy0 p₀))).trans
    (le_mul_of_one_le_left (by linarith) (by nlinarith))) (abs_nonneg δ)
/-- Global Lipschitz bound $|v_0(p_0 + \delta) - v_0(p_0)| \le |\delta|$ on group velocity. -/
theorem abs_vel0_sub_le (p₀ δ : ℝ) : |vel0 (p₀ + δ) - vel0 p₀| ≤ |δ| := by
  rw [vel0_def, vel0_def]; set a := p₀ + δ; set Ea := energy0 a; set Eb := energy0 p₀
  have hEa := one_le_energy0 a; have hEb := one_le_energy0 p₀
  have hEa_pos : 0 < Ea := by linarith
  have hEb_pos : 0 < Eb := by linarith
  change |a / Ea - p₀ / Eb| ≤ |δ|
  have hprod_sq : (Ea * Eb) ^ 2 - (1 + a * p₀) ^ 2 = δ ^ 2 := by
    dsimp [Ea, Eb, a]; rw [mul_pow, energy0_sq, energy0_sq]; ring
  rcases le_or_gt 0 (a * p₀) with hap | hap
  · have hge : 1 + a * p₀ ≤ Ea * Eb := by
      by_contra! hlt; nlinarith [hprod_sq, sq_nonneg δ, show 0 < Ea * Eb by positivity]
    have hd : a - p₀ = δ := by dsimp [a]; ring
    have hident : (a * Eb - Ea * p₀) ^ 2 = δ ^ 2 - 2 * (a * p₀) * (Ea * Eb - (1 + a * p₀)) := by
      linear_combination a ^ 2 * energy0_sq p₀ + p₀ ^ 2 * energy0_sq a - (a - p₀ + δ) * hd
    rw [div_sub_div _ _ hEa_pos.ne' hEb_pos.ne', abs_div, abs_of_pos (mul_pos hEa_pos hEb_pos),
      div_le_iff₀ (mul_pos hEa_pos hEb_pos)]
    refine abs_le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, sq_abs]
    nlinarith [hident, mul_nonneg hap (sub_nonneg.mpr hge),
      mul_le_mul_of_nonneg_left (show 1 ≤ (Ea * Eb) ^ 2 by nlinarith) (sq_nonneg δ)]
  · have ha_le : |a / Ea| ≤ |a| := by
      rw [abs_div, abs_of_pos hEa_pos]; exact div_le_self (abs_nonneg a) hEa
    have hb_le : |p₀ / Eb| ≤ |p₀| := by
      rw [abs_div, abs_of_pos hEb_pos]; exact div_le_self (abs_nonneg p₀) hEb
    have hsq : (|a| + |p₀|) ^ 2 = |δ| ^ 2 := by
      have hab : |a| * |p₀| = -(a * p₀) := by rw [← abs_mul, abs_of_neg hap]
      rw [sq_abs]; nlinarith [sq_abs a, sq_abs p₀, hab, show a - p₀ = δ by dsimp [a]; ring]
    exact (abs_sub _ _).trans
      (by nlinarith [abs_le_of_sq_le_sq' hsq.le (abs_nonneg δ), abs_nonneg a, abs_nonneg p₀])
/-- Global quadratic Taylor remainder bound
$|E_0(p_0 + \delta) - E_0(p_0) - v_0(p_0)\delta| \le \delta^2 / 2$. -/
theorem abs_energy0_taylor_le (p₀ δ : ℝ) :
    |energy0 (p₀ + δ) - energy0 p₀ - vel0 p₀ * δ| ≤ δ ^ 2 / 2 := by
  rw [vel0_def, ← energy0_def]; set a := p₀ + δ; set Ea := energy0 a; set Eb := energy0 p₀
  have hEa := one_le_energy0 a; have hEb := one_le_energy0 p₀; have hEb_pos : 0 < Eb := by linarith
  have hrew : Ea - Eb - p₀ / Eb * δ = (Ea * Eb - (1 + a * p₀)) / Eb := by
    have h2 := energy0_sq p₀; field_simp [hEb_pos.ne']; dsimp [Eb, a] at h2 ⊢; nlinarith
  have hdiff_sq : (Ea * Eb) ^ 2 - (1 + a * p₀) ^ 2 = δ ^ 2 := by
    dsimp [Ea, Eb, a]; rw [mul_pow, energy0_sq, energy0_sq]; ring
  have hsum_sq : (Ea * Eb) ^ 2 - (1 - a * p₀) ^ 2 = (a + p₀) ^ 2 := by
    dsimp [Ea, Eb, a]; rw [mul_pow, energy0_sq, energy0_sq]; ring
  have hnonneg : 0 ≤ Ea * Eb - (1 + a * p₀) := by
    by_contra! hlt; nlinarith [hdiff_sq, sq_nonneg δ, show 0 < Ea * Eb by positivity]
  have hge : 1 - a * p₀ ≤ Ea * Eb := by
    by_contra! hlt; nlinarith [hsum_sq, sq_nonneg (a + p₀), show 0 < Ea * Eb by positivity]
  rw [hrew, abs_div, abs_of_nonneg hnonneg, abs_of_pos hEb_pos, div_le_div_iff₀ hEb_pos zero_lt_two]
  have hden : 2 ≤ Eb * (Ea * Eb + (1 + a * p₀)) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hden hnonneg]
private lemma norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  set m := (a + b) / 2; set h := (a - b) / 2
  have hfac : cis a - cis b = cis m * ((2 : ℂ) * I * (Real.sin h : ℂ)) := by
    dsimp [cis]; rw [show I * (a : ℂ) = I * (m : ℂ) + I * (h : ℂ) by dsimp [m, h]; push_cast; ring,
      show I * (b : ℂ) = I * (m : ℂ) + (-I * (h : ℂ)) by dsimp [m, h]; push_cast; ring,
      exp_add, exp_add, cis_neg_eq_cos_sub_sin h]
    change cis m * cis h - _ = _; rw [cis_eq_cos_add_sin h]; ring
  rw [hfac, norm_mul, norm_cis, one_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
    norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
    (by dsimp [h]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring)
/-- Linearized momentum-space kernel whose inverse Fourier integral yields
`(spaU1Minus, spaU1Plus)`. -/
@[expose] def spaLinKernel (w p₀ t : ℝ) (i : Fin 2) (η : ℝ) : ℂ :=
  (modeCoeffMinus 0 1 p₀ i : ℂ) * exp (-I * ((w * energy0 p₀ * t + vel0 p₀ * t * η : ℝ) : ℂ)) +
    (modeCoeffPlus 0 1 p₀ i : ℂ) * exp (I * ((w * energy0 p₀ * t + vel0 p₀ * t * η : ℝ) : ℂ))
/-- Fourier integral representation of `spaU1Minus` and `spaU1Plus` with linearized dispersion. -/
theorem spaU1_eq_fourier (w p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t s : ℝ) (i : Fin 2) :
    ![spaU1Minus w p₀ σ t s, spaU1Plus w p₀ σ t s] i =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) *
        ∫ η : ℝ, (fourierGaussianHat σ η : ℂ) *
          (exp (I * (η : ℂ) * (s : ℂ)) * spaLinKernel w p₀ t i η) := by
  let θ (η : ℝ) := w * energy0 p₀ * t + vel0 p₀ * t * η
  let J (sgn : ℝ) : ℂ :=
    ∫ η : ℝ, (fourierGaussianHat σ η : ℂ) * (exp (I * (η : ℂ) * (s : ℂ)) * cis (sgn * θ η))
  have hphi (sgn : ℝ) : (gaussianAmp σ (s + sgn * vel0 p₀ * t) : ℂ) *
      exp (I * (w : ℂ) * ((p₀ * s + sgn * energy0 p₀ * t : ℝ) : ℂ)) =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * J sgn := by
    have hinv := inv_fourier_integral_fourierGaussianHat hσ (s + sgn * vel0 p₀ * t)
    have hint : J sgn = (∫ η : ℝ, exp (I * ((s + sgn * vel0 p₀ * t : ℝ) : ℂ) * (η : ℂ)) *
          (fourierGaussianHat σ η : ℂ)) * cis (sgn * (w * energy0 p₀ * t)) := by
      dsimp [J, θ]; rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_); dsimp only [cis]
      have hexp : exp (I * (η : ℂ) * (s : ℂ)) *
          exp (I * ((sgn * (w * energy0 p₀ * t + vel0 p₀ * t * η) : ℝ) : ℂ)) =
          exp (I * ((s + sgn * vel0 p₀ * t : ℝ) : ℂ) * (η : ℂ)) *
            exp (I * ((sgn * (w * energy0 p₀ * t) : ℝ) : ℂ)) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      linear_combination (fourierGaussianHat σ η : ℂ) * hexp
    rw [hint, show exp (I * (w : ℂ) * ((p₀ * s + sgn * energy0 p₀ * t : ℝ) : ℂ)) =
      exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * cis (sgn * (w * energy0 p₀ * t)) by
      dsimp [cis]; rw [← exp_add]; congr 1; push_cast; ring]
    linear_combination -exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) *
      cis (sgn * (w * energy0 p₀ * t)) * hinv
  have hi (sgn : ℝ) : Integrable (fun η : ℝ ↦ (fourierGaussianHat σ η : ℂ) *
      (exp (I * (η : ℂ) * (s : ℂ)) * cis (sgn * θ η))) volume :=
    integrable_hat_mul_bounded hσ (by dsimp [cis, θ]; fun_prop) fun _ ↦ by
      rw [norm_mul, exp_I_mul₂, norm_cis, norm_cis, mul_one]
  have hlin (cM cP : ℂ) : (∫ η : ℝ, (fourierGaussianHat σ η : ℂ) * (exp (I * (η : ℂ) * (s : ℂ)) *
        (cM * exp (-I * (θ η : ℂ)) + cP * exp (I * (θ η : ℂ))))) = cM * J (-1) + cP * J 1 := by
    dsimp [J]; rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi (-1)).const_mul cM) ((hi 1).const_mul cP)]
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp only [cis, one_mul, ofReal_neg, mul_neg, neg_mul]; ring
  have hM : phiMinusPacket w p₀ σ t s =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * J (-1) := by
    simpa [phiMinusPacket_def, sub_eq_add_neg, neg_mul] using hphi (-1)
  have hP : phiPlusPacket w p₀ σ t s =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * J 1 := by
    simpa [phiPlusPacket_def] using hphi 1
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, spaLinKernel, modeCoeffMinus,
      modeCoeffPlus]
  · rw [spaU1Minus_def, hM, hP, hlin]; push_cast; ring
  · rw [spaU1Plus_def, hM, hP, hlin]; push_cast; ring
private lemma modeCoeff_zero_one (p : ℝ) :
    modeCoeffMinus 0 1 p 0 = (energy0 p)⁻¹ / 2 ∧ modeCoeffPlus 0 1 p 0 = -(energy0 p)⁻¹ / 2 ∧
      modeCoeffMinus 0 1 p 1 = (1 - vel0 p) / 2 ∧ modeCoeffPlus 0 1 p 1 = (1 + vel0 p) / 2 := by
  have hE : energy0 p ≠ 0 := (energy0_pos p).ne'
  dsimp [modeCoeffMinus, modeCoeffPlus]; rw [vel0_def, ← energy0_def]
  exact ⟨by ring, by ring, by field_simp [hE]; ring, by field_simp [hE]; ring⟩
private lemma norm_spa_kernel_diff_le {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (η : ℝ) (i : Fin 2) :
    ‖(diracDispersionProp w t (p₀ + η / w)).mulVec ![(0 : ℂ), (1 : ℂ)] i -
      spaLinKernel w p₀ t i η‖ ≤ |η| / w + t * η ^ 2 / (2 * w) := by
  rw [show ![(0 : ℂ), (1 : ℂ)] = ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] by simp,
    diracDispersionProp_mulVec_eq_modes]; dsimp only [spaLinKernel]
  set δ := η / w; set θ₁ := w * t * energy0 (p₀ + δ); set θ₀ := w * energy0 p₀ * t + vel0 p₀ * t * η
  have hδ : |δ| = |η| / w := by dsimp [δ]; rw [abs_div, abs_of_pos hw]
  have hθ_le : |θ₁ - θ₀| ≤ t * η ^ 2 / (2 * w) := by
    rw [show θ₁ - θ₀ = (w * t) * (energy0 (p₀ + δ) - energy0 p₀ - vel0 p₀ * δ) by
      dsimp [θ₁, θ₀, δ]; field_simp [hw.ne']; ring, abs_mul, abs_of_nonneg (mul_nonneg hw.le ht)]
    exact (mul_le_mul_of_nonneg_left (abs_energy0_taylor_le p₀ δ) (mul_nonneg hw.le ht)).trans_eq
      (by dsimp [δ]; field_simp [hw.ne'])
  have heM : ‖cis (-θ₁) - cis (-θ₀)‖ ≤ t * η ^ 2 / (2 * w) := by
    have h := norm_cis_sub_le (-θ₁) (-θ₀); rw [neg_sub_neg, abs_sub_comm] at h; exact h.trans hθ_le
  have heP : ‖cis θ₁ - cis θ₀‖ ≤ t * η ^ 2 / (2 * w) := (norm_cis_sub_le θ₁ θ₀).trans hθ_le
  rw [← cis_neg θ₁, ← cis_neg θ₀]
  change ‖(modeCoeffMinus 0 1 (p₀ + δ) i : ℂ) * cis (-θ₁) +
      (modeCoeffPlus 0 1 (p₀ + δ) i : ℂ) * cis θ₁ -
      ((modeCoeffMinus 0 1 p₀ i : ℂ) * cis (-θ₀) + (modeCoeffPlus 0 1 p₀ i : ℂ) * cis θ₀)‖ ≤ _
  have htri (a₁ a₀ b₁ b₀ : ℝ) :
      ‖(a₁ : ℂ) * cis (-θ₁) + (b₁ : ℂ) * cis θ₁ - ((a₀ : ℂ) * cis (-θ₀) + (b₀ : ℂ) * cis θ₀)‖ ≤
        (|a₁ - a₀| + |b₁ - b₀|) + (|a₀| + |b₀|) * (t * η ^ 2 / (2 * w)) := by
    rw [show (a₁ : ℂ) * cis (-θ₁) + (b₁ : ℂ) * cis θ₁ -
          ((a₀ : ℂ) * cis (-θ₀) + (b₀ : ℂ) * cis θ₀) =
        (((a₁ - a₀ : ℝ) : ℂ) * cis (-θ₁) + ((b₁ - b₀ : ℝ) : ℂ) * cis θ₁) +
          ((a₀ : ℂ) * (cis (-θ₁) - cis (-θ₀)) + (b₀ : ℂ) * (cis θ₁ - cis θ₀)) by push_cast; ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      ((norm_add_le _ _).trans ?_))
    · rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left heM (abs_nonneg _))
        (mul_le_mul_of_nonneg_left heP (abs_nonneg _))
  refine (htri _ _ _ _).trans ?_
  obtain ⟨h1M0, h1P0, h1M1, h1P1⟩ := modeCoeff_zero_one (p₀ + δ)
  obtain ⟨h0M0, h0P0, h0M1, h0P1⟩ := modeCoeff_zero_one p₀
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [h1M0, h0M0, h1P0, h0P0, show (energy0 (p₀ + δ))⁻¹ / 2 - (energy0 p₀)⁻¹ / 2 =
        ((energy0 (p₀ + δ))⁻¹ - (energy0 p₀)⁻¹) / 2 by ring,
      show -(energy0 (p₀ + δ))⁻¹ / 2 - -(energy0 p₀)⁻¹ / 2 =
        -((energy0 (p₀ + δ))⁻¹ - (energy0 p₀)⁻¹) / 2 by ring,
      abs_div, abs_div, abs_neg, abs_div, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos (inv_pos.mpr (energy0_pos p₀))]
    have hi0 : (energy0 p₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_energy0 p₀)
    nlinarith [abs_inv_energy0_sub_le p₀ δ, hδ, show 0 ≤ t * η ^ 2 / (2 * w) by positivity]
  · have hv := abs_lt.mp (abs_vel0_lt_one p₀)
    rw [h1M1, h0M1, h1P1, h0P1,
      show (1 - vel0 (p₀ + δ)) / 2 - (1 - vel0 p₀) / 2 = -(vel0 (p₀ + δ) - vel0 p₀) / 2 by ring,
      show (1 + vel0 (p₀ + δ)) / 2 - (1 + vel0 p₀) / 2 = (vel0 (p₀ + δ) - vel0 p₀) / 2 by ring,
      abs_div, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (show 0 ≤ (1 - vel0 p₀) / 2 by linarith),
      abs_of_nonneg (show 0 ≤ (1 + vel0 p₀) / 2 by linarith)]
    linarith [abs_vel0_sub_le p₀ δ, hδ]
private lemma fourierGaussianHat_moments_le {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi)⁻¹ * (∫ η : ℝ, fourierGaussianHat σ η * |η|) ≤ σ ^ (-(3 / 2 : ℝ)) ∧
      (2 * Real.pi)⁻¹ * (∫ η : ℝ, fourierGaussianHat σ η * η ^ 2) ≤ 2 * σ ^ (-(5 / 2 : ℝ)) := by
  have hmom := integrable_fourierGaussianHat_mul_abs_pow hσ
  have hg_int := integrable_exp_neg_mul_sq (show 0 < σ ^ 2 / 2 by positivity)
  set A := (8 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 4); have hA : 0 ≤ A := by positivity
  have hpt1 (η : ℝ) :
      fourierGaussianHat σ η * |η| ≤ (A * σ⁻¹) * Real.exp (-(σ ^ 2 / 2) * η ^ 2) := by
    set u := σ * |η|
    have h1 := mul_le_mul_of_nonneg_right (show u ≤ Real.exp (u ^ 2 / 2) by
      nlinarith [sq_nonneg (u - 1), Real.add_one_le_exp (u ^ 2 / 2)])
      (Real.exp_pos (-σ ^ 2 * η ^ 2)).le
    rw [← Real.exp_add, show u ^ 2 / 2 + -σ ^ 2 * η ^ 2 = -(σ ^ 2 / 2) * η ^ 2 by
      dsimp [u]; rw [mul_pow, sq_abs]; ring] at h1
    rw [fourierGaussianHat_def, show A * Real.exp (-σ ^ 2 * η ^ 2) * |η| =
      (A * σ⁻¹) * (u * Real.exp (-σ ^ 2 * η ^ 2)) by dsimp [u]; field_simp [hσ.ne'] ]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (inv_nonneg.mpr hσ.le))
  have hpt2 (η : ℝ) :
      fourierGaussianHat σ η * η ^ 2 ≤ (2 * A * (σ ^ 2)⁻¹) * Real.exp (-(σ ^ 2 / 2) * η ^ 2) := by
    set u2 := σ ^ 2 * η ^ 2
    have h1 := mul_le_mul_of_nonneg_right (show u2 / 2 ≤ Real.exp (u2 / 2) by
      linarith [Real.add_one_le_exp (u2 / 2)]) (Real.exp_pos (-σ ^ 2 * η ^ 2)).le
    rw [← Real.exp_add, show u2 / 2 + -σ ^ 2 * η ^ 2 = -(σ ^ 2 / 2) * η ^ 2 by
      dsimp [u2]; ring] at h1
    rw [fourierGaussianHat_def, show A * Real.exp (-σ ^ 2 * η ^ 2) * η ^ 2 =
      (A * (σ ^ 2)⁻¹) * (u2 * Real.exp (-σ ^ 2 * η ^ 2)) by dsimp [u2]; field_simp [hσ.ne'] ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (by positivity : 0 ≤ (σ ^ 2)⁻¹))]
  have hint1 := (integral_mono hmom.2.1 (hg_int.const_mul _) hpt1).trans_eq
    (by rw [integral_const_mul, integral_gaussian])
  have hint2 := (integral_mono hmom.2.2 (hg_int.const_mul _) hpt2).trans_eq
    (by rw [integral_const_mul, integral_gaussian])
  have hc1 : (2 * Real.pi)⁻¹ * ((A * σ⁻¹) * Real.sqrt (Real.pi / (σ ^ 2 / 2))) ≤
      σ ^ (-(3 / 2 : ℝ)) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    have hrhs : (σ ^ (-(3 / 2 : ℝ))) ^ 4 = (σ ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le,
        show (-(3 / 2 : ℝ)) * ((4 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hσ.le,
        Real.rpow_natCast]
    rw [hrhs, mul_pow, mul_pow, mul_pow, rpow_quarter_pow_four (by positivity),
      show Real.sqrt (Real.pi / (σ ^ 2 / 2)) ^ 4 = (Real.sqrt (Real.pi / (σ ^ 2 / 2)) ^ 2) ^ 2 by
        ring, Real.sq_sqrt (by positivity),
      show ((2 * Real.pi)⁻¹) ^ 4 * ((8 * Real.pi * σ ^ 2) * (σ⁻¹) ^ 4 *
        (Real.pi / (σ ^ 2 / 2)) ^ 2) = (2 / Real.pi) * (σ ^ 6)⁻¹ by
        field_simp [Real.pi_ne_zero, hσ.ne']; ring]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  have hc2 : (2 * Real.pi)⁻¹ * ((2 * A * (σ ^ 2)⁻¹) * Real.sqrt (Real.pi / (σ ^ 2 / 2))) ≤
      2 * σ ^ (-(5 / 2 : ℝ)) := by
    rw [show σ ^ (-(5 / 2 : ℝ)) = σ ^ (-(3 / 2 : ℝ)) * σ⁻¹ by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hσ]; congr 1; ring,
      show (2 * Real.pi)⁻¹ * ((2 * A * (σ ^ 2)⁻¹) * Real.sqrt (Real.pi / (σ ^ 2 / 2))) =
        2 * ((2 * Real.pi)⁻¹ * ((A * σ⁻¹) * Real.sqrt (Real.pi / (σ ^ 2 / 2)))) * σ⁻¹ by
        field_simp [hσ.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 (by positivity)) zero_le_two
  exact ⟨(mul_le_mul_of_nonneg_left hint1 (by positivity)).trans hc1,
    (mul_le_mul_of_nonneg_left hint2 (by positivity)).trans hc2⟩
private lemma integrable_hat_two_modes {σ : ℝ} (hσ : 0 < σ) (s : ℝ) {uM uP θ : ℝ → ℝ}
    (huM : Continuous uM) (huP : Continuous uP) (hθ : Continuous θ)
    (hbnd : ∀ η, |uM η| + |uP η| ≤ 2) :
    Integrable (fun η : ℝ ↦ (fourierGaussianHat σ η : ℂ) * (exp (I * (η : ℂ) * (s : ℂ)) *
      ((uM η : ℂ) * exp (-I * (θ η : ℂ)) + (uP η : ℂ) * exp (I * (θ η : ℂ))))) volume :=
  integrable_hat_mul_bounded (B := 2) hσ (by fun_prop) fun η ↦ by
    rw [norm_mul, exp_I_mul₂, norm_cis, one_mul, ← cis_neg]
    change ‖(uM η : ℂ) * cis (-θ η) + (uP η : ℂ) * cis (θ η)‖ ≤ 2; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_cis, norm_cis, mul_one, mul_one, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; exact hbnd η
private lemma norm_diracFourierSol_sub_spaU1_le {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (i : Fin 2) :
    ‖diracFourierSol w 0 1 p₀ σ t s i - ![spaU1Minus w p₀ σ t s, spaU1Plus w p₀ σ t s] i‖ ≤
      (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  have hmom := integrable_fourierGaussianHat_mul_abs_pow hσ
  have hmoms := fourierGaussianHat_moments_le hσ
  have hp_cont : Continuous (fun η : ℝ ↦ p₀ + η / w) :=
    continuous_const.add (continuous_id.div_const w)
  have hK1_int : Integrable (fun η : ℝ ↦ (fourierGaussianHat σ η : ℂ) *
      (exp (I * (η : ℂ) * (s : ℂ)) *
        (diracDispersionProp w t (p₀ + η / w)).mulVec ![(0 : ℂ), (1 : ℂ)] i)) volume := by
    simp_rw [show ![(0 : ℂ), (1 : ℂ)] = ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] by simp,
      diracDispersionProp_mulVec_eq_modes]
    exact integrable_hat_two_modes hσ s ((continuous_modeCoeff 0 1 i).1.comp hp_cont)
      ((continuous_modeCoeff 0 1 i).2.comp hp_cont)
      (continuous_const.mul (continuous_energy0.comp hp_cont)) fun η ↦ by
        have hm := abs_modeCoeff_le 0 1 (p₀ + η / w) i; norm_num at hm; linarith [hm.1, hm.2]
  have hK0_int : Integrable (fun η : ℝ ↦ (fourierGaussianHat σ η : ℂ) *
      (exp (I * (η : ℂ) * (s : ℂ)) * spaLinKernel w p₀ t i η)) volume :=
    integrable_hat_two_modes hσ s continuous_const continuous_const (by fun_prop) fun _ ↦ by
      have hm := abs_modeCoeff_le 0 1 p₀ i; norm_num at hm; linarith [hm.1, hm.2]
  let diff (η : ℝ) : ℂ := (fourierGaussianHat σ η : ℂ) * (exp (I * (η : ℂ) * (s : ℂ)) *
    ((diracDispersionProp w t (p₀ + η / w)).mulVec ![(0 : ℂ), (1 : ℂ)] i - spaLinKernel w p₀ t i η))
  have hdiff_int : Integrable diff volume :=
    (hK1_int.sub hK0_int).congr (Eventually.of_forall fun η ↦ by dsimp [diff]; ring)
  have hrew : diracFourierSol w 0 1 p₀ σ t s i - ![spaU1Minus w p₀ σ t s, spaU1Plus w p₀ σ t s] i =
      ((2 * Real.pi)⁻¹ : ℂ) * exp (I * (w : ℂ) * (p₀ : ℂ) * (s : ℂ)) * ∫ η : ℝ, diff η := by
    rw [diracFourierSol_apply, spaU1_eq_fourier w p₀ hσ t s i, ← mul_sub]
    congr 1; simp only [ofReal_zero, ofReal_one]
    rw [← integral_sub (hK1_int.congr (Eventually.of_forall fun _ ↦ by ring)) hK0_int]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by dsimp [diff]; ring)
  let maj (η : ℝ) := w⁻¹ * (fourierGaussianHat σ η * |η|) +
    (t / (2 * w)) * (fourierGaussianHat σ η * η ^ 2)
  have hmaj_int : Integrable maj volume := (hmom.2.1.const_mul _).add (hmom.2.2.const_mul _)
  rw [hrew, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, exp_I_mul₃, norm_cis, mul_one]
  have hint_le : ‖∫ η : ℝ, diff η‖ ≤ w⁻¹ * (∫ η : ℝ, fourierGaussianHat σ η * |η|) +
      (t / (2 * w)) * (∫ η : ℝ, fourierGaussianHat σ η * η ^ 2) := by
    refine (norm_integral_le_integral_norm diff).trans
      ((integral_mono hdiff_int.norm hmaj_int fun η ↦ ?_).trans_eq ?_)
    · dsimp [diff, maj]
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fourierGaussianHat_nonneg σ η), exp_I_mul₂, norm_cis, one_mul,
        show w⁻¹ * (fourierGaussianHat σ η * |η|) +
          (t / (2 * w)) * (fourierGaussianHat σ η * η ^ 2) =
          fourierGaussianHat σ η * (|η| / w + t * η ^ 2 / (2 * w)) by ring]
      exact mul_le_mul_of_nonneg_left (norm_spa_kernel_diff_le hw p₀ ht η i)
        (fourierGaussianHat_nonneg σ η)
    · dsimp [maj]; rw [integral_add (hmom.2.1.const_mul _) (hmom.2.2.const_mul _),
        integral_const_mul, integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (2 * Real.pi)⁻¹),
    mul_le_mul_of_nonneg_left hmoms.1 (inv_nonneg.mpr hw.le),
    mul_le_mul_of_nonneg_left hmoms.2 (show 0 ≤ t / (2 * w) by positivity),
    show w⁻¹ * σ ^ (-(3 / 2 : ℝ)) + (t / (2 * w)) * (2 * σ ^ (-(5 / 2 : ℝ))) =
      (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w by ring]
/-- Global uniform $O(1 / w)$ stationary phase error bound for `psiMinus` on
$\mathbb{R}_{\ge 0} \times \mathbb{R}$. -/
theorem norm_psiMinus_sub_spaU1Minus_le {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖psiMinus w p₀ σ t s - spaU1Minus w p₀ σ t s‖ ≤
      (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  rw [psiMinus_eq_diracFourierSol hw p₀ hσ ht s]
  simpa using norm_diracFourierSol_sub_spaU1_le hw p₀ hσ ht s 0
/-- Global uniform $O(1 / w)$ stationary phase error bound for `psiPlus` on
$\mathbb{R}_{\ge 0} \times \mathbb{R}$. -/
theorem norm_psiPlus_sub_spaU1Plus_le {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ‖psiPlus w p₀ σ t s - spaU1Plus w p₀ σ t s‖ ≤
      (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  rw [psiPlus_eq_diracFourierSol hw p₀ hσ ht s]
  simpa using norm_diracFourierSol_sub_spaU1_le hw p₀ hσ ht s 1

/-! ### 3. Semiclassical Remainder Estimate and Precision Threshold `spaThreshold` -/

private lemma besselFirstZero_mul_energy0_lt {p₀ T w t : ℝ} (hp₀ : p₀ ≠ 0) (hT : 0 < T)
    (hw : 2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T) < w)
    (ht : |vel0 p₀| / 2 * T ≤ t) : besselFirstZero * energy0 p₀ < w * t := by
  have hp_pos := abs_pos.mpr hp₀; have hE_pos := energy0_pos p₀; have hj_pos := besselFirstZero_pos
  have hw_pos : 0 < w := lt_trans (by positivity) hw
  have hv_eq : |vel0 p₀| / 2 * T = |p₀| * T / (2 * energy0 p₀) := by
    rw [vel0_def, ← energy0_def, abs_div, abs_of_pos hE_pos]; ring
  have hprod : (2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T)) * (|vel0 p₀| / 2 * T) =
      besselFirstZero * energy0 p₀ := by
    rw [hv_eq, ← energy0_sq]; field_simp [hp_pos.ne', hT.ne', hE_pos.ne']
  exact (lt_of_eq_of_lt hprod.symm (mul_lt_mul_of_pos_right hw
    (by rw [hv_eq]; positivity))).trans_le (mul_le_mul_of_nonneg_left ht hw_pos.le)
private lemma semiclassical_bound_of_sq_lt {C p₀ T σ w t : ℝ} (hC : 0 < C) (hp₀ : p₀ ≠ 0)
    (hσ : 0 < σ) (ht0 : 0 ≤ t) (htT : t ≤ T) (hw_pos : 0 < w)
    (hw : ((C * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)))) / (C * |p₀| ^ 5)) ^ 2 < w) :
    C * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w ≤
      C * |p₀| ^ 5 * Real.exp (1 * t / σ) / Real.sqrt w := by
  let M := σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)); have hsw := Real.sqrt_pos.mpr hw_pos
  have hM : σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ)) ≤ M :=
    add_le_add_right (mul_le_mul_of_nonneg_right htT (by positivity)) _
  have hCM : C * M ≤ C * |p₀| ^ 5 * Real.sqrt w := (div_le_iff₀
    (mul_pos hC (pow_pos (abs_pos.mpr hp₀) 5))).mp (Real.le_sqrt_of_sq_le hw.le) |>.trans_eq
    (mul_comm _ _)
  have hdiv : C * M / w ≤ C * |p₀| ^ 5 / Real.sqrt w := (div_le_div_iff₀ hw_pos hsw).mpr
    ((mul_le_mul_of_nonneg_right hCM hsw.le).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt hw_pos.le]))
  exact ((by gcongr : _ ≤ C * M / w).trans hdiv).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) hsw.le)
/-- Stationary phase approximation for `psiMinus` and `psiPlus` on
$[|v_0| T / 2, T] \times \mathbb{R}$ with universal constants $A, B > 0$ and active
two-critical-point condition $j_0 E_0 < w t$. -/
theorem stationary_phase_approx :
    ∃ A > 0, ∃ B > 0, ∀ {p₀ T σ : ℝ}, p₀ ≠ 0 → 0 < T → 0 < σ →
      ∃ Ω > 0, ∀ {w t : ℝ} (s : ℝ), Ω < w → t ∈ Set.Icc (|vel0 p₀| / 2 * T) T →
        ∃ R_minus R_plus : ℂ,
          psiMinus w p₀ σ t s = spaU1Minus w p₀ σ t s + R_minus ∧
          psiPlus w p₀ σ t s = spaU1Plus w p₀ σ t s + R_plus ∧
          ‖R_minus‖ ≤ A * |p₀| ^ 5 * Real.exp (B * t / σ) / Real.sqrt w ∧
          ‖R_plus‖ ≤ A * |p₀| ^ 5 * Real.exp (B * t / σ) / Real.sqrt w ∧
          besselFirstZero * energy0 p₀ < w * t := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun {p₀ T σ} hp₀ hT hσ ↦ ?_⟩
  have hp_pos := abs_pos.mpr hp₀; have hj_pos := besselFirstZero_pos
  let Ω₁ := ((1 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)))) / (1 * |p₀| ^ 5)) ^ 2
  let Ω₂ := 2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T)
  have hΩ₂ : 0 < Ω₂ := by dsimp [Ω₂]; positivity
  refine ⟨max Ω₁ Ω₂, lt_of_lt_of_le hΩ₂ (le_max_right _ _), fun {w t} s hw ht ↦ ?_⟩
  have hw_pos : 0 < w := lt_trans (lt_of_lt_of_le hΩ₂ (le_max_right _ _)) hw
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hbnd := semiclassical_bound_of_sq_lt zero_lt_one hp₀ hσ ht0 ht.2 hw_pos
    (lt_of_le_of_lt (le_max_left _ _) hw)
  simp only [one_mul] at hbnd
  exact ⟨psiMinus w p₀ σ t s - spaU1Minus w p₀ σ t s,
    psiPlus w p₀ σ t s - spaU1Plus w p₀ σ t s, (add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm,
    (norm_psiMinus_sub_spaU1Minus_le hw_pos p₀ hσ ht0 s).trans (by simpa using hbnd),
    (norm_psiPlus_sub_spaU1Plus_le hw_pos p₀ hσ ht0 s).trans (by simpa using hbnd),
    besselFirstZero_mul_energy0_lt hp₀ hT (lt_of_le_of_lt (le_max_right _ _) hw) ht.1⟩
/-- Explicit frequency threshold $\Omega_0(\varepsilon, p_0, T, \sigma)$ ensuring remainder norm
below $\varepsilon$ and $j_0 E_0 < w t$ on $[|v_0| T / 2, T]$. -/
@[expose] def spaThreshold (ε A B p₀ T σ : ℝ) : ℝ :=
  max (p₀ ^ 10 * A ^ 2 * Real.exp (2 * B * T / σ) / ε ^ 2)
    (2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T))
lemma spaThreshold_def (ε A B p₀ T σ : ℝ) : spaThreshold ε A B p₀ T σ =
    max (p₀ ^ 10 * A ^ 2 * Real.exp (2 * B * T / σ) / ε ^ 2)
      (2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T)) := rfl
private lemma spaThreshold_lt_imp {ε A B p₀ T σ w t : ℝ} {R : ℂ} (hε : 0 < ε) (hA : 0 < A)
    (hB : 0 < B) (hp₀ : p₀ ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hw : spaThreshold ε A B p₀ T σ < w) (ht : t ∈ Set.Icc (|vel0 p₀| / 2 * T) T)
    (hR : ‖R‖ ≤ A * |p₀| ^ 5 * Real.exp (B * t / σ) / Real.sqrt w) :
    ‖R‖ < ε ∧ besselFirstZero * energy0 p₀ < w * t := by
  have hw1 := lt_of_le_of_lt (le_max_left _ _) hw; have hw2 := lt_of_le_of_lt (le_max_right _ _) hw
  have hp_pos := abs_pos.mpr hp₀; have hj_pos := besselFirstZero_pos
  have hw_pos : 0 < w := lt_trans (by positivity) hw2
  have hsq : (A * |p₀| ^ 5 * Real.exp (B * T / σ) / ε) ^ 2 =
      p₀ ^ 10 * A ^ 2 * Real.exp (2 * B * T / σ) / ε ^ 2 := by
    have hp10 : |p₀| ^ 10 = p₀ ^ 10 := by
      rw [show (10 : ℕ) = 2 * 5 from rfl, pow_mul, pow_mul, sq_abs]
    rw [div_pow, mul_pow, mul_pow, ← pow_mul, hp10, ← Real.exp_nat_mul]; ring_nf
  have hlt_sqrt : A * |p₀| ^ 5 * Real.exp (B * T / σ) / ε < Real.sqrt w := by
    rw [← hsq] at hw1
    simpa [Real.sqrt_sq (by positivity : 0 ≤ A * |p₀| ^ 5 * Real.exp (B * T / σ) / ε)] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hw1
  have hlt_eps : A * |p₀| ^ 5 * Real.exp (B * T / σ) / Real.sqrt w < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hw_pos)]
    exact (div_lt_iff₀ hε).mp hlt_sqrt |>.trans_eq (mul_comm _ _)
  have hexp_le : Real.exp (B * t / σ) ≤ Real.exp (B * T / σ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hB.le) hσ.le)
  exact ⟨lt_of_le_of_lt (hR.trans (by gcongr)) hlt_eps,
    besselFirstZero_mul_energy0_lt hp₀ hT hw2 ht.1⟩
/-- Arbitrary-$\varepsilon$ stationary phase approximation on $[|v_0| T / 2, T] \times \mathbb{R}$
via `spaThreshold` (Theorem 3.2 `\label{thm:SPA}` and Appendix A `\Omega_0`,
`nptz_arxiv.tex:439–473, 830–836`). -/
theorem stationary_phase_approx_eps :
    ∃ A > 0, ∃ B > 0, ∀ {p₀ T σ : ℝ}, p₀ ≠ 0 → 0 < T → 0 < σ →
      ∃ Ω > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {w t : ℝ} (s : ℝ),
        max Ω (spaThreshold ε A B p₀ T σ) < w →
        t ∈ Set.Icc (|vel0 p₀| / 2 * T) T →
        ‖psiMinus w p₀ σ t s - spaU1Minus w p₀ σ t s‖ < ε ∧
          ‖psiPlus w p₀ σ t s - spaU1Plus w p₀ σ t s‖ < ε ∧
          besselFirstZero * energy0 p₀ < w * t := by
  obtain ⟨A, hA, B, hB, hSPA⟩ := stationary_phase_approx
  refine ⟨A, hA, B, hB, fun {p₀ T σ} hp₀ hT hσ ↦ ?_⟩
  obtain ⟨Ω, hΩ, hbound⟩ := hSPA hp₀ hT hσ
  refine ⟨Ω, hΩ, fun {ε} hε {w t} s hw ht ↦ ?_⟩
  obtain ⟨Rm, Rp, hRm_eq, hRp_eq, hRm, hRp, _⟩ :=
    hbound s (lt_of_le_of_lt (le_max_left _ _) hw) ht
  have hw_th := lt_of_le_of_lt (le_max_right _ _) hw
  have hm := spaThreshold_lt_imp hε hA hB hp₀ hT hσ hw_th ht hRm
  have hp := spaThreshold_lt_imp hε hA hB hp₀ hT hσ hw_th ht hRp
  rw [show psiMinus w p₀ σ t s - spaU1Minus w p₀ σ t s = Rm by linear_combination hRm_eq,
    show psiPlus w p₀ σ t s - spaU1Plus w p₀ σ t s = Rp by linear_combination hRp_eq]
  exact ⟨hm.1, hp.1, hm.2⟩

/-! ### 4. Chiral Parity, Mixed Spinor Packets, and Basis Specializations -/

@[simp, grind =] lemma energy0_neg (p₀ : ℝ) : energy0 (-p₀) = energy0 p₀ := by simp [energy0_def]
@[simp, grind =] lemma vel0_neg (p₀ : ℝ) : vel0 (-p₀) = -vel0 p₀ := by
  rw [vel0_def, vel0_def, neg_sq, neg_div]
private lemma phiPlusPacket_neg (w p₀ σ t s : ℝ) :
    phiPlusPacket w (-p₀) σ t (-s) = phiPlusPacket w p₀ σ t s := by
  rw [phiPlusPacket_def, phiPlusPacket_def, vel0_neg, energy0_neg,
    show -s + -vel0 p₀ * t = -(s + vel0 p₀ * t) by ring, gaussianAmp_neg,
    show -p₀ * -s + energy0 p₀ * t = p₀ * s + energy0 p₀ * t by ring]
private lemma phiMinusPacket_neg (w p₀ σ t s : ℝ) :
    phiMinusPacket w (-p₀) σ t (-s) = phiMinusPacket w p₀ σ t s := by
  rw [phiMinusPacket_def, phiMinusPacket_def, vel0_neg, energy0_neg,
    show -s - -vel0 p₀ * t = -(s - vel0 p₀ * t) by ring, gaussianAmp_neg,
    show -p₀ * -s - energy0 p₀ * t = p₀ * s - energy0 p₀ * t by ring]
/-- Parity relation $U_2^-(t, s) = U_1^+(t, -s)\big|_{p_0 \mapsto -p_0}$. -/
theorem spaU2Minus_eq_spaU1Plus_neg (w p₀ σ t s : ℝ) :
    spaU2Minus w p₀ σ t s = spaU1Plus w (-p₀) σ t (-s) := by
  rw [spaU2Minus_def, spaU1Plus_def, energy0_neg, phiMinusPacket_neg, phiPlusPacket_neg]
  push_cast; ring
/-- Parity relation $U_2^+(t, s) = U_1^-(t, -s)\big|_{p_0 \mapsto -p_0}$. -/
theorem spaU2Plus_eq_spaU1Minus_neg (w p₀ σ t s : ℝ) :
    spaU2Plus w p₀ σ t s = spaU1Minus w (-p₀) σ t (-s) := by
  rw [spaU2Plus_def, spaU1Minus_def, energy0_neg, phiMinusPacket_neg, phiPlusPacket_neg]; ring
private abbrev j0K (w t s σ' : ℝ) : ℝ := Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2))
private abbrev j1K (w t s σ' : ℝ) : ℝ :=
  Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) / Real.sqrt (t ^ 2 - (s - σ') ^ 2)
private lemma diracBesselSol_zero_apply (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w ψ₀ t s 0 = ψ₀ (s - t) 0 - ((w / 2 : ℝ) : ℂ) *
      (∫ σ' in (s - t)..(s + t), ((j1K w t s σ' * (t + (s - σ')) : ℝ) : ℂ) * ψ₀ σ' 0) -
      (I * (w : ℂ) / 2) * ∫ σ' in (s - t)..(s + t), (j0K w t s σ' : ℂ) * ψ₀ σ' 1 := rfl
private lemma diracBesselSol_one_apply (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w ψ₀ t s 1 = ψ₀ (s + t) 1 - ((w / 2 : ℝ) : ℂ) *
      (∫ σ' in (s - t)..(s + t), ((j1K w t s σ' * (t - (s - σ')) : ℝ) : ℂ) * ψ₀ σ' 1) -
      (I * (w : ℂ) / 2) * ∫ σ' in (s - t)..(s + t), (j0K w t s σ' : ℂ) * ψ₀ σ' 0 := rfl
private lemma intervalIntegral_neg_refl {f g : ℝ → ℂ} (t s : ℝ) (hfg : ∀ x, f x = g (-x)) :
    (∫ σ' in (s - t)..(s + t), f σ') = ∫ u in (-s - t)..(-s + t), g u := by
  rw [show -s - t = -(s + t) by ring, show -s + t = -(s - t) by ring,
    ← intervalIntegral.integral_comp_neg g]
  exact intervalIntegral.integral_congr fun x _ ↦ hfg x
private lemma diracBesselSol_swap_neg_zero (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w (fun x ↦ ![ψ₀ (-x) 1, ψ₀ (-x) 0]) t s 0 =
      diracBesselSol w ψ₀ t (-s) 1 := by
  rw [diracBesselSol_zero_apply, diracBesselSol_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show -(s - t) = -s + t by ring]
  rw [intervalIntegral_neg_refl t s (g := fun u ↦ ((j1K w t (-s) u * (t - (-s - u)) : ℝ) : ℂ) *
        ψ₀ u 1) (fun x ↦ by dsimp only [j1K]; rw [show (-s - -x) ^ 2 = (s - x) ^ 2 by ring,
          show t - (-s - -x) = t + (s - x) by ring]),
    intervalIntegral_neg_refl t s (g := fun u ↦ (j0K w t (-s) u : ℂ) * ψ₀ u 0)
      (fun x ↦ by dsimp only [j0K]; rw [show (-s - -x) ^ 2 = (s - x) ^ 2 by ring])]
/-- Left-right chiral parity of `diracBesselSol` under component swap and $s \mapsto -s$. -/
theorem diracBesselSol_swap_neg (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w (fun x ↦ ![ψ₀ (-x) 1, ψ₀ (-x) 0]) t s =
      ![diracBesselSol w ψ₀ t (-s) 1, diracBesselSol w ψ₀ t (-s) 0] :=
  funext <| Fin.forall_fin_two.mpr ⟨diracBesselSol_swap_neg_zero w ψ₀ t s, by
    have h := diracBesselSol_swap_neg_zero w (fun x ↦ ![ψ₀ (-x) 1, ψ₀ (-x) 0]) t (-s)
    have hinv : (fun x ↦ ![(fun y ↦ ![ψ₀ (-y) 1, ψ₀ (-y) 0]) (-x) 1,
        (fun y ↦ ![ψ₀ (-y) 1, ψ₀ (-y) 0]) (-x) 0]) = ψ₀ :=
      funext fun _ ↦ funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
    rw [hinv, neg_neg] at h; simpa using h.symm⟩
private lemma isMacroDiracSolution_linear {w : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → Fin 2 → ℂ} (c₁ c₂ : ℂ)
    (h₁ : IsMacroDiracSolution w ψ₁) (h₂ : IsMacroDiracSolution w ψ₂) :
    IsMacroDiracSolution w (fun t s i ↦ c₁ * ψ₁ t s i + c₂ * ψ₂ t s i) := by
  rw [isMacroDiracSolution_iff_components]
  refine ⟨contDiff_pi.mpr fun i ↦ ((contDiff_pi.mp h₁.contDiff i).const_smul c₁).add
      ((contDiff_pi.mp h₂.contDiff i).const_smul c₂), fun t s ↦ ?_⟩
  have ht (i : Fin 2) : deriv (fun τ ↦ c₁ * ψ₁ τ s i + c₂ * ψ₂ τ s i) t =
      c₁ * deriv (ψ₁ · s i) t + c₂ * deriv (ψ₂ · s i) t :=
    ((((contDiff_slice_time h₁.contDiff s i).differentiable one_ne_zero t).hasDerivAt.const_mul
      c₁).add (((contDiff_slice_time h₂.contDiff s i).differentiable
        one_ne_zero t).hasDerivAt.const_mul c₂)).deriv
  have hs (i : Fin 2) : deriv (fun s' ↦ c₁ * ψ₁ t s' i + c₂ * ψ₂ t s' i) s =
      c₁ * deriv (ψ₁ t · i) s + c₂ * deriv (ψ₂ t · i) s :=
    ((((contDiff_slice_space h₁.contDiff t i).differentiable one_ne_zero s).hasDerivAt.const_mul
      c₁).add (((contDiff_slice_space h₂.contDiff t i).differentiable
        one_ne_zero s).hasDerivAt.const_mul c₂)).deriv
  rw [ht 0, hs 0, ht 1, hs 1]
  exact ⟨by linear_combination c₁ * h₁.deriv_zero t s + c₂ * h₂.deriv_zero t s,
    by linear_combination c₁ * h₁.deriv_one t s + c₂ * h₂.deriv_one t s⟩
private lemma diracBesselSol_linear (w : ℝ) {φ₁ φ₂ : ℝ → Fin 2 → ℂ} (c₁ c₂ : ℂ)
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (i : Fin 2) :
    diracBesselSol w (fun x j ↦ c₁ * φ₁ x j + c₂ * φ₂ x j) t s i =
      c₁ * diracBesselSol w φ₁ t s i + c₂ * diracBesselSol w φ₂ t s i := by
  have hsol := isMacroDiracSolution_linear c₁ c₂
    (isMacroDiracSolution_diracBesselSmooth w hφ₁) (isMacroDiracSolution_diracBesselSmooth w hφ₂)
  have heq := congrFun (eq_diracBesselSol_of_isMacroDiracSolution hsol ht s) i
  simp only [diracBesselSmooth_zero, ← diracBesselSol_eq_diracBesselSmooth w _ ht s] at heq
  exact heq.symm
private lemma psiMixedInit_eq_psiComplexInit_local (ϑ w p₀ σ : ℝ) :
    psiMixedInit ϑ w p₀ σ =
      psiComplexInit (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ :=
  funext fun _ ↦ funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
/-- Exact decomposition of `diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ)` on
$t \ge 0$ in terms of `psiMinus` and `psiPlus` at $(p_0, s)$ and $(-p_0, -s)$. -/
theorem diracBesselSol_psiComplexInit_eq (aMinus aPlus : ℂ) (w p₀ σ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) :
    diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s =
      ![aPlus * psiMinus w p₀ σ t s + aMinus * psiPlus w (-p₀) σ t (-s),
        aPlus * psiPlus w p₀ σ t s + aMinus * psiMinus w (-p₀) σ t (-s)] := by
  let φ₂ : ℝ → Fin 2 → ℂ :=
    fun x ↦ ![psiSingleInit w (-p₀) σ (-x) 1, psiSingleInit w (-p₀) σ (-x) 0]
  have hφ₂ : ContDiff ℝ 1 φ₂ := contDiff_pi.mpr <| Fin.forall_fin_two.mpr
    ⟨(contDiff_pi.mp (contDiff_psiSingleInit w (-p₀) σ) 1).comp contDiff_neg,
     (contDiff_pi.mp (contDiff_psiSingleInit w (-p₀) σ) 0).comp contDiff_neg⟩
  have hinit : psiComplexInit aMinus aPlus w p₀ σ = fun x j ↦
      aPlus * psiSingleInit w p₀ σ x j + aMinus * φ₂ x j :=
    funext fun _ ↦ funext <| Fin.forall_fin_two.mpr ⟨by simp [φ₂]; ring, by simp [φ₂]; ring⟩
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [hinit, diracBesselSol_linear w _ _ (contDiff_psiSingleInit w p₀ σ) hφ₂ ht s 0]
    have h0 := congrFun (diracBesselSol_swap_neg w (psiSingleInit w (-p₀) σ) t s) 0
    simp only [φ₂, h0, Matrix.cons_val_zero, diracBesselSol_psiSingleInit_zero,
      diracBesselSol_psiSingleInit_one]
  · rw [hinit, diracBesselSol_linear w _ _ (contDiff_psiSingleInit w p₀ σ) hφ₂ ht s 1]
    have h1 := congrFun (diracBesselSol_swap_neg w (psiSingleInit w (-p₀) σ) t s) 1
    simp only [φ₂, h1, Matrix.cons_val_one, Matrix.cons_val_zero,
      diracBesselSol_psiSingleInit_zero, diracBesselSol_psiSingleInit_one]
/-- Exact decomposition of `diracBesselSol w (psiMixedInit ϑ w p₀ σ)` on $t \ge 0$ in terms of
`psiMinus` and `psiPlus` at $(p_0, s)$ and $(-p_0, -s)$. -/
theorem diracBesselSol_psiMixedInit_eq (ϑ w p₀ σ : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    diracBesselSol w (psiMixedInit ϑ w p₀ σ) t s =
      ![(Real.sin (ϑ / 2) : ℂ) * psiMinus w p₀ σ t s +
          (Real.cos (ϑ / 2) : ℂ) * psiPlus w (-p₀) σ t (-s),
        (Real.sin (ϑ / 2) : ℂ) * psiPlus w p₀ σ t s +
          (Real.cos (ϑ / 2) : ℂ) * psiMinus w (-p₀) σ t (-s)] := by
  rw [psiMixedInit_eq_psiComplexInit_local, diracBesselSol_psiComplexInit_eq _ _ w p₀ σ ht s]
/-- Full spinor wave-packet decomposition of `spaUComplex` into `phiMinusPacket` and
`phiPlusPacket` (`\label{cor:mixed}`, `nptz_arxiv.tex:494–503`). -/
theorem spaUComplex_eq_packets (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaUComplex aMinus aPlus w p₀ σ t s =
      ![(1 / (2 * (energy0 p₀ : ℂ))) *
          ((aPlus + aMinus * ((energy0 p₀ + p₀ : ℝ) : ℂ)) * phiMinusPacket w p₀ σ t s +
            (-aPlus + aMinus * ((energy0 p₀ - p₀ : ℝ) : ℂ)) * phiPlusPacket w p₀ σ t s),
        (1 / (2 * (energy0 p₀ : ℂ))) *
          ((aMinus + aPlus * ((energy0 p₀ - p₀ : ℝ) : ℂ)) * phiMinusPacket w p₀ σ t s +
            (-aMinus + aPlus * ((energy0 p₀ + p₀ : ℝ) : ℂ)) * phiPlusPacket w p₀ σ t s)] :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [spaUComplex_zero, spaU1Minus_def, spaU2Minus_def, Matrix.cons_val_zero]
        push_cast; ring,
     by simp only [spaUComplex_one, spaU1Plus_def, spaU2Plus_def, Matrix.cons_val_one,
          Matrix.cons_val_zero]; push_cast; ring⟩
/-- Real-angle mixed approximation `spaUMixed` as a specialization of `spaUComplex`. -/
theorem spaUMixed_eq_spaUComplex (ϑ w p₀ σ t s : ℝ) :
    spaUMixed ϑ w p₀ σ t s =
      spaUComplex (Real.cos (ϑ / 2) : ℂ) (Real.sin (ϑ / 2) : ℂ) w p₀ σ t s :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [spaUMixed_zero, spaUComplex_zero],
     by simp only [spaUMixed_one, spaUComplex_one]⟩
/-- Full spinor wave-packet decomposition of `spaUMixed` into `phiMinusPacket` and
`phiPlusPacket`. -/
theorem spaUMixed_eq_packets (ϑ w p₀ σ t s : ℝ) :
    spaUMixed ϑ w p₀ σ t s =
      ![(1 / (2 * (energy0 p₀ : ℂ))) *
          (((Real.sin (ϑ / 2) + Real.cos (ϑ / 2) * (energy0 p₀ + p₀) : ℝ) : ℂ) *
              phiMinusPacket w p₀ σ t s +
            ((-Real.sin (ϑ / 2) + Real.cos (ϑ / 2) * (energy0 p₀ - p₀) : ℝ) : ℂ) *
              phiPlusPacket w p₀ σ t s),
        (1 / (2 * (energy0 p₀ : ℂ))) *
          (((Real.cos (ϑ / 2) + Real.sin (ϑ / 2) * (energy0 p₀ - p₀) : ℝ) : ℂ) *
              phiMinusPacket w p₀ σ t s +
            ((-Real.cos (ϑ / 2) + Real.sin (ϑ / 2) * (energy0 p₀ + p₀) : ℝ) : ℂ) *
              phiPlusPacket w p₀ σ t s)] := by
  rw [spaUMixed_eq_spaUComplex, spaUComplex_eq_packets]; push_cast; rfl
/-- Global uniform $O(1 / w)$ remainder bound for `psiComplexInit aMinus aPlus w p₀ σ` on
$t \ge 0$ for arbitrary $(a_-, a_+) \in \mathbb{C}^2$. -/
theorem norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le (aMinus aPlus : ℂ) {w : ℝ}
    (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (i : Fin 2) :
    ‖diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s i -
        spaUComplex aMinus aPlus w p₀ σ t s i‖ ≤
      (‖aMinus‖ + ‖aPlus‖) * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  let Bnd := (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w
  have hm2 : ‖psiMinus w (-p₀) σ t (-s) - spaU2Plus w p₀ σ t s‖ ≤ Bnd := by
    rw [spaU2Plus_eq_spaU1Minus_neg]; exact norm_psiMinus_sub_spaU1Minus_le hw (-p₀) hσ ht (-s)
  have hp2 : ‖psiPlus w (-p₀) σ t (-s) - spaU2Minus w p₀ σ t s‖ ≤ Bnd := by
    rw [spaU2Minus_eq_spaU1Plus_neg]; exact norm_psiPlus_sub_spaU1Plus_le hw (-p₀) hσ ht (-s)
  have hcomb {u₁ u₀ v₁ v₀ : ℂ} (h1 : ‖u₁ - u₀‖ ≤ Bnd) (h2 : ‖v₁ - v₀‖ ≤ Bnd) :
      ‖aPlus * u₁ + aMinus * v₁ - (aPlus * u₀ + aMinus * v₀)‖ ≤ (‖aMinus‖ + ‖aPlus‖) * Bnd := by
    rw [show aPlus * u₁ + aMinus * v₁ - (aPlus * u₀ + aMinus * v₀) =
      aPlus * (u₁ - u₀) + aMinus * (v₁ - v₀) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans
      (by rw [add_comm, ← add_mul])
  rw [diracBesselSol_psiComplexInit_eq aMinus aPlus w p₀ σ ht s, mul_div_assoc]
  revert i; exact Fin.forall_fin_two.mpr
    ⟨by simp only [Matrix.cons_val_zero, spaUComplex_zero]
        exact hcomb (norm_psiMinus_sub_spaU1Minus_le hw p₀ hσ ht s) hp2,
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, spaUComplex_one]
        exact hcomb (norm_psiPlus_sub_spaU1Plus_le hw p₀ hσ ht s) hm2⟩
/-- Global uniform $O(1 / w)$ remainder bound for normalized complex spinor initial data
$\|a_-\|^2 + \|a_+\|^2 = 1$ on $t \ge 0$. -/
theorem norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two {aMinus aPlus : ℂ}
    (ha : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1) {w : ℝ} (hw : 0 < w) (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (i : Fin 2) :
    ‖diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s i -
        spaUComplex aMinus aPlus w p₀ σ t s i‖ ≤
      Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  have hcs : ‖aMinus‖ + ‖aPlus‖ ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le
    (by nlinarith [sq_nonneg (‖aMinus‖ - ‖aPlus‖), ha])
  refine (norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le aMinus aPlus hw p₀ hσ ht s i).trans
    ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hcs (by positivity)
/-- Global uniform $O(1 / w)$ remainder bound for `psiMixedInit ϑ w p₀ σ` on $t \ge 0$ for any
chiral angle $\vartheta \in \mathbb{R}$. -/
theorem norm_diracBesselSol_psiMixedInit_sub_spaUMixed_le (ϑ : ℝ) {w : ℝ} (hw : 0 < w)
    (p₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (i : Fin 2) :
    ‖diracBesselSol w (psiMixedInit ϑ w p₀ σ) t s i - spaUMixed ϑ w p₀ σ t s i‖ ≤
      Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + t * σ ^ (-(5 / 2 : ℝ))) / w := by
  have ha : ‖(Real.cos (ϑ / 2) : ℂ)‖ ^ 2 + ‖(Real.sin (ϑ / 2) : ℂ)‖ ^ 2 = 1 := by
    simp only [norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  rw [psiMixedInit_eq_psiComplexInit_local, spaUMixed_eq_spaUComplex]
  exact norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two ha hw p₀ hσ ht s i
/-- Stationary phase approximation with uniform remainder bound on
$[|v_0| T / 2, T] \times \mathbb{R}$ for `psiComplexInit aMinus aPlus w p₀ σ` and arbitrary
normalized $(a_-, a_+) \in \mathbb{C}^2$ with $\|a_-\|^2 + \|a_+\|^2 = 1$
(`\label{cor:mixed}`, `nptz_arxiv.tex:476–508`). -/
theorem stationary_phase_approx_complex :
    ∃ A > 0, ∃ B > 0, ∀ {p₀ T σ : ℝ}, p₀ ≠ 0 → 0 < T → 0 < σ →
      ∃ Ω > 0, ∀ {aMinus aPlus : ℂ}, ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1 →
        ∀ {w t : ℝ} (s : ℝ), Ω < w → t ∈ Set.Icc (|vel0 p₀| / 2 * T) T →
          ∃ R : Fin 2 → ℂ,
            diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s =
              spaUComplex aMinus aPlus w p₀ σ t s + R ∧
            (∀ i, ‖R i‖ ≤ A * |p₀| ^ 5 * Real.exp (B * t / σ) / Real.sqrt w) ∧
            besselFirstZero * energy0 p₀ < w * t := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  refine ⟨Real.sqrt 2, hrt2, 1, zero_lt_one, fun {p₀ T σ} hp₀ hT hσ ↦ ?_⟩
  have hp_pos := abs_pos.mpr hp₀; have hj_pos := besselFirstZero_pos
  let Ω₁ := ((Real.sqrt 2 * (σ ^ (-(3 / 2 : ℝ)) + T * σ ^ (-(5 / 2 : ℝ)))) /
    (Real.sqrt 2 * |p₀| ^ 5)) ^ 2
  let Ω₂ := 2 * (1 + p₀ ^ 2) * besselFirstZero / (|p₀| * T)
  have hΩ₂ : 0 < Ω₂ := by dsimp [Ω₂]; positivity
  refine ⟨max Ω₁ Ω₂, lt_of_lt_of_le hΩ₂ (le_max_right _ _),
    fun {aMinus aPlus} ha {w t} s hw ht ↦ ?_⟩
  have hw_pos : 0 < w := lt_trans (lt_of_lt_of_le hΩ₂ (le_max_right _ _)) hw
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hbnd := semiclassical_bound_of_sq_lt hrt2 hp₀ hσ ht0 ht.2 hw_pos
    (lt_of_le_of_lt (le_max_left _ _) hw)
  exact ⟨diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s -
      spaUComplex aMinus aPlus w p₀ σ t s,
    (add_sub_cancel _ _).symm,
    fun i ↦ (norm_diracBesselSol_psiComplexInit_sub_spaUComplex_le_sqrt_two
      ha hw_pos p₀ hσ ht0 s i).trans hbnd,
    besselFirstZero_mul_energy0_lt hp₀ hT (lt_of_le_of_lt (le_max_right _ _) hw) ht.1⟩
/-- Arbitrary-$\varepsilon$ stationary phase approximation on $[|v_0| T / 2, T] \times \mathbb{R}$
for `psiComplexInit aMinus aPlus w p₀ σ` and arbitrary normalized $(a_-, a_+) \in \mathbb{C}^2$
via `spaThreshold` (`\label{cor:mixed}` and Appendix A `\Omega_0`,
`nptz_arxiv.tex:476–508, 830–836`). -/
theorem stationary_phase_approx_complex_eps :
    ∃ A > 0, ∃ B > 0, ∀ {p₀ T σ : ℝ}, p₀ ≠ 0 → 0 < T → 0 < σ →
      ∃ Ω > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {aMinus aPlus : ℂ}, ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1 →
        ∀ {w t : ℝ} (s : ℝ), max Ω (spaThreshold ε A B p₀ T σ) < w →
          t ∈ Set.Icc (|vel0 p₀| / 2 * T) T →
          (∀ i, ‖diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s i -
              spaUComplex aMinus aPlus w p₀ σ t s i‖ < ε) ∧
            besselFirstZero * energy0 p₀ < w * t := by
  obtain ⟨A, hA, B, hB, hSPA⟩ := stationary_phase_approx_complex
  refine ⟨A, hA, B, hB, fun {p₀ T σ} hp₀ hT hσ ↦ ?_⟩
  obtain ⟨Ω, hΩ, hbound⟩ := hSPA hp₀ hT hσ
  refine ⟨Ω, hΩ, fun {ε} hε {aMinus aPlus} ha {w t} s hw ht ↦ ?_⟩
  obtain ⟨R, hReq, hR, _⟩ := hbound ha s (lt_of_le_of_lt (le_max_left _ _) hw) ht
  have hw_th := lt_of_le_of_lt (le_max_right _ _) hw
  have hdiff (i : Fin 2) :
      diracBesselSol w (psiComplexInit aMinus aPlus w p₀ σ) t s i -
        spaUComplex aMinus aPlus w p₀ σ t s i = R i :=
    sub_eq_iff_eq_add'.mpr (congrFun hReq i)
  exact ⟨fun i ↦ hdiff i ▸ (spaThreshold_lt_imp hε hA hB hp₀ hT hσ hw_th ht (hR i)).1,
    (spaThreshold_lt_imp hε hA hB hp₀ hT hσ hw_th ht (hR 0)).2⟩
/-- Stationary phase approximation with uniform remainder bound on
$[|v_0| T / 2, T] \times \mathbb{R}$ for `psiMixedInit ϑ w p₀ σ` and arbitrary
$\vartheta \in \mathbb{R}$. -/
theorem stationary_phase_approx_mixed :
    ∃ A > 0, ∃ B > 0, ∀ {p₀ T σ : ℝ}, p₀ ≠ 0 → 0 < T → 0 < σ →
      ∃ Ω > 0, ∀ (ϑ : ℝ) {w t : ℝ} (s : ℝ), Ω < w → t ∈ Set.Icc (|vel0 p₀| / 2 * T) T →
        ∃ R : Fin 2 → ℂ,
          diracBesselSol w (psiMixedInit ϑ w p₀ σ) t s = spaUMixed ϑ w p₀ σ t s + R ∧
          (∀ i, ‖R i‖ ≤ A * |p₀| ^ 5 * Real.exp (B * t / σ) / Real.sqrt w) ∧
          besselFirstZero * energy0 p₀ < w * t := by
  obtain ⟨A, hA, B, hB, hC⟩ := stationary_phase_approx_complex
  refine ⟨A, hA, B, hB, fun {p₀ T σ} hp₀ hT hσ ↦ ?_⟩
  obtain ⟨Ω, hΩ, hbound⟩ := hC hp₀ hT hσ
  refine ⟨Ω, hΩ, fun ϑ {w t} s hw ht ↦ ?_⟩
  have ha : ‖(Real.cos (ϑ / 2) : ℂ)‖ ^ 2 + ‖(Real.sin (ϑ / 2) : ℂ)‖ ^ 2 = 1 := by
    simp only [norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  simpa only [psiMixedInit_eq_psiComplexInit_local, spaUMixed_eq_spaUComplex] using
    hbound ha s hw ht
private lemma thetaPos_one_trig (p₀ : ℝ) :
    Real.cos (thetaPos 1 p₀) = p₀ / energy0 p₀ ∧ Real.sin (thetaPos 1 p₀) = 1 / energy0 p₀ ∧
      2 * energy0 p₀ * Real.cos (thetaPos 1 p₀ / 2) ^ 2 = energy0 p₀ + p₀ ∧
      2 * energy0 p₀ * Real.sin (thetaPos 1 p₀ / 2) ^ 2 = energy0 p₀ - p₀ ∧
      2 * energy0 p₀ * Real.sin (thetaPos 1 p₀ / 2) * Real.cos (thetaPos 1 p₀ / 2) = 1 := by
  have hE := energy0_pos p₀; have hp_le := abs_le.mp (abs_le_energy0 p₀)
  have hcos : Real.cos (thetaPos 1 p₀) = p₀ / energy0 p₀ := by
    rw [thetaPos_def, show Real.sqrt (p₀ ^ 2 + 1 ^ 2) = energy0 p₀ by
      rw [energy0_def, show p₀ ^ 2 + 1 ^ 2 = 1 + p₀ ^ 2 by ring] ]
    exact Real.cos_arccos (by rw [le_div_iff₀ hE]; linarith) (by rw [div_le_iff₀ hE]; linarith)
  have hsin_nn : 0 ≤ Real.sin (thetaPos 1 p₀) := by
    rw [thetaPos_def]; exact Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsin : Real.sin (thetaPos 1 p₀) = 1 / energy0 p₀ :=
    (pow_left_inj₀ hsin_nn (by positivity) (by norm_num : 2 ≠ 0)).mp <| by
      have h1 := Real.sin_sq_add_cos_sq (thetaPos 1 p₀); have h2 := energy0_sq p₀
      rw [hcos] at h1; field_simp [hE.ne'] at h1 ⊢; nlinarith
  have hc2 : 2 * energy0 p₀ * Real.cos (thetaPos 1 p₀ / 2) ^ 2 = energy0 p₀ + p₀ := by
    have h2m := Real.cos_two_mul (thetaPos 1 p₀ / 2)
    rw [show 2 * (thetaPos 1 p₀ / 2) = thetaPos 1 p₀ by ring, hcos] at h2m
    field_simp [hE.ne'] at h2m; linarith
  have hsc : 2 * energy0 p₀ * Real.sin (thetaPos 1 p₀ / 2) * Real.cos (thetaPos 1 p₀ / 2) = 1 := by
    have h2s := Real.sin_two_mul (thetaPos 1 p₀ / 2)
    rw [show 2 * (thetaPos 1 p₀ / 2) = thetaPos 1 p₀ by ring, hsin] at h2s
    field_simp [hE.ne'] at h2s; linarith
  exact ⟨hcos, hsin, hc2, by nlinarith [Real.sin_sq_add_cos_sq (thetaPos 1 p₀ / 2), hc2], hsc⟩
private lemma thetaPos_scale {w : ℝ} (hw : 0 < w) (p₀ : ℝ) :
    thetaPos w (w * p₀) = thetaPos 1 p₀ := by
  rw [thetaPos_def, thetaPos_def, show (w * p₀) ^ 2 + w ^ 2 = w ^ 2 * (p₀ ^ 2 + 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le, mul_div_mul_left _ _ hw.ne']
/-- Specialization of `spaUMixed` at $\vartheta = 0$ (`spaUPos`). -/
theorem spaUPos_eq_packets (w p₀ σ t s : ℝ) :
    spaUPos w p₀ σ t s =
      ![(1 / (2 * (energy0 p₀ : ℂ))) *
          (((energy0 p₀ + p₀ : ℝ) : ℂ) * phiMinusPacket w p₀ σ t s +
            ((energy0 p₀ - p₀ : ℝ) : ℂ) * phiPlusPacket w p₀ σ t s),
        (1 / (2 * (energy0 p₀ : ℂ))) * (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s)] := by
  rw [spaUPos_def, spaUMixed_eq_packets]; simp [sub_eq_add_neg]
/-- Bloch-angle form of `spaUPos` in terms of `thetaPos 1 p₀ / 2`. -/
theorem spaUPos_eq_thetaPos (w p₀ σ t s : ℝ) :
    spaUPos w p₀ σ t s =
      ![((Real.cos (thetaPos 1 p₀ / 2) ^ 2 : ℝ) : ℂ) * phiMinusPacket w p₀ σ t s +
          ((Real.sin (thetaPos 1 p₀ / 2) ^ 2 : ℝ) : ℂ) * phiPlusPacket w p₀ σ t s,
        ((Real.sin (thetaPos 1 p₀ / 2) * Real.cos (thetaPos 1 p₀ / 2) : ℝ) : ℂ) *
          (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s)] := by
  obtain ⟨_, _, hc2, hs2, hsc⟩ := thetaPos_one_trig p₀
  have hE : (energy0 p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy0_pos p₀).ne'
  rw [spaUPos_eq_packets, ← hc2, ← hs2]
  have hsc' : (2 : ℂ) * (energy0 p₀ : ℂ) * (Real.sin (thetaPos 1 p₀ / 2) : ℂ) *
      (Real.cos (thetaPos 1 p₀ / 2) : ℂ) = 1 := by exact_mod_cast hsc
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.cons_val_zero, ofReal_mul, ofReal_ofNat]; field_simp [hE]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ofReal_mul]; field_simp [hE]
    linear_combination -hsc' * (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s)
/-- At $\vartheta = \Theta_{+,p_0}$ (`thetaPos 1 p₀`) and $w > 0$, `psiMixedInit` coincides with the
positive-energy eigenspinor wave packet `energyPacketPos w (w * p₀) σ`. -/
theorem psiMixedInit_thetaPos_eq_energyPacketPos {w : ℝ} (hw : 0 < w) (p₀ σ s : ℝ) :
    psiMixedInit (thetaPos 1 p₀) w p₀ σ s = energyPacketPos w (w * p₀) σ s :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [psiMixedInit_zero, energyPacketPos_apply, energyPlaneWavePos_zero,
          thetaPos_scale hw p₀, ofReal_mul]; ring_nf,
     by simp only [psiMixedInit_one, energyPacketPos_apply, energyPlaneWavePos_one,
          thetaPos_scale hw p₀, ofReal_mul]; ring_nf⟩
/-- At $\vartheta = \Theta_{+,p_0}$ (`thetaPos 1 p₀`), the negative-energy `phiPlusPacket`
coefficient in `spaUMixed` vanishes identically. -/
theorem spaUMixed_thetaPos_eq_phiMinusPacket (w p₀ σ t s : ℝ) :
    spaUMixed (thetaPos 1 p₀) w p₀ σ t s =
      ![(Real.cos (thetaPos 1 p₀ / 2) : ℂ) * phiMinusPacket w p₀ σ t s,
        (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * phiMinusPacket w p₀ σ t s] := by
  obtain ⟨_, _, hc2, hs2, hsc⟩ := thetaPos_one_trig p₀
  have h1 := Real.sin_sq_add_cos_sq (thetaPos 1 p₀ / 2)
  have hE : (energy0 p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy0_pos p₀).ne'
  set sn := Real.sin (thetaPos 1 p₀ / 2); set cs := Real.cos (thetaPos 1 p₀ / 2)
  have h0m : sn + cs * (energy0 p₀ + p₀) = 2 * energy0 p₀ * cs := by
    linear_combination -sn * hsc - cs * hc2 + 2 * energy0 p₀ * cs * h1
  have h0p : -sn + cs * (energy0 p₀ - p₀) = 0 := by linear_combination sn * hsc - cs * hs2
  have h1m : cs + sn * (energy0 p₀ - p₀) = 2 * energy0 p₀ * sn := by
    linear_combination -cs * hsc - sn * hs2 + 2 * energy0 p₀ * sn * h1
  have h1p : -cs + sn * (energy0 p₀ + p₀) = 0 := by linear_combination cs * hsc - sn * hc2
  rw [spaUMixed_eq_packets]; exact funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [Matrix.cons_val_zero]; rw [h0m, h0p]
        simp only [ofReal_mul, ofReal_ofNat, ofReal_zero]; field_simp [hE]; ring,
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h1m, h1p]
        simp only [ofReal_mul, ofReal_ofNat, ofReal_zero]; field_simp [hE]; ring⟩
/-- At $w > 0$, `energyPacketNeg w (w * p₀) σ` coincides with `psiComplexInit` at
$(a_-, a_+) = (i \sin(\Theta_{+,p_0}/2), -i \cos(\Theta_{+,p_0}/2))$. -/
theorem psiComplexInit_energyPacketNeg_eq {w : ℝ} (hw : 0 < w) (p₀ σ s : ℝ) :
    psiComplexInit (I * (Real.sin (thetaPos 1 p₀ / 2) : ℂ))
        (-(I * (Real.cos (thetaPos 1 p₀ / 2) : ℂ))) w p₀ σ s =
      energyPacketNeg w (w * p₀) σ s := by
  have hcos : Real.cos (thetaNeg w (w * p₀) / 2) = Real.sin (thetaPos 1 p₀ / 2) := by
    rw [thetaNeg_def, thetaPos_scale hw p₀,
      show (Real.pi - thetaPos 1 p₀) / 2 = Real.pi / 2 - thetaPos 1 p₀ / 2 by ring,
      Real.cos_pi_div_two_sub]
  have hsin : Real.sin (thetaNeg w (w * p₀) / 2) = Real.cos (thetaPos 1 p₀ / 2) := by
    rw [thetaNeg_def, thetaPos_scale hw p₀,
      show (Real.pi - thetaPos 1 p₀) / 2 = Real.pi / 2 - thetaPos 1 p₀ / 2 by ring,
      Real.sin_pi_div_two_sub]
  exact funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [psiComplexInit_zero, energyPacketNeg_apply, energyPlaneWaveNeg_zero,
          hcos, ofReal_mul]; ring_nf,
     by simp only [psiComplexInit_one, energyPacketNeg_apply, energyPlaneWaveNeg_one,
          hsin, ofReal_mul]; ring_nf⟩
/-- For the negative-energy eigenspinor parameters
$a_- = i \sin(\Theta_{+,p_0}/2)$, $a_+ = -i \cos(\Theta_{+,p_0}/2)$ corresponding to
`energyPacketNeg`, the positive-energy `phiMinusPacket` term in `spaUComplex` vanishes and only
`phiPlusPacket` survives (Remark in `\label{Ufull}`, `nptz_arxiv.tex:512–514`). -/
theorem spaUComplex_energyPacketNeg_eq (w p₀ σ t s : ℝ) :
    spaUComplex (I * (Real.sin (thetaPos 1 p₀ / 2) : ℂ))
        (-(I * (Real.cos (thetaPos 1 p₀ / 2) : ℂ))) w p₀ σ t s =
      ![I * (Real.sin (thetaPos 1 p₀ / 2) : ℂ) * phiPlusPacket w p₀ σ t s,
        -(I * (Real.cos (thetaPos 1 p₀ / 2) : ℂ)) * phiPlusPacket w p₀ σ t s] := by
  obtain ⟨_, _, hc2, hs2, hsc⟩ := thetaPos_one_trig p₀
  have h1 := Real.sin_sq_add_cos_sq (thetaPos 1 p₀ / 2)
  have hE : (energy0 p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (energy0_pos p₀).ne'
  set sn := Real.sin (thetaPos 1 p₀ / 2); set cs := Real.cos (thetaPos 1 p₀ / 2)
  have h0m : -cs + sn * (energy0 p₀ + p₀) = 0 := by linear_combination cs * hsc - sn * hc2
  have h0p : cs + sn * (energy0 p₀ - p₀) = 2 * energy0 p₀ * sn := by
    linear_combination -cs * hsc - sn * hs2 + 2 * energy0 p₀ * sn * h1
  have h1m : sn - cs * (energy0 p₀ - p₀) = 0 := by linear_combination -sn * hsc + cs * hs2
  have h1p : -sn - cs * (energy0 p₀ + p₀) = -(2 * energy0 p₀ * cs) := by
    linear_combination sn * hsc + cs * hc2 - 2 * energy0 p₀ * cs * h1
  have h0m' : -(I * (cs : ℂ)) + I * (sn : ℂ) * ((energy0 p₀ + p₀ : ℝ) : ℂ) = 0 := by
    rw [show -(I * (cs : ℂ)) + I * (sn : ℂ) * ((energy0 p₀ + p₀ : ℝ) : ℂ) =
      I * ((-cs + sn * (energy0 p₀ + p₀) : ℝ) : ℂ) by push_cast; ring, h0m, ofReal_zero, mul_zero]
  have h0p' : -(-(I * (cs : ℂ))) + I * (sn : ℂ) * ((energy0 p₀ - p₀ : ℝ) : ℂ) =
      I * ((2 * energy0 p₀ * sn : ℝ) : ℂ) := by
    rw [← h0p]; push_cast; ring
  have h1m' : I * (sn : ℂ) + -(I * (cs : ℂ)) * ((energy0 p₀ - p₀ : ℝ) : ℂ) = 0 := by
    rw [show I * (sn : ℂ) + -(I * (cs : ℂ)) * ((energy0 p₀ - p₀ : ℝ) : ℂ) =
      I * ((sn - cs * (energy0 p₀ - p₀) : ℝ) : ℂ) by push_cast; ring, h1m, ofReal_zero, mul_zero]
  have h1p' : -(I * (sn : ℂ)) + -(I * (cs : ℂ)) * ((energy0 p₀ + p₀ : ℝ) : ℂ) =
      -(I * ((2 * energy0 p₀ * cs : ℝ) : ℂ)) := by
    rw [show -(I * (sn : ℂ)) + -(I * (cs : ℂ)) * ((energy0 p₀ + p₀ : ℝ) : ℂ) =
      I * ((-sn - cs * (energy0 p₀ + p₀) : ℝ) : ℂ) by push_cast; ring, h1p]; push_cast; ring
  rw [spaUComplex_eq_packets]; exact funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [Matrix.cons_val_zero]; rw [h0m', h0p']
        simp only [ofReal_mul, ofReal_ofNat, zero_mul, zero_add]; field_simp [hE],
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h1m', h1p']
        simp only [ofReal_mul, ofReal_ofNat, zero_mul, zero_add]; field_simp [hE]⟩

end Papers.arxiv_2512_21423
