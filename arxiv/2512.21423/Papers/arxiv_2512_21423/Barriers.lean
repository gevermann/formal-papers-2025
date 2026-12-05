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
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stationary Phase Velocity Field, Hyperbola Barriers, and Invariant Regions

Algebraic, asymptotic, and ODE barrier analysis for 1D free Dirac Gaussian wave packets
(`arXiv:2512.21423v2`, §3.3, ll. 517–593) under standard Lean axioms: eigenmode decomposition
and rescaled ODE (`spaUComplex_eq_eigen`, `diracDensity_spaUComplex*`,
`spaVelocityComplex_eq_rescaledFieldGen`, `spaUPos_*`, `spaVelocity_*`), spatial asymptotics and
zero-locus barrier bounds (`abs_rescaledFieldF_*`, `zeroCurveY0Gen_mem_Icc_genBarriers`,
`barrierCPlus_*`), and forward-invariant hyperbola regions (`genBarrierB*`, `genHyperbolaS*`,
`barrierB*`, `hyperbolaS*`).
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I add_im add_re conj_im conj_re neg_re ofReal_im ofReal_re sub_im sub_re)
open Filter Function Real Set
open scoped Real Topology

/-! ### 0. Imported Definition Rewriting Helpers -/

private lemma energy0_def' (p : ℝ) : energy0 p = sqrt (1 + p ^ 2) := rfl
private lemma vel0_div (p : ℝ) : vel0 p = p / energy0 p := rfl
private lemma spaVelocityComplex_def' (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaVelocityComplex aMinus aPlus w p₀ σ t s =
      bohmVelocity (spaUComplex aMinus aPlus w p₀ σ t s) := rfl
private lemma eigenAmpMinus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : eigenAmpMinus aMinus aPlus p₀ =
    (cos (thetaPos 1 p₀ / 2) : ℂ) * aMinus + (sin (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl
private lemma eigenAmpPlus_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : eigenAmpPlus aMinus aPlus p₀ =
    (sin (thetaPos 1 p₀ / 2) : ℂ) * aMinus - (cos (thetaPos 1 p₀ / 2) : ℂ) * aPlus := rfl
private lemma rightPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : rightPacketAmp aMinus aPlus p₀ =
    if 0 < p₀ then eigenAmpMinus aMinus aPlus p₀ else eigenAmpPlus aMinus aPlus p₀ := rfl
private lemma leftPacketAmp_def' (aMinus aPlus : ℂ) (p₀ : ℝ) : leftPacketAmp aMinus aPlus p₀ =
    if 0 < p₀ then eigenAmpPlus aMinus aPlus p₀ else eigenAmpMinus aMinus aPlus p₀ := rfl
private lemma rescaledFieldGen_def' (Θ₀ r a w φ x y : ℝ) : rescaledFieldGen Θ₀ r a w φ x y =
    cos Θ₀ * (exp (2 * x * y) - r ^ 2) / (exp (2 * x * y) + r ^ 2) +
      sin Θ₀ * (2 * r * exp (x * y)) / (exp (2 * x * y) + r ^ 2) * cos (a * w * x + φ) := rfl
private lemma rescaledFieldF_def' (Θ₀ a w x y : ℝ) :
    rescaledFieldF Θ₀ a w x y = rescaledFieldGen Θ₀ (tan (Θ₀ / 2)) a w 0 x y := rfl
private lemma zeroCurveY0Gen_def' (Θ₀ r a w φ x : ℝ) : zeroCurveY0Gen Θ₀ r a w φ x =
    (1 / x) * log (r / (tan Θ₀ * cos (a * w * x + φ) +
      sqrt (1 + tan Θ₀ ^ 2 * cos (a * w * x + φ) ^ 2))) := rfl
private lemma barrierCPlus_def' (Θ₀ : ℝ) : barrierCPlus Θ₀ = max 0 (unclampedBarrierCPlus Θ₀) := rfl

/-! ### 1. Relativistic Bloch Angle Identities -/

private lemma rad_sub_pos (b : ℝ) : 0 < sqrt (1 + b ^ 2) - b := sub_pos.mpr <|
  (le_abs_self b).trans_lt <| sqrt_sq_eq_abs b ▸ sqrt_lt_sqrt (sq_nonneg b) (by linarith)
private lemma rad_add_pos (b : ℝ) : 0 < sqrt (1 + b ^ 2) + b := by simpa using rad_sub_pos (-b)
private lemma rad_mul_conj (b : ℝ) : (sqrt (1 + b ^ 2) + b) * (sqrt (1 + b ^ 2) - b) = 1 := by
  linear_combination sq_sqrt (by positivity : 0 ≤ 1 + b ^ 2)
private lemma exp_two_xy (x y : ℝ) : exp (2 * x * y) = exp (x * y) ^ 2 := by
  rw [← exp_nat_mul]; congr 1; ring
private lemma energy0_pos' (p : ℝ) : 0 < energy0 p := sqrt_pos.mpr (by positivity)
private lemma abs_vel0_lt_one' (p : ℝ) : |vel0 p| < 1 := by
  rw [vel0_div, abs_div, abs_of_pos (energy0_pos' p), div_lt_one (energy0_pos' p)]
  exact sqrt_sq_eq_abs p ▸ sqrt_lt_sqrt (sq_nonneg p) (by linarith)
lemma vel0_pos {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 < vel0 p₀ := div_pos hp₀ (energy0_pos' p₀)
private lemma vel0_neg' {p₀ : ℝ} (hp₀ : p₀ < 0) : vel0 p₀ < 0 :=
  div_neg_of_neg_of_pos hp₀ (energy0_pos' p₀)
lemma energy0_abs (p₀ : ℝ) : energy0 |p₀| = energy0 p₀ := by rw [energy0_def', energy0_def', sq_abs]
lemma vel0_abs (p₀ : ℝ) : vel0 |p₀| = |vel0 p₀| := by
  rw [vel0_div, vel0_div, abs_div, abs_of_pos (energy0_pos' p₀), energy0_abs]
lemma thetaPos_one_eq_arccos_vel0 (p₀ : ℝ) : thetaPos 1 p₀ = arccos (vel0 p₀) := by
  change arccos (p₀ / sqrt (p₀ ^ 2 + 1 ^ 2)) = arccos (p₀ / sqrt (1 + p₀ ^ 2)); congr 2; ring_nf
lemma thetaPos_one_neg (p₀ : ℝ) : thetaPos 1 (-p₀) = π - thetaPos 1 p₀ := by
  rw [thetaPos_one_eq_arccos_vel0, thetaPos_one_eq_arccos_vel0, vel0_div, vel0_div,
    energy0_def', energy0_def', neg_sq, neg_div, arccos_neg]
lemma thetaPos_one_of_neg {p₀ : ℝ} (hp₀ : p₀ < 0) : thetaPos 1 p₀ = π - thetaPos 1 |p₀| := by
  rw [abs_of_neg hp₀, ← thetaPos_one_neg, neg_neg]
private lemma thetaPos_mem_Ioo_pi (p₀ : ℝ) : thetaPos 1 p₀ ∈ Ioo 0 π := by
  have h := abs_lt.mp (abs_vel0_lt_one' p₀)
  exact thetaPos_one_eq_arccos_vel0 p₀ ▸ ⟨arccos_pos.mpr h.2, arccos_lt_pi.mpr h.1⟩
private lemma cos_half_pos {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 π) : 0 < cos (Θ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hΘ.1, pi_pos], by linarith [hΘ.2]⟩
private lemma sin_half_pos {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 π) : 0 < sin (Θ / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hΘ.1]) (by linarith [hΘ.2, pi_pos])
lemma thetaPos_one_mem_Ioo {p₀ : ℝ} (hp₀ : 0 < p₀) : thetaPos 1 p₀ ∈ Ioo 0 (π / 2) :=
  ⟨(thetaPos_mem_Ioo_pi p₀).1, thetaPos_one_eq_arccos_vel0 p₀ ▸ arccos_lt_pi_div_two.mpr
    (vel0_pos hp₀)⟩
lemma thetaPos_one_abs_mem_Ioo {p₀ : ℝ} (hp₀ : p₀ ≠ 0) : thetaPos 1 |p₀| ∈ Ioo 0 (π / 2) :=
  thetaPos_one_mem_Ioo (abs_pos.mpr hp₀)
@[simp] lemma cos_thetaPos_one (p₀ : ℝ) : cos (thetaPos 1 p₀) = vel0 p₀ :=
  have h := abs_le.mp (abs_vel0_lt_one' p₀).le; thetaPos_one_eq_arccos_vel0 p₀ ▸ cos_arccos h.1 h.2
@[simp] lemma sin_thetaPos_one (p₀ : ℝ) : sin (thetaPos 1 p₀) = (energy0 p₀)⁻¹ := by
  have hE := energy0_pos' p₀; have hsq : 1 - (p₀ / energy0 p₀) ^ 2 = ((energy0 p₀)⁻¹) ^ 2 := by
    field_simp [hE.ne']; change sqrt (1 + p₀ ^ 2) ^ 2 - p₀ ^ 2 =
      1; rw [sq_sqrt (by positivity)]; ring
  rw [thetaPos_one_eq_arccos_vel0, sin_arccos, vel0_div, hsq, sqrt_sq (inv_nonneg.mpr hE.le)]
lemma cos_div_sin_thetaPos_one (p₀ : ℝ) : cos (thetaPos 1 p₀) / sin (thetaPos 1 p₀) = p₀ := by
  rw [cos_thetaPos_one, sin_thetaPos_one, vel0_div, div_inv_eq_mul,
    div_mul_cancel₀ _ (energy0_pos' p₀).ne']
lemma inv_sin_thetaPos_one (p₀ : ℝ) : (sin (thetaPos 1 p₀))⁻¹ = energy0 p₀ :=
  (sin_thetaPos_one p₀).symm ▸ inv_inv (energy0 p₀)
lemma cos_half_thetaPos_one_sq (p₀ : ℝ) :
    cos (thetaPos 1 p₀ / 2) ^ 2 = (energy0 p₀ + p₀) / (2 * energy0 p₀) := by
  have := (energy0_pos' p₀).ne'; rw [cos_sq, show 2 * (thetaPos 1 p₀ / 2) = thetaPos 1 p₀ by ring,
    cos_thetaPos_one, vel0_div]; field_simp
lemma sin_half_thetaPos_one_sq (p₀ : ℝ) :
    sin (thetaPos 1 p₀ / 2) ^ 2 = (energy0 p₀ - p₀) / (2 * energy0 p₀) := by
  have := (energy0_pos' p₀).ne'; rw [sin_sq, cos_half_thetaPos_one_sq]; field_simp; ring
lemma sin_half_mul_cos_half_thetaPos_one (p₀ : ℝ) :
    sin (thetaPos 1 p₀ / 2) * cos (thetaPos 1 p₀ / 2) = 1 / (2 * energy0 p₀) := by
  have h := sin_thetaPos_one p₀; rw [show thetaPos 1 p₀ = 2 * (thetaPos 1 p₀ / 2) by ring,
    sin_two_mul] at h; linarith [show (energy0 p₀)⁻¹ = 2 * (1 / (2 * energy0 p₀)) by ring]
lemma tan_half_thetaPos_one (p₀ : ℝ) : tan (thetaPos 1 p₀ / 2) = energy0 p₀ - p₀ := by
  have hE := energy0_pos' p₀; refine mul_right_cancel₀ (b :=
    1 / (2 * energy0 p₀)) (by positivity) ?_
  rw [tan_eq_sin_div_cos, ← sin_half_mul_cos_half_thetaPos_one p₀, show sin (thetaPos 1 p₀ / 2) /
    cos (thetaPos 1 p₀ / 2) * (sin (thetaPos 1 p₀ / 2) * cos (thetaPos 1 p₀ / 2)) =
      sin (thetaPos 1 p₀ / 2) ^ 2 by field_simp [(cos_half_pos (thetaPos_mem_Ioo_pi p₀)).ne'],
    sin_half_thetaPos_one_sq, sin_half_mul_cos_half_thetaPos_one]; ring
lemma thetaPos_one_sqrt_three : thetaPos 1 (sqrt 3) = π / 6 := by
  rw [thetaPos_one_eq_arccos_vel0, vel0_div]; change arccos (sqrt 3 / sqrt (1 + sqrt 3 ^ 2)) = _
  rw [sq_sqrt (by norm_num), show (1 + 3 : ℝ) =
    2 ^ 2 by norm_num, sqrt_sq (by norm_num), ← cos_pi_div_six]
  exact arccos_cos (by positivity) (by linarith [pi_pos])

/-! ### 2. Stationary Phase Spinor Structure, Density, and Rescaled ODE -/

private def eigenSpinor (Θ : ℝ) (zM zP : ℂ) : Fin 2 → ℂ
  | 0 => (cos (Θ / 2) : ℂ) * zM + (sin (Θ / 2) : ℂ) * zP
  | 1 => (sin (Θ / 2) : ℂ) * zM - (cos (Θ / 2) : ℂ) * zP

private lemma spaUComplex_eq_eigenSpinor (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaUComplex aMinus aPlus w p₀ σ t s =
      eigenSpinor (thetaPos 1 p₀) (eigenAmpMinus aMinus aPlus p₀ * phiMinusPacket w p₀ σ t s)
        (eigenAmpPlus aMinus aPlus p₀ * phiPlusPacket w p₀ σ t s) := by
  set E := (energy0 p₀ : ℂ); set p := (p₀ : ℂ)
  set φM := phiMinusPacket w p₀ σ t s; set φP := phiPlusPacket w p₀ σ t s
  have hE : E ≠ 0 := Complex.ofReal_ne_zero.mpr (energy0_pos' p₀).ne'
  have hc2 : 2 * E * (cos (thetaPos 1 p₀ / 2) : ℂ) ^ 2 = E + p := by
    rw [show (cos (thetaPos 1 p₀ / 2) : ℂ) ^ 2 = (E + p) / (2 * E) by
      dsimp only [E, p]; exact_mod_cast cos_half_thetaPos_one_sq p₀]; field_simp [hE]
  have hs2 : 2 * E * (sin (thetaPos 1 p₀ / 2) : ℂ) ^ 2 = E - p := by
    rw [show (sin (thetaPos 1 p₀ / 2) : ℂ) ^ 2 = (E - p) / (2 * E) by
      dsimp only [E, p]; exact_mod_cast sin_half_thetaPos_one_sq p₀]; field_simp [hE]
  have hsc : 2 * E * ((sin (thetaPos 1 p₀ / 2) : ℂ) * (cos (thetaPos 1 p₀ / 2) : ℂ)) = 1 := by
    rw [show (sin (thetaPos 1 p₀ / 2) : ℂ) * (cos (thetaPos 1 p₀ / 2) : ℂ) = 1 / (2 * E) by
      dsimp only [E]; exact_mod_cast sin_half_mul_cos_half_thetaPos_one p₀]; field_simp [hE]
  ext i; fin_cases i
  · simp only [Fin.zero_eta]; rw [spaUComplex_zero]
    change aPlus * ((1 / (2 * E)) * (φM - φP)) + aMinus * ((1 / (2 * E)) *
      (φP * ((energy0 p₀ - p₀ : ℝ) : ℂ) + φM * ((energy0 p₀ + p₀ : ℝ) : ℂ))) = _
    rw [eigenSpinor, eigenAmpMinus_def', eigenAmpPlus_def', Complex.ofReal_add, Complex.ofReal_sub]
    field_simp [hE]; linear_combination -aMinus * φM * hc2 - aMinus * φP * hs2 - aPlus * (φM -
      φP) * hsc
  · simp only [Fin.mk_one]; rw [spaUComplex_one]
    change aPlus * ((1 / (2 * E)) * (φM * ((energy0 p₀ - p₀ : ℝ) : ℂ) + φP * ((energy0 p₀ + p₀ :
      ℝ) : ℂ))) + aMinus * ((1 / (2 * E)) * (-φP + φM)) = _
    rw [eigenSpinor, eigenAmpMinus_def', eigenAmpPlus_def', Complex.ofReal_add, Complex.ofReal_sub]
    field_simp [hE]; linear_combination -aPlus * φM * hs2 - aPlus * φP * hc2 - aMinus * (φM -
      φP) * hsc

/-- Energy-eigenbasis decomposition of `spaUComplex` into `phiMinusPacket`
and `phiPlusPacket`. -/
theorem spaUComplex_eq_eigen (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    spaUComplex aMinus aPlus w p₀ σ t s =
      (eigenAmpMinus aMinus aPlus p₀ * phiMinusPacket w p₀ σ t s) •
          ![(cos (thetaPos 1 p₀ / 2) : ℂ), (sin (thetaPos 1 p₀ / 2) : ℂ)] +
        (eigenAmpPlus aMinus aPlus p₀ * phiPlusPacket w p₀ σ t s) •
          ![(sin (thetaPos 1 p₀ / 2) : ℂ), -(cos (thetaPos 1 p₀ / 2) : ℂ)] := by
  rw [spaUComplex_eq_eigenSpinor]
  ext i; fin_cases i <;> simp [eigenSpinor, sub_eq_add_neg] <;> ring

lemma spaUPos_eq_spaUComplex (w p₀ σ t s : ℝ) : spaUPos w p₀ σ t s =
    spaUComplex 1 0 w p₀ σ t s := by
  ext i; fin_cases i <;> [simp only [Fin.zero_eta]; simp only [Fin.mk_one]]
  · change (sin (0 / 2) : ℂ) * _ + (cos (0 / 2) : ℂ) * _ = _; rw [spaUComplex_zero]; simp
  · change (sin (0 / 2) : ℂ) * _ + (cos (0 / 2) : ℂ) * _ = _; rw [spaUComplex_one]; simp
lemma spaVelocity_eq_spaVelocityComplex (w p₀ σ t s : ℝ) :
    spaVelocity w p₀ σ t s = spaVelocityComplex 1 0 w p₀ σ t s := by
  change bohmVelocity (spaUPos w p₀ σ t s) = bohmVelocity (spaUComplex 1 0 w p₀ σ t s)
  rw [spaUPos_eq_spaUComplex]

/-- Top and bottom spinor components of `spaUPos`. -/
theorem spaUPos_zero (w p₀ σ t s : ℝ) : spaUPos w p₀ σ t s 0 =
    (cos (thetaPos 1 p₀ / 2) ^ 2 : ℂ) * phiMinusPacket w p₀ σ t s +
      (sin (thetaPos 1 p₀ / 2) ^ 2 : ℂ) * phiPlusPacket w p₀ σ t s := by
  rw [spaUPos_eq_spaUComplex, spaUComplex_eq_eigenSpinor, eigenSpinor, eigenAmpMinus_def',
    eigenAmpPlus_def']; push_cast; ring
theorem spaUPos_one (w p₀ σ t s : ℝ) : spaUPos w p₀ σ t s 1 =
    (sin (thetaPos 1 p₀ / 2) * cos (thetaPos 1 p₀ / 2) : ℂ) *
      (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s) := by
  rw [spaUPos_eq_spaUComplex, spaUComplex_eq_eigenSpinor, eigenSpinor, eigenAmpMinus_def',
    eigenAmpPlus_def']; push_cast; ring

/-- Norm-squared preservation for `(eigenAmpMinus, eigenAmpPlus)` and
`(rightPacketAmp, leftPacketAmp)`. -/
theorem norm_sq_eigenAmp_add (aMinus aPlus : ℂ) (p₀ : ℝ) :
    ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 + ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 =
      ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    (Complex.normSq_eq_norm_sq z).symm ▸ by rw [Complex.normSq_apply]; ring
  simp only [eigenAmpMinus_def', eigenAmpPlus_def', hnorm, add_re, add_im, sub_re, sub_im,
    Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (aMinus.re ^ 2 + aMinus.im ^ 2 + aPlus.re ^ 2 + aPlus.im ^ 2) *
    cos_sq_add_sin_sq (thetaPos 1 p₀ / 2)
theorem norm_sq_packetAmp_add (aMinus aPlus : ℂ) (p₀ : ℝ) :
    ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 + ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 =
      ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 := by
  by_cases hp₀ : 0 < p₀
  · simp [rightPacketAmp_def', leftPacketAmp_def', hp₀, norm_sq_eigenAmp_add]
  · simp [rightPacketAmp_def', leftPacketAmp_def', hp₀, add_comm, norm_sq_eigenAmp_add]

private lemma dirac_bohm_eigenSpinor (Θ : ℝ) (zM zP : ℂ) :
    diracDensity (eigenSpinor Θ zM zP) = ‖zM‖ ^ 2 + ‖zP‖ ^ 2 ∧
      bohmVelocity (eigenSpinor Θ zM zP) =
        (cos Θ * (‖zM‖ ^ 2 - ‖zP‖ ^ 2) + sin Θ * (2 * (starRingEnd ℂ zM * zP).re)) /
          (‖zM‖ ^ 2 + ‖zP‖ ^ 2) := by
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    (Complex.normSq_eq_norm_sq z).symm ▸ by rw [Complex.normSq_apply]; ring
  have hcos : cos Θ = cos (Θ / 2) ^ 2 - sin (Θ / 2) ^ 2 := by
    simpa [two_mul] using cos_two_mul' (Θ / 2)
  have hsin : sin Θ = 2 * sin (Θ / 2) * cos (Θ / 2) := by simpa [two_mul] using sin_two_mul (Θ / 2)
  have halg : ‖eigenSpinor Θ zM zP 0‖ ^ 2 + ‖eigenSpinor Θ zM zP 1‖ ^ 2 = ‖zM‖ ^ 2 + ‖zP‖ ^ 2 ∧
      ‖eigenSpinor Θ zM zP 0‖ ^ 2 - ‖eigenSpinor Θ zM zP 1‖ ^ 2 =
        cos Θ * (‖zM‖ ^ 2 - ‖zP‖ ^ 2) + sin Θ * (2 * (starRingEnd ℂ zM * zP).re) := by
    simp only [eigenSpinor, hnorm, Complex.mul_re, Complex.mul_im, conj_re, conj_im, neg_mul,
      sub_neg_eq_add, hcos, hsin, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul]
    exact ⟨by linear_combination (zM.re ^ 2 + zM.im ^ 2 + zP.re ^ 2 + zP.im ^ 2) *
      cos_sq_add_sin_sq (Θ / 2), by ring⟩
  exact ⟨diracDensity_def _ ▸ halg.1, by rw [bohmVelocity_def, halg.1, halg.2]⟩
private lemma norm_exp_sq (r w θ : ℝ) : ‖(r : ℂ) * Complex.exp (I * w * θ)‖ ^ 2 = r ^ 2 := by
  rw [norm_mul, mul_pow, show I * (w : ℂ) * (θ : ℂ) = ((w * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real, norm_eq_abs, sq_abs]
private lemma star_phiM_mul_phiP (w p₀ σ t s : ℝ) :
    starRingEnd ℂ (phiMinusPacket w p₀ σ t s) * phiPlusPacket w p₀ σ t s =
      ((gaussianAmp σ (s - vel0 p₀ * t) * gaussianAmp σ (s + vel0 p₀ * t) : ℝ) : ℂ) *
        Complex.exp (((2 * w * energy0 p₀ * t : ℝ) : ℂ) * I) := by
  change starRingEnd ℂ ((_ : ℂ) * Complex.exp _) * ((_ : ℂ) * Complex.exp _) = _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    ← Complex.exp_add]; congr 2; push_cast; ring
private lemma re_star_amp_phi (cM cP : ℂ) (w p₀ σ t s : ℝ) :
    (starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) * (cP * phiPlusPacket w p₀ σ t s)).re =
      ‖cM‖ * ‖cP‖ * gaussianAmp σ (s - vel0 p₀ * t) * gaussianAmp σ (s + vel0 p₀ * t) *
        cos (2 * w * energy0 p₀ * t + Complex.arg (starRingEnd ℂ cM * cP)) := by
  set ζ := starRingEnd ℂ cM * cP
  conv_lhs => rw [show starRingEnd ℂ (cM * phiMinusPacket w p₀ σ t s) * (cP * phiPlusPacket w p₀
      σ t s) = ζ * (starRingEnd ℂ (phiMinusPacket w p₀ σ t s) * phiPlusPacket w p₀ σ t s) by
      rw [map_mul]; ring, star_phiM_mul_phiP, ← Complex.norm_mul_exp_arg_mul_I ζ, mul_mul_mul_comm,
    ← Complex.ofReal_mul, ← Complex.exp_add, show (Complex.arg ζ : ℂ) * I + ((2 * w * energy0 p₀ *
      t : ℝ) : ℂ) * I = ((2 * w * energy0 p₀ * t + Complex.arg ζ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, norm_mul, Complex.norm_conj]
  ring

/-- Exact interference cancellation in `diracDensity (spaUComplex aMinus aPlus w p₀ σ t s)`. -/
theorem diracDensity_spaUComplex (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) =
      ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s - vel0 p₀ * t) ^ 2 +
        ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s + vel0 p₀ * t) ^ 2 := by
  rw [spaUComplex_eq_eigenSpinor, (dirac_bohm_eigenSpinor _ _ _).1, norm_mul, norm_mul,
    mul_pow, mul_pow]; congr 2 <;> exact norm_exp_sq ..

/-- Right/left packet form of `diracDensity (spaUComplex aMinus aPlus w p₀ σ t s)` for all
`p₀ : ℝ`. -/
theorem diracDensity_spaUComplex_eq_right_left (aMinus aPlus : ℂ) (w p₀ σ t s : ℝ) :
    diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) =
      ‖rightPacketAmp aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s - |vel0 p₀| * t) ^ 2 +
        ‖leftPacketAmp aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s + |vel0 p₀| * t) ^ 2 := by
  rw [diracDensity_spaUComplex]; by_cases hp₀ : 0 < p₀
  · simp [rightPacketAmp_def', leftPacketAmp_def', hp₀, abs_of_pos (vel0_pos hp₀)]
  · have hv : vel0 p₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp₀) (energy0_pos' p₀).le
    simp only [rightPacketAmp_def', leftPacketAmp_def', hp₀, ↓reduceIte, abs_of_nonpos hv, neg_mul,
      sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- Exact interference cancellation and energy-ratio form of `diracDensity (spaUPos)`. -/
theorem diracDensity_spaUPos (w p₀ σ t s : ℝ) : diracDensity (spaUPos w p₀ σ t s) =
    cos (thetaPos 1 p₀ / 2) ^ 2 * gaussianAmp σ (s - vel0 p₀ * t) ^ 2 +
      sin (thetaPos 1 p₀ / 2) ^ 2 * gaussianAmp σ (s + vel0 p₀ * t) ^ 2 := by
  rw [spaUPos_eq_spaUComplex, diracDensity_spaUComplex, eigenAmpMinus_def', eigenAmpPlus_def',
    mul_one, mul_zero, add_zero, mul_one, mul_zero, sub_zero, Complex.norm_real, Complex.norm_real,
    norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
theorem diracDensity_spaUPos_eq_energy (w p₀ σ t s : ℝ) : diracDensity (spaUPos w p₀ σ t s) =
    (energy0 p₀ + p₀) / (2 * energy0 p₀) * gaussianAmp σ (s - vel0 p₀ * t) ^ 2 +
      (energy0 p₀ - p₀) / (2 * energy0 p₀) * gaussianAmp σ (s + vel0 p₀ * t) ^ 2 := by
  rw [diracDensity_spaUPos, cos_half_thetaPos_one_sq, sin_half_thetaPos_one_sq]
lemma gaussianAmp_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gaussianAmp σ x :=
  gaussianAmp_def σ x ▸ mul_pos (rpow_pos_of_pos (by positivity) _) (exp_pos _)

/-- Positivity of `diracDensity (spaUComplex aMinus aPlus w p₀ σ t s)`. -/
lemma diracDensity_spaUComplex_pos {aMinus aPlus : ℂ} (ha : aMinus ≠ 0 ∨ aPlus ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) (w p₀ t s : ℝ) : 0 < diracDensity (spaUComplex aMinus aPlus w p₀ σ t s)
      := by
  rw [diracDensity_spaUComplex]
  have hsum : 0 < ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 + ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 := by
    rw [norm_sq_eigenAmp_add]; rcases ha with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  by_cases hM : eigenAmpMinus aMinus aPlus p₀ = 0
  · rw [hM, norm_zero, zero_pow two_ne_zero] at hsum ⊢; rw [zero_add] at hsum
    rw [zero_mul, zero_add]; exact mul_pos hsum (sq_pos_of_pos (gaussianAmp_pos hσ _))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hM))
      (sq_pos_of_pos (gaussianAmp_pos hσ _))) (by positivity)
lemma diracDensity_spaUComplex_pos_of_unit {aMinus aPlus : ℂ} (ha : ‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 = 1)
    {σ : ℝ} (hσ : 0 < σ) (w p₀ t s : ℝ) : 0 < diracDensity (spaUComplex aMinus aPlus w p₀ σ t s) :=
  diracDensity_spaUComplex_pos (by by_contra h; push Not at h; simp [h.1, h.2] at ha) hσ w p₀ t s
lemma diracDensity_spaUPos_pos {σ : ℝ} (hσ : 0 < σ) (w p₀ t s : ℝ) :
    0 < diracDensity (spaUPos w p₀ σ t s) := by
  simpa only [spaUPos_eq_spaUComplex] using diracDensity_spaUComplex_pos (Or.inl one_ne_zero) hσ ..

/-- Stationary phase Bohmian velocity formula. -/
theorem spaVelocity_eq_velU (w p₀ σ t s : ℝ) :
    let Θ₀ := thetaPos 1 p₀; let zM := phiMinusPacket w p₀ σ t s
    let zP := phiPlusPacket w p₀ σ t s
    spaVelocity w p₀ σ t s = cos Θ₀ * (cos (Θ₀ / 2) ^ 2 * ‖zM‖ ^ 2 - sin (Θ₀ / 2) ^ 2 * ‖zP‖ ^ 2) /
        (cos (Θ₀ / 2) ^ 2 * ‖zM‖ ^ 2 + sin (Θ₀ / 2) ^ 2 * ‖zP‖ ^ 2) +
      sin Θ₀ * (2 * (starRingEnd ℂ zM * zP).re * sin (Θ₀ / 2) * cos (Θ₀ / 2)) /
        (cos (Θ₀ / 2) ^ 2 * ‖zM‖ ^ 2 + sin (Θ₀ / 2) ^ 2 * ‖zP‖ ^ 2) := by
  intro Θ₀ zM zP
  rw [spaVelocity_eq_spaVelocityComplex, spaVelocityComplex_def', spaUComplex_eq_eigenSpinor,
    (dirac_bohm_eigenSpinor _ _ _).2, eigenAmpMinus_def', eigenAmpPlus_def', mul_one, mul_zero,
    add_zero, mul_one, mul_zero, sub_zero]
  have hmul_c : starRingEnd ℂ ((cos (thetaPos 1 p₀ / 2) : ℂ) * zM) * ((sin (thetaPos 1 p₀ / 2) : ℂ)
      * zP) = ((sin (thetaPos 1 p₀ / 2) * cos (thetaPos 1 p₀ / 2) : ℝ) : ℂ) *
      (starRingEnd ℂ zM * zP) := by rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
  rw [hmul_c, Complex.re_ofReal_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Complex.norm_real, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]; ring

private lemma gaussianAmp_sub_eq_add_mul_exp {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) (t s : ℝ) :
    gaussianAmp σ (s - v * t) =
      gaussianAmp σ (s + v * t) * exp ((sqrt v / σ * t) * (sqrt v / σ * s)) := by
  have hxy : (sqrt v / σ * t) * (sqrt v / σ * s) = v / σ ^ 2 * t * s := by
    rw [show (sqrt v / σ * t) * (sqrt v / σ * s) =
      sqrt v ^ 2 / σ ^ 2 * t * s by ring, sq_sqrt hv.le]
  rw [hxy, gaussianAmp_def, gaussianAmp_def, mul_assoc ((2 * π * σ ^ 2) ^ _), ← exp_add]
  congr 2; have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp; ring

/-- Rescaled ODE coordinate representation of `spaVelocityComplex` via `rescaledFieldGen` for
all `p₀ ≠ 0` and non-degenerate eigenmodes. -/
theorem spaVelocityComplex_eq_rescaledFieldGen {aMinus aPlus : ℂ} {w p₀ σ : ℝ}
    (hp₀ : p₀ ≠ 0) (hσ : 0 < σ)
    (hm : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hp : eigenAmpPlus aMinus aPlus p₀ ≠ 0) (t s : ℝ) :
    let r := ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖
    let φ := Complex.arg (starRingEnd ℂ (eigenAmpMinus aMinus aPlus p₀) *
      eigenAmpPlus aMinus aPlus p₀)
    spaVelocityComplex aMinus aPlus w p₀ σ t s =
      rescaledFieldGen (thetaPos 1 |p₀|) r (2 * σ * energy0 p₀ / sqrt |vel0 p₀|) w φ
        (sqrt |vel0 p₀| / σ * t) (sqrt |vel0 p₀| / σ * s) := by
  intro r φ; set v := |vel0 p₀|; set a := 2 * σ * energy0 p₀ / sqrt v
  have hv : 0 < v := abs_pos.mpr (div_ne_zero hp₀ (energy0_pos' p₀).ne')
  have hcM : ‖eigenAmpMinus aMinus aPlus p₀‖ ≠ 0 := (norm_pos_iff.mpr hm).ne'
  have hcP : ‖eigenAmpPlus aMinus aPlus p₀‖ ≠ 0 := (norm_pos_iff.mpr hp).ne'
  have hfL_pos : 0 < gaussianAmp σ (s + v * t) := gaussianAmp_pos hσ _
  have hg := gaussianAmp_sub_eq_add_mul_exp hσ hv t s
  have hawx : a * w * (sqrt v / σ * t) = 2 * w * energy0 p₀ * t := by
    dsimp [a]; field_simp [hσ.ne', (sqrt_pos.mpr hv).ne']
  have hden : exp (2 * (sqrt v / σ * t) * (sqrt v / σ * s)) + r ^ 2 ≠ 0 := by positivity
  rw [spaVelocityComplex_def', spaUComplex_eq_eigenSpinor, (dirac_bohm_eigenSpinor _ _ _).2,
    norm_mul, norm_mul, mul_pow, mul_pow,
    show ‖phiMinusPacket w p₀ σ t s‖ ^ 2 = gaussianAmp σ (s - vel0 p₀ * t) ^ 2 from norm_exp_sq ..,
    show ‖phiPlusPacket w p₀ σ t s‖ ^ 2 = gaussianAmp σ (s + vel0 p₀ * t) ^ 2 from norm_exp_sq ..,
    re_star_amp_phi _ _ w p₀ σ t s, rescaledFieldGen_def', hawx, exp_two_xy]
  set E := exp ((sqrt v / σ * t) * (sqrt v / σ * s)); rw [exp_two_xy] at hden
  rcases lt_or_gt_of_ne hp₀ with hp₀_neg | hp₀_pos
  · have hr : r = ‖eigenAmpMinus aMinus aPlus p₀‖ / ‖eigenAmpPlus aMinus aPlus p₀‖ := by
      simp [r, rightPacketAmp_def', leftPacketAmp_def', not_lt.mpr hp₀_neg.le]
    have hdL : ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s + v * t) ^ 2 +
        ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 * (gaussianAmp σ (s + v * t) * E) ^ 2 ≠ 0 := by
      positivity
    rw [show vel0 p₀ = -v by simp [v, abs_of_neg (vel0_neg' hp₀_neg)], neg_mul, sub_neg_eq_add,
      ← sub_eq_add_neg, hg, thetaPos_one_of_neg hp₀_neg, cos_pi_sub, sin_pi_sub, hr]
    dsimp only [φ]; field_simp [hcP, hfL_pos.ne', hden, hdL]; ring
  · have hr : r = ‖eigenAmpPlus aMinus aPlus p₀‖ / ‖eigenAmpMinus aMinus aPlus p₀‖ := by
      simp [r, rightPacketAmp_def', leftPacketAmp_def', hp₀_pos]
    have hdR : ‖eigenAmpMinus aMinus aPlus p₀‖ ^ 2 * (gaussianAmp σ (s + v * t) * E) ^ 2 +
        ‖eigenAmpPlus aMinus aPlus p₀‖ ^ 2 * gaussianAmp σ (s + v * t) ^ 2 ≠ 0 := by positivity
    rw [show vel0 p₀ = v by simp [v, abs_of_pos (vel0_pos hp₀_pos)], hg, abs_of_pos hp₀_pos, hr]
    dsimp only [φ]; field_simp [hcM, hfL_pos.ne', hden, hdR]

/-- Rescaled coordinate representation `spaVelocity = rescaledFieldF`. -/
theorem spaVelocity_eq_rescaledFieldF {p₀ σ : ℝ} (hp₀ : 0 < p₀) (hσ : 0 < σ) (w t s : ℝ) :
    let Θ₀ := thetaPos 1 p₀
    spaVelocity w p₀ σ t s = rescaledFieldF Θ₀ (2 * σ * energy0 p₀ / sqrt (vel0 p₀)) w
      (sqrt (vel0 p₀) / σ * t) (sqrt (vel0 p₀) / σ * s) := by
  intro Θ₀; have hc := cos_half_pos (thetaPos_mem_Ioo_pi p₀)
  have hs := sin_half_pos (thetaPos_mem_Ioo_pi p₀)
  have hm : eigenAmpMinus 1 0 p₀ ≠ 0 := by
    rw [eigenAmpMinus_def', mul_one, mul_zero, add_zero, Complex.ofReal_ne_zero]; exact hc.ne'
  have hp : eigenAmpPlus 1 0 p₀ ≠ 0 := by
    rw [eigenAmpPlus_def', mul_one, mul_zero, sub_zero, Complex.ofReal_ne_zero]; exact hs.ne'
  have hr : ‖leftPacketAmp (1 : ℂ) 0 p₀‖ / ‖rightPacketAmp (1 : ℂ) 0 p₀‖ = tan (Θ₀ / 2) := by
    simp only [leftPacketAmp_def', rightPacketAmp_def', hp₀, ↓reduceIte, eigenAmpMinus_def',
      eigenAmpPlus_def', mul_one, mul_zero, add_zero, sub_zero, Complex.norm_real, norm_eq_abs]
    rw [abs_of_pos hs, abs_of_pos hc, tan_eq_sin_div_cos]
  have hφ : Complex.arg (starRingEnd ℂ (eigenAmpMinus 1 0 p₀) * eigenAmpPlus 1 0 p₀) = 0 := by
    rw [eigenAmpMinus_def', eigenAmpPlus_def']; simp only [mul_one, mul_zero, add_zero, sub_zero]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.arg_ofReal_of_nonneg (mul_pos hc hs).le]
  simpa only [← spaVelocity_eq_spaVelocityComplex, abs_of_pos hp₀, abs_of_pos (vel0_pos hp₀), hr,
    hφ, ← rescaledFieldF_def', Θ₀] using
    spaVelocityComplex_eq_rescaledFieldGen (aMinus := 1) (aPlus := 0) (w := w) hp₀.ne' hσ hm hp t s

/-- Chain-rule rescaling transforming `s'(t) = spaVelocity` into `y'(x) = rescaledFieldF`. -/
theorem hasDerivAt_rescaled_of_spaVelocity {w p₀ σ x : ℝ} {s : ℝ → ℝ} (hp₀ : 0 < p₀) (hσ : 0 < σ)
    (hs : HasDerivAt s (spaVelocity w p₀ σ (σ / sqrt (vel0 p₀) * x) (s (σ / sqrt (vel0 p₀) * x)))
      (σ / sqrt (vel0 p₀) * x)) :
    let y : ℝ → ℝ := fun x' ↦ sqrt (vel0 p₀) / σ * s (σ / sqrt (vel0 p₀) * x')
    HasDerivAt y (rescaledFieldF (thetaPos 1 p₀) (2 * σ * energy0 p₀ / sqrt (vel0 p₀))
      w x (y x)) x := by
  have hvel := spaVelocity_eq_rescaledFieldF hp₀ hσ w (σ / sqrt (vel0 p₀) * x)
    (s (σ / sqrt (vel0 p₀) * x))
  rw [show sqrt (vel0 p₀) / σ * (σ / sqrt (vel0 p₀) * x) = x by
    field_simp [hσ.ne', (sqrt_pos.mpr (vel0_pos hp₀)).ne']] at hvel
  exact ((hs.comp x ((hasDerivAt_id x).const_mul (σ / sqrt (vel0 p₀)))).const_mul
    (sqrt (vel0 p₀) / σ)).congr_deriv (by rw [mul_one, ← hvel]; field_simp [hσ.ne',
      (sqrt_pos.mpr (vel0_pos hp₀)).ne'])

/-! ### 3. Asymptotics, Zero Curve $y_0(x)$, and Hyperbola Constants -/

/-- Uniform `w`-independent exponential decay constant `2 (1 + η) / η^2` (`η = tan(Θ₀ / 2)`). -/
@[expose] def rescaledAsympConst (Θ₀ : ℝ) : ℝ := 2 * (1 + tan (Θ₀ / 2)) / tan (Θ₀ / 2) ^ 2
lemma rescaledAsympConst_def (Θ₀ : ℝ) :
    rescaledAsympConst Θ₀ = 2 * (1 + tan (Θ₀ / 2)) / tan (Θ₀ / 2) ^ 2 := rfl
private lemma rescaledFieldGen_rat (Θ₀ r a w φ x y : ℝ) : let X := exp (x * y)
    rescaledFieldGen Θ₀ r a w φ x y = (cos Θ₀ * (X ^ 2 - r ^ 2) +
      2 * r * X * (sin Θ₀ * cos (a * w * x + φ))) / (X ^ 2 + r ^ 2) := by
  intro X; rw [rescaledFieldGen_def', exp_two_xy, div_mul_eq_mul_div, ← add_div]; congr 1; ring
private lemma abs_sin_cos_le (α β : ℝ) : |sin α * cos β| ≤ 1 := (abs_mul (sin α) (cos β)).trans_le
  <| (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one α)).trans (abs_cos_le_one β)
private lemma abs_lin_le {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * u + b * v| ≤ a + b := (abs_add_le _ _).trans <| add_le_add
  (by rw [abs_mul, abs_of_nonneg ha]; nlinarith [abs_nonneg u])
  (by rw [abs_mul, abs_of_nonneg hb]; nlinarith [abs_nonneg v])
private lemma tan_half_Ioo {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) : tan (Θ₀ / 2) ∈ Ioo 0 1 :=
  ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith [hΘ₀.1]) (by linarith [hΘ₀.2, pi_pos]),
    tan_pi_div_four ▸ strictMonoOn_tan ⟨by linarith [hΘ₀.1, pi_pos], by linarith [hΘ₀.2, pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [hΘ₀.2])⟩
lemma rescaledAsympConst_pos {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) : 0 < rescaledAsympConst Θ₀ := by
  have := (tan_half_Ioo hΘ₀).1; rw [rescaledAsympConst_def]; positivity
private lemma abs_asymp_tail {Θ₀ a w x y sgn t : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hsgn : sgn = 1 ∨ sgn = -1) (hX : sgn * exp (x * y) ≥ sgn * 1)
    (ht : (sgn = 1 → t = (exp (x * y))⁻¹) ∧ (sgn = -1 → t = exp (x * y))) :
    |rescaledFieldF Θ₀ a w x y - sgn * cos Θ₀| ≤ rescaledAsympConst Θ₀ * t := by
  set η := tan (Θ₀ / 2); set X := exp (x * y); set c := sin Θ₀ * cos (a * w * x)
  have hη := tan_half_Ioo hΘ₀; have hη0 := hη.1; have hXp : 0 < X := exp_pos _
  have hden : 0 < X ^ 2 + η ^ 2 := by positivity
  rw [rescaledFieldF_def', rescaledFieldGen_rat, add_zero, rescaledAsympConst_def]
  rcases hsgn with rfl | rfl
  · rw [ht.1 rfl, one_mul]; simp only [one_mul] at hX
    rw [show (cos Θ₀ * (X ^ 2 - η ^ 2) + 2 * η * X * c) / (X ^ 2 + η ^ 2) - cos Θ₀ =
      (2 * η ^ 2 * (-cos Θ₀) + 2 * η * X * c) / (X ^ 2 + η ^ 2) by
        dsimp [η, X, c]; field_simp [hden.ne']; ring, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine (abs_lin_le (by positivity) (by positivity) (by simpa using abs_cos_le_one Θ₀)
      (abs_sin_cos_le Θ₀ _)).trans (le_of_mul_le_mul_right ?_ (by positivity : 0 < X * η ^ 2))
    rw [show 2 * (1 + η) / η ^ 2 * X⁻¹ * (X ^ 2 + η ^ 2) * (X * η ^ 2) = 2 * (1 + η) *
      (X ^ 2 + η ^ 2) by dsimp [η, X] at hη0 hXp ⊢; field_simp [hη0.ne', hXp.ne']]
    have hη2 : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hη2) (sq_nonneg X), mul_nonneg (by positivity : 0 ≤ η ^ 2)
      (mul_nonneg hXp.le (sub_nonneg.mpr (hη2.trans hX))), mul_nonneg (by linarith) (sq_nonneg η)]
  · rw [ht.2 rfl, neg_mul, one_mul, sub_neg_eq_add]; simp only [neg_mul, one_mul] at hX
    rw [show (cos Θ₀ * (X ^ 2 - η ^ 2) + 2 * η * X * c) / (X ^ 2 + η ^ 2) + cos Θ₀ =
      (2 * X ^ 2 * cos Θ₀ + 2 * η * X * c) / (X ^ 2 + η ^ 2) by
        dsimp [η, X, c]; field_simp [hden.ne']; ring, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine (abs_lin_le (by positivity) (by positivity) (abs_cos_le_one Θ₀)
      (abs_sin_cos_le Θ₀ _)).trans (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hη0))
    rw [show 2 * (1 + η) / η ^ 2 * X * (X ^ 2 + η ^ 2) * η ^ 2 = 2 * (1 + η) * X *
      (X ^ 2 + η ^ 2) by dsimp [η] at hη0 ⊢; field_simp [hη0.ne']]
    nlinarith [mul_nonneg (sub_nonneg.mpr (by linarith : X ≤ 1)) (mul_nonneg hXp.le (sq_nonneg η)),
      mul_nonneg (add_nonneg zero_le_one hη0.le) (mul_nonneg hXp.le (sq_nonneg X))]

/-- Uniform `w`-independent exponential rates and spatial limits for `rescaledFieldF`. -/
theorem abs_rescaledFieldF_sub_cos_le {Θ₀ x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x)
    (hy : 0 ≤ y) (a w : ℝ) : |rescaledFieldF Θ₀ a w x y - cos Θ₀| ≤
      rescaledAsympConst Θ₀ * exp (-x * y) := by
  simpa [exp_neg, neg_mul] using abs_asymp_tail (sgn := 1) hΘ₀ (Or.inl rfl)
    (by simpa using one_le_exp (mul_nonneg hx.le hy)) ⟨fun _ ↦ rfl, fun h ↦ by norm_num at h⟩
theorem abs_rescaledFieldF_add_cos_le {Θ₀ x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x)
    (hy : y ≤ 0) (a w : ℝ) : |rescaledFieldF Θ₀ a w x y - (-cos Θ₀)| ≤
      rescaledAsympConst Θ₀ * exp (x * y) := by
  simpa using abs_asymp_tail (sgn := -1) hΘ₀ (Or.inr rfl)
    (by simpa using exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx.le hy))
    ⟨fun h ↦ by norm_num at h, fun _ ↦ rfl⟩
private lemma tendsto_exp_tail {Θ₀ a w x c l : ℝ} {L : Filter ℝ}
    (hL : Tendsto (fun y ↦ exp (c * y)) L (𝓝 0)) (hb : ∀ᶠ y in L, |rescaledFieldF Θ₀ a w x y - l| ≤
      rescaledAsympConst Θ₀ * exp (c * y)) : Tendsto (fun y ↦ rescaledFieldF Θ₀ a w x y) L (𝓝 l) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) (hb.mono fun _ h ↦ (norm_eq_abs _).trans_le h) (by simpa using hL.const_mul _)
theorem tendsto_rescaledFieldF_atTop {Θ₀ x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x) (a w : ℝ) :
    Tendsto (fun y ↦ rescaledFieldF Θ₀ a w x y) atTop (𝓝 (cos Θ₀)) :=
  tendsto_exp_tail (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hx)))
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hy ↦
      by simpa [neg_mul] using abs_rescaledFieldF_sub_cos_le hΘ₀ hx hy a w)
theorem tendsto_rescaledFieldF_atBot {Θ₀ x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x) (a w : ℝ) :
    Tendsto (fun y ↦ rescaledFieldF Θ₀ a w x y) atBot (𝓝 (-cos Θ₀)) :=
  tendsto_exp_tail (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hx))
    ((eventually_le_atBot (0 : ℝ)).mono fun _ hy ↦ abs_rescaledFieldF_add_cos_le hΘ₀ hx hy a w)
theorem rescaledFieldF_eq_quadratic {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (a w x y : ℝ) :
    let η := tan (Θ₀ / 2); let X := exp (x * y); rescaledFieldF Θ₀ a w x y =
      cos Θ₀ / (X ^ 2 + η ^ 2) * (X ^ 2 + 2 * tan Θ₀ * cos (a * w * x) * η * X - η ^ 2) := by
  intro η X; have hcos := (cos_pos_of_mem_Ioo ⟨by linarith [hΘ₀.1, pi_pos], hΘ₀.2⟩).ne'
  have hden : X ^ 2 + η ^ 2 ≠ 0 := by dsimp [X]; positivity
  rw [rescaledFieldF_def', rescaledFieldGen_rat, add_zero, tan_eq_sin_div_cos Θ₀]
  dsimp only [η, X] at hden ⊢; field_simp [hcos, hden]; ring

private lemma gen_signs {Θ₀ r x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x)
    (a w φ y : ℝ) : let y₀ := zeroCurveY0Gen Θ₀ r a w φ x
    (y ≤ y₀ → rescaledFieldGen Θ₀ r a w φ x y ≤ 0) ∧
      (y < y₀ → rescaledFieldGen Θ₀ r a w φ x y < 0) ∧
      (y₀ ≤ y → 0 ≤ rescaledFieldGen Θ₀ r a w φ x y) := by
  intro y₀; set b := tan Θ₀ * cos (a * w * x + φ); set X := exp (x * y)
  set X₀ := r / (b + sqrt (1 + b ^ 2)); set X₁ := r * (sqrt (1 + b ^ 2) + b)
  have hbpos := (add_comm _ b) ▸ rad_add_pos b
  have hden : 0 < X ^ 2 + r ^ 2 := by dsimp [X]; positivity
  have hcpos := cos_pos_of_mem_Ioo ⟨by linarith [hΘ₀.1, pi_pos], hΘ₀.2⟩
  have hX₀ : X₀ = r * (sqrt (1 + b ^ 2) - b) := by
    dsimp [X₀]
    rw [div_eq_iff hbpos.ne', mul_assoc, mul_comm _ (b + _), add_comm b, rad_mul_conj, mul_one]
  have hexp : exp (x * y₀) = X₀ := by
    rw [show y₀ = zeroCurveY0Gen Θ₀ r a w φ x from rfl, zeroCurveY0Gen_def', ← mul_assoc,
      mul_one_div_cancel hx.ne', one_mul, show tan Θ₀ ^ 2 * cos (a * w * x + φ) ^ 2 = b ^ 2 by
        dsimp [b]; ring, exp_log (div_pos hr hbpos)]
  have hquad : (X + X₁) * (X - X₀) = X ^ 2 + 2 * b * r * X - r ^ 2 := by
    rw [hX₀]; dsimp [X₁]; linear_combination -r ^ 2 * rad_mul_conj b
  have hKp : 0 < cos Θ₀ / (X ^ 2 + r ^ 2) * (X + X₁) :=
    mul_pos (div_pos hcpos hden) (add_pos (exp_pos _) (mul_pos hr (by linarith [rad_add_pos b])))
  have hrew : rescaledFieldGen Θ₀ r a w φ x y = (cos Θ₀ / (X ^ 2 + r ^ 2) * (X + X₁)) *
      (X - exp (x * y₀)) := by
    rw [hexp, rescaledFieldGen_rat, mul_assoc (cos Θ₀ / _), hquad]
    dsimp only [X, b] at hden ⊢; rw [tan_eq_sin_div_cos Θ₀]; field_simp [hcpos.ne', hden.ne']; ring
  have hexp_le {u v} (h : u ≤ v) : exp (x * u) ≤ exp (x * v) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h hx.le)
  rw [hrew]; exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hKp.le (sub_nonpos.mpr (hexp_le h)),
    fun h ↦ mul_neg_of_pos_of_neg hKp (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hx))),
    fun h ↦ mul_nonneg hKp.le (sub_nonneg.mpr (hexp_le h))⟩

/-- Sign and zero-locus theorems for `rescaledFieldGen` and `rescaledFieldF`. -/
theorem rescaledFieldGen_nonpos_of_le_zeroCurveY0Gen {Θ₀ r a w φ x y : ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x) (hy : y ≤ zeroCurveY0Gen Θ₀ r a w φ x) :
    rescaledFieldGen Θ₀ r a w φ x y ≤ 0 := (gen_signs hΘ₀ hr hx a w φ y).1 hy
theorem rescaledFieldGen_neg_of_lt_zeroCurveY0Gen {Θ₀ r a w φ x y : ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x) (hy : y < zeroCurveY0Gen Θ₀ r a w φ x) :
    rescaledFieldGen Θ₀ r a w φ x y < 0 := (gen_signs hΘ₀ hr hx a w φ y).2.1 hy
theorem rescaledFieldGen_nonneg_of_zeroCurveY0Gen_le {Θ₀ r a w φ x y : ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x) (hy : zeroCurveY0Gen Θ₀ r a w φ x ≤ y) :
    0 ≤ rescaledFieldGen Θ₀ r a w φ x y := (gen_signs hΘ₀ hr hx a w φ y).2.2 hy
theorem rescaledFieldGen_zeroCurveY0Gen {Θ₀ r x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r)
    (hx : 0 < x) (a w φ : ℝ) : rescaledFieldGen Θ₀ r a w φ x (zeroCurveY0Gen Θ₀ r a w φ x) = 0 :=
  le_antisymm (rescaledFieldGen_nonpos_of_le_zeroCurveY0Gen hΘ₀ hr hx le_rfl)
    (rescaledFieldGen_nonneg_of_zeroCurveY0Gen_le hΘ₀ hr hx le_rfl)
theorem rescaledFieldF_nonpos_of_le_zeroCurveY0 {Θ₀ a w x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx : 0 < x) (hy : y ≤ zeroCurveY0 Θ₀ a w x) : rescaledFieldF Θ₀ a w x y ≤ 0 :=
  rescaledFieldGen_nonpos_of_le_zeroCurveY0Gen hΘ₀ (tan_half_Ioo hΘ₀).1 hx hy
theorem rescaledFieldF_neg_of_lt_zeroCurveY0 {Θ₀ a w x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx : 0 < x) (hy : y < zeroCurveY0 Θ₀ a w x) : rescaledFieldF Θ₀ a w x y < 0 :=
  rescaledFieldGen_neg_of_lt_zeroCurveY0Gen hΘ₀ (tan_half_Ioo hΘ₀).1 hx hy
theorem rescaledFieldF_nonneg_of_zeroCurveY0_le {Θ₀ a w x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx : 0 < x) (hy : zeroCurveY0 Θ₀ a w x ≤ y) : 0 ≤ rescaledFieldF Θ₀ a w x y :=
  rescaledFieldGen_nonneg_of_zeroCurveY0Gen_le hΘ₀ (tan_half_Ioo hΘ₀).1 hx hy
theorem rescaledFieldF_zeroCurveY0 {Θ₀ x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x) (a w : ℝ) :
    rescaledFieldF Θ₀ a w x (zeroCurveY0 Θ₀ a w x) = 0 :=
  rescaledFieldGen_zeroCurveY0Gen hΘ₀ (tan_half_Ioo hΘ₀).1 hx a w 0

private lemma barrierC_lt_and_sum {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) :
    barrierCMinus Θ₀ < unclampedBarrierCPlus Θ₀ ∧
      barrierCMinus Θ₀ + unclampedBarrierCPlus Θ₀ < 0 := by
  have hη := tan_half_Ioo hΘ₀
  refine ⟨log_lt_log (div_pos hη.1 (rad_add_pos _)) (div_lt_div_of_pos_left hη.1 (rad_sub_pos _)
    (by linarith [tan_pos_of_pos_of_lt_pi_div_two hΘ₀.1 hΘ₀.2])), ?_⟩
  change log (_ / _) + log (_ / _) < 0
  rw [← log_mul (div_pos hη.1 (rad_add_pos _)).ne' (div_pos hη.1 (rad_sub_pos _)).ne',
    div_mul_div_comm, rad_mul_conj, div_one]
  exact log_neg (mul_pos hη.1 hη.1) (by nlinarith [hη.1, hη.2])
lemma barrierCMinus_lt_zero {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) : barrierCMinus Θ₀ < 0 :=
  by obtain ⟨_, _⟩ := barrierC_lt_and_sum hΘ₀; linarith
private lemma CPlus_arg_sub_one {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) :
    tan (Θ₀ / 2) / (sqrt (1 + tan Θ₀ ^ 2) - tan Θ₀) - 1 = (1 + tan (Θ₀ / 2)) * (tan Θ₀ - 1) := by
  set η := tan (Θ₀ / 2); have hη := tan_half_Ioo hΘ₀
  have h1sub : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
  have hc2 := (cos_half_pos ⟨hΘ₀.1, by linarith [hΘ₀.2, pi_pos]⟩).ne'
  have htan2 : tan Θ₀ = 2 * η / (1 - η ^ 2) := by
    have hs := sin_two_mul (Θ₀ / 2); have hc := cos_two_mul' (Θ₀ / 2)
    rw [show 2 * (Θ₀ / 2) = Θ₀ by ring] at hs hc
    rw [tan_eq_sin_div_cos, hs, hc, show sin (Θ₀ / 2) = η * cos (Θ₀ / 2) by
      dsimp [η]; rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ hc2]]; field_simp [hc2, h1sub.ne']
  have h1add : 1 + η ≠ 0 := by linarith [hη.1]
  have h1sub1 : 1 - η ≠ 0 := by linarith [hη.2]
  have hsub : sqrt (1 + tan Θ₀ ^ 2) - tan Θ₀ = (1 - η) / (1 + η) := by
    rw [htan2, show 1 + (2 * η / (1 - η ^ 2)) ^ 2 = ((1 + η ^ 2) / (1 - η ^ 2)) ^ 2 by
      field_simp [h1sub.ne']; ring, sqrt_sq (by positivity)]; field_simp [h1sub.ne', h1add]; ring
  rw [hsub, htan2]; dsimp [η] at h1sub h1sub1 h1add ⊢; field_simp [h1sub.ne', h1sub1, h1add]; ring
lemma unclampedBarrierCPlus_lt_zero {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 4)) :
    unclampedBarrierCPlus Θ₀ < 0 := by
  have hΘ : Θ₀ ∈ Ioo 0 (π / 2) := ⟨hΘ₀.1, by linarith [hΘ₀.2, pi_pos]⟩; have hη := tan_half_Ioo hΘ
  have := tan_pi_div_four ▸ strictMonoOn_tan ⟨by linarith [hΘ.1, pi_pos], hΘ.2⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hΘ₀.2
  exact log_neg (div_pos hη.1 (rad_sub_pos _)) (by nlinarith [CPlus_arg_sub_one hΘ, hη.1])
@[simp] lemma barrierCPlus_pi_div_four : barrierCPlus (π / 4) = 0 := by
  have harg := CPlus_arg_sub_one (Θ₀ := π / 4) ⟨by positivity, by linarith [pi_pos]⟩
  rw [tan_pi_div_four, sub_self, mul_zero] at harg
  change max 0 (log (tan (π / 4 / 2) / (sqrt (1 + tan (π / 4) ^ 2) - tan (π / 4)))) = 0
  rw [tan_pi_div_four, show tan (π / 4 / 2) / (sqrt (1 + 1 ^ 2) - 1) = 1 by linarith, log_one,
    max_self]
lemma barrierCPlus_eq_zero_of_le {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioc 0 (π / 4)) : barrierCPlus Θ₀ = 0 := by
  rcases eq_or_lt_of_le hΘ₀.2 with rfl | hlt
  · exact barrierCPlus_pi_div_four
  · rw [barrierCPlus_def']; exact max_eq_left (unclampedBarrierCPlus_lt_zero ⟨hΘ₀.1, hlt⟩).le
lemma barrierCPlus_nonneg (Θ₀ : ℝ) : 0 ≤ barrierCPlus Θ₀ := by
  rw [barrierCPlus_def']; exact le_max_left _ _
lemma barrierCPlus_pos {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo (π / 4) (π / 2)) : 0 < barrierCPlus Θ₀ := by
  have hΘ : Θ₀ ∈ Ioo 0 (π / 2) := ⟨by linarith [hΘ₀.1, pi_pos], hΘ₀.2⟩; have hη := tan_half_Ioo hΘ
  have := tan_pi_div_four ▸ strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    ⟨by linarith [hΘ.1, pi_pos], hΘ.2⟩ hΘ₀.1
  rw [barrierCPlus_def']; exact lt_max_of_lt_right (log_pos (by nlinarith [CPlus_arg_sub_one hΘ,
    hη.1]))

/-- Asymmetric magnitude bound `|barrierCPlus Θ₀| < -barrierCMinus Θ₀` on `(0, π / 2)`. -/
theorem abs_barrierCPlus_lt_neg_barrierCMinus {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) :
    |barrierCPlus Θ₀| < -barrierCMinus Θ₀ := by
  obtain ⟨_, hsum⟩ := barrierC_lt_and_sum hΘ₀; have hcm := barrierCMinus_lt_zero hΘ₀
  rw [abs_of_nonneg (barrierCPlus_nonneg Θ₀), barrierCPlus_def']; exact max_lt (neg_pos.mpr hcm)
    (by linarith)

lemma genBarrierCMinus_nonpos (Θ₀ r : ℝ) : genBarrierCMinus Θ₀ r ≤ 0 := min_le_left _ _
lemma genBarrierCPlus_nonneg (Θ₀ r : ℝ) : 0 ≤ genBarrierCPlus Θ₀ r := le_max_left _ _
private lemma genBarrierCMinus_tan_half {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) :
    genBarrierCMinus Θ₀ (tan (Θ₀ / 2)) = barrierCMinus Θ₀ :=
  min_eq_right (barrierCMinus_lt_zero hΘ₀).le
private lemma genBarrierBMinus_tan_half {Θ₀ : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (x : ℝ) :
    genBarrierBMinus Θ₀ (tan (Θ₀ / 2)) x = barrierBMinus Θ₀ x := by
  change genBarrierCMinus Θ₀ (tan (Θ₀ / 2)) / x = barrierCMinus Θ₀ / x
  rw [genBarrierCMinus_tan_half hΘ₀]
private lemma genBarrierBPlus_tan_half (Θ₀ x : ℝ) :
    genBarrierBPlus Θ₀ (tan (Θ₀ / 2)) x = barrierBPlus Θ₀ x := rfl

private lemma zeroCurve_unclamped_mem_Icc {Θ₀ r x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r)
    (hx : 0 < x) (a w φ : ℝ) :
    log (r / (sqrt (1 + tan Θ₀ ^ 2) + tan Θ₀)) / x ≤ zeroCurveY0Gen Θ₀ r a w φ x ∧
      zeroCurveY0Gen Θ₀ r a w φ x ≤ log (r / (sqrt (1 + tan Θ₀ ^ 2) - tan Θ₀)) / x := by
  set T := tan Θ₀; set b := T * cos (a * w * x + φ)
  have hT := tan_pos_of_pos_of_lt_pi_div_two hΘ₀.1 hΘ₀.2; have hposT := rad_sub_pos T
  have habs : |b| ≤ T := by
    dsimp [b]; rw [abs_mul, abs_of_pos hT]; exact mul_le_of_le_one_right hT.le (abs_cos_le_one _)
  have hsq_le : sqrt (1 + b ^ 2) ≤ sqrt (1 + T ^ 2) :=
    sqrt_le_sqrt (add_le_add_right (sq_le_sq.mpr (habs.trans_eq (abs_of_pos hT).symm)) 1)
  have hd_high : b + sqrt (1 + b ^ 2) ≤ sqrt (1 + T ^ 2) + T := by linarith [(abs_le.mp habs).2]
  have hd_low : sqrt (1 + T ^ 2) - T ≤ b + sqrt (1 + b ^ 2) := le_of_mul_le_mul_right (by
    have := mul_le_mul_of_nonneg_left (show sqrt (1 + b ^ 2) - b ≤ sqrt (1 + T ^ 2) + T by
      linarith [(abs_le.mp habs).1]) hposT.le
    linarith [rad_mul_conj T, rad_mul_conj b]) (rad_sub_pos b)
  have hlog {d₁ d₂ : ℝ} (hd₂ : 0 < d₂) (h : d₂ ≤ d₁) : log (r / d₁) / x ≤ log (r / d₂) / x :=
    div_le_div_of_nonneg_right (log_le_log (div_pos hr (hd₂.trans_le h))
      (div_le_div_of_nonneg_left hr.le hd₂ h)) hx.le
  rw [zeroCurveY0Gen_def', one_div_mul_eq_div, show tan Θ₀ ^ 2 * cos (a * w * x + φ) ^ 2 = b ^ 2
    by dsimp [b]; ring]
  exact ⟨hlog (hposT.trans_le hd_low) hd_high, hlog hposT hd_low⟩

/-- For `x > 0, r > 0`, `zeroCurveY0Gen` lies in `[genBarrierBMinus, genBarrierBPlus]`. -/
theorem zeroCurveY0Gen_mem_Icc_genBarriers {Θ₀ r x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r)
    (hx : 0 < x) (a w φ : ℝ) :
    genBarrierBMinus Θ₀ r x ≤ zeroCurveY0Gen Θ₀ r a w φ x ∧
      zeroCurveY0Gen Θ₀ r a w φ x ≤ genBarrierBPlus Θ₀ r x := by
  obtain ⟨hlo, hhi⟩ := zeroCurve_unclamped_mem_Icc hΘ₀ hr hx a w φ
  exact ⟨(div_le_div_of_nonneg_right (min_le_right _ _) hx.le).trans hlo,
    hhi.trans (div_le_div_of_nonneg_right (le_max_right _ _) hx.le)⟩
theorem zeroCurveY0_mem_Icc_barriers {Θ₀ x : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hx : 0 < x)
    (a w : ℝ) : barrierBMinus Θ₀ x ≤ zeroCurveY0 Θ₀ a w x ∧
      zeroCurveY0 Θ₀ a w x ≤ barrierBPlus Θ₀ x := by
  change barrierBMinus Θ₀ x ≤ zeroCurveY0Gen Θ₀ (tan (Θ₀ / 2)) a w 0 x ∧
    zeroCurveY0Gen Θ₀ (tan (Θ₀ / 2)) a w 0 x ≤ barrierBPlus Θ₀ x
  simpa only [genBarrierBMinus_tan_half hΘ₀, genBarrierBPlus_tan_half] using
    zeroCurveY0Gen_mem_Icc_genBarriers hΘ₀ (tan_half_Ioo hΘ₀).1 hx a w 0

/-- Generalized and specialized barrier sign-region lemmas. -/
theorem rescaledFieldGen_nonpos_of_le_genBarrierBMinus {Θ₀ r a w φ x y : ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x) (hy : y ≤ genBarrierBMinus Θ₀ r x) :
    rescaledFieldGen Θ₀ r a w φ x y ≤ 0 := rescaledFieldGen_nonpos_of_le_zeroCurveY0Gen hΘ₀ hr hx
  (hy.trans (zeroCurveY0Gen_mem_Icc_genBarriers hΘ₀ hr hx a w φ).1)
theorem rescaledFieldGen_nonneg_of_genBarrierBPlus_le {Θ₀ r a w φ x y : ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx : 0 < x) (hy : genBarrierBPlus Θ₀ r x ≤ y) :
    0 ≤ rescaledFieldGen Θ₀ r a w φ x y := rescaledFieldGen_nonneg_of_zeroCurveY0Gen_le hΘ₀ hr hx
  ((zeroCurveY0Gen_mem_Icc_genBarriers hΘ₀ hr hx a w φ).2.trans hy)
theorem rescaledFieldF_nonpos_of_le_barrierBMinus {Θ₀ a w x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx : 0 < x) (hy : y ≤ barrierBMinus Θ₀ x) : rescaledFieldF Θ₀ a w x y ≤ 0 :=
  rescaledFieldGen_nonpos_of_le_genBarrierBMinus hΘ₀ (tan_half_Ioo hΘ₀).1 hx
    (by rwa [genBarrierBMinus_tan_half hΘ₀])
theorem rescaledFieldF_nonneg_of_barrierBPlus_le {Θ₀ a w x y : ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx : 0 < x) (hy : barrierBPlus Θ₀ x ≤ y) : 0 ≤ rescaledFieldF Θ₀ a w x y :=
  rescaledFieldGen_nonneg_of_genBarrierBPlus_le hΘ₀ (tan_half_Ioo hΘ₀).1 hx hy

/-! ### 4. Forward-Invariant Barrier Regions -/

/-- Uniform spatial Lipschitz bound for `rescaledFieldGen` on any vertical fiber `x`. -/
theorem abs_rescaledFieldGen_sub_le (Θ₀ r a w φ x y₁ y₂ : ℝ) :
    |rescaledFieldGen Θ₀ r a w φ x y₁ - rescaledFieldGen Θ₀ r a w φ x y₂| ≤
      2 * |x| * |y₁ - y₂| := by
  set c := cos (a * w * x + φ)
  let g : ℝ → ℝ := fun u ↦ cos Θ₀ * (exp u ^ 2 - r ^ 2) / (exp u ^ 2 + r ^ 2) +
    sin Θ₀ * (2 * r * exp u) / (exp u ^ 2 + r ^ 2) * c
  have hfg (y : ℝ) : rescaledFieldGen Θ₀ r a w φ x y = g (x * y) := by
    rw [rescaledFieldGen_def', exp_two_xy]
  have hg_d (u : ℝ) : DifferentiableAt ℝ g u ∧ ‖deriv g u‖ ≤ 2 := by
    set X := exp u; have hD : X ^ 2 + r ^ 2 ≠ 0 := by dsimp [X]; positivity
    have hd_e2 := ((hasDerivAt_exp u).pow 2).congr_deriv (show _ = 2 * X ^ 2 by dsimp [X]; ring)
    have hd1 := (((hd_e2.sub_const (r ^ 2)).const_mul (cos Θ₀)).div (hd_e2.add_const (r ^ 2))
      hD).congr_deriv (show _ = (4 * r ^ 2 * X ^ 2 / (X ^ 2 + r ^ 2) ^ 2) * cos Θ₀ by
        dsimp [X]; field_simp [hD]; ring)
    have hd2 := (((((hasDerivAt_exp u).const_mul (2 * r)).const_mul (sin Θ₀)).div
      (hd_e2.add_const (r ^ 2)) hD).mul_const c).congr_deriv (show _ = (2 * r * X * (r ^ 2 - X ^ 2)
        / (X ^ 2 + r ^ 2) ^ 2) * (sin Θ₀ * c) by dsimp [X]; field_simp [hD]; ring)
    have hb1 : 4 * r ^ 2 * X ^ 2 / (X ^ 2 + r ^ 2) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr <| by nlinarith [sq_nonneg (X ^ 2 - r ^ 2)]
    have hb2 : |2 * r * X * (r ^ 2 - X ^ 2) / (X ^ 2 + r ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (X ^ 2 + r ^ 2) ^ 2), div_le_one (by positivity),
        abs_le]; exact ⟨by nlinarith [sq_nonneg (r ^ 2 - X ^ 2 + 2 * r * X)],
        by nlinarith [sq_nonneg (r ^ 2 - X ^ 2 - 2 * r * X)]⟩
    have hd_g : HasDerivAt g _ u := hd1.add hd2
    rw [norm_eq_abs, hd_g.deriv]; refine ⟨hd_g.differentiableAt, (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]; nlinarith [abs_cos_le_one Θ₀,
      abs_sin_cos_le Θ₀ (a * w * x + φ), abs_nonneg (cos Θ₀), abs_nonneg (sin Θ₀ * c),
      abs_nonneg (2 * r * X * (r ^ 2 - X ^ 2) / (X ^ 2 + r ^ 2) ^ 2)]
  rw [hfg y₁, hfg y₂]; simpa only [norm_eq_abs, ← mul_sub, abs_mul, mul_assoc] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (C := 2) (f := g)
      (fun u _ ↦ (hg_d u).1) (fun u _ ↦ (hg_d u).2) convex_univ (mem_univ (x * y₂))
      (mem_univ (x * y₁))

private lemma gen_barriers_inv {Θ₀ r x₁ x₂ : ℝ} {y : ℝ → ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hr : 0 < r) (hx₁ : 0 < x₁) (a w φ : ℝ) (hd : ∀ x ∈ Icc x₁ x₂,
      HasDerivWithinAt y (rescaledFieldGen Θ₀ r a w φ x (y x)) (Icc x₁ x₂) x) :
    (y x₁ ≤ genBarrierBMinus Θ₀ r x₁ →
      (∀ x ∈ Icc x₁ x₂, y x ≤ genBarrierBMinus Θ₀ r x) ∧ AntitoneOn y (Icc x₁ x₂)) ∧
    (genBarrierBPlus Θ₀ r x₁ ≤ y x₁ →
      (∀ x ∈ Icc x₁ x₂, genBarrierBPlus Θ₀ r x ≤ y x) ∧ MonotoneOn y (Icc x₁ x₂)) := by
  by_cases hle : x₁ ≤ x₂
  · have hint (x) (hx : x ∈ Ioo x₁ x₂) := (hd x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    have hy_c : ContinuousOn y (Icc x₁ x₂) := fun x hx ↦ (hd x hx).continuousWithinAt
    have hy_d : DifferentiableOn ℝ y (interior (Icc x₁ x₂)) := fun x hx ↦
      (hint x (by rwa [interior_Icc] at hx)).differentiableAt.differentiableWithinAt
    have hcont (c : ℝ) : ContinuousOn (fun x ↦ c / x) (Icc x₁ x₂) := fun _ hx ↦
      (continuousAt_const.div continuousAt_id (hx₁.trans_le hx.1).ne').continuousWithinAt
    have hcd (c : ℝ) {x} (hx : x ∈ Ioo x₁ x₂) : HasDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x :=
      (((hasDerivAt_inv (hx₁.trans hx.1).ne').const_mul c).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (div_eq_mul_inv c t).symm)).congr_deriv (by ring)
    have hlip : ∀ x ∈ Ioo x₁ x₂, ∀ y₁ y₂, y₂ ≤ y₁ → rescaledFieldGen Θ₀ r a w φ x y₁ -
        rescaledFieldGen Θ₀ r a w φ x y₂ ≤ 2 * x₂ * (y₁ - y₂) := fun x hx y₁ y₂ hy12 ↦
      (le_abs_self _).trans <| (abs_rescaledFieldGen_sub_le Θ₀ r a w φ x y₁ y₂).trans <| by
        rw [abs_of_pos (hx₁.trans hx.1), abs_of_nonneg (sub_nonneg.mpr hy12)]
        exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (sub_nonneg.mpr hy12)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hinv := ODE.ode_comparison_le_of_le (K := 2 * x₂) (by linarith) hy_c (hcont _) hint
        (fun _ ↦ hcd _) hlip (fun _ _ ↦ le_rfl)
        (fun x hx ↦ (rescaledFieldGen_nonpos_of_le_genBarrierBMinus hΘ₀ hr (hx₁.trans hx.1)
          le_rfl).trans (div_nonneg (neg_nonneg.mpr (genBarrierCMinus_nonpos Θ₀ r)) (sq_nonneg x)))
        h0
      exact ⟨hinv, antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂) hy_c hy_d fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hint x hx).deriv]
        exact rescaledFieldGen_nonpos_of_le_genBarrierBMinus hΘ₀ hr (hx₁.trans hx.1)
          (hinv x (Ioo_subset_Icc_self hx))⟩
    · have hinv := ODE.ode_comparison_le_of_le (K := 2 * x₂) (by linarith) (hcont _) hy_c
        (fun _ ↦ hcd _) hint hlip (fun x hx ↦ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (genBarrierCPlus_nonneg Θ₀ r)) (sq_nonneg x)).trans
            (rescaledFieldGen_nonneg_of_genBarrierBPlus_le hΘ₀ hr (hx₁.trans hx.1) le_rfl))
        (fun _ _ ↦ le_rfl) h0
      exact ⟨hinv, monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂) hy_c hy_d fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hint x hx).deriv]
        exact rescaledFieldGen_nonneg_of_genBarrierBPlus_le hΘ₀ hr (hx₁.trans hx.1)
          (hinv x (Ioo_subset_Icc_self hx))⟩
  · simp [Icc_eq_empty hle, AntitoneOn, MonotoneOn]

/-- Generalized and specialized forward invariance of `genBarrierB*` and `barrierB*`. -/
theorem genBarrierBMinus_invariant {Θ₀ r a w φ x₁ x₂ : ℝ} {y : ℝ → ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx₁ : 0 < x₁)
    (hd : ∀ x ∈ Icc x₁ x₂, HasDerivWithinAt y (rescaledFieldGen Θ₀ r a w φ x (y x))
      (Icc x₁ x₂) x) (h0 : y x₁ ≤ genBarrierBMinus Θ₀ r x₁) :
    (∀ x ∈ Icc x₁ x₂, y x ≤ genBarrierBMinus Θ₀ r x) ∧ AntitoneOn y (Icc x₁ x₂) :=
  (gen_barriers_inv hΘ₀ hr hx₁ a w φ hd).1 h0
theorem genBarrierBPlus_invariant {Θ₀ r a w φ x₁ x₂ : ℝ} {y : ℝ → ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hx₁ : 0 < x₁)
    (hd : ∀ x ∈ Icc x₁ x₂, HasDerivWithinAt y (rescaledFieldGen Θ₀ r a w φ x (y x))
      (Icc x₁ x₂) x) (h0 : genBarrierBPlus Θ₀ r x₁ ≤ y x₁) :
    (∀ x ∈ Icc x₁ x₂, genBarrierBPlus Θ₀ r x ≤ y x) ∧ MonotoneOn y (Icc x₁ x₂) :=
  (gen_barriers_inv hΘ₀ hr hx₁ a w φ hd).2 h0
theorem barrierBMinus_invariant {Θ₀ a w x₁ x₂ : ℝ} {y : ℝ → ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx₁ : 0 < x₁) (hd : ∀ x ∈ Icc x₁ x₂, HasDerivWithinAt y (rescaledFieldF Θ₀ a w x (y x))
      (Icc x₁ x₂) x) (h0 : y x₁ ≤ barrierBMinus Θ₀ x₁) :
    (∀ x ∈ Icc x₁ x₂, y x ≤ barrierBMinus Θ₀ x) ∧ AntitoneOn y (Icc x₁ x₂) := by
  simpa only [genBarrierBMinus_tan_half hΘ₀] using genBarrierBMinus_invariant hΘ₀
    (tan_half_Ioo hΘ₀).1 hx₁ hd (by rwa [genBarrierBMinus_tan_half hΘ₀])
theorem barrierBPlus_invariant {Θ₀ a w x₁ x₂ : ℝ} {y : ℝ → ℝ} (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2))
    (hx₁ : 0 < x₁) (hd : ∀ x ∈ Icc x₁ x₂, HasDerivWithinAt y (rescaledFieldF Θ₀ a w x (y x))
      (Icc x₁ x₂) x) (h0 : barrierBPlus Θ₀ x₁ ≤ y x₁) :
    (∀ x ∈ Icc x₁ x₂, barrierBPlus Θ₀ x ≤ y x) ∧ MonotoneOn y (Icc x₁ x₂) :=
  genBarrierBPlus_invariant hΘ₀ (tan_half_Ioo hΘ₀).1 hx₁ hd h0

private lemma spacetime_barriers_gen {Θ₀ r a w φ σ v₀ t₁ t₂ : ℝ} {s : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (hΘ₀ : Θ₀ ∈ Ioo 0 (π / 2)) (hr : 0 < r) (hσ : 0 < σ) (hv₀ : 0 < v₀) (ht₁ : 0 < t₁)
    (hV : ∀ t u, V t u = rescaledFieldGen Θ₀ r a w φ (sqrt v₀ / σ * t) (sqrt v₀ / σ * u))
    (hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (V t (s t)) (Icc t₁ t₂) t) :
    (s t₁ ≤ genHyperbolaSMinus Θ₀ r σ v₀ t₁ →
      (∀ t ∈ Icc t₁ t₂, s t ≤ genHyperbolaSMinus Θ₀ r σ v₀ t) ∧ AntitoneOn s (Icc t₁ t₂)) ∧
    (genHyperbolaSPlus Θ₀ r σ v₀ t₁ ≤ s t₁ →
      (∀ t ∈ Icc t₁ t₂, genHyperbolaSPlus Θ₀ r σ v₀ t ≤ s t) ∧ MonotoneOn s (Icc t₁ t₂)) := by
  set κ := sqrt v₀ / σ; let y : ℝ → ℝ := fun x ↦ κ * s (κ⁻¹ * x)
  have hκ : 0 < κ := div_pos (sqrt_pos.mpr hv₀) hσ
  have hm {q u v t : ℝ} (hq : 0 < q) (ht : t ∈ Icc u v) : q * t ∈ Icc (q * u) (q * v) :=
    ⟨mul_le_mul_of_nonneg_left ht.1 hq.le, mul_le_mul_of_nonneg_left ht.2 hq.le⟩
  have hy (t : ℝ) : y (κ * t) = κ * s t := by dsimp [y]; rw [inv_mul_cancel_left₀ hκ.ne']
  have hmul (C t : ℝ) (ht : 0 < t) : κ * (σ ^ 2 * C / (v₀ * t)) = C / (κ * t) := by
    dsimp [κ]; field_simp [hσ.ne', (sqrt_pos.mpr hv₀).ne', ht.ne', hv₀.ne']; rw [sq_sqrt hv₀.le]
    ring
  have hyd : ∀ x ∈ Icc (κ * t₁) (κ * t₂), HasDerivWithinAt y
      (rescaledFieldGen Θ₀ r a w φ x (y x)) (Icc (κ * t₁) (κ * t₂)) x := fun x hx ↦ by
    have hinv : ∀ x' ∈ Icc (κ * t₁) (κ * t₂), κ⁻¹ * x' ∈ Icc t₁ t₂ := fun _ hx' ↦ by
      simpa [inv_mul_cancel_left₀ hκ.ne'] using hm (inv_pos.mpr hκ) hx'
    refine ((((hd (κ⁻¹ * x) (hinv x hx)).comp x ((((hasDerivAt_id x).const_mul κ⁻¹).congr_deriv
      (mul_one _)).hasDerivWithinAt (s := Icc (κ * t₁) (κ * t₂))) hinv).const_mul κ).congr
      (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    rw [show κ * (V (κ⁻¹ * x) (s (κ⁻¹ * x)) * κ⁻¹) = V (κ⁻¹ * x) (s (κ⁻¹ * x)) by
      field_simp [hκ.ne'], hV, show κ * (κ⁻¹ * x) = x from mul_inv_cancel_left₀ hκ.ne' x]
  have hpb := gen_barriers_inv hΘ₀ hr (mul_pos hκ ht₁) a w φ hyd
  have hS_M {t} (ht : 0 < t) : s t ≤ genHyperbolaSMinus Θ₀ r σ v₀ t ↔
      y (κ * t) ≤ genBarrierBMinus Θ₀ r (κ * t) := by
    change s t ≤ σ ^ 2 * _ / (v₀ * t) ↔ y (κ * t) ≤ _ / (κ * t)
    rw [← mul_le_mul_iff_of_pos_left hκ, ← hy, hmul _ t ht]
  have hS_P {t} (ht : 0 < t) : genHyperbolaSPlus Θ₀ r σ v₀ t ≤ s t ↔
      genBarrierBPlus Θ₀ r (κ * t) ≤ y (κ * t) := by
    change σ ^ 2 * _ / (v₀ * t) ≤ s t ↔ _ / (κ * t) ≤ y (κ * t)
    rw [← mul_le_mul_iff_of_pos_left hκ, ← hy, hmul _ t ht]
  exact ⟨fun h0 ↦ let h1 := hpb.1 ((hS_M ht₁).mp h0); ⟨fun t ht ↦ (hS_M (ht₁.trans_le
    ht.1)).mpr (h1.1 _ (hm hκ ht)), fun _ hu _ hv huv ↦ (mul_le_mul_iff_of_pos_left hκ).mp <|
      hy _ ▸ hy _ ▸ h1.2 (hm hκ hu) (hm hκ hv) (mul_le_mul_of_nonneg_left huv hκ.le)⟩,
    fun h0 ↦ let h2 := hpb.2 ((hS_P ht₁).mp h0); ⟨fun t ht ↦ (hS_P (ht₁.trans_le ht.1)).mpr
      (h2.1 _ (hm hκ ht)), fun _ hu _ hv huv ↦ (mul_le_mul_iff_of_pos_left hκ).mp <|
      hy _ ▸ hy _ ▸ h2.2 (hm hκ hu) (hm hκ hv) (mul_le_mul_of_nonneg_left huv hκ.le)⟩⟩

private lemma packetAmp_ratio_pos {aMinus aPlus : ℂ} {p₀ : ℝ}
    (hm : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hp : eigenAmpPlus aMinus aPlus p₀ ≠ 0) :
    0 < ‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖ := by
  by_cases hpos : 0 < p₀ <;> simp only [leftPacketAmp_def', rightPacketAmp_def', hpos, ↓reduceIte]
  · exact div_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hm)
  · exact div_pos (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hp)

/-- Generalized and specialized spacetime hyperbola forward invariance for `spaVelocityComplex`
and `spaVelocity`. -/
theorem genHyperbolaSMinus_invariant_complex {aMinus aPlus : ℂ} {w p₀ σ t₁ t₂ : ℝ} {s : ℝ → ℝ}
    (hp₀ : p₀ ≠ 0) (hσ : 0 < σ) (ht₁ : 0 < t₁)
    (hm : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hp : eigenAmpPlus aMinus aPlus p₀ ≠ 0)
    (hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s
      (spaVelocityComplex aMinus aPlus w p₀ σ t (s t)) (Icc t₁ t₂) t)
    (h0 : s t₁ ≤ genHyperbolaSMinus (thetaPos 1 |p₀|)
      (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| t₁) :
    (∀ t ∈ Icc t₁ t₂, s t ≤ genHyperbolaSMinus (thetaPos 1 |p₀|)
      (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| t) ∧
      AntitoneOn s (Icc t₁ t₂) :=
  (spacetime_barriers_gen (thetaPos_one_abs_mem_Ioo hp₀) (packetAmp_ratio_pos hm hp) hσ
    (abs_pos.mpr (div_ne_zero hp₀ (energy0_pos' p₀).ne')) ht₁
    (fun t u ↦ spaVelocityComplex_eq_rescaledFieldGen hp₀ hσ hm hp t u) hd).1 h0
theorem genHyperbolaSPlus_invariant_complex {aMinus aPlus : ℂ} {w p₀ σ t₁ t₂ : ℝ} {s : ℝ → ℝ}
    (hp₀ : p₀ ≠ 0) (hσ : 0 < σ) (ht₁ : 0 < t₁)
    (hm : eigenAmpMinus aMinus aPlus p₀ ≠ 0) (hp : eigenAmpPlus aMinus aPlus p₀ ≠ 0)
    (hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s
      (spaVelocityComplex aMinus aPlus w p₀ σ t (s t)) (Icc t₁ t₂) t)
    (h0 : genHyperbolaSPlus (thetaPos 1 |p₀|)
      (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| t₁ ≤ s t₁) :
    (∀ t ∈ Icc t₁ t₂, genHyperbolaSPlus (thetaPos 1 |p₀|)
      (‖leftPacketAmp aMinus aPlus p₀‖ / ‖rightPacketAmp aMinus aPlus p₀‖) σ |vel0 p₀| t ≤ s t) ∧
      MonotoneOn s (Icc t₁ t₂) :=
  (spacetime_barriers_gen (thetaPos_one_abs_mem_Ioo hp₀) (packetAmp_ratio_pos hm hp) hσ
    (abs_pos.mpr (div_ne_zero hp₀ (energy0_pos' p₀).ne')) ht₁
    (fun t u ↦ spaVelocityComplex_eq_rescaledFieldGen hp₀ hσ hm hp t u) hd).2 h0
theorem hyperbolaSMinus_invariant {w p₀ σ t₁ t₂ : ℝ} {s : ℝ → ℝ} (hp₀ : 0 < p₀) (hσ : 0 < σ)
    (ht₁ : 0 < t₁) (hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (spaVelocity w p₀ σ t (s t))
      (Icc t₁ t₂) t) (h0 : s t₁ ≤ hyperbolaSMinus (thetaPos 1 p₀) σ (vel0 p₀) t₁) :
    (∀ t ∈ Icc t₁ t₂, s t ≤ hyperbolaSMinus (thetaPos 1 p₀) σ (vel0 p₀) t) ∧
      AntitoneOn s (Icc t₁ t₂) := by
  have hΘ := thetaPos_one_mem_Ioo hp₀
  have hS (t : ℝ) : genHyperbolaSMinus (thetaPos 1 p₀) (tan (thetaPos 1 p₀ / 2)) σ (vel0 p₀) t =
      hyperbolaSMinus (thetaPos 1 p₀) σ (vel0 p₀) t := by
    change σ ^ 2 * _ / _ = σ ^ 2 * _ / _; rw [genBarrierCMinus_tan_half hΘ]
  simpa only [hS] using (spacetime_barriers_gen hΘ (tan_half_Ioo hΘ).1 hσ (vel0_pos hp₀) ht₁
    (fun t u ↦ spaVelocity_eq_rescaledFieldF hp₀ hσ w t u) hd).1 (by rwa [hS])
theorem hyperbolaSPlus_invariant {w p₀ σ t₁ t₂ : ℝ} {s : ℝ → ℝ} (hp₀ : 0 < p₀) (hσ : 0 < σ)
    (ht₁ : 0 < t₁) (hd : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt s (spaVelocity w p₀ σ t (s t))
      (Icc t₁ t₂) t) (h0 : hyperbolaSPlus (thetaPos 1 p₀) σ (vel0 p₀) t₁ ≤ s t₁) :
    (∀ t ∈ Icc t₁ t₂, hyperbolaSPlus (thetaPos 1 p₀) σ (vel0 p₀) t ≤ s t) ∧
      MonotoneOn s (Icc t₁ t₂) :=
  (spacetime_barriers_gen (thetaPos_one_mem_Ioo hp₀) (tan_half_Ioo (thetaPos_one_mem_Ioo hp₀)).1
    hσ (vel0_pos hp₀) ht₁ (fun t u ↦ spaVelocity_eq_rescaledFieldF hp₀ hσ w t u) hd).2 h0

end Papers.arxiv_2512_21423
