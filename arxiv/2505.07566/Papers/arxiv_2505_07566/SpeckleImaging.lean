module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07566.Defs
public import Papers.arxiv_2505_07566.ParaxialPSFExpansions
public import Papers.arxiv_2505_07566.ParaxialPSF

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Speckle Imaging Functional Expansion (`prop:imagingspeckle`)

Repaired asymptotic expansion of $I^c(\varphi_c(y_0))$ over the rescaled dual focal spot
$\Upsilon(\mathcal{D}_\delta^c(y_0))$ (`arXiv:2505.07566`, Section 4.2, `L895--931`) under
standard Lean axioms.

## Main declarations
* `speckleKernelBis`, `speckleKernelBis_def`, `speckleKernelBis_apply`: leading-order kernel.
* `speckleKernelBis_error_le`, `pointSpreadFunction3D_sub_speckleKernelBis_le`: $O(1)$ PSF error.
* `focalShiftEquiv`, `det_focalShiftEquiv`, `volume_preserving_focalShift_jacobian`:
  $\eta^2$ Jacobian.
* `prop_imaging_speckle`, `prop_imaging_speckle_factor_eta`: repaired `prop:imagingspeckle`.

## Formalization notes
* `prop:imagingspeckle` (`L898`, `L921`): reversing $|\varphi_c(y)| - |\varphi_c(y_0)|$ to
  $|z| - |\varphi_c(y)|$ reversed signs; the first three exponentials carry $-i$, not $+i$.
* `L898`: the first argument of $\mathcal{G}^2$ is
  $\frac{\omega\ell_0}{c^\star|y_0|}\tilde{y}^\perp$ (up to sign), without the extra
  $(c / c^\star)^2$ factor.
* The dual-spot integral omits the $O(\delta)$ truncation remainder.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-! ### 1. Leading-Order Speckle Kernel and Uniform Asymptotic Error -/

/-- Leading-order paraxial speckle kernel in the rescaled dual-spot variable `w`, corresponding
to the repaired integrand of Proposition `prop:imagingspeckle` (`L898`). -/
def speckleKernelBis (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (y0 w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  let wPerp := transverseProj w; let wPar := axialCoord w; let y0Perp := rTr η y0
  (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
      (16 * Real.pi ^ 2 * ‖pMap c cStar y0‖ ^ 2) ^ 2 : ℝ) : ℂ)) *
    ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) *
      cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ⟪wPerp, y0Perp⟫_ℝ : ℝ) : ℂ)) *
      cexp (-cI * ((2 * ω / cStar * wPar : ℝ) : ℂ)) *
      cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ‖wPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
        (‖y0Perp + wPerp‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
      fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp)
        (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2

/-- Unfolding identity for `speckleKernelBis`. -/
theorem speckleKernelBis_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ) :
    speckleKernelBis η ℓ0 B0set cStar c = fun y0 w ↦
      (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖pMap c cStar y0‖ ^ 2) ^ 2 : ℝ) : ℂ)) *
        ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) *
          cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
            ⟪transverseProj w, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
          cexp (-cI * ((2 * ω / cStar * axialCoord w : ℝ) : ℂ)) *
          cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
            ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
          cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
            (‖rTr η y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
          fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • transverseProj w)
            (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2 := by
  funext y0 w; rw [speckleKernelBis]

/-- Pointwise unfolding identity for `speckleKernelBis`. -/
@[simp, grind =] theorem speckleKernelBis_apply (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (y0 w : EuclideanSpace ℝ (Fin 3)) : speckleKernelBis η ℓ0 B0set cStar c y0 w =
      (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
          (16 * Real.pi ^ 2 * ‖pMap c cStar y0‖ ^ 2) ^ 2 : ℝ) : ℂ)) *
        ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) *
          cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
            ⟪transverseProj w, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
          cexp (-cI * ((2 * ω / cStar * axialCoord w : ℝ) : ℂ)) *
          cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
            ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
          cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
            (‖rTr η y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
          fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • transverseProj w)
            (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2 := by rw [speckleKernelBis]

private lemma norm_cexp_I (a : ℝ) : ‖cexp (cI * (a : ℂ))‖ = 1 := by
  rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]

private lemma norm_transverseProj_le (w : E3) : ‖transverseProj w‖ ≤ ‖w‖ := by
  have h := norm_sq_fromTransverseAxial (transverseProj w) (axialCoord w)
  rw [fromTransverseAxial_eta] at h
  exact le_of_sq_le_sq (by linarith [sq_nonneg (axialCoord w)]) (norm_nonneg _)

private lemma abs_axialCoord_le (w : E3) : |axialCoord w| ≤ ‖w‖ := by
  have h := norm_sq_fromTransverseAxial (transverseProj w) (axialCoord w)
  rw [fromTransverseAxial_eta] at h
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg ‖transverseProj w‖]) (norm_nonneg _)

private lemma eq_paraxialPt_rescaled {η : ℝ} (hη : 0 < η) (y : E3) :
    y = paraxialPt η (rTr η y) (axialCoord y) := by
  rw [paraxialPt_apply, rescaledTransverse_apply,
    smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr hη), fromTransverseAxial_eta]

private lemma add_focalShift_eq {η : ℝ} (hη : 0 < η) (y0 w : E3) :
    y0 + focalShift η (transverseProj w) (axialCoord w) =
      paraxialPt η (rTr η y0 + transverseProj w) (axialCoord y0 + η * axialCoord w) := by
  conv_lhs => rw [eq_paraxialPt_rescaled hη y0]
  rw [paraxialPt_apply, focalShift_apply, ← fromTransverseAxial_add, ← smul_add, paraxialPt_apply]

private lemma abs_div_le_div {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b)
    (hac : |a| ≤ c) : |a / b| ≤ c / d := by
  rw [abs_div, abs_of_pos hb]; exact div_le_div₀ ((abs_nonneg a).trans hac) hac hd hdb

private lemma integrand_diff_le_of_bounds
    {ω wMax D1 D2 M_D A_D A_E A_G η : ℝ} {E1 E2 G1 G2 : ℂ}
    (hw0 : 0 ≤ ω) (hwwMax : ω ≤ wMax) (hη : 0 ≤ η) (hD2_nn : 0 ≤ D2) (hD2_le : D2 ≤ M_D)
    (hAD_nn : 0 ≤ A_D) (hAE_nn : 0 ≤ A_E) (hAG_nn : 0 ≤ A_G)
    (hE1 : ‖E1‖ = 1) (hE2 : ‖E2‖ = 1) (hG1 : ‖G1‖ ≤ 4) (hG2 : ‖G2‖ ≤ 4)
    (hD_sq : |D1 ^ 2 - D2 ^ 2| ≤ A_D * η) (hE_diff : ‖E1 - E2‖ ≤ A_E * η)
    (hG_diff : ‖G1 - G2‖ ≤ A_G * η) :
    ‖((ω ^ 2 : ℝ) : ℂ) * (D1 ^ 2 : ℂ) * E1 * G1 ^ 2 -
      ((ω ^ 2 : ℝ) : ℂ) * (D2 ^ 2 : ℂ) * E2 * G2 ^ 2‖ ≤
      wMax ^ 2 * (16 * A_D + M_D ^ 2 * (16 * A_E + 8 * A_G)) * η := by
  have hw2 : ‖((ω ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]; exact pow_le_pow_left₀ hw0 hwwMax 2
  have hG4 : ‖G1‖ ^ 2 ≤ 16 := (pow_le_pow_left₀ (norm_nonneg _) hG1 2).trans_eq (by norm_num)
  have hG_sq : ‖G1 ^ 2 - G2 ^ 2‖ ≤ 8 * A_G * η := by
    rw [show G1 ^ 2 - G2 ^ 2 = (G1 - G2) * (G1 + G2) by ring, norm_mul]
    exact (mul_le_mul hG_diff ((norm_add_le _ _).trans (add_le_add hG1 hG2)) (norm_nonneg _)
      (by positivity)).trans_eq (by norm_num; ring)
  have hEG : ‖E1 * G1 ^ 2 - E2 * G2 ^ 2‖ ≤ (16 * A_E + 8 * A_G) * η := by
    rw [show E1 * G1 ^ 2 - E2 * G2 ^ 2 = (E1 - E2) * G1 ^ 2 + E2 * (G1 ^ 2 - G2 ^ 2) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_pow, hE2, one_mul]
    nlinarith [mul_le_mul hE_diff hG4 (by positivity) (by positivity)]
  have hDEG : ‖(D1 ^ 2 : ℂ) * (E1 * G1 ^ 2) - (D2 ^ 2 : ℂ) * (E2 * G2 ^ 2)‖ ≤
      (16 * A_D + M_D ^ 2 * (16 * A_E + 8 * A_G)) * η := by
    rw [show (D1 ^ 2 : ℂ) * (E1 * G1 ^ 2) - (D2 ^ 2 : ℂ) * (E2 * G2 ^ 2) =
      ((D1 ^ 2 - D2 ^ 2 : ℝ) : ℂ) * (E1 * G1 ^ 2) +
        ((D2 ^ 2 : ℝ) : ℂ) * (E1 * G1 ^ 2 - E2 * G2 ^ 2) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hE1, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg D2)]
    nlinarith [mul_le_mul hD_sq hG4 (by positivity) (by positivity),
      mul_le_mul (pow_le_pow_left₀ hD2_nn hD2_le 2) hEG (norm_nonneg _) (by positivity)]
  rw [show ((ω ^ 2 : ℝ) : ℂ) * (D1 ^ 2 : ℂ) * E1 * G1 ^ 2 -
      ((ω ^ 2 : ℝ) : ℂ) * (D2 ^ 2 : ℂ) * E2 * G2 ^ 2 =
      ((ω ^ 2 : ℝ) : ℂ) * ((D1 ^ 2 : ℂ) * (E1 * G1 ^ 2) - (D2 ^ 2 : ℂ) * (E2 * G2 ^ 2)) by ring,
    norm_mul]
  exact (mul_le_mul hw2 hDEG (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma speckle_geom_expansions {c cStar yMin R : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hyMin : 0 < yMin) (hR : 0 ≤ R) :
    ∃ C_qz C_q0 C_z0 C_diff2 : ℝ, 0 ≤ C_qz ∧ 0 ≤ C_q0 ∧ 0 ≤ C_z0 ∧ 0 ≤ C_diff2 ∧
      ∀ η ∈ Ioo 0 (min (1 : ℝ) (yMin / (2 * (R + 1)))), ∀ (y0 w : E3),
        ‖rTr η y0‖ ≤ R → yMin ≤ axialCoord y0 → ‖transverseProj w‖ ≤ R → |axialCoord w| ≤ R →
          let mz := (c / cStar) * (yMin / 2); let z := pMap c cStar y0
          let q := pMap c cStar (y0 + focalShift η (transverseProj w) (axialCoord w))
          let L0 := (c / cStar) ^ 3 * ⟪transverseProj w, rTr η y0⟫_ℝ / ‖y0‖ +
            (c / cStar) ^ 3 * ‖transverseProj w‖ ^ 2 / (2 * ‖y0‖) + (c / cStar) * axialCoord w
          yMin ≤ ‖y0‖ ∧ mz ≤ (c / cStar) * ‖y0‖ ∧ mz ≤ ‖z‖ ∧ mz ≤ ‖q‖ ∧
            |‖q‖ - ‖z‖| ≤ C_qz * η ∧ |‖q‖ - (c / cStar) * ‖y0‖| ≤ C_q0 * η ∧
            |‖z‖ - (c / cStar) * ‖y0‖| ≤ C_z0 * η ∧
            |(‖z‖ - ‖q‖) - (-η * L0)| ≤ C_diff2 * η ^ 2 := by
  let mz := (c / cStar) * (yMin / 2); let C_y := R ^ 2 / (2 * yMin)
  let C_z0 := (c / cStar) ^ 2 * |(c / cStar) ^ 2 - 1| * R ^ 2 / (2 * (c / cStar) * yMin)
  let C_qz := ((c / cStar) ^ 4 * 3 * R ^ 2 + (c / cStar) ^ 2 * R ^ 2) / (2 * mz) +
    2 * (c / cStar) * R
  let C_q0 := C_qz + C_z0
  let C_L0 := (c / cStar) ^ 3 * R ^ 2 / yMin + (c / cStar) ^ 3 * R ^ 2 / (2 * yMin) +
    (c / cStar) * R
  let C_diff2 := ((c / cStar) ^ 2 * 2 * C_y * R + C_L0 * (C_q0 + C_z0) +
    (c / cStar) ^ 2 * R ^ 2) / (2 * mz)
  have hmz_pos : 0 < mz := by dsimp only [mz]; positivity
  refine ⟨C_qz, C_q0, C_z0, C_diff2, by positivity, by positivity, by positivity, by positivity,
    fun η hη y0 w hy0Perp hy0Par hwPerp hwPar ↦ ?_⟩
  have hη_pos := hη.1; have hη_lt1 : η < 1 := hη.2.trans_le (min_le_left _ _)
  let y0Perp := rTr η y0; let y0Par := axialCoord y0; let wPerp := transverseProj w
  let wPar := axialCoord w; let z := pMap c cStar y0
  let q := pMap c cStar (y0 + focalShift η wPerp wPar)
  have hy0_eq := eq_paraxialPt_rescaled hη_pos y0; have hy_eq := add_focalShift_eq hη_pos y0 w
  have hz_eq : z = paraxialPt η ((c / cStar) ^ 2 • y0Perp) ((c / cStar) * y0Par) := by
    dsimp only [z]; conv_lhs => rw [hy0_eq, paraxialMap_paraxialPt]
  have hq_eq : q = paraxialPt η ((c / cStar) ^ 2 • (y0Perp + wPerp))
      ((c / cStar) * (y0Par + η * wPar)) := by dsimp only [q]; rw [hy_eq, paraxialMap_paraxialPt]
  have hyPar_ge : yMin / 2 ≤ y0Par + η * wPar := by
    have hlt : η * (R + 1) < yMin / 2 := by
      rw [← lt_div_iff₀ (by positivity : 0 < R + 1)]
      simpa [div_div] using hη.2.trans_le (min_le_right _ _)
    nlinarith [(abs_le.mp hwPar).1]
  have hy0_ge : yMin ≤ ‖y0‖ :=
    hy0Par.trans ((norm_paraxialPt_ge _ _ _).trans_eq (by rw [← hy0_eq]))
  have hcc : 0 ≤ c / cStar := (div_pos hc hcStar).le
  have hy0_pos : 0 < ‖y0‖ := hyMin.trans_le hy0_ge
  have hcy0_ge : mz ≤ (c / cStar) * ‖y0‖ := mul_le_mul_of_nonneg_left (by linarith) hcc
  have hz_ge : mz ≤ ‖z‖ := (mul_le_mul_of_nonneg_left (by linarith : yMin / 2 ≤ y0Par) hcc).trans
    ((norm_paraxialPt_ge _ _ _).trans_eq (by rw [← hz_eq]))
  have hq_ge : mz ≤ ‖q‖ := (mul_le_mul_of_nonneg_left hyPar_ge hcc).trans
    ((norm_paraxialPt_ge _ _ _).trans_eq (by rw [← hq_eq]))
  have hz_pos : 0 < ‖z‖ := hmz_pos.trans_le hz_ge; have hq_pos : 0 < ‖q‖ := hmz_pos.trans_le hq_ge
  have hin : |⟪wPerp, y0Perp⟫_ℝ| ≤ R ^ 2 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hwPerp hy0Perp (norm_nonneg _) hR).trans_eq (by ring))
  have hwPerp_sq : ‖wPerp‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwPerp 2
  have hwPar_sq : wPar ^ 2 ≤ R ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg wPar) hwPar 2
  have hy0_diff : |‖y0‖ - y0Par| ≤ C_y * η := by
    have hsq : ‖y0‖ ^ 2 - y0Par ^ 2 = η * ‖y0Perp‖ ^ 2 := by
      conv_lhs => rw [hy0_eq, paraxialPt_apply, norm_sq_fromTransverseAxial, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη_pos.le]
      dsimp only [y0Perp, y0Par]; ring
    have hden : 0 < ‖y0‖ + y0Par := add_pos hy0_pos (hyMin.trans_le hy0Par)
    rw [show ‖y0‖ - y0Par = (η * ‖y0Perp‖ ^ 2) / (‖y0‖ + y0Par) by
      rw [eq_div_iff hden.ne', ← hsq]; ring]
    have hnum : |η * ‖y0Perp‖ ^ 2| ≤ η * R ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg hη_pos.le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy0Perp 2) hη_pos.le
    exact (abs_div_le_div hden (mul_pos two_pos hyMin) (by linarith) hnum).trans_eq
      (by dsimp only [C_y]; ring)
  have hz0_diff : |‖z‖ - (c / cStar) * ‖y0‖| ≤ C_z0 * η := by
    have h := (paraxialMap_norm_expansion hη_pos hc hcStar hyMin hR hy0Perp hy0Par).2
    rwa [← hy0_eq] at h
  let A_perp := (c / cStar) ^ 4 * (2 * ⟪wPerp, y0Perp⟫_ℝ + ‖wPerp‖ ^ 2)
  let A_par := (c / cStar) ^ 2 * 2 * y0Par * wPar; let A_quad_z := (c / cStar) ^ 2 * wPar ^ 2
  have hsq_qz : ‖q‖ ^ 2 - ‖z‖ ^ 2 = η * (A_perp + A_par) + η ^ 2 * A_quad_z := by
    rw [hq_eq, hz_eq]; simp only [paraxialPt_apply, norm_sq_fromTransverseAxial, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg η), Real.norm_of_nonneg (sq_nonneg (c / cStar)),
      mul_pow, norm_add_sq_real, Real.sq_sqrt hη_pos.le]
    dsimp only [A_perp, A_par, A_quad_z]; rw [real_inner_comm y0Perp wPerp]; ring
  have hqz_pos := add_pos hq_pos hz_pos
  have hqz_diff : |‖q‖ - ‖z‖| ≤ C_qz * η := by
    have hPerp : |A_perp| ≤ (c / cStar) ^ 4 * (3 * R ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
      rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg ‖wPerp‖)]; nlinarith
    have hnum1 : |η * A_perp + η ^ 2 * A_quad_z| ≤
        ((c / cStar) ^ 4 * 3 * R ^ 2 + (c / cStar) ^ 2 * R ^ 2) * η := by
      have hq2 : |A_quad_z| ≤ (c / cStar) ^ 2 * R ^ 2 := by
        rw [abs_of_nonneg (by dsimp only [A_quad_z]; positivity)]
        exact mul_le_mul_of_nonneg_left hwPar_sq (sq_nonneg _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul η, abs_mul (η ^ 2), abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg η)]
      nlinarith [mul_le_mul_of_nonneg_left hPerp hη_pos.le,
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg η),
        mul_le_mul_of_nonneg_right (show η ^ 2 ≤ η by nlinarith)
          (show 0 ≤ (c / cStar) ^ 2 * R ^ 2 by positivity)]
    have hy0Par_pos : 0 < y0Par := hyMin.trans_le hy0Par
    have hz_y0Par : (c / cStar) * y0Par ≤ ‖q‖ + ‖z‖ := by
      have := (norm_paraxialPt_ge η ((c / cStar) ^ 2 • y0Perp) ((c / cStar) * y0Par)).trans_eq
        (by rw [← hz_eq]); linarith [norm_nonneg q]
    have hnum2 : |η * A_par| ≤ η * ((c / cStar) ^ 2 * 2 * y0Par * R) := by
      rw [abs_mul, abs_of_pos hη_pos]; refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      dsimp only [A_par]; rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hwPar (by positivity)
    rw [show ‖q‖ - ‖z‖ =
        (η * A_perp + η ^ 2 * A_quad_z) / (‖q‖ + ‖z‖) + η * A_par / (‖q‖ + ‖z‖) by
      rw [← add_div, eq_div_iff hqz_pos.ne']; linear_combination hsq_qz]
    refine (abs_add_le _ _).trans ((add_le_add
      (abs_div_le_div hqz_pos (mul_pos two_pos hmz_pos) (by linarith) hnum1)
      (abs_div_le_div hqz_pos (mul_pos (div_pos hc hcStar) hy0Par_pos) hz_y0Par hnum2)).trans_eq
      (by dsimp only [C_qz]; field_simp [hc.ne', hcStar.ne', hy0Par_pos.ne']))
  have hq0_diff : |‖q‖ - (c / cStar) * ‖y0‖| ≤ C_q0 * η := by
    rw [show ‖q‖ - (c / cStar) * ‖y0‖ = (‖q‖ - ‖z‖) + (‖z‖ - (c / cStar) * ‖y0‖) by ring]
    exact (abs_add_le _ _).trans (by dsimp only [C_q0]; linarith)
  let L0 := (c / cStar) ^ 3 * ⟪wPerp, y0Perp⟫_ℝ / ‖y0‖ +
    (c / cStar) ^ 3 * ‖wPerp‖ ^ 2 / (2 * ‖y0‖) + (c / cStar) * wPar
  have hL0_le : |L0| ≤ C_L0 := by
    dsimp only [L0, C_L0]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine abs_div_le_div hy0_pos hyMin hy0_ge ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hcc 3)]
      exact mul_le_mul_of_nonneg_left hin (by positivity)
    · refine abs_div_le_div (mul_pos two_pos hy0_pos) (mul_pos two_pos hyMin) (by linarith) ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg hcc 3), abs_of_nonneg (sq_nonneg ‖wPerp‖)]
      exact mul_le_mul_of_nonneg_left hwPerp_sq (by positivity)
    · rw [abs_mul, abs_of_pos (div_pos hc hcStar)]; exact mul_le_mul_of_nonneg_left hwPar hcc
  have hzq_exp : |(‖z‖ - ‖q‖) - (-η * L0)| ≤ C_diff2 * η ^ 2 := by
    have hL0_2cy : L0 * (2 * (c / cStar) * ‖y0‖) - (A_perp + A_par) =
        (c / cStar) ^ 2 * 2 * (‖y0‖ - y0Par) * wPar := by
      dsimp only [L0, A_perp, A_par]; field_simp [hc.ne', hcStar.ne', hy0_pos.ne']; ring
    have hzq : ‖z‖ - ‖q‖ = -(η * (A_perp + A_par) + η ^ 2 * A_quad_z) / (‖q‖ + ‖z‖) := by
      rw [eq_div_iff hqz_pos.ne']; linear_combination -hsq_qz
    rw [show (‖z‖ - ‖q‖) - (-η * L0) = (η * ((c / cStar) ^ 2 * 2 * (‖y0‖ - y0Par) * wPar +
          L0 * ((‖q‖ - (c / cStar) * ‖y0‖) + (‖z‖ - (c / cStar) * ‖y0‖))) -
          η ^ 2 * A_quad_z) / (‖q‖ + ‖z‖) by
      rw [hzq, eq_div_iff hqz_pos.ne', ← hL0_2cy]; field_simp [hqz_pos.ne']; ring]
    have hnum : |η * ((c / cStar) ^ 2 * 2 * (‖y0‖ - y0Par) * wPar +
          L0 * ((‖q‖ - (c / cStar) * ‖y0‖) + (‖z‖ - (c / cStar) * ‖y0‖))) - η ^ 2 * A_quad_z| ≤
        ((c / cStar) ^ 2 * 2 * C_y * R + C_L0 * (C_q0 + C_z0) + (c / cStar) ^ 2 * R ^ 2) *
          η ^ 2 := by
      have h1 : |η * ((c / cStar) ^ 2 * 2 * (‖y0‖ - y0Par) * wPar +
            L0 * ((‖q‖ - (c / cStar) * ‖y0‖) + (‖z‖ - (c / cStar) * ‖y0‖)))| ≤
          η ^ 2 * ((c / cStar) ^ 2 * 2 * C_y * R + C_L0 * (C_q0 + C_z0)) := by
        rw [abs_mul, abs_of_pos hη_pos]
        have h1a : |(c / cStar) ^ 2 * 2 * (‖y0‖ - y0Par) * wPar| ≤
            (c / cStar) ^ 2 * 2 * (C_y * η) * R := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hy0_diff (by positivity)) hwPar
            (abs_nonneg _) (by positivity)
        have h1b : |L0 * ((‖q‖ - (c / cStar) * ‖y0‖) + (‖z‖ - (c / cStar) * ‖y0‖))| ≤
            C_L0 * (C_q0 * η + C_z0 * η) := by
          rw [abs_mul]
          exact mul_le_mul hL0_le ((abs_add_le _ _).trans (add_le_add hq0_diff hz0_diff))
            (abs_nonneg _) (by dsimp only [C_L0]; positivity)
        exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1a h1b))
          hη_pos.le).trans_eq (by ring)
      have h2 : |η ^ 2 * A_quad_z| ≤ η ^ 2 * ((c / cStar) ^ 2 * R ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg η),
          abs_of_nonneg (by dsimp only [A_quad_z]; positivity)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwPar_sq (sq_nonneg _))
          (sq_nonneg _)
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact (abs_div_le_div hqz_pos (mul_pos two_pos hmz_pos) (by linarith) hnum).trans_eq
      (by dsimp only [C_diff2]; ring)
  exact ⟨hy0_ge, hcy0_ge, hz_ge, hq_ge, hqz_diff, hq0_diff, hz0_diff, hzq_exp⟩

/-- Uniform $O(1)$ approximation of `paraxialPSF3DBis` at $(\varphi_c(y_0), y_0 + (\eta^{1/2}
w^\perp, \eta w^\parallel))$ by `speckleKernelBis` on a bounded positive frequency band and
bounded paraxial box. -/
theorem speckleKernelBis_error_le {c cStar ℓ0 wMin wMax yMin yMax R : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hR : 0 ≤ R) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ (y0 w : EuclideanSpace ℝ (Fin 3)),
        ‖rTr η y0‖ ≤ R → axialCoord y0 ∈ Icc yMin yMax →
        ‖transverseProj w‖ ≤ R → |axialCoord w| ≤ R →
          let y := y0 + focalShift η (transverseProj w) (axialCoord w)
          ‖paraxialPSF3DBis η ℓ0 B0set cStar c (pMap c cStar y0) y -
            speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ≤ C := by
  have hwMax : 0 ≤ wMax := hwMin.le.trans hw
  have hB0' : B0set ⊆ Icc 0 wMax := hB0.trans (Icc_subset_Icc hwMin.le le_rfl)
  rcases speckle_geom_expansions hc hcStar hyMin hR with
    ⟨C_qz, C_q0, C_z0, C_diff2, hC_qz, hC_q0, hC_z0, hC_diff2, hgeom⟩
  let η0 := min (1 : ℝ) (yMin / (2 * (R + 1))); let mz := (c / cStar) * (yMin / 2)
  let C_phase := 2 * wMax / c * C_diff2 +
    wMax / c * |1 - (cStar / c) ^ 2| * (c / cStar) ^ 4 * (4 * R ^ 2) * (C_q0 / mz ^ 2)
  let C_xi1 := wMax * ℓ0 / c * (c / cStar) ^ 2 * (C_z0 / mz ^ 2 * R + C_q0 / mz ^ 2 * (2 * R))
  let C_xi2 := wMax * ℓ0 ^ 2 / c * (C_z0 / mz ^ 2 + (c / cStar) ^ 2 * (C_q0 / mz ^ 2))
  let C_G := 4 * (2 * C_xi1 + C_xi2); let M_D := (c / cStar) * (16 * Real.pi ^ 2 * mz ^ 2)⁻¹
  let C_D := (c / cStar) * (16 * Real.pi ^ 2 * mz ^ 3)⁻¹ * C_qz
  let C_term := 16 * (2 * M_D * C_D) + M_D ^ 2 * (16 * C_phase + 8 * C_G)
  let C := wMax ^ 3 * ℓ0 ^ 4 * C_term
  have hmz_pos : 0 < mz := by dsimp only [mz]; positivity
  have hcc : 0 ≤ c / cStar := (div_pos hc hcStar).le
  refine ⟨C, η0, by positivity, lt_min one_pos (by positivity),
    fun η hη y0 w hy0Perp hy0A hwPerp hwPar ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  let y0Perp := rTr η y0; let wPerp := transverseProj w; let wPar := axialCoord w
  let y1 := y0 + focalShift η wPerp wPar; let z := pMap c cStar y0; let q := pMap c cStar y1
  let L0 := (c / cStar) ^ 3 * ⟪wPerp, y0Perp⟫_ℝ / ‖y0‖ +
    (c / cStar) ^ 3 * ‖wPerp‖ ^ 2 / (2 * ‖y0‖) + (c / cStar) * wPar
  rcases hgeom η hη y0 w hy0Perp hy0A.1 hwPerp hwPar with
    ⟨hy0_ge, hcy0_ge, hz_ge, hq_ge, hqz_diff, hq0_diff, hz0_diff, hzq_exp⟩
  have hy0_pos : 0 < ‖y0‖ := hyMin.trans_le hy0_ge
  have hz_pos : 0 < ‖z‖ := hmz_pos.trans_le hz_ge; have hq_pos : 0 < ‖q‖ := hmz_pos.trans_le hq_ge
  have hy0_eq := eq_paraxialPt_rescaled hη_pos y0; have hy_eq := add_focalShift_eq hη_pos y0 w
  have hrTr_z : rTr η z = (c / cStar) ^ 2 • y0Perp := by
    dsimp only [z]
    conv_lhs => rw [hy0_eq, paraxialMap_paraxialPt, rescaledTransverse_paraxialPt hη_pos]
  have hrTr_q : rTr η q = (c / cStar) ^ 2 • (y0Perp + wPerp) := by
    dsimp only [q, y1]; rw [hy_eq, paraxialMap_paraxialPt, rescaledTransverse_paraxialPt hη_pos]
  let D_psf := (c / cStar) * (16 * Real.pi ^ 2 * ‖z‖ * ‖q‖)⁻¹
  let D_0 := (c / cStar) * (16 * Real.pi ^ 2 * ‖z‖ ^ 2)⁻¹
  have hden0 : 16 * Real.pi ^ 2 * mz ^ 2 ≤ 16 * Real.pi ^ 2 * ‖z‖ * ‖q‖ := by
    rw [mul_assoc (16 * Real.pi ^ 2) ‖z‖ ‖q‖, show mz ^ 2 = mz * mz by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hz_ge hq_ge hmz_pos.le (norm_nonneg _)) (by positivity)
  have hD_psf_le : D_psf ≤ M_D := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden0) hcc
  have hD0_le : D_0 ≤ M_D := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmz_pos.le hz_ge 2) (by positivity))) hcc
  have hD_sq_diff : |D_psf ^ 2 - D_0 ^ 2| ≤ 2 * M_D * C_D * η := by
    have hD_diff : |D_psf - D_0| ≤ C_D * η := by
      have hden : 16 * Real.pi ^ 2 * mz ^ 3 ≤ 16 * Real.pi ^ 2 * ‖z‖ ^ 2 * ‖q‖ := by
        rw [mul_assoc (16 * Real.pi ^ 2) (‖z‖ ^ 2) ‖q‖, show mz ^ 3 = mz ^ 2 * mz by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ hmz_pos.le hz_ge 2) hq_ge hmz_pos.le (by positivity))
          (by positivity)
      have hnumD : |(c / cStar) * (‖z‖ - ‖q‖)| ≤ (c / cStar) * (C_qz * η) := by
        rw [abs_mul, abs_of_nonneg hcc, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hqz_diff hcc
      rw [show D_psf - D_0 = (c / cStar) * (‖z‖ - ‖q‖) / (16 * Real.pi ^ 2 * ‖z‖ ^ 2 * ‖q‖) by
        dsimp only [D_psf, D_0]; field_simp [Real.pi_ne_zero, hz_pos.ne', hq_pos.ne']]
      exact (abs_div_le_div (by positivity) (by positivity : 0 < 16 * Real.pi ^ 2 * mz ^ 3)
        hden hnumD).trans_eq (by dsimp only [C_D]; ring)
    rw [show D_psf ^ 2 - D_0 ^ 2 = (D_psf - D_0) * (D_psf + D_0) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ D_psf + D_0 by dsimp only [D_psf, D_0]; positivity)]
    exact (mul_le_mul hD_diff (add_le_add hD_psf_le hD0_le) (by positivity)
      (by positivity)).trans_eq (by ring)
  let E_psf : ℝ → ℂ := fun ω ↦ cexp (cI * ((2 * ω / (η * c) * (‖z‖ - ‖q‖) : ℝ) : ℂ)) *
    cexp (cI * ((ω / c * (1 - (cStar / c) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖) : ℝ) : ℂ))
  let E_0 : ℝ → ℂ := fun ω ↦
    cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ⟪wPerp, y0Perp⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((2 * ω / cStar * wPar : ℝ) : ℂ)) *
    cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ‖wPerp‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) * (‖y0Perp + wPerp‖ ^ 2 / ‖y0‖) : ℝ) : ℂ))
  let G_psf : ℝ → ℂ := fun ω ↦ fresnelAperture
    ((ω * ℓ0 / c) • (‖z‖⁻¹ • rTr η z - ‖q‖⁻¹ • rTr η q))
    (ω * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖q‖))
  let G_0 : ℝ → ℂ := fun ω ↦ fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp)
    (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))
  have hpsf_eq : paraxialPSF3DBis η ℓ0 B0set cStar c z y1 = ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) *
      ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf ω * G_psf ω ^ 2 := by
    rw [paraxialPSF3DBis_apply, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [D_psf, E_psf, G_psf, q]; push_cast; ring
  have h0_eq : speckleKernelBis η ℓ0 B0set cStar c y0 w = ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) *
      ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 ω * G_0 ω ^ 2 := by
    rw [speckleKernelBis_apply, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [D_0, E_0, G_0, z, y0Perp, wPerp, wPar]; push_cast; ring
  have hcontG_psf : Continuous G_psf :=
    continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)
  have hcontG_0 : Continuous G_0 := continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)
  have hpsf_int : IntegrableOn
      (fun ω ↦ ((ω ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf ω * G_psf ω ^ 2) B0set :=
    integrableOn_B0set_of_continuous hB0' (by fun_prop)
  have h0_int : IntegrableOn
      (fun ω ↦ ((ω ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 ω * G_0 ω ^ 2) B0set :=
    integrableOn_B0set_of_continuous hB0' (by fun_prop)
  change ‖paraxialPSF3DBis η ℓ0 B0set cStar c z y1 - speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ≤ C
  rw [hpsf_eq, h0_eq, ← mul_sub, ← integral_sub hpsf_int h0_int,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_B0set_le hB0' hwMax
    (C := wMax ^ 2 * C_term * η) (by positivity) fun ω hω ↦ ?_) (by positivity)).trans_eq
    (by dsimp only [C]; field_simp [hη_pos.ne'])
  rcases hB0' hω with ⟨hω0, hωMax⟩
  have hE_psf_eq : E_psf ω = cexp (cI * ((2 * ω / (η * c) * (‖z‖ - ‖q‖) +
      ω / c * (1 - (cStar / c) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖) : ℝ) : ℂ)) := by
    dsimp only [E_psf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE_0_eq : E_0 ω = cexp (cI * ((-2 * ω / c * L0 +
      ω / cStar * ((c / cStar) ^ 2 - 1) * (‖y0Perp + wPerp‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) := by
    dsimp only [E_0]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [L0]; push_cast; field_simp [hc.ne', hcStar.ne', hy0_pos.ne']; ring
  have hq_inv := (abs_inv_sub_inv_le hmz_pos hq_ge hcy0_ge).trans
    (div_le_div_of_nonneg_right hq0_diff (by positivity))
  have hz_inv := (abs_inv_sub_inv_le hmz_pos hz_ge hcy0_ge).trans
    (div_le_div_of_nonneg_right hz0_diff (by positivity))
  have hperp2 : ‖y0Perp + wPerp‖ ≤ 2 * R := (norm_add_le _ _).trans (by linarith)
  have hE_diff : ‖E_psf ω - E_0 ω‖ ≤ C_phase * η := by
    rw [hE_psf_eq, hE_0_eq]; refine (norm_cexp_I_mul_sub_le _ _).trans ?_
    rw [show 2 * ω / (η * c) * (‖z‖ - ‖q‖) +
        ω / c * (1 - (cStar / c) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖) -
        (-2 * ω / c * L0 + ω / cStar * ((c / cStar) ^ 2 - 1) * (‖y0Perp + wPerp‖ ^ 2 / ‖y0‖)) =
        2 * ω / (η * c) * ((‖z‖ - ‖q‖) - (-η * L0)) + ω / c * (1 - (cStar / c) ^ 2) *
          (c / cStar) ^ 4 * ‖y0Perp + wPerp‖ ^ 2 * (‖q‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹) by
      rw [hrTr_q, norm_smul, Real.norm_of_nonneg (sq_nonneg (c / cStar)), mul_pow]
      field_simp [hη_pos.ne', hc.ne', hcStar.ne', hq_pos.ne', hy0_pos.ne']; ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : |2 * ω / (η * c) * ((‖z‖ - ‖q‖) - (-η * L0))| ≤ 2 * wMax / c * C_diff2 * η := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hωMax (by positivity)) (by positivity)) hzq_exp (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [hη_pos.ne', hc.ne'])
    have hperp2_sq : ‖y0Perp + wPerp‖ ^ 2 ≤ 4 * R ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hperp2 2).trans_eq (by ring)
    have h2 : |ω / c * (1 - (cStar / c) ^ 2) * (c / cStar) ^ 4 * ‖y0Perp + wPerp‖ ^ 2 *
          (‖q‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹)| ≤
        wMax / c * |1 - (cStar / c) ^ 2| * (c / cStar) ^ 4 * (4 * R ^ 2) *
          (C_q0 / mz ^ 2) * η := by
      simp only [abs_mul]; rw [abs_of_nonneg (div_nonneg hω0 hc.le),
        abs_of_nonneg (pow_nonneg hcc 4), abs_of_nonneg (sq_nonneg ‖y0Perp + wPerp‖)]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hωMax hc.le) (by positivity)) (by positivity)) hperp2_sq
        (sq_nonneg _) (by positivity)) hq_inv (abs_nonneg _) (by positivity)).trans_eq (by ring)
    dsimp only [C_phase]; linarith
  have hG_diff : ‖G_psf ω - G_0 ω‖ ≤ C_G * η := by
    dsimp only [G_psf, G_0]; rw [← fresnelAperture_neg_fst ((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp)]
    refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
    have h1 : ‖(ω * ℓ0 / c) • (‖z‖⁻¹ • rTr η z - ‖q‖⁻¹ • rTr η q) -
        -((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp)‖ ≤ C_xi1 * η := by
      rw [show (ω * ℓ0 / c) • (‖z‖⁻¹ • rTr η z - ‖q‖⁻¹ • rTr η q) -
          -((ω * ℓ0 / (cStar * ‖y0‖)) • wPerp) = (ω * ℓ0 / c * (c / cStar) ^ 2) •
            ((‖z‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹) • y0Perp -
              (‖q‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹) • (y0Perp + wPerp)) by
        rw [hrTr_z, hrTr_q]; ext i
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hc.ne', hcStar.ne', hy0_pos.ne']; ring,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hωMax hℓ0.le) hc.le) (by positivity))
        (add_le_add (mul_le_mul hz_inv hy0Perp (norm_nonneg _) (by positivity))
          (mul_le_mul hq_inv hperp2 (norm_nonneg _) (by positivity)))
        (by positivity) (by positivity)).trans_eq (by dsimp only [C_xi1]; ring)
    have h2 : |ω * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖q‖) -
        ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)| ≤ C_xi2 * η := by
      rw [show ω * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖q‖) -
          ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1) = ω * ℓ0 ^ 2 / c *
            ((‖z‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹) -
              (c / cStar) ^ 2 * (‖q‖⁻¹ - ((c / cStar) * ‖y0‖)⁻¹)) by
        field_simp [hc.ne', hcStar.ne', hy0_pos.ne', hz_pos.ne', hq_pos.ne']; ring,
        abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (c / cStar))]
      exact (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hωMax (sq_nonneg ℓ0)) hc.le)
        (add_le_add hz_inv (mul_le_mul_of_nonneg_left hq_inv (sq_nonneg _)))
        (by positivity) (by positivity)).trans_eq (by dsimp only [C_xi2]; ring)
    dsimp only [C_G]; linarith
  have hE1 : ‖E_psf ω‖ = 1 := by rw [hE_psf_eq, norm_cexp_I]
  have hE2 : ‖E_0 ω‖ = 1 := by rw [hE_0_eq, norm_cexp_I]
  have hG1 : ‖G_psf ω‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
  have hG2 : ‖G_0 ω‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
  exact (integrand_diff_le_of_bounds hω0 hωMax hη_pos.le (by dsimp only [D_0]; positivity) hD0_le
    (by dsimp only [C_D]; positivity) (by dsimp only [C_phase]; positivity)
    (by dsimp only [C_G]; positivity) hE1 hE2 hG1 hG2 hD_sq_diff hE_diff hG_diff).trans_eq
    (by dsimp only [C_term])

/-- Combined uniform $O(1)$ approximation of `pointSpreadFunction3D` by `speckleKernelBis` at
$(\varphi_c(y_0), y_0 + (\eta^{1/2} w^\perp, \eta w^\parallel))$, combining `lem_psf_paraxial_bis`
and `speckleKernelBis_error_le`. -/
theorem pointSpreadFunction3D_sub_speckleKernelBis_le {c cStar ℓ0 wMin wMax yMin yMax R : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hR : 0 ≤ R) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ (y0 w : EuclideanSpace ℝ (Fin 3)),
        ‖rTr η y0‖ ≤ R → axialCoord y0 ∈ Icc yMin yMax →
        ‖transverseProj w‖ ≤ R → |axialCoord w| ≤ R →
          let y := y0 + focalShift η (transverseProj w) (axialCoord w)
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun ω ↦ ω / η) '' B0set) cStar c
              (pMap c cStar y0) y -
            speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ≤ C := by
  let R' := max ((c / cStar) ^ 2 * R) (2 * R)
  rcases lem_psf_paraxial_bis (yMin := yMin / 2) (yMax := yMax + R) (zMin := (c / cStar) * yMin)
      (zMax := (c / cStar) * yMax) (R := R') hc hcStar hℓ0 hwMin hw hB0 (by positivity)
      (by positivity) (le_max_of_le_right (by positivity)) with ⟨C1, η1, hC1, hη1, hpar⟩
  rcases speckleKernelBis_error_le (yMax := yMax) hc hcStar hℓ0 hwMin hw hB0 hyMin hR with
    ⟨C2, η2, hC2, hη2, hker⟩
  let η0 := min (min η1 η2) (min 1 (yMin / (2 * (R + 1))))
  refine ⟨C1 + C2, η0, add_nonneg hC1 hC2,
    lt_min (lt_min hη1 hη2) (lt_min one_pos (by positivity)),
    fun η hη y0 w hy0P hy0A hwP hwA ↦ ?_⟩
  have hη1' : η ∈ Ioo 0 η1 := ⟨hη.1, hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hη2' : η ∈ Ioo 0 η2 := ⟨hη.1, hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hη_lt1 : η < 1 := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy0_eq := eq_paraxialPt_rescaled hη.1 y0; have hy_eq := add_focalShift_eq hη.1 y0 w
  have hz_eq : pMap c cStar y0 =
      paraxialPt η ((c / cStar) ^ 2 • rTr η y0) ((c / cStar) * axialCoord y0) := by
    conv_lhs => rw [hy0_eq, paraxialMap_paraxialPt]
  have hzP : ‖(c / cStar) ^ 2 • rTr η y0‖ ≤ R' := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hy0P (sq_nonneg _)).trans (le_max_left _ _)
  have hyP : ‖rTr η y0 + transverseProj w‖ ≤ R' :=
    (norm_add_le _ _).trans (by linarith [le_max_right ((c / cStar) ^ 2 * R) (2 * R)])
  have hyA : axialCoord y0 + η * axialCoord w ∈ Icc (yMin / 2) (yMax + R) := by
    have hlt : η * (R + 1) < yMin / 2 := by
      rw [← lt_div_iff₀ (by positivity : 0 < R + 1)]
      simpa [div_div] using hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by nlinarith [hy0A.1, hη.1, (abs_le.mp hwA).1],
      by nlinarith [hy0A.2, hη.1, hη_lt1, hR, (abs_le.mp hwA).2]⟩
  have hcc : 0 ≤ c / cStar := (div_pos hc hcStar).le
  have h1 := hpar η hη1' (rTr η y0 + transverseProj w) ((c / cStar) ^ 2 • rTr η y0)
    (axialCoord y0 + η * axialCoord w) ((c / cStar) * axialCoord y0) hyP hzP hyA
    ⟨mul_le_mul_of_nonneg_left hy0A.1 hcc, mul_le_mul_of_nonneg_left hy0A.2 hcc⟩
  rw [← hz_eq, ← hy_eq] at h1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (paraxialPSF3DBis η ℓ0 B0set cStar c
    (pMap c cStar y0) (y0 + focalShift η (transverseProj w) (axialCoord w))) _).trans
    (add_le_add h1 (hker η hη2' y0 w hy0P hy0A hwP hwA))

/-! ### 2. Change of Variables for the Rescaled Dual Focal Spot -/

/-- Continuous linear equivalence $w \mapsto (\eta^{1/2} w^\perp, \eta w^\parallel)$ on
$\mathbb{R}^{d+1}$ for $\eta > 0$. -/
def focalShiftEquiv {d : ℕ} {η : ℝ} (hη : 0 < η) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ focalShift η (transverseProj w) (axialCoord w)
      map_add' := fun _ _ ↦ by simp [focalShift_apply, smul_add, mul_add, fromTransverseAxial_add]
      map_smul' := fun a _ ↦ by
        simp [focalShift_apply, smul_comm (Real.sqrt η) a, mul_left_comm η a,
          fromTransverseAxial_smul]
      invFun := fun y ↦
        fromTransverseAxial ((Real.sqrt η)⁻¹ • transverseProj y) (η⁻¹ * axialCoord y)
      left_inv := fun _ ↦ by
        simp [focalShift_apply, inv_smul_smul₀ (Real.sqrt_ne_zero'.mpr hη),
          inv_mul_cancel_left₀ hη.ne']
      right_inv := fun _ ↦ by
        simp [focalShift_apply, smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr hη),
          mul_inv_cancel_left₀ hη.ne'] }

/-- Forward evaluation of `focalShiftEquiv`. -/
@[simp, grind =] theorem focalShiftEquiv_apply {d : ℕ} {η : ℝ} (hη : 0 < η)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    focalShiftEquiv hη w = focalShift η (transverseProj w) (axialCoord w) := by
  rw [focalShiftEquiv]; rfl

/-- Determinant of `focalShiftEquiv`: $\det(\cdot) = (\eta^{1/2})^d \eta$. -/
theorem det_focalShiftEquiv {d : ℕ} {η : ℝ} (hη : 0 < η) :
    LinearMap.det ((focalShiftEquiv (d := d) hη).toLinearMap) = (Real.sqrt η) ^ d * η := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (focalShiftEquiv (d := d) hη).toLinearMap =
      Matrix.diagonal (Fin.snoc (fun _ : Fin d ↦ Real.sqrt η) η) := by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change focalShiftEquiv hη (EuclideanSpace.single j 1) i = _
    rw [focalShiftEquiv_apply, focalShift_apply]
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;>
      simp [Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _), axialCoord_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_castSucc]; simp

private def focalShiftAffineMeasEquiv {η : ℝ} (hη : 0 < η) (y0 : E3) : E3 ≃ᵐ E3 :=
  (focalShiftEquiv (d := 2) hη).toHomeomorph.toMeasurableEquiv.trans
    (Homeomorph.addLeft y0).toMeasurableEquiv

private lemma focalShiftAffineMeasEquiv_apply {η : ℝ} (hη : 0 < η) (y0 w : E3) :
    focalShiftAffineMeasEquiv hη y0 w = y0 + focalShift η (transverseProj w) (axialCoord w) := by
  rw [focalShiftAffineMeasEquiv]; rfl

private lemma map_restrict_focalShift_affine {η : ℝ} (hη : 0 < η) (y0 : E3) (S : Set E3) :
    Measure.map (focalShiftAffineMeasEquiv hη y0) (volume.restrict (rescaledDualSpot η y0 S)) =
      ENNReal.ofReal (η ^ 2)⁻¹ • volume.restrict S := by
  let eLin : E3 ≃ᵐ E3 := (focalShiftEquiv (d := 2) hη).toHomeomorph.toMeasurableEquiv
  let eTr : E3 ≃ᵐ E3 := (Homeomorph.addLeft y0).toMeasurableEquiv
  let e := focalShiftAffineMeasEquiv hη y0
  have he_pre : e ⁻¹' S = rescaledDualSpot η y0 S := by
    ext w; simp [e, focalShiftAffineMeasEquiv_apply, mem_rescaledDualSpot_iff]
  have hdet3 : LinearMap.det (focalShiftEquiv (d := 2) hη).toLinearMap = η ^ 2 := by
    rw [det_focalShiftEquiv, Real.sq_sqrt hη.le, sq]
  have hmap_lin : Measure.map eLin volume = ENNReal.ofReal (η ^ 2)⁻¹ • volume := by
    change Measure.map (focalShiftEquiv (d := 2) hη).toLinearMap volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E3))
      (by rw [hdet3]; positivity), hdet3, abs_inv, abs_of_pos (sq_pos_of_pos hη)]
  have hmap_e : Measure.map e volume = ENNReal.ofReal (η ^ 2)⁻¹ • volume := by
    change Measure.map (eTr ∘ eLin) volume = _
    rw [← Measure.map_map eTr.measurable eLin.measurable, hmap_lin,
      Measure.map_smul _ eTr.measurable.aemeasurable]
    congr 1; exact (measurePreserving_add_left (volume : Measure E3) y0).map_eq
  ext A hA
  rw [e.map_apply, Measure.restrict_apply (e.measurable hA), ← he_pre,
    show e ⁻¹' A ∩ e ⁻¹' S = e ⁻¹' (A ∩ S) from rfl, ← e.map_apply, hmap_e]
  simp only [smul_apply, Measure.restrict_apply hA, smul_eq_mul]

/-- Exact change-of-variables formula for the anisotropic focal-spot transformation
$w \mapsto y_0 + (\eta^{1/2} w^\perp, \eta w^\parallel)$ in $\mathbb{R}^3$. -/
theorem volume_preserving_focalShift_jacobian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {η : ℝ} (hη : 0 < η) (y0 : EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → F) :
    ∫ y in S, f y =
      η ^ 2 • ∫ w in rescaledDualSpot η y0 S,
        f (y0 + focalShift η (transverseProj w) (axialCoord w)) := by
  let e := focalShiftAffineMeasEquiv hη y0
  have hmap := e.measurableEmbedding.integral_map
    (μ := volume.restrict (rescaledDualSpot η y0 S)) f
  rw [map_restrict_focalShift_affine hη y0 S, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg η))] at hmap
  have heq := congrArg (η ^ 2 • ·) hmap
  rw [smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hη).ne', one_smul] at heq
  simpa only [e, focalShiftAffineMeasEquiv_apply] using heq

/-! ### 3. Repaired Speckle Imaging Expansion (`prop:imagingspeckle`) -/

private lemma measurable_hg3 {α : Type*} [MeasurableSpace α] {k : α → ℝ} {x y : α → E3}
    (hk : Measurable k) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a ↦ HelmholtzPDE.helmholtzGreen3D (k a) (x a) (y a)) := by
  have heq : (fun a ↦ HelmholtzPDE.helmholtzGreen3D (k a) (x a) (y a)) = fun a ↦
      cexp (cI * (k a : ℂ) * (‖x a - y a‖ : ℂ)) / (4 * (Real.pi : ℂ) * (‖x a - y a‖ : ℂ)) := by
    ext a; by_cases h : x a = y a <;> simp [h, HelmholtzPDE.helmholtzGreen3D_eq_of_ne]
  rw [heq]; fun_prop

private lemma stronglyMeasurable_pointSpreadFunction3D (ℓ : ℝ) (Bset : Set ℝ) (cStar c : ℝ)
    (z : E3) : StronglyMeasurable (pointSpreadFunction3D ℓ Bset cStar c z) := by
  have hpe : Measurable (probeEmbed (d := 2)) := (isometry_probeEmbed 2).continuous.measurable
  let g1 : (ℝ × E3) × E2 → ℂ := fun p ↦ HelmholtzPDE.helmholtzGreen3D (p.1.1 / c) z
    (probeEmbed p.2) * starRingEnd ℂ (HelmholtzPDE.helmholtzGreen3D (p.1.1 / cStar) p.1.2
    (probeEmbed p.2))
  have hg1 : Measurable g1 :=
    (measurable_hg3 (measurable_fst.fst.div_const c) measurable_const
      (hpe.comp measurable_snd)).mul (Complex.continuous_conj.measurable.comp
      (measurable_hg3 (measurable_fst.fst.div_const cStar) measurable_fst.snd
        (hpe.comp measurable_snd)))
  have hq : Measurable (fun q : ℝ × E3 ↦ ((q.1 ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_fst.pow_const 2)
  have hpsf_eq : pointSpreadFunction3D ℓ Bset cStar c z = fun y ↦
      ∫ ω, (((ω ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 ℓ, g1 ((ω, y), xr)) ^ 2)
        ∂(volume.restrict Bset) := by ext y; rw [pointSpreadFunction3D_apply]
  rw [hpsf_eq]
  exact (hq.stronglyMeasurable.mul
    ((hg1.stronglyMeasurable.integral_prod_right').pow 2)).integral_prod_left'

private lemma continuous_speckleKernelBis {η ℓ0 cStar c wMax : ℝ} {B0set : Set ℝ}
    (hB0 : B0set ⊆ Icc 0 wMax) (y0 : E3) :
    Continuous (fun w ↦ speckleKernelBis η ℓ0 B0set cStar c y0 w) := by
  have _ : IsFiniteMeasure (volume.restrict B0set) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hB0).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
  have htr : Continuous (transverseProj (d := 2)) := by
    rw [show (transverseProj (d := 2)) = _ from funext transverseProj_def]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.castSucc)
  have hax : Continuous (axialCoord (d := 2)) := by
    rw [axialCoord_def]; exact PiLp.continuous_apply 2 _ (Fin.last 2)
  let F : E3 → ℝ → ℂ := fun w ω ↦ ((ω ^ 2 : ℝ) : ℂ) *
    cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
      ⟪transverseProj w, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
    cexp (-cI * ((2 * ω / cStar * axialCoord w : ℝ) : ℂ)) *
    cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 * ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
    cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
      (‖rTr η y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
    fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • transverseProj w)
      (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2
  have hG : Continuous (fun p : E3 × ℝ ↦
      fresnelAperture ((p.2 * ℓ0 / (cStar * ‖y0‖)) • transverseProj p.1)
        (p.2 * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))) :=
    continuous_fresnelAperture_comp (by fun_prop) (by fun_prop)
  have hF : Continuous (fun p : E3 × ℝ ↦ F p.1 p.2) := by dsimp only [F]; fun_prop
  have hneg : ∀ a : ℝ, ‖cexp (-cI * (a : ℂ))‖ = 1 := fun a ↦ by
    rw [show -cI * (a : ℂ) = cI * ((-a : ℝ) : ℂ) by push_cast; ring, norm_cexp_I]
  have hbound : ∀ w : E3, ∀ᵐ ω ∂(volume.restrict B0set), ‖F w ω‖ ≤ 16 * wMax ^ 2 := fun w ↦
    (ae_restrict_of_ae_restrict_of_subset hB0 (ae_restrict_mem measurableSet_Icc)).mono
      fun ω hω ↦ by
      have hw2 : ‖((ω ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
        exact pow_le_pow_left₀ hω.1 hω.2 2
      have hG2 : ‖fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • transverseProj w)
          (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1))‖ ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fresnelAperture_le (d := 2) _ _) 2).trans_eq
          (by norm_num)
      dsimp only [F]; simp only [norm_mul, norm_pow, norm_cexp_I, hneg, mul_one]
      exact (mul_le_mul hw2 hG2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [speckleKernelBis_def]
  exact continuous_const.mul (continuous_of_dominated
    (fun w ↦ (hF.comp (Continuous.prodMk_right w)).aestronglyMeasurable)
    hbound (integrable_const _) (.of_forall fun ω ↦ hF.comp (Continuous.prodMk_left ω)))

/-- **Repaired Proposition `prop:imagingspeckle` (`L895--931`)**: quantitative expansion of the
imaging functional $I^c(\varphi_c(y_0))$ over the rescaled dual focal spot
$\Upsilon(\mathcal{D}_\delta^c(y_0))$ in the paraxial speckle regime, retaining the $O(\delta)$
dual-spot truncation remainder and the uniform $O(\eta^2)$ PSF expansion remainder. -/
theorem prop_imaging_speckle {c cStar ℓ0 wMin wMax yMin yMax R : ℝ} {B0set : Set ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hR : 0 ≤ R) :
    ∃ C' η0 : ℝ, 0 ≤ C' ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ {D Ω : Set (EuclideanSpace ℝ (Fin 3))} {nEps : EuclideanSpace ℝ (Fin 3) → ℝ}
        {nStar M δ : ℝ} {y0 : EuclideanSpace ℝ (Fin 3)},
        MeasurableSet D → AEStronglyMeasurable nEps (volume.restrict D) →
        (∀ y ∈ D, |nEps y - nStar| ≤ M) →
        ‖rTr η y0‖ ≤ R → axialCoord y0 ∈ Icc yMin yMax →
        IsDualFocalSpot3D D (Real.sqrt η * ℓ0) ((fun ω ↦ ω / η) '' B0set) cStar c δ
          (pMap c cStar y0) Ω →
        rescaledDualSpot η y0 (D ∩ closure Ω) ⊆ closedBall 0 R →
          ‖(∫ y in D, ((nEps y - nStar : ℝ) : ℂ) *
              pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun ω ↦ ω / η) '' B0set) cStar c
                (pMap c cStar y0) y) -
            ((η ^ 2 : ℝ) : ℂ) * ∫ w in rescaledDualSpot η y0 (D ∩ closure Ω),
              ((nEps (y0 + focalShift η (transverseProj w) (axialCoord w)) - nStar : ℝ) : ℂ) *
                speckleKernelBis η ℓ0 B0set cStar c y0 w‖ ≤
            M * δ * (∫ y in D, ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
                ((fun ω ↦ ω / η) '' B0set) cStar c (pMap c cStar y0) y‖) +
              M * C' * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) * η ^ 2 := by
  rcases pointSpreadFunction3D_sub_speckleKernelBis_le (yMax := yMax)
      hc hcStar hℓ0 hwMin hw hB0 hyMin hR with ⟨C', η0, hC', hη0, hker⟩
  refine ⟨C', η0, hC', hη0,
    fun η hη {D Ω nEps nStar M δ y0} hD_meas hn_meas hn_bdd hy0P hy0A hspot hS_sub ↦ ?_⟩
  let Bset := (fun ω ↦ ω / η) '' B0set; let S := D ∩ closure Ω
  let psf := pointSpreadFunction3D (Real.sqrt η * ℓ0) Bset cStar c (pMap c cStar y0)
  let ker := speckleKernelBis η ℓ0 B0set cStar c y0
  let S_res := rescaledDualSpot η y0 S; let e := focalShiftAffineMeasEquiv hη.1 y0
  let f : E3 → ℂ := fun y ↦ ((nEps y - nStar : ℝ) : ℂ) * psf y
  let g : E3 → ℂ := fun w ↦ ((nEps (e w) - nStar : ℝ) : ℂ) * ker w
  rw [isDualFocalSpot3D_iff] at hspot
  have hI_pos : 0 < ∫ y in D, ‖psf y‖ := by
    have hδ := (integral_nonneg fun _ ↦ norm_nonneg _).trans_lt hspot.2
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ norm_nonneg _) fun h ↦ ?_
    rw [← h, mul_zero] at hδ; exact lt_irrefl _ hδ
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, setIntegral_empty] at hI_pos; simp at hI_pos
  have hM : 0 ≤ M := let ⟨y, hy⟩ := hD_ne; (abs_nonneg _).trans (hn_bdd y hy)
  have hpsf_norm_int : IntegrableOn (fun y ↦ ‖psf y‖) D := by_contra fun h ↦ by
    have := integral_undef h; linarith
  have hpsf_sm : StronglyMeasurable psf :=
    stronglyMeasurable_pointSpreadFunction3D (Real.sqrt η * ℓ0) Bset cStar c (pMap c cStar y0)
  have hf_int : IntegrableOn f D :=
    ((integrable_norm_iff hpsf_sm.aestronglyMeasurable).mp hpsf_norm_int).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hn_meas.sub aestronglyMeasurable_const))
      ((ae_restrict_mem hD_meas).mono fun y hy ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd y hy)
  have hsplit := integral_inter_add_sdiff (t := closure Ω) isClosed_closure.measurableSet hf_int
  have hjac := volume_preserving_focalShift_jacobian hη.1 y0 S f
  rw [Complex.real_smul] at hjac; simp only [← focalShiftAffineMeasEquiv_apply hη.1 y0] at hjac
  have hS_res_meas : MeasurableSet S_res := by
    rw [show S_res = e ⁻¹' S by
      ext w; simp [S_res, e, focalShiftAffineMeasEquiv_apply, mem_rescaledDualSpot_iff]]
    exact e.measurable (hD_meas.inter isClosed_closure.measurableSet)
  have hS_res_lt : volume S_res < ⊤ := (measure_mono hS_sub).trans_lt measure_closedBall_lt_top
  have _ : IsFiniteMeasure (volume.restrict S_res) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_res_lt⟩
  have hker_cont : Continuous ker :=
    continuous_speckleKernelBis (hB0.trans (Icc_subset_Icc hwMin.le le_rfl)) y0
  rcases (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
    hker_cont.continuousOn with ⟨K, hK⟩
  have hn_e_meas : AEStronglyMeasurable (fun w ↦ nEps (e w)) (volume.restrict S_res) := by
    have h1 := (hn_meas.mono_measure (Measure.restrict_mono (inter_subset_left : S ⊆ D)
      le_rfl)).smul_measure (ENNReal.ofReal (η ^ 2)⁻¹)
    rw [← map_restrict_focalShift_affine hη.1 y0 S] at h1; exact h1.comp_measurable e.measurable
  have hn_sub_e_meas : AEStronglyMeasurable (fun w ↦ ((nEps (e w) - nStar : ℝ) : ℂ))
      (volume.restrict S_res) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hn_e_meas.sub aestronglyMeasurable_const)
  have hn_bd : ∀ w ∈ S_res, ‖((nEps (e w) - nStar : ℝ) : ℂ)‖ ≤ M := fun w hw ↦ by
    have hm := mem_rescaledDualSpot_iff.mp hw
    rw [← focalShiftAffineMeasEquiv_apply hη.1 y0 w] at hm
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hn_bdd (e w) hm.1
  have hdiff_res : ∀ w ∈ S_res, ‖psf (e w) - ker w‖ ≤ C' := fun w hw ↦
    have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hS_sub hw)
    hker η hη y0 w hy0P hy0A ((norm_transverseProj_le w).trans hwR)
      ((abs_axialCoord_le w).trans hwR)
  have hfe_int : Integrable (fun w ↦ f (e w)) (volume.restrict S_res) :=
    Integrable.of_bound
      (hn_sub_e_meas.mul (hpsf_sm.comp_measurable e.measurable).aestronglyMeasurable)
      (M * (K + C')) ((ae_restrict_mem hS_res_meas).mono fun w hw ↦ by
        have hpsf_bd : ‖psf (e w)‖ ≤ K + C' := by
          simpa [sub_add_cancel, add_comm] using (norm_add_le (psf (e w) - ker w) (ker w)).trans
            (add_le_add (hdiff_res w hw) (hK w (hS_sub hw)))
        rw [norm_mul]; exact mul_le_mul (hn_bd w hw) hpsf_bd (norm_nonneg _) hM)
  have hg_int : Integrable g (volume.restrict S_res) :=
    Integrable.of_bound (hn_sub_e_meas.mul hker_cont.aestronglyMeasurable) (M * K)
      ((ae_restrict_mem hS_res_meas).mono fun w hw ↦ by
        rw [norm_mul]; exact mul_le_mul (hn_bd w hw) (hK w (hS_sub hw)) (norm_nonneg _) hM)
  have heq : (∫ y in D, f y) - ((η ^ 2 : ℝ) : ℂ) * ∫ w in S_res, g w =
      (∫ y in D \ closure Ω, f y) + ((η ^ 2 : ℝ) : ℂ) * ∫ w in S_res, (f (e w) - g w) := by
    rw [← hsplit, hjac, integral_sub hfe_int hg_int]; ring
  have hterm1 : ‖∫ y in D \ closure Ω, f y‖ ≤ M * δ * ∫ y in D, ‖psf y‖ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) ((hpsf_norm_int.mono_set Set.sdiff_subset).const_mul M)
      ((ae_restrict_mem (hD_meas.diff isClosed_closure.measurableSet)).mono fun y hy ↦ by
        dsimp only [f]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hn_bdd y hy.1) (norm_nonneg _))).trans ?_)
    rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hspot.2.le hM).trans_eq (by ring)
  have hterm2 : ‖((η ^ 2 : ℝ) : ℂ) * ∫ w in S_res, (f (e w) - g w)‖ ≤
      M * C' * volume.real (closedBall (0 : E3) R) * η ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg η)]
    have hint2 : ‖∫ w in S_res, (f (e w) - g w)‖ ≤ M * C' * volume.real S_res :=
      norm_setIntegral_le_of_norm_le_const hS_res_lt fun w hw ↦ by
        rw [show f (e w) - g w = ((nEps (e w) - nStar : ℝ) : ℂ) * (psf (e w) - ker w) by
          dsimp only [f, g]; ring, norm_mul]
        exact mul_le_mul (hn_bd w hw) (hdiff_res w hw) (norm_nonneg _) hM
    have hvol : volume.real S_res ≤ volume.real (closedBall (0 : E3) R) :=
      measureReal_mono hS_sub measure_closedBall_lt_top.ne
    exact (mul_le_mul_of_nonneg_left (hint2.trans (mul_le_mul_of_nonneg_left hvol
      (mul_nonneg hM hC'))) (sq_nonneg η)).trans_eq (by ring)
  change ‖(∫ y in D, f y) - ((η ^ 2 : ℝ) : ℂ) * ∫ w in S_res, g w‖ ≤
    M * δ * (∫ y in D, ‖psf y‖) + M * C' * volume.real (closedBall (0 : E3) R) * η ^ 2
  rw [heq]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Equivalent form of `prop_imaging_speckle` with the leading $\eta$ prefactor factored out
front to match `L898` of `article_amsart.tex`. -/
theorem prop_imaging_speckle_factor_eta {c cStar ℓ0 wMin wMax yMin yMax R : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hR : 0 ≤ R) :
    ∃ C' η0 : ℝ, 0 ≤ C' ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ {D Ω : Set (EuclideanSpace ℝ (Fin 3))} {nEps : EuclideanSpace ℝ (Fin 3) → ℝ}
        {nStar M δ : ℝ} {y0 : EuclideanSpace ℝ (Fin 3)},
        MeasurableSet D → AEStronglyMeasurable nEps (volume.restrict D) →
        (∀ y ∈ D, |nEps y - nStar| ≤ M) →
        ‖rTr η y0‖ ≤ R → axialCoord y0 ∈ Icc yMin yMax →
        IsDualFocalSpot3D D (Real.sqrt η * ℓ0) ((fun ω ↦ ω / η) '' B0set) cStar c δ
          (pMap c cStar y0) Ω →
        rescaledDualSpot η y0 (D ∩ closure Ω) ⊆ closedBall 0 R →
          ‖(∫ y in D, ((nEps y - nStar : ℝ) : ℂ) *
              pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun ω ↦ ω / η) '' B0set) cStar c
                (pMap c cStar y0) y) -
            (η : ℂ) * (((c / cStar) ^ 2 * ℓ0 ^ 4 /
                (16 * Real.pi ^ 2 * ‖pMap c cStar y0‖ ^ 2) ^ 2 : ℝ) : ℂ) *
              ∫ w in rescaledDualSpot η y0 (D ∩ closure Ω),
                ((nEps (y0 + focalShift η (transverseProj w) (axialCoord w)) - nStar : ℝ) : ℂ) *
                  ∫ ω in B0set, ((ω ^ 2 : ℝ) : ℂ) *
                    cexp (-cI * ((2 * ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
                      ⟪transverseProj w, rTr η y0⟫_ℝ : ℝ) : ℂ)) *
                    cexp (-cI * ((2 * ω / cStar * axialCoord w : ℝ) : ℂ)) *
                    cexp (-cI * ((ω / (cStar * ‖y0‖) * (c / cStar) ^ 2 *
                      ‖transverseProj w‖ ^ 2 : ℝ) : ℂ)) *
                    cexp (cI * ((ω / cStar * ((c / cStar) ^ 2 - 1) *
                      (‖rTr η y0 + transverseProj w‖ ^ 2 / ‖y0‖) : ℝ) : ℂ)) *
                    fresnelAperture ((ω * ℓ0 / (cStar * ‖y0‖)) • transverseProj w)
                      (ω * ℓ0 ^ 2 / (cStar * ‖y0‖) * ((cStar / c) ^ 2 - 1)) ^ 2‖ ≤
            M * δ * (∫ y in D, ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
                ((fun ω ↦ ω / η) '' B0set) cStar c (pMap c cStar y0) y‖) +
              M * C' * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) * η ^ 2 := by
  rcases prop_imaging_speckle (yMax := yMax) hc hcStar hℓ0 hwMin hw hB0 hyMin hR with
    ⟨C', η0, hC', hη0, hmain⟩
  refine ⟨C', η0, hC', hη0, fun η hη {D Ω nEps nStar M δ y0} hD hn_m hn_b hy0P hy0A hspot hS ↦ ?_⟩
  convert hmain η hη hD hn_m hn_b hy0P hy0A hspot hS using 3
  symm; simp_rw [speckleKernelBis_apply, mul_left_comm _ (((η⁻¹ * (c / cStar) ^ 2 * ℓ0 ^ 4 /
    (16 * Real.pi ^ 2 * ‖pMap c cStar y0‖ ^ 2) ^ 2 : ℝ) : ℂ))]
  rw [integral_const_mul, ← mul_assoc]; congr 1; push_cast; field_simp [hη.1.ne']

end Papers.arxiv_2505_07566
