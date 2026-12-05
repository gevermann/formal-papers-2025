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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Paraxial Point Spread Function and Focusing Analysis

Establishes the sharp local paraxial focal-spot expansions (`cor:DLF`, `eq:PSFDelta`,
`PSFbroadband`) and confocal focusing characterization (`prop:amplitude`, `eq:Fcbroadband`, Fig. 2)
for `arXiv:2505.07566` under standard Lean axioms.

## Main declarations

* `cor_dlf_sharp`, `cor_dlf_orthogonal`, `cor_dlf_narrowband_sharp`: sharp local focal-spot
  expansions around $\varphi_c(y_0)$ (including the missing linear cross phase
  $2 \omega \langle y_0^\perp, \Delta z^\perp \rangle / (y_0^\parallel c^\star)$ and the
  repaired narrowband `Real.sinc` integral).
* `normalizedParaxialTrace`, `normalizedParaxialTrace_def`, `normalizedParaxialTrace_apply`:
  speed-normalized paraxial confocal trace $(c / c^\star)^2 \mathcal{F}_{y_0}^{\mathrm{par}}(c)$.
* `norm_normalizedParaxialTrace_lt_self`: strict global maximum at $c = c^\star$ for
  `normalizedParaxialTrace`.
* `hasDerivAt_norm_sq_paraxialConfocalTrace3D_at`, `exists_lt_norm_paraxialConfocalTrace3D`:
  negative derivative $-(4 / c^\star) \lVert \mathcal{F}_{y_0}(c^\star) \rVert^2$ of the
  unnormalized squared trace at $c^\star$ and strict counterexample $c \in (0, c^\star)$ with
  larger unnormalized amplitude.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 3.3.2 and Section 3.5
(`\label{prop:amplitude}`, Fig. 2).

## Formalization notes

* In `cor:DLF` (`eq:PSFDelta`), the linear cross-term phase
  $\exp(i \frac{2\omega}{y_0^\parallel c^\star} \langle y_0^\perp, \Delta z^\perp \rangle)$ is
  omitted when $y_0^\perp$ and $\Delta z^\perp$ are not orthogonal (`cor_dlf_sharp`,
  `cor_dlf_orthogonal`). In `PSFbroadband`, the `Real.sinc` argument additionally lacks the factor
  of $2$ on $\Delta z^\parallel / c$ and the cross term (`cor_dlf_narrowband_sharp`).
* In `prop:amplitude`, the unnormalized paraxial confocal trace has derivative
  $-(4 / c^\star) \lVert \mathcal{F}_{y_0}(c^\star) \rVert^2 < 0$ at $c = c^\star$
  (`hasDerivAt_norm_sq_paraxialConfocalTrace3D_at`, `exists_lt_norm_paraxialConfocalTrace3D`);
  normalizing by $(c / c^\star)^2$ restores the unique strict maximum at $c^\star$
  (`norm_normalizedParaxialTrace_lt_self`).
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Topology

local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "pInv" => paraxialMapInv
local notation "rTr" => rescaledTransverse

/-! ### 1. Local Focal-Spot Asymptotics (`cor:DLF`, `eq:PSFDelta`, `PSFbroadband`) -/

private lemma norm_cexp_I (a : ℝ) : ‖cexp (cI * (a : ℂ))‖ = 1 := by
  rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]

private lemma norm_paraxialPt_le_of_le_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (vPerp : EuclideanSpace ℝ (Fin 2)) (vPar : ℝ) :
    ‖paraxialPt η vPerp vPar‖ ≤ ‖vPerp‖ + |vPar| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [paraxialPt_apply, norm_sq_fromTransverseAxial, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη0, ← sq_abs vPar]
  nlinarith [sq_nonneg ‖vPerp‖, abs_nonneg vPar, norm_nonneg vPerp]

private def localParaxialPSF3D (η ℓ0 cStar c : ℝ) (B0set : Set ℝ)
    (y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)) (y0Par ΔzPar : ℝ) : ℂ :=
  (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
    ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
      cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ)) *
      fresnelAperture ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
        (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2

private lemma cor_dlf_integrand_diff_le
    {c cStar ℓ0 wMax y0Par ΔzPar η w m ny nq Cy Cq A_lin C_diff2 M_D C_D C_phase C_xi1 C_xi2
      C_G C_term D_psf D_0 : ℝ}
    {y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hy0Par : 0 < y0Par)
    (hm_pos : 0 < m) (hm_le : m ≤ y0Par) (hη_pos : 0 < η) (hny_pos : 0 < ny) (hnq_pos : 0 < nq)
    (hw0 : 0 ≤ w) (hwwMax : w ≤ wMax) (hy_ge : m ≤ ny) (hq_ge : m ≤ nq)
    (hMD_nn : 0 ≤ M_D) (hCD_nn : 0 ≤ C_D)
    (hCphase_nn : 0 ≤ C_phase) (hCG_nn : 0 ≤ C_G)
    (hD0_nn : 0 ≤ D_0) (hD0_le : D_0 ≤ M_D)
    (hy_diff : |ny - y0Par| ≤ Cy * η) (hq_diff : |nq - y0Par| ≤ Cq * η)
    (hqy_exp : |nq - ny - η * (A_lin / (2 * y0Par))| ≤ C_diff2 * η ^ 2)
    (hD_sq_diff : |D_psf ^ 2 - D_0 ^ 2| ≤ 2 * M_D * C_D * η)
    (hA_lin : A_lin = 2 * (cStar / c) ^ 2 * ⟪y0Perp, ΔzPerp⟫_ℝ +
      (cStar / c) ^ 4 * ‖ΔzPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar)
    (hC_phase : C_phase = 2 * wMax / cStar * C_diff2 +
      wMax / cStar * |(c / cStar) ^ 2 - 1| * ‖y0Perp + (cStar / c) ^ 2 • ΔzPerp‖ ^ 2 *
        (Cq / m ^ 2))
    (hC_xi1 : C_xi1 = wMax * ℓ0 / cStar *
      (Cq / m ^ 2 * ‖y0Perp + (cStar / c) ^ 2 • ΔzPerp‖ + Cy / m ^ 2 * ‖y0Perp‖))
    (hC_xi2 : C_xi2 = wMax * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 * (Cq / m ^ 2) + Cy / m ^ 2))
    (hC_G : C_G = 4 * (2 * C_xi1 + C_xi2))
    (hC_term : C_term = 16 * (2 * M_D * C_D) + M_D ^ 2 * (16 * C_phase + 8 * C_G)) :
    let qPerp := y0Perp + (cStar / c) ^ 2 • ΔzPerp
    let E_psf := cexp (cI * ((2 * w / (η * cStar) * (nq - ny) : ℝ) : ℂ)) *
      cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / nq) : ℝ) : ℂ))
    let E_0 :=
      cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
      cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ))
    let G_psf := fresnelAperture ((w * ℓ0 / cStar) • (nq⁻¹ • qPerp - ny⁻¹ • y0Perp))
      (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / nq - 1 / ny))
    let G_0 := fresnelAperture ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
      (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1))
    ‖((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf * G_psf ^ 2 -
      ((w ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 * G_0 ^ 2‖ ≤ wMax ^ 2 * C_term * η := by
  intro qPerp E_psf E_0 G_psf G_0
  have hwMax : 0 ≤ wMax := hw0.trans hwwMax
  have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ wMax ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
    exact pow_le_pow_left₀ hw0 hwwMax 2
  have hE_psf_eq : E_psf = cexp (cI * ((2 * w / (η * cStar) * (nq - ny) +
      w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / nq) : ℝ) : ℂ)) := by
    dsimp only [E_psf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hE_0_eq : E_0 = cexp (cI * ((2 * w / cStar * (A_lin / (2 * y0Par)) +
      w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / y0Par) : ℝ) : ℂ)) := by
    have hq_sq : ‖qPerp‖ ^ 2 = ‖y0Perp‖ ^ 2 + 2 * (cStar / c) ^ 2 * ⟪y0Perp, ΔzPerp⟫_ℝ +
        (cStar / c) ^ 4 * ‖ΔzPerp‖ ^ 2 := by
      dsimp only [qPerp]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      ring
    have harg : w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 +
        2 * w / c * ΔzPar +
        w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 +
        2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ =
        2 * w / cStar * (A_lin / (2 * y0Par)) +
          w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / y0Par) := by
      rw [hq_sq, hA_lin]
      field_simp [hc.ne', hcStar.ne', hy0Par.ne']; ring
    dsimp only [E_0]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ) +
          cI * ((2 * w / c * ΔzPar : ℝ) : ℂ) +
          cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ) +
          cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ) =
          cI * (((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 +
            2 * w / c * ΔzPar +
            w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 +
            2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ)) : ℂ) by push_cast; ring,
      harg]
  have hE_psf_norm : ‖E_psf‖ = 1 := by rw [hE_psf_eq, norm_cexp_I]
  have hE_0_norm : ‖E_0‖ = 1 := by rw [hE_0_eq, norm_cexp_I]
  have hG_psf_norm : ‖G_psf‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
  have hG_0_norm : ‖G_0‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
  have hE_diff : ‖E_psf - E_0‖ ≤ C_phase * η := by
    rw [hE_psf_eq, hE_0_eq]
    refine (norm_cexp_I_mul_sub_le _ _).trans ?_
    have hph : 2 * w / (η * cStar) * (nq - ny) +
        w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / nq) -
        (2 * w / cStar * (A_lin / (2 * y0Par)) +
          w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / y0Par)) =
        2 * w / (η * cStar) * (nq - ny - η * (A_lin / (2 * y0Par))) +
          w / cStar * ((c / cStar) ^ 2 - 1) * ‖qPerp‖ ^ 2 * (nq⁻¹ - y0Par⁻¹) := by
      field_simp [hη_pos.ne', hcStar.ne', hy0Par.ne', hnq_pos.ne']; ring
    rw [hph]
    refine (abs_add_le _ _).trans ?_
    have h1 : |2 * w / (η * cStar) * (nq - ny - η * (A_lin / (2 * y0Par)))| ≤
        2 * wMax / cStar * C_diff2 * η := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hw0)
        (mul_pos hη_pos hcStar).le)]
      calc 2 * w / (η * cStar) * |nq - ny - η * (A_lin / (2 * y0Par))|
          ≤ 2 * wMax / (η * cStar) * (C_diff2 * η ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwwMax
              (by positivity)) (by positivity)) hqy_exp (abs_nonneg _) (by positivity)
        _ = (2 * wMax / cStar * C_diff2 * η) * (η / η) := by ring
        _ = 2 * wMax / cStar * C_diff2 * η := by rw [div_self hη_pos.ne', mul_one]
    have hinv_q := (abs_inv_sub_inv_le hm_pos hq_ge hm_le).trans
      (div_le_div_of_nonneg_right hq_diff (by positivity))
    have h2 : |w / cStar * ((c / cStar) ^ 2 - 1) * ‖qPerp‖ ^ 2 * (nq⁻¹ - y0Par⁻¹)| ≤
        wMax / cStar * |(c / cStar) ^ 2 - 1| * ‖qPerp‖ ^ 2 * (Cq / m ^ 2) * η := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hw0 hcStar.le),
        abs_of_nonneg (sq_nonneg ‖qPerp‖)]
      calc w / cStar * |(c / cStar) ^ 2 - 1| * ‖qPerp‖ ^ 2 * |nq⁻¹ - y0Par⁻¹|
          ≤ wMax / cStar * |(c / cStar) ^ 2 - 1| * ‖qPerp‖ ^ 2 * (Cq * η / m ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hwwMax hcStar.le) (by positivity)) (by positivity))
              hinv_q (abs_nonneg _) (by positivity)
        _ = wMax / cStar * |(c / cStar) ^ 2 - 1| * ‖qPerp‖ ^ 2 * (Cq / m ^ 2) * η := by ring
    rw [hC_phase]; linarith
  have hG_diff : ‖G_psf - G_0‖ ≤ C_G * η := by
    dsimp only [G_psf, G_0]
    refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
    have hq_inv := (abs_inv_sub_inv_le hm_pos hq_ge hm_le).trans
      (div_le_div_of_nonneg_right hq_diff (by positivity))
    have hy_inv := (abs_inv_sub_inv_le hm_pos hy_ge hm_le).trans
      (div_le_div_of_nonneg_right hy_diff (by positivity))
    have hxi1_eq : (w * ℓ0 / cStar) • (nq⁻¹ • qPerp - ny⁻¹ • y0Perp) -
        (w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp =
        (w * ℓ0 / cStar) • ((nq⁻¹ - y0Par⁻¹) • qPerp - (ny⁻¹ - y0Par⁻¹) • y0Perp) := by
      have hq_sub : qPerp - y0Perp = (cStar / c) ^ 2 • ΔzPerp := by dsimp only [qPerp]; abel
      have hsc : w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2 =
          (w * ℓ0 / cStar) * y0Par⁻¹ * (cStar / c) ^ 2 := by ring
      rw [hsc, ← smul_smul, ← smul_smul, ← hq_sub]
      simp only [smul_sub, sub_smul]; abel
    have hxi2_eq : w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / nq - 1 / ny) -
        w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1) =
        w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 * (nq⁻¹ - y0Par⁻¹) - (ny⁻¹ - y0Par⁻¹)) := by
      field_simp [hc.ne', hcStar.ne', hy0Par.ne', hnq_pos.ne', hny_pos.ne']; ring
    have hxi1_bound : ‖(w * ℓ0 / cStar) • (nq⁻¹ • qPerp - ny⁻¹ • y0Perp) -
        (w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp‖ ≤ C_xi1 * η := by
      rw [hxi1_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc w * ℓ0 / cStar * (|nq⁻¹ - y0Par⁻¹| * ‖qPerp‖ + |ny⁻¹ - y0Par⁻¹| * ‖y0Perp‖)
          ≤ wMax * ℓ0 / cStar * (Cq * η / m ^ 2 * ‖qPerp‖ + Cy * η / m ^ 2 * ‖y0Perp‖) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwwMax hℓ0.le)
                hcStar.le)
              (add_le_add (mul_le_mul_of_nonneg_right hq_inv (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hy_inv (norm_nonneg _)))
              (by positivity) (by positivity)
        _ = C_xi1 * η := by rw [hC_xi1]; ring
    have hxi2_bound : |w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / nq - 1 / ny) -
        w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)| ≤ C_xi2 * η := by
      rw [hxi2_eq, abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 * |nq⁻¹ - y0Par⁻¹| + |ny⁻¹ - y0Par⁻¹|)
          ≤ wMax * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 * (Cq * η / m ^ 2) + Cy * η / m ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwwMax
                (sq_nonneg ℓ0)) hcStar.le)
              (add_le_add (mul_le_mul_of_nonneg_left hq_inv (sq_nonneg _)) hy_inv)
              (by positivity) (by positivity)
        _ = C_xi2 * η := by rw [hC_xi2]; ring
    calc 4 * (2 * ‖(w * ℓ0 / cStar) • (nq⁻¹ • qPerp - ny⁻¹ • y0Perp) -
          (w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp‖ +
          |w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / nq - 1 / ny) -
            w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)|)
        ≤ 4 * (2 * (C_xi1 * η) + C_xi2 * η) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hxi1_bound
            (by norm_num)) hxi2_bound) (by norm_num)
      _ = C_G * η := by rw [hC_G]; ring
  have hG_sq_diff : ‖G_psf ^ 2 - G_0 ^ 2‖ ≤ 8 * C_G * η := by
    rw [show G_psf ^ 2 - G_0 ^ 2 = (G_psf - G_0) * (G_psf + G_0) by ring, norm_mul]
    calc ‖G_psf - G_0‖ * ‖G_psf + G_0‖
        ≤ (C_G * η) * (‖G_psf‖ + ‖G_0‖) :=
          mul_le_mul hG_diff (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (C_G * η) * (4 + 4) :=
          mul_le_mul_of_nonneg_left (add_le_add hG_psf_norm hG_0_norm) (by positivity)
      _ = 8 * C_G * η := by ring
  have hEG_diff : ‖E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2‖ ≤ (16 * C_phase + 8 * C_G) * η := by
    rw [show E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2 =
      (E_psf - E_0) * G_psf ^ 2 + E_0 * (G_psf ^ 2 - G_0 ^ 2) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hE_0_norm, one_mul]
    have hG4 : ‖G_psf‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) hG_psf_norm 2).trans_eq (by norm_num)
    calc ‖E_psf - E_0‖ * ‖G_psf‖ ^ 2 + ‖G_psf ^ 2 - G_0 ^ 2‖
        ≤ (C_phase * η) * 16 + 8 * C_G * η :=
          add_le_add (mul_le_mul hE_diff hG4 (by positivity) (by positivity)) hG_sq_diff
      _ = (16 * C_phase + 8 * C_G) * η := by ring
  have hDEG_diff : ‖(D_psf ^ 2 : ℂ) * (E_psf * G_psf ^ 2) -
      (D_0 ^ 2 : ℂ) * (E_0 * G_0 ^ 2)‖ ≤ C_term * η := by
    rw [show (D_psf ^ 2 : ℂ) * (E_psf * G_psf ^ 2) -
        (D_0 ^ 2 : ℂ) * (E_0 * G_0 ^ 2) =
        ((D_psf ^ 2 - D_0 ^ 2 : ℝ) : ℂ) * (E_psf * G_psf ^ 2) +
        ((D_0 ^ 2 : ℝ) : ℂ) * (E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((D_psf ^ 2 - D_0 ^ 2 : ℝ) : ℂ) * (E_psf * G_psf ^ 2)‖ =
        |D_psf ^ 2 - D_0 ^ 2| * ‖G_psf‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, hE_psf_norm, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have h2 : ‖((D_0 ^ 2 : ℝ) : ℂ) * (E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2)‖ =
        D_0 ^ 2 * ‖E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg D_0)]
    rw [h1, h2]
    have hG4 : ‖G_psf‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) hG_psf_norm 2).trans_eq (by norm_num)
    have hD0_2 : D_0 ^ 2 ≤ M_D ^ 2 := pow_le_pow_left₀ hD0_nn hD0_le 2
    calc |D_psf ^ 2 - D_0 ^ 2| * ‖G_psf‖ ^ 2 + D_0 ^ 2 * ‖E_psf * G_psf ^ 2 - E_0 * G_0 ^ 2‖
        ≤ (2 * M_D * C_D * η) * 16 + M_D ^ 2 * ((16 * C_phase + 8 * C_G) * η) :=
          add_le_add (mul_le_mul hD_sq_diff hG4 (by positivity) (by positivity))
            (mul_le_mul hD0_2 hEG_diff (norm_nonneg _) (by positivity))
      _ = C_term * η := by rw [hC_term]; ring
  have hfull_eq : ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf * G_psf ^ 2 -
      ((w ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 * G_0 ^ 2 =
      ((w ^ 2 : ℝ) : ℂ) * ((D_psf ^ 2 : ℂ) * (E_psf * G_psf ^ 2) -
        (D_0 ^ 2 : ℂ) * (E_0 * G_0 ^ 2)) := by ring
  rw [hfull_eq, norm_mul]
  exact (mul_le_mul hw2 hDEG_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma cor_dlf_sharp_of_nonneg {c cStar ℓ0 wMax y0Par ΔzPar : ℝ}
    {y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMax : 0 ≤ wMax) (hy0Par : 0 < y0Par) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧
      ∀ B0set : Set ℝ, B0set ⊆ Icc 0 wMax → ∀ η ∈ Ioo 0 η0,
        let y := paraxialPt η y0Perp y0Par
        let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
        ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z y -
          localParaxialPSF3D η ℓ0 cStar c B0set y0Perp ΔzPerp y0Par ΔzPar‖ ≤ C := by
  let zPerpFull := (c / cStar) ^ 2 • y0Perp + ΔzPerp
  let qPerp := y0Perp + (cStar / c) ^ 2 • ΔzPerp
  let zMin := (c / cStar) * y0Par / 2
  let R := max ‖y0Perp‖ ‖zPerpFull‖
  have hzMin : 0 < zMin := by dsimp only [zMin]; positivity
  have hR : 0 ≤ R := le_max_of_le_left (norm_nonneg _)
  rcases lem_psf_paraxial_of_nonneg hc hcStar hℓ0 hwMax hy0Par hzMin hR with ⟨C0, hC0, hpar⟩
  let ηz := (c / cStar) * y0Par / (2 * (|ΔzPar| + 1))
  let ηq := y0Par / (2 * ((cStar / c) * |ΔzPar| + 1))
  let η0 := min (1 : ℝ) (min ηz ηq)
  have hη0_pos : 0 < η0 := lt_min one_pos (lt_min (by dsimp only [ηz]; positivity)
    (by dsimp only [ηq]; positivity))
  let m := y0Par / 2
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  let Cy := ‖y0Perp‖ ^ 2 / (2 * y0Par)
  let Cq := (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * |ΔzPar| +
    ((cStar / c) * ΔzPar) ^ 2) / y0Par
  let A_lin := 2 * (cStar / c) ^ 2 * ⟪y0Perp, ΔzPerp⟫_ℝ +
    (cStar / c) ^ 4 * ‖ΔzPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar
  let A_quad := ((cStar / c) * ΔzPar) ^ 2
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = A_quad / y0Par + |A_lin| * (Cq + Cy) / (2 * y0Par ^ 2)) with
    ⟨C_diff2, hC_diff2⟩
  have hCdiff2_nn : 0 ≤ C_diff2 := by rw [hC_diff2]; positivity
  let M_D := (cStar / c) * (16 * Real.pi ^ 2 * m ^ 2)⁻¹
  let C_D := (cStar / c) * ((16 * Real.pi ^ 2 * m ^ 4)⁻¹ *
    (Cy * (‖qPerp‖ + 3 * y0Par / 2) + y0Par * Cq))
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = 2 * wMax / cStar * C_diff2 +
      wMax / cStar * |(c / cStar) ^ 2 - 1| * ‖qPerp‖ ^ 2 * (Cq / m ^ 2)) with
    ⟨C_phase, hC_phase⟩
  have hCphase_nn : 0 ≤ C_phase := by rw [hC_phase]; positivity
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = wMax * ℓ0 / cStar *
      (Cq / m ^ 2 * ‖qPerp‖ + Cy / m ^ 2 * ‖y0Perp‖)) with ⟨C_xi1, hC_xi1⟩
  have hCxi1_nn : 0 ≤ C_xi1 := by rw [hC_xi1]; positivity
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = wMax * ℓ0 ^ 2 / cStar *
      ((cStar / c) ^ 2 * (Cq / m ^ 2) + Cy / m ^ 2)) with ⟨C_xi2, hC_xi2⟩
  have hCxi2_nn : 0 ≤ C_xi2 := by rw [hC_xi2]; positivity
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = 4 * (2 * C_xi1 + C_xi2)) with ⟨C_G, hC_G⟩
  have hCG_nn : 0 ≤ C_G := by rw [hC_G]; positivity
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = 16 * (2 * M_D * C_D) +
      M_D ^ 2 * (16 * C_phase + 8 * C_G)) with ⟨C_term, hC_term⟩
  have hCterm_nn : 0 ≤ C_term := by rw [hC_term]; positivity
  rcases (⟨_, rfl⟩ : ∃ x : ℝ, x = wMax ^ 3 * ℓ0 ^ 4 * C_term) with ⟨C1, hC1⟩
  have hC1_nn : 0 ≤ C1 := by rw [hC1]; positivity
  refine ⟨C0 + C1, η0, add_nonneg hC0 hC1_nn, hη0_pos, fun B0set hB0 η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_lt1 : η < 1 := hη.2.trans_le (min_le_left _ _)
  have hη_z : η < ηz := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_q : η < ηq := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let y := paraxialPt η y0Perp y0Par
  let zPar := (c / cStar) * y0Par + η * ΔzPar
  let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
  let q := pInv c cStar z
  have hz_eq : z = paraxialPt η zPerpFull zPar := by
    dsimp only [z, y, zPerpFull, zPar]
    rw [paraxialMap_paraxialPt, paraxialPt_apply, paraxialPt_apply, focalShift_apply,
      ← fromTransverseAxial_add, smul_add]
  have hzPar_ge : zMin ≤ zPar := by
    have hlt : η * (|ΔzPar| + 1) < (c / cStar) * y0Par / 2 := by
      rw [← lt_div_iff₀ (by positivity : 0 < |ΔzPar| + 1)]
      simpa [ηz, div_div] using hη_z
    have h1 : η * |ΔzPar| ≤ (c / cStar) * y0Par / 2 := by
      rw [mul_add, mul_one] at hlt; linarith only [hη_pos, hlt]
    have h2 : -(η * |ΔzPar|) ≤ η * ΔzPar := by
      calc -(η * |ΔzPar|) = η * (-|ΔzPar|) := by ring
        _ ≤ η * ΔzPar := mul_le_mul_of_nonneg_left (neg_abs_le ΔzPar) hη_pos.le
    dsimp only [zMin, zPar]; linarith only [h1, h2]
  have hpar_bound : ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set)
      cStar c z y - paraxialPSF3D η ℓ0 B0set cStar c z y‖ ≤ C0 := by
    rw [hz_eq]
    exact hpar B0set hB0 η ⟨hη_pos, hη_lt1⟩ y0Perp zPerpFull y0Par zPar
      (le_max_left _ _) (le_max_right _ _) le_rfl hzPar_ge
  let qPar := y0Par + η * (cStar / c) * ΔzPar
  have hq_eq : q = paraxialPt η qPerp qPar := by
    rw [show q = pInv c cStar z from rfl, hz_eq, paraxialMapInv_apply, paraxialMap_paraxialPt]
    congr 1
    · ext i
      simp only [zPerpFull, qPerp, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      field_simp [hc.ne', hcStar.ne']
    · dsimp only [zPar, qPar]
      field_simp [hc.ne', hcStar.ne']
  have hqPar_abs : |η * (cStar / c) * ΔzPar| ≤ y0Par / 2 := by
    have hlt : η * ((cStar / c) * |ΔzPar| + 1) < y0Par / 2 := by
      rw [← lt_div_iff₀ (by positivity : 0 < (cStar / c) * |ΔzPar| + 1)]
      simpa [ηq, div_div] using hη_q
    rw [abs_mul, abs_mul, abs_of_pos hη_pos, abs_of_pos (div_pos hcStar hc)]
    rw [mul_add, mul_one, ← mul_assoc] at hlt
    linarith only [hη_pos, hlt]
  have hqPar_ge : m ≤ qPar := by
    have := (abs_le.mp hqPar_abs).1
    dsimp only [m, qPar]; linarith
  have hqPar_le : qPar ≤ 3 * y0Par / 2 := by
    have := (abs_le.mp hqPar_abs).2
    dsimp only [qPar]; linarith
  have hy_ge_y0 : y0Par ≤ ‖y‖ := norm_paraxialPt_ge η y0Perp y0Par
  have hy_ge : m ≤ ‖y‖ := by dsimp only [m]; linarith
  have hq_ge : m ≤ ‖q‖ := hqPar_ge.trans (by rw [hq_eq]; exact norm_paraxialPt_ge η qPerp qPar)
  have hy_pos : 0 < ‖y‖ := hm_pos.trans_le hy_ge
  have hq_pos : 0 < ‖q‖ := hm_pos.trans_le hq_ge
  have hq_le : ‖q‖ ≤ ‖qPerp‖ + 3 * y0Par / 2 := by
    rw [hq_eq]
    refine (norm_paraxialPt_le_of_le_one hη_pos.le hη_lt1.le qPerp qPar).trans ?_
    rw [abs_of_nonneg (hm_pos.le.trans hqPar_ge)]
    linarith
  have hy_diff : |‖y‖ - y0Par| ≤ Cy * η := by
    have hsq : ‖y‖ ^ 2 - y0Par ^ 2 = η * ‖y0Perp‖ ^ 2 := by
      rw [show y = paraxialPt η y0Perp y0Par from rfl, paraxialPt_apply,
        norm_sq_fromTransverseAxial, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η),
        mul_pow, Real.sq_sqrt hη_pos.le]
      ring
    have heq : ‖y‖ - y0Par = (η * ‖y0Perp‖ ^ 2) / (‖y‖ + y0Par) := by
      rw [← hsq]; field_simp [(add_pos hy_pos hy0Par).ne']; ring
    rw [heq, abs_div, abs_of_pos (add_pos hy_pos hy0Par),
      abs_of_nonneg (mul_nonneg hη_pos.le (sq_nonneg _))]
    calc (η * ‖y0Perp‖ ^ 2) / (‖y‖ + y0Par)
        ≤ (η * ‖y0Perp‖ ^ 2) / (2 * y0Par) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = Cy * η := by dsimp only [Cy]; ring
  have hq_diff : |‖q‖ - y0Par| ≤ Cq * η := by
    have hsq : ‖q‖ ^ 2 - y0Par ^ 2 = η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar +
        η * ((cStar / c) * ΔzPar) ^ 2) := by
      rw [hq_eq, paraxialPt_apply, norm_sq_fromTransverseAxial, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη_pos.le]
      dsimp only [qPar]; ring
    have heq : ‖q‖ - y0Par = (η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar +
        η * ((cStar / c) * ΔzPar) ^ 2)) / (‖q‖ + y0Par) := by
      rw [← hsq]; field_simp [(add_pos hq_pos hy0Par).ne']; ring
    have hnum : |η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar +
        η * ((cStar / c) * ΔzPar) ^ 2)| ≤
        η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * |ΔzPar| + ((cStar / c) * ΔzPar) ^ 2) := by
      rw [abs_mul, abs_of_pos hη_pos]
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add
        (le_of_eq (abs_of_nonneg (sq_nonneg _))) ?_)) ?_
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (div_pos hcStar hc), abs_of_pos hy0Par]
      · rw [abs_mul, abs_of_pos hη_pos, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) hη_lt1.le
    rw [heq, abs_div, abs_of_pos (add_pos hq_pos hy0Par)]
    calc |η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar +
            η * ((cStar / c) * ΔzPar) ^ 2)| / (‖q‖ + y0Par)
        ≤ (η * (‖qPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * |ΔzPar| +
            ((cStar / c) * ΔzPar) ^ 2)) / y0Par :=
          div_le_div₀ (by positivity) hnum hy0Par (by linarith [norm_nonneg q])
      _ = Cq * η := by dsimp only [Cq]; ring
  have hqy_exp : |‖q‖ - ‖y‖ - η * (A_lin / (2 * y0Par))| ≤ C_diff2 * η ^ 2 := by
    have hq_sq : ‖qPerp‖ ^ 2 = ‖y0Perp‖ ^ 2 + 2 * (cStar / c) ^ 2 * ⟪y0Perp, ΔzPerp⟫_ℝ +
        (cStar / c) ^ 4 * ‖ΔzPerp‖ ^ 2 := by
      dsimp only [qPerp]
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      ring
    have hsq_qy : ‖q‖ ^ 2 - ‖y‖ ^ 2 = η * A_lin + η ^ 2 * A_quad := by
      rw [hq_eq, show y = paraxialPt η y0Perp y0Par from rfl, paraxialPt_apply, paraxialPt_apply,
        norm_sq_fromTransverseAxial, norm_sq_fromTransverseAxial, norm_smul, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, mul_pow, Real.sq_sqrt hη_pos.le, hq_sq]
      dsimp only [qPar, A_lin, A_quad]; ring
    have heq : ‖q‖ - ‖y‖ - η * (A_lin / (2 * y0Par)) =
        η ^ 2 * A_quad / (‖q‖ + ‖y‖) +
          η * A_lin * (2 * y0Par - (‖q‖ + ‖y‖)) / ((‖q‖ + ‖y‖) * (2 * y0Par)) := by
      have hqy : ‖q‖ - ‖y‖ = (η * A_lin + η ^ 2 * A_quad) / (‖q‖ + ‖y‖) := by
        rw [← hsq_qy]; field_simp [(add_pos hq_pos hy_pos).ne']; ring
      rw [hqy]; field_simp [(add_pos hq_pos hy_pos).ne', hy0Par.ne']; ring
    have hsum_diff : |2 * y0Par - (‖q‖ + ‖y‖)| ≤ (Cq + Cy) * η := by
      rw [show 2 * y0Par - (‖q‖ + ‖y‖) = (y0Par - ‖q‖) + (y0Par - ‖y‖) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm y0Par ‖q‖, abs_sub_comm y0Par ‖y‖]
      linarith
    have hqy_ge : y0Par ≤ ‖q‖ + ‖y‖ := by linarith
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (add_pos hq_pos hy_pos), abs_div,
      abs_of_pos (mul_pos (add_pos hq_pos hy_pos) (by positivity : 0 < 2 * y0Par)),
      abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_nonneg (by dsimp only [A_quad]; positivity),
      abs_mul, abs_mul, abs_of_pos hη_pos]
    have h1 : η ^ 2 * A_quad / (‖q‖ + ‖y‖) ≤ A_quad / y0Par * η ^ 2 := by
      calc η ^ 2 * A_quad / (‖q‖ + ‖y‖)
          ≤ η ^ 2 * A_quad / y0Par :=
            div_le_div_of_nonneg_left (by dsimp only [A_quad]; positivity) hy0Par hqy_ge
        _ = A_quad / y0Par * η ^ 2 := by ring
    have h2 : η * |A_lin| * |2 * y0Par - (‖q‖ + ‖y‖)| / ((‖q‖ + ‖y‖) * (2 * y0Par)) ≤
        |A_lin| * (Cq + Cy) / (2 * y0Par ^ 2) * η ^ 2 := by
      calc η * |A_lin| * |2 * y0Par - (‖q‖ + ‖y‖)| / ((‖q‖ + ‖y‖) * (2 * y0Par))
          ≤ η * |A_lin| * ((Cq + Cy) * η) / (y0Par * (2 * y0Par)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hsum_diff (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_right hqy_ge (by positivity))
        _ = |A_lin| * (Cq + Cy) / (2 * y0Par ^ 2) * η ^ 2 := by ring
    rw [hC_diff2]; linarith
  have hrTr_y : rTr η y = y0Perp := rescaledTransverse_paraxialPt hη_pos y0Perp y0Par
  have hrTr_q : rTr η q = qPerp := by rw [hq_eq, rescaledTransverse_paraxialPt hη_pos]
  let D_psf : ℝ := (cStar / c) * (16 * Real.pi ^ 2 * ‖y‖ * ‖q‖)⁻¹
  let D_0 : ℝ := (cStar / c) * (16 * Real.pi ^ 2 * y0Par ^ 2)⁻¹
  have hD_psf_le : D_psf ≤ M_D := by
    dsimp only [D_psf, M_D]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (div_pos hcStar hc).le
    calc 16 * Real.pi ^ 2 * m ^ 2
        = 16 * Real.pi ^ 2 * (m * m) := by ring
      _ ≤ 16 * Real.pi ^ 2 * (‖y‖ * ‖q‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hy_ge hq_ge hm_pos.le (norm_nonneg _))
            (by positivity)
      _ = 16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ := by ring
  have hD_0_le : D_0 ≤ M_D := by
    dsimp only [D_0, M_D]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (div_pos hcStar hc).le
    have hm2 : m ^ 2 ≤ y0Par ^ 2 := by dsimp only [m]; nlinarith only [hy0Par]
    nlinarith only [hm2, sq_nonneg Real.pi]
  have hD_diff : |D_psf - D_0| ≤ C_D * η := by
    have hDeq : D_psf - D_0 = (cStar / c) * ((16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ * y0Par ^ 2)⁻¹ *
        ((y0Par - ‖y‖) * ‖q‖ + y0Par * (y0Par - ‖q‖))) := by
      dsimp only [D_psf, D_0]
      field_simp [Real.pi_ne_zero, hy_pos.ne', hq_pos.ne', hy0Par.ne']
      ring
    rw [hDeq, abs_mul, abs_of_pos (div_pos hcStar hc), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ * y0Par ^ 2)⁻¹)]
    have hden : 16 * Real.pi ^ 2 * m ^ 4 ≤ 16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ * y0Par ^ 2 := by
      have hm_y0 : m ≤ y0Par := by dsimp only [m]; linarith
      have h1 : m ^ 2 ≤ ‖y‖ * ‖q‖ := by
        rw [sq]; exact mul_le_mul hy_ge hq_ge hm_pos.le (norm_nonneg _)
      have h2 : m ^ 2 * m ^ 2 ≤ ‖y‖ * ‖q‖ * y0Par ^ 2 :=
        mul_le_mul h1 (pow_le_pow_left₀ hm_pos.le hm_y0 2) (by positivity) (by positivity)
      calc 16 * Real.pi ^ 2 * m ^ 4 = 16 * Real.pi ^ 2 * (m ^ 2 * m ^ 2) := by ring
        _ ≤ 16 * Real.pi ^ 2 * (‖y‖ * ‖q‖ * y0Par ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ * y0Par ^ 2 := by ring
    have hnum : |(y0Par - ‖y‖) * ‖q‖ + y0Par * (y0Par - ‖q‖)| ≤
        (Cy * (‖qPerp‖ + 3 * y0Par / 2) + y0Par * Cq) * η := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_sub_comm y0Par ‖y‖, abs_sub_comm y0Par ‖q‖,
        abs_of_nonneg (norm_nonneg q), abs_of_pos hy0Par]
      have h1 := mul_le_mul hy_diff hq_le (norm_nonneg _) (by dsimp only [Cy]; positivity)
      have h2 := mul_le_mul_of_nonneg_left hq_diff hy0Par.le
      linarith
    dsimp only [C_D]
    rw [mul_assoc (cStar / c) _ η]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hcStar hc).le
    calc (16 * Real.pi ^ 2 * ‖y‖ * ‖q‖ * y0Par ^ 2)⁻¹ *
          |(y0Par - ‖y‖) * ‖q‖ + y0Par * (y0Par - ‖q‖)|
        ≤ (16 * Real.pi ^ 2 * m ^ 4)⁻¹ *
            ((Cy * (‖qPerp‖ + 3 * y0Par / 2) + y0Par * Cq) * η) :=
          mul_le_mul (inv_anti₀ (by positivity) hden) hnum (abs_nonneg _) (by positivity)
      _ = (16 * Real.pi ^ 2 * m ^ 4)⁻¹ *
            (Cy * (‖qPerp‖ + 3 * y0Par / 2) + y0Par * Cq) * η := by ring
  have hD_sq_diff : |D_psf ^ 2 - D_0 ^ 2| ≤ 2 * M_D * C_D * η := by
    rw [show D_psf ^ 2 - D_0 ^ 2 = (D_psf - D_0) * (D_psf + D_0) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ D_psf + D_0 by dsimp only [D_psf, D_0]; positivity)]
    calc |D_psf - D_0| * (D_psf + D_0)
        ≤ (C_D * η) * (M_D + M_D) :=
          mul_le_mul hD_diff (add_le_add hD_psf_le hD_0_le) (by positivity) (by positivity)
      _ = 2 * M_D * C_D * η := by ring
  let E_psf : ℝ → ℂ := fun w ↦
    cexp (cI * ((2 * w / (η * cStar) * (‖q‖ - ‖y‖) : ℝ) : ℂ)) *
      cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) * (‖qPerp‖ ^ 2 / ‖q‖) : ℝ) : ℂ))
  let E_0 : ℝ → ℂ := fun w ↦
    cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
      cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ))
  let G_psf : ℝ → ℂ := fun w ↦
    fresnelAperture ((w * ℓ0 / cStar) • (‖q‖⁻¹ • qPerp - ‖y‖⁻¹ • y0Perp))
      (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y‖))
  let G_0 : ℝ → ℂ := fun w ↦
    fresnelAperture ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
      (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1))
  have hpsf_eq : paraxialPSF3D η ℓ0 B0set cStar c z y =
      ((η⁻¹ : ℝ) : ℂ) * ((ℓ0 ^ 4 : ℝ) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf w * G_psf w ^ 2 := by
    rw [paraxialPSF3D_apply, hrTr_q, hrTr_y, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [D_psf, E_psf, G_psf, q]; push_cast; ring
  have h0_eq : (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 :
        ℝ)) : ℂ) * ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * E_0 w * G_0 w ^ 2 =
      ((η⁻¹ : ℝ) : ℂ) * ((ℓ0 ^ 4 : ℝ) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 w * G_0 w ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [D_0, E_0, G_0]; push_cast; ring
  have hdlf_bound : ‖paraxialPSF3D η ℓ0 B0set cStar c z y -
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * E_0 w * G_0 w ^ 2‖ ≤ C1 := by
    rw [hpsf_eq, h0_eq, ← mul_sub]
    have hcontE_psf : Continuous E_psf :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const (η * cStar) |>.mul continuous_const)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_id.div_const cStar).mul continuous_const).mul continuous_const))))
    have hcontE_0 : Continuous E_0 := by
      have hc1 : Continuous (fun w : ℝ ↦
          cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_id.div_const (y0Par * cStar)).mul continuous_const).mul continuous_const)))
      have hc2 : Continuous (fun w : ℝ ↦ cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).div_const c).mul continuous_const)))
      have hc3 : Continuous (fun w : ℝ ↦
          cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_id.div_const (y0Par * cStar)).mul continuous_const).mul continuous_const)))
      have hc4 : Continuous (fun w : ℝ ↦
          cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).div_const (y0Par * cStar)).mul continuous_const)))
      exact ((hc1.mul hc2).mul hc3).mul hc4
    have hcontG_psf : Continuous G_psf := continuous_fresnelAperture_comp
      (((continuous_id.mul continuous_const).div_const cStar).smul continuous_const)
      (((continuous_id.mul continuous_const).div_const cStar).mul continuous_const)
    have hcontG_0 : Continuous G_0 := continuous_fresnelAperture_comp
      ((((continuous_id.mul continuous_const).div_const (y0Par * cStar)).mul
        continuous_const).smul continuous_const)
      (((continuous_id.mul continuous_const).div_const (y0Par * cStar)).mul continuous_const)
    have hcont1 : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf w *
        G_psf w ^ 2) :=
      (((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).mul
        hcontE_psf).mul (hcontG_psf.pow 2)
    have hcont2 : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) * (D_0 ^ 2 : ℂ) * E_0 w * G_0 w ^ 2) :=
      (((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).mul
        hcontE_0).mul (hcontG_0.pow 2)
    rw [← integral_sub (integrableOn_B0set_of_continuous hB0 hcont1)
      (integrableOn_B0set_of_continuous hB0 hcont2), norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le),
      Real.norm_of_nonneg (pow_nonneg hℓ0.le 4)]
    refine (mul_le_mul_of_nonneg_left (norm_setIntegral_B0set_le hB0 hwMax
      (C := wMax ^ 2 * C_term * η) (by positivity) fun w hw ↦ ?_)
      (by positivity)).trans_eq ?_
    · have hw_mem := hB0 hw
      have hD0_nn : 0 ≤ D_0 := by dsimp only [D_0]; positivity
      have hm_le : m ≤ y0Par := by dsimp only [m]; linarith
      have hA_lin : A_lin = 2 * (cStar / c) ^ 2 * ⟪y0Perp, ΔzPerp⟫_ℝ +
          (cStar / c) ^ 4 * ‖ΔzPerp‖ ^ 2 + 2 * (cStar / c) * y0Par * ΔzPar := rfl
      have hres := cor_dlf_integrand_diff_le hc hcStar hℓ0 hy0Par hm_pos hm_le hη_pos
        hy_pos hq_pos hw_mem.1 hw_mem.2 hy_ge hq_ge (by dsimp only [M_D]; positivity)
        (by dsimp only [C_D]; positivity) hCphase_nn hCG_nn hD0_nn hD_0_le
        hy_diff hq_diff hqy_exp hD_sq_diff hA_lin hC_phase hC_xi1 hC_xi2 hC_G hC_term
        (w := w) (D_psf := D_psf)
      simpa only [E_psf, E_0, G_psf, G_0] using hres
    · calc η⁻¹ * ℓ0 ^ 4 * (wMax * (wMax ^ 2 * C_term * η))
          = (η⁻¹ * η) * (wMax ^ 3 * ℓ0 ^ 4 * C_term) := by ring
        _ = C1 := by rw [inv_mul_cancel₀ hη_pos.ne', one_mul, ← hC1]
  have hloc_eq : localParaxialPSF3D η ℓ0 cStar c B0set y0Perp ΔzPerp y0Par ΔzPar =
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * E_0 w * G_0 w ^ 2 := by
    dsimp only [localParaxialPSF3D, E_0, G_0]
    simp_rw [mul_assoc]
  rw [hloc_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (paraxialPSF3D η ℓ0 B0set cStar c z y) _).trans
    (add_le_add hpar_bound hdlf_bound)

/-- Sharp local focal-spot asymptotic expansion around $\varphi_c(y_0)$ (`cor:DLF`, `eq:PSFDelta`),
including the linear transverse cross-term phase
$\exp(i \frac{2\omega}{y_0^\parallel c^\star} \langle y_0^\perp, \Delta z^\perp \rangle)$. -/
theorem cor_dlf_sharp {c cStar ℓ0 wMin wMax y0Par ΔzPar : ℝ}
    {B0set : Set ℝ} {y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hy0Par : 0 < y0Par) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      let y := paraxialPt η y0Perp y0Par
      let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
      ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z y -
        (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
          ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
            cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) *
              ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
            cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
            cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 *
              ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
            cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ)) *
            fresnelAperture
              ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
              (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2‖ ≤ C := by
  have hwMax : 0 ≤ wMax := hwMin.le.trans hw
  have hB0' : B0set ⊆ Icc 0 wMax := hB0.trans (Icc_subset_Icc hwMin.le le_rfl)
  rcases cor_dlf_sharp_of_nonneg hc hcStar hℓ0 hwMax hy0Par (y0Perp := y0Perp)
    (ΔzPerp := ΔzPerp) (ΔzPar := ΔzPar) with ⟨C, η0, hC, hη0, hbound⟩
  exact ⟨C, η0, hC, hη0, fun η hη ↦ hbound B0set hB0' η hη⟩

/-- Orthogonal specialization of `cor_dlf_sharp` recovering the literal `eq:PSFDelta` formula
when $\langle y_0^\perp, \Delta z^\perp \rangle = 0$. -/
theorem cor_dlf_orthogonal {c cStar ℓ0 wMin wMax y0Par ΔzPar : ℝ}
    {B0set : Set ℝ} {y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hy0Par : 0 < y0Par) (horth : ⟪y0Perp, ΔzPerp⟫_ℝ = 0) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      let y := paraxialPt η y0Perp y0Par
      let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
      ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z y -
        (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
          ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
            cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) *
              ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
            cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
            cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 *
              ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
            fresnelAperture
              ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
              (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2‖ ≤ C := by
  rcases cor_dlf_sharp hc hcStar hℓ0 hwMin hw hB0 hy0Par (y0Perp := y0Perp)
    (ΔzPerp := ΔzPerp) (ΔzPar := ΔzPar) with ⟨C, η0, hC, hη0, hbound⟩
  refine ⟨C, η0, hC, hη0, fun η hη ↦ ?_⟩
  simpa [horth] using hbound η hη

private lemma setIntegral_Icc_cexp_linear (ω0 B0 α : ℝ) (hB0 : 0 < B0) :
    ∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) =
      cexp (cI * ((ω0 * α : ℝ) : ℂ)) * ((2 * B0 * Real.sinc (B0 * α) : ℝ) : ℂ) := by
  rw [bandwidthInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hshift : ∫ w in (ω0 - B0)..(ω0 + B0), cexp (cI * ((w * α : ℝ) : ℂ)) =
      ∫ t in (-B0)..B0, cexp (cI * (((t + ω0) * α : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_comp_add_right
      (fun w ↦ cexp (cI * ((w * α : ℝ) : ℂ))) ω0]
    simp [sub_eq_add_neg, add_comm]
  rw [hshift]
  have hsplit : (fun t : ℝ ↦ cexp (cI * (((t + ω0) * α : ℝ) : ℂ))) =
      fun t : ℝ ↦ cexp (cI * ((ω0 * α : ℝ) : ℂ)) * cexp (cI * ((t * α : ℝ) : ℂ)) := by
    ext t; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, intervalIntegral.integral_const_mul]
  congr 1
  by_cases hα : α = 0
  · subst hα
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Real.sinc_zero, mul_one, Complex.real_smul]
    push_cast; ring
  · have hmul := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ cexp ((u : ℂ) * cI)) hα (a := -B0) (b := B0)
    have hcomm : (fun t : ℝ ↦ cexp (cI * ((t * α : ℝ) : ℂ))) =
        fun t : ℝ ↦ cexp (((t * α : ℝ) : ℂ) * cI) := by
      ext t; congr 1; ring
    rw [hcomm, hmul, show (-B0) * α = -(B0 * α) by ring, integral_exp_mul_I_eq_sinc,
      Complex.real_smul]
    push_cast; field_simp [hα]

/-- Repaired narrowband `Real.sinc` approximation (`PSFbroadband`) on
`bandwidthInterval ω0 B0` with uniform $O(\eta^{-1} B_0^2) + O(1)$ error for
$B_0 \in (0, \omega_0)$. -/
theorem cor_dlf_narrowband_sharp {c cStar ℓ0 ω0 y0Par ΔzPar : ℝ}
    {y0Perp ΔzPerp : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hω0 : 0 < ω0) (hy0Par : 0 < y0Par) :
    ∃ C1 C2 η0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 < η0 ∧
      ∀ B0 ∈ Ioo 0 ω0, ∀ η ∈ Ioo 0 η0,
        let y := paraxialPt η y0Perp y0Par
        let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
        let α := 2 / c * ΔzPar + 2 / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ +
          ((c / cStar) ^ 2 - 1) / (y0Par * cStar) * ‖y0Perp‖ ^ 2 +
          (cStar / c) ^ 2 / (y0Par * cStar) * ‖ΔzPerp‖ ^ 2
        ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
            ((fun w ↦ w / η) '' bandwidthInterval ω0 B0) cStar c z y -
          (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
            (((2 * B0 * Real.sinc (B0 * α) : ℝ) : ℂ) * ((ω0 ^ 2 : ℝ) : ℂ) *
              cexp (cI * ((ω0 * α : ℝ) : ℂ)) *
              fresnelAperture
                ((ω0 * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
                (ω0 * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2)‖ ≤
          C1 * η⁻¹ * B0 ^ 2 + C2 := by
  let ξ1_0 : EuclideanSpace ℝ (Fin 2) := (ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp
  let ξ2_0 : ℝ := ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)
  let P0 : ℝ := (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2
  let C_env : ℝ := 16 * (3 * ω0) + (2 * ω0) ^ 2 * (32 * (2 * ‖ξ1_0‖ + |ξ2_0|))
  rcases cor_dlf_sharp_of_nonneg hc hcStar hℓ0 (wMax := 2 * ω0) (by positivity) hy0Par
    (y0Perp := y0Perp) (ΔzPerp := ΔzPerp) (ΔzPar := ΔzPar) with ⟨C2, η0, hC2, hη0, hdlf⟩
  refine ⟨2 * P0 * C_env, C2, η0, by positivity, hC2, hη0, fun B0 hB0 η hη ↦ ?_⟩
  have hB0_pos : 0 < B0 := hB0.1
  have hB0_lt : B0 < ω0 := hB0.2
  have hB0_sub : bandwidthInterval ω0 B0 ⊆ Icc 0 (2 * ω0) := by
    intro w hw
    rw [mem_bandwidthInterval_iff] at hw
    exact ⟨by linarith, by linarith⟩
  let y := paraxialPt η y0Perp y0Par
  let z := paraxialMap c cStar y + focalShift η ΔzPerp ΔzPar
  let α := 2 / c * ΔzPar + 2 / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ +
    ((c / cStar) ^ 2 - 1) / (y0Par * cStar) * ‖y0Perp‖ ^ 2 +
    (cStar / c) ^ 2 / (y0Par * cStar) * ‖ΔzPerp‖ ^ 2
  let env : ℝ → ℂ := fun w ↦ ((w ^ 2 : ℝ) : ℂ) * fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2
  have hG_norm : ∀ w : ℝ, ‖fresnelAperture (w • ξ1_0) (w * ξ2_0)‖ ≤ 4 := fun w ↦
    (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
  have hcont_env : Continuous env :=
    (Complex.continuous_ofReal.comp (continuous_pow 2)).mul
      ((continuous_fresnelAperture_comp (continuous_id.smul continuous_const)
        (continuous_id.mul continuous_const)).pow 2)
  have hcont_exp : Continuous (fun w : ℝ ↦ cexp (cI * ((w * α : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hdlf' := hdlf (bandwidthInterval ω0 B0) hB0_sub η hη
  have hmain_eq : ∫ w in bandwidthInterval ω0 B0, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
      cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
      cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ)) *
      fresnelAperture ((w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
        (w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2 =
      ∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env w := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hxi1 : (w * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp = w • ξ1_0 := by
      dsimp only [ξ1_0]; rw [smul_smul]; ring_nf
    have hxi2 : w * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1) = w * ξ2_0 := by
      dsimp only [ξ2_0]; ring
    have hexp : cexp (cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) *
          ‖y0Perp‖ ^ 2 : ℝ) : ℂ)) *
        cexp (cI * ((2 * w / c * ΔzPar : ℝ) : ℂ)) *
        cexp (cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ)) *
        cexp (cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ)) =
        cexp (cI * ((w * α : ℝ) : ℂ)) := by
      have harg : w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 +
          2 * w / c * ΔzPar +
          w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 +
          2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ = w * α := by
        dsimp only [α]; ring
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [show cI * ((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 : ℝ) : ℂ) +
            cI * ((2 * w / c * ΔzPar : ℝ) : ℂ) +
            cI * ((w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 : ℝ) : ℂ) +
            cI * ((2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ) : ℂ) =
            cI * (((w / (y0Par * cStar) * ((c / cStar) ^ 2 - 1) * ‖y0Perp‖ ^ 2 +
              2 * w / c * ΔzPar +
              w / (y0Par * cStar) * (cStar / c) ^ 2 * ‖ΔzPerp‖ ^ 2 +
              2 * w / (y0Par * cStar) * ⟪y0Perp, ΔzPerp⟫_ℝ : ℝ)) : ℂ) by push_cast; ring,
        harg]
    dsimp only [env]; rw [hxi1, hxi2, ← hexp]; ring
  have hsinc_eq : ((2 * B0 * Real.sinc (B0 * α) : ℝ) : ℂ) * ((ω0 ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((ω0 * α : ℝ) : ℂ)) *
      fresnelAperture ((ω0 * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
        (ω0 * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2 =
      ∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env ω0 := by
    rw [integral_mul_const, setIntegral_Icc_cexp_linear ω0 B0 α hB0_pos]
    have hxi1 : (ω0 * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp = ω0 • ξ1_0 := by
      dsimp only [ξ1_0]; rw [smul_smul]; ring_nf
    have hxi2 : ω0 * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1) = ω0 * ξ2_0 := by
      dsimp only [ξ2_0]; ring
    dsimp only [env]; rw [hxi1, hxi2]; ring
  have hnb_bound : ‖(((η⁻¹ * P0 : ℝ) : ℂ) *
      ((∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env w) -
       (∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env ω0)))‖ ≤
      2 * P0 * C_env * η⁻¹ * B0 ^ 2 := by
    have hint1 : IntegrableOn (fun w ↦ cexp (cI * ((w * α : ℝ) : ℂ)) * env w)
        (bandwidthInterval ω0 B0) :=
      integrableOn_B0set_of_continuous hB0_sub (hcont_exp.mul hcont_env)
    have hint2 : IntegrableOn (fun w ↦ cexp (cI * ((w * α : ℝ) : ℂ)) * env ω0)
        (bandwidthInterval ω0 B0) :=
      integrableOn_B0set_of_continuous hB0_sub (hcont_exp.mul continuous_const)
    rw [← integral_sub hint1 hint2,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hη.1.le)
        (by dsimp only [P0]; positivity))]
    have hvol_lt : volume (bandwidthInterval ω0 B0) < ⊤ := by
      rw [bandwidthInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hvol_real : volume.real (bandwidthInterval ω0 B0) = 2 * B0 := by
      rw [Measure.real, bandwidthInterval_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have hdiff_int := norm_setIntegral_le_of_norm_le_const hvol_lt (C := C_env * B0)
      (f := fun w ↦ cexp (cI * ((w * α : ℝ) : ℂ)) * env w -
        cexp (cI * ((w * α : ℝ) : ℂ)) * env ω0) fun w hw ↦ by
        rw [mem_bandwidthInterval_iff] at hw
        have hw_abs : |w - ω0| ≤ B0 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hw_nonneg : 0 ≤ w := by linarith
        have hw_le : w ≤ 2 * ω0 := by linarith
        have hw2_diff : |w ^ 2 - ω0 ^ 2| ≤ 3 * ω0 * B0 := by
          rw [show w ^ 2 - ω0 ^ 2 = (w - ω0) * (w + ω0) by ring, abs_mul,
            abs_of_nonneg (show 0 ≤ w + ω0 by linarith)]
          exact (mul_le_mul hw_abs (show w + ω0 ≤ 3 * ω0 by linarith) (by positivity)
            hB0_pos.le).trans_eq (by ring)
        have hG_diff : ‖fresnelAperture (w • ξ1_0) (w * ξ2_0) -
            fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0)‖ ≤ 4 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0 := by
          refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_mul, abs_mul]
          calc 4 * (2 * (|w - ω0| * ‖ξ1_0‖) + |w - ω0| * |ξ2_0|)
              ≤ 4 * (2 * (B0 * ‖ξ1_0‖) + B0 * |ξ2_0|) := by
                refine mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_abs
                    (norm_nonneg _)) (by norm_num))
                  (mul_le_mul_of_nonneg_right hw_abs (abs_nonneg _))) (by norm_num)
            _ = 4 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0 := by ring
        have hG_sq_diff : ‖fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 -
            fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0) ^ 2‖ ≤
            32 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0 := by
          rw [show fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 -
              fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0) ^ 2 =
              (fresnelAperture (w • ξ1_0) (w * ξ2_0) -
                fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0)) *
              (fresnelAperture (w • ξ1_0) (w * ξ2_0) +
                fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0)) by ring, norm_mul]
          calc ‖fresnelAperture (w • ξ1_0) (w * ξ2_0) -
                fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0)‖ *
                ‖fresnelAperture (w • ξ1_0) (w * ξ2_0) +
                  fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0)‖
              ≤ (4 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0) * (4 + 4) :=
                mul_le_mul hG_diff ((norm_add_le _ _).trans (add_le_add (hG_norm w) (hG_norm ω0)))
                  (norm_nonneg _) (by positivity)
            _ = 32 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0 := by ring
        have henv_diff : ‖env w - env ω0‖ ≤ C_env * B0 := by
          dsimp only [env]
          rw [show ((w ^ 2 : ℝ) : ℂ) * fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 -
              ((ω0 ^ 2 : ℝ) : ℂ) * fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0) ^ 2 =
              ((w ^ 2 - ω0 ^ 2 : ℝ) : ℂ) * fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 +
              ((ω0 ^ 2 : ℝ) : ℂ) * (fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 -
                fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0) ^ 2) by push_cast; ring]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ω0)]
          have hGw16 : ‖fresnelAperture (w • ξ1_0) (w * ξ2_0)‖ ^ 2 ≤ 16 :=
            (pow_le_pow_left₀ (norm_nonneg _) (hG_norm w) 2).trans_eq (by norm_num)
          have hω0_sq : ω0 ^ 2 ≤ (2 * ω0) ^ 2 := by nlinarith
          calc |w ^ 2 - ω0 ^ 2| * ‖fresnelAperture (w • ξ1_0) (w * ξ2_0)‖ ^ 2 +
                ω0 ^ 2 * ‖fresnelAperture (w • ξ1_0) (w * ξ2_0) ^ 2 -
                  fresnelAperture (ω0 • ξ1_0) (ω0 * ξ2_0) ^ 2‖
              ≤ (3 * ω0 * B0) * 16 + (2 * ω0) ^ 2 * (32 * (2 * ‖ξ1_0‖ + |ξ2_0|) * B0) :=
                add_le_add (mul_le_mul hw2_diff hGw16 (by positivity) (by positivity))
                  (mul_le_mul hω0_sq hG_sq_diff (norm_nonneg _) (by positivity))
            _ = C_env * B0 := by dsimp only [C_env]; ring
        rw [← mul_sub, norm_mul, norm_cexp_I, one_mul]
        exact henv_diff
    rw [hvol_real] at hdiff_int
    calc (η⁻¹ * P0) * ‖∫ w in bandwidthInterval ω0 B0,
          cexp (cI * ((w * α : ℝ) : ℂ)) * env w -
          cexp (cI * ((w * α : ℝ) : ℂ)) * env ω0‖
        ≤ (η⁻¹ * P0) * (C_env * B0 * (2 * B0)) :=
          mul_le_mul_of_nonneg_left hdiff_int
            (mul_nonneg (inv_nonneg.mpr hη.1.le) (by dsimp only [P0]; positivity))
      _ = 2 * P0 * C_env * η⁻¹ * B0 ^ 2 := by ring
  have hpre_eq : ((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ) :
      ℂ) = ((η⁻¹ * P0 : ℝ) : ℂ) := by
    dsimp only [P0]; push_cast; ring
  have hterm1 : ‖pointSpreadFunction3D (Real.sqrt η * ℓ0)
        ((fun w ↦ w / η) '' bandwidthInterval ω0 B0) cStar c z y -
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
        ∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env w‖ ≤ C2 := by
    dsimp only [y, z]
    rw [← hmain_eq]
    exact hdlf'
  have hterm2 : ‖(((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) :
        ℂ) * (∫ w in bandwidthInterval ω0 B0, cexp (cI * ((w * α : ℝ) : ℂ)) * env w) -
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * y0Par ^ 2) ^ 2 : ℝ)) : ℂ) *
        (((2 * B0 * Real.sinc (B0 * α) : ℝ) : ℂ) * ((ω0 ^ 2 : ℝ) : ℂ) *
          cexp (cI * ((ω0 * α : ℝ) : ℂ)) *
          fresnelAperture ((ω0 * ℓ0 / (y0Par * cStar) * (cStar / c) ^ 2) • ΔzPerp)
            (ω0 * ℓ0 ^ 2 / (y0Par * cStar) * ((cStar / c) ^ 2 - 1)) ^ 2)‖ ≤
      2 * P0 * C_env * η⁻¹ * B0 ^ 2 := by
    rw [hpre_eq, hsinc_eq, ← mul_sub]
    exact hnb_bound
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-! ### 2. Focusing Analysis and `prop:amplitude` (`eq:Fcbroadband`, Fig. 2) -/

/-- Speed-normalized paraxial confocal trace
$(c / c^\star)^2 \mathcal{F}_{y_0}^{\mathrm{par}}(c)$ canceling the geometric $(c^\star / c)^2$
amplitude bias in `paraxialConfocalTrace3D`. -/
def normalizedParaxialTrace (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : ℂ :=
  ((c / cStar) ^ 2 : ℂ) * paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c

/-- Unfolding identity for `normalizedParaxialTrace`. -/
theorem normalizedParaxialTrace_def (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) :
    normalizedParaxialTrace η ℓ0 B0set cStar y0 =
      fun c : ℝ ↦ ((c / cStar) ^ 2 : ℂ) * paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c := by
  ext c; rw [normalizedParaxialTrace]

/-- Pointwise unfolding identity for `normalizedParaxialTrace`. -/
@[simp, grind =] theorem normalizedParaxialTrace_apply (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar : ℝ)
    (y0 : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    normalizedParaxialTrace η ℓ0 B0set cStar y0 c =
      ((c / cStar) ^ 2 : ℂ) * paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c := by
  rw [normalizedParaxialTrace]

private lemma complex_integral_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : ∫ x, ((f x : ℝ) : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa only [← Complex.coe_algebraMap] using integral_ofReal

private lemma normalizedParaxialTrace_eq {η ℓ0 cStar c : ℝ} (hcStar : cStar ≠ 0) (hc : c ≠ 0)
    (B0set : Set ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) :
    let C0 : ℝ := η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2
    let κ : ℝ := ((c / cStar) ^ 2 - 1) * (‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar
    let β : ℝ := ℓ0 ^ 2 * ((cStar / c) ^ 2 - 1) / (cStar * ‖y0‖)
    normalizedParaxialTrace η ℓ0 B0set cStar y0 c =
      (C0 : ℂ) * ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((w * κ : ℝ) : ℂ)) *
        fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β) ^ 2 := by
  rw [normalizedParaxialTrace_apply, paraxialConfocalTrace3D_apply, paraxialPSF3D_apply,
    paraxialMapInv_paraxialMap hc hcStar, sub_self, ← mul_assoc]
  have hpre : ((c / cStar) ^ 2 : ℂ) *
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ * ‖y0‖) ^ 2 : ℝ)) : ℂ) =
      ((η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hc, hcStar]
  rw [hpre]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, sub_self, smul_zero]
  rw [show w / cStar * ((c / cStar) ^ 2 - 1) * (‖rTr η y0‖ ^ 2 / ‖y0‖) =
      w * (((c / cStar) ^ 2 - 1) * (‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar) by ring,
    show w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖y0‖ - 1 / ‖y0‖) =
      w * (ℓ0 ^ 2 * ((cStar / c) ^ 2 - 1) / (cStar * ‖y0‖)) by ring]

private lemma normalizedParaxialTrace_self (η ℓ0 cStar : ℝ) (hcStar : cStar ≠ 0)
    (B0set : Set ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) :
    let C0 : ℝ := η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2
    normalizedParaxialTrace η ℓ0 B0set cStar y0 cStar =
      ((16 * C0 * ∫ w in B0set, w ^ 2 : ℝ) : ℂ) := by
  rw [normalizedParaxialTrace_eq hcStar hcStar, div_self hcStar]
  simp only [one_pow, sub_self, zero_mul, zero_div, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one, fresnelAperture_zero]
  rw [integral_mul_const, complex_integral_ofReal]
  push_cast; ring

/-- Strict global maximum at $c = c^\star$ for `normalizedParaxialTrace`: for all $c > 0$ with
$c \ne c^\star$, $\lVert \widetilde{\mathcal{F}}_{y_0}^{\mathrm{par}}(c) \rVert <
\lVert \widetilde{\mathcal{F}}_{y_0}^{\mathrm{par}}(c^\star) \rVert$. -/
theorem norm_normalizedParaxialTrace_lt_self {η ℓ0 cStar c : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hc : 0 < c) (hne : c ≠ cStar)
    (hy0 : y0 ≠ 0) (hB0 : B0set ⊆ Ioi 0) (hB0_pos : 0 < ∫ w in B0set, w ^ 2) :
    ‖normalizedParaxialTrace η ℓ0 B0set cStar y0 c‖ <
      ‖normalizedParaxialTrace η ℓ0 B0set cStar y0 cStar‖ := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  have hint_w2 : IntegrableOn (fun w : ℝ ↦ w ^ 2) B0set := by
    by_contra hnot
    rw [integral_undef hnot] at hB0_pos
    exact lt_irrefl 0 hB0_pos
  have hvol_pos : 0 < volume B0set := by
    by_contra hvol
    have hzero : volume B0set = 0 := le_antisymm (not_lt.mp hvol) zero_le
    simp [Measure.restrict_eq_zero.mpr hzero] at hB0_pos
  let C0 : ℝ := η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  let κ : ℝ := ((c / cStar) ^ 2 - 1) * (‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar
  let β : ℝ := ℓ0 ^ 2 * ((cStar / c) ^ 2 - 1) / (cStar * ‖y0‖)
  have hβ_ne : β ≠ 0 := by
    have hrat_ne : cStar / c ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hc.ne').mp h).symm
    have hsq_ne : (cStar / c) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
      rcases sq_eq_one_iff.mp h with h1 | h1
      · exact hrat_ne h1
      · linarith [div_pos hcStar hc])
    dsimp only [β]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hℓ0.ne') hsq_ne)
      (mul_ne_zero hcStar.ne' hy0_pos.ne')
  let g : ℝ → ℂ := fun w ↦ ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((w * κ : ℝ) : ℂ)) *
    fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β) ^ 2
  have hg_cont : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const))))).mul
      ((continuous_fresnelAperture_comp continuous_const
        (continuous_id.mul continuous_const)).pow 2)
  have hg_le : ∀ w : ℝ, ‖g w‖ ≤ 16 * w ^ 2 := fun w ↦ by
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w),
      norm_cexp_I, mul_one, norm_pow]
    have hG2 : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β)‖ ≤ 4 :=
      (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hG4 : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β)‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) hG2 2).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left hG4 (sq_nonneg w)).trans_eq (by ring)
  have hint_g : IntegrableOn g B0set :=
    (hint_w2.const_mul 16).mono' hg_cont.aestronglyMeasurable
      (.of_forall fun w ↦ by
        simpa [Real.norm_of_nonneg (by positivity : 0 ≤ 16 * w ^ 2)] using hg_le w)
  have hdiff_pos : 0 < ∫ w in B0set, (16 * w ^ 2 - ‖g w‖) := by
    have hsupp : Function.support (fun w : ℝ ↦ 16 * w ^ 2 - ‖g w‖) ∩ B0set = B0set := by
      refine inter_eq_right.mpr fun w hw ↦ ?_
      have hw_pos : 0 < w := hB0 hw
      have hwβ_ne : w * β ≠ 0 := mul_ne_zero hw_pos.ne' hβ_ne
      have hG_lt : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β)‖ < 4 :=
        (norm_fresnelAperture_lt (d := 2) (by norm_num)
          (Or.inr hwβ_ne)).trans_eq (by norm_num)
      have hG_sq_lt : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β)‖ ^ 2 < 16 := by
        nlinarith [norm_nonneg (fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β))]
      have hgw_lt : ‖g w‖ < 16 * w ^ 2 := by
        dsimp only [g]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w),
          norm_cexp_I, mul_one, norm_pow]
        nlinarith [sq_pos_of_pos hw_pos]
      exact ne_of_gt (sub_pos.mpr hgw_lt)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun w ↦ sub_nonneg.mpr (hg_le w))
      ((hint_w2.const_mul 16).sub hint_g.norm), hsupp]
    exact hvol_pos
  have hint_norm_lt : ∫ w in B0set, ‖g w‖ < 16 * ∫ w in B0set, w ^ 2 := by
    have hsub := integral_sub (hint_w2.const_mul 16) hint_g.norm
    rw [integral_const_mul] at hsub
    linarith
  rw [normalizedParaxialTrace_eq hcStar.ne' hc.ne',
    normalizedParaxialTrace_self η ℓ0 cStar hcStar.ne' B0set y0, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hC0_pos.le,
    Real.norm_of_nonneg (by positivity)]
  calc C0 * ‖∫ w in B0set, g w‖
      ≤ C0 * ∫ w in B0set, ‖g w‖ := mul_le_mul_of_nonneg_left
        (norm_integral_le_integral_norm g) hC0_pos.le
    _ < C0 * (16 * ∫ w in B0set, w ^ 2) := mul_lt_mul_of_pos_left hint_norm_lt hC0_pos
    _ = 16 * C0 * ∫ w in B0set, w ^ 2 := by ring

private lemma fresnelAperture_zero_hasDerivAt (ξ2 : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) t)
      (∫ u in unitCubeTransverse 2,
        cexp (cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)) * (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ))) ξ2 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict (unitCubeTransverse 2)
  have hfin : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  have _ : IsFiniteMeasure μ := ⟨by simp [μ, hfin]⟩
  have hmeas_set : MeasurableSet (unitCubeTransverse 2) := by
    have hcl : IsClosed (unitCubeTransverse 2) := by
      rw [show unitCubeTransverse 2 = ⋂ i : Fin 2, (fun u : EuclideanSpace ℝ (Fin 2) ↦ u i) ⁻¹'
        Icc (-1 : ℝ) 1 by ext u; simp [mem_unitCubeTransverse_iff]]
      exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    exact hcl.measurableSet
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t u ↦
    cexp (cI * ((‖u‖ ^ 2 / 2 * t : ℝ) : ℂ))
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t u ↦
    F t u * (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ))
  have hF_eq : (fun t : ℝ ↦ fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) t) =
      fun t ↦ ∫ u, F t u ∂μ := by
    ext t; rw [fresnelAperture_apply]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp [F]
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun t ↦
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((continuous_norm.pow 2).div_const 2).mul continuous_const)))
  have hF'_cont : Continuous (F' ξ2) :=
    (hF_cont ξ2).mul (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_norm.pow 2).div_const 2)))
  have hF_int : Integrable (F ξ2) μ :=
    Integrable.of_bound (hF_cont ξ2).aestronglyMeasurable 1
      (.of_forall fun u ↦ (norm_cexp_I _).le)
  have h_bound : ∀ᵐ u ∂μ, ∀ x ∈ (univ : Set ℝ), ‖F' x u‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem hmeas_set] with u hu x _
    rw [mem_unitCubeTransverse_iff] at hu
    dsimp only [F', F]
    rw [norm_mul, norm_cexp_I, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : u 0 ^ 2 ≤ 1 := by nlinarith only [(hu 0).1, (hu 0).2]
    have h1 : u 1 ^ 2 ≤ 1 := by nlinarith only [(hu 1).1, (hu 1).2]
    linarith
  have h_diff : ∀ᵐ u ∂μ, ∀ x ∈ (univ : Set ℝ), HasDerivAt (fun t ↦ F t u) (F' x u) x := by
    refine .of_forall fun u x _ ↦ ?_
    have hlin0 : HasDerivAt (fun t : ℝ ↦ cI * (((‖u‖ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ)))
        (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) x := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
          ((‖u‖ ^ 2 / 2 : ℝ) : ℂ)).const_mul cI)
    have hlin : HasDerivAt (fun t : ℝ ↦ cI * ((‖u‖ ^ 2 / 2 * t : ℝ) : ℂ))
        (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ)) x :=
      hlin0.congr_of_eventuallyEq (.of_forall fun t ↦ by push_cast; ring)
    exact (Complex.hasDerivAt_exp _).comp x hlin
  rw [hF_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ ↦ 1) univ_mem (.of_forall fun x ↦ (hF_cont x).aestronglyMeasurable)
    hF_int hF'_cont.aestronglyMeasurable h_bound (integrable_const 1) h_diff).2

private lemma norm_fresnelAperture_zero_deriv_le (ξ2 : ℝ) :
    ‖∫ u in unitCubeTransverse 2,
      cexp (cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)) * (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 4 := by
  have hfin : volume (unitCubeTransverse 2) < ⊤ :=
    (volume_unitCubeTransverse 2).trans_lt (ENNReal.pow_lt_top (by norm_num))
  refine (norm_setIntegral_le_of_norm_le_const hfin (C := 1) fun u hu ↦ ?_).trans_eq ?_
  · rw [mem_unitCubeTransverse_iff] at hu
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : u 0 ^ 2 ≤ 1 := by nlinarith only [(hu 0).1, (hu 0).2]
    have h1 : u 1 ^ 2 ≤ 1 := by nlinarith only [(hu 1).1, (hu 1).2]
    rw [norm_mul, norm_cexp_I, one_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [volume_real_unitCubeTransverse]; norm_num

/-- At $c = c^\star$, the squared modulus of `paraxialConfocalTrace3D` has strictly negative
derivative $-(4 / c^\star) \lVert \mathcal{F}_{y_0}^{\mathrm{par}}(c^\star) \rVert^2$
(`prop:amplitude` / Fig. 2 analysis). -/
theorem hasDerivAt_norm_sq_paraxialConfocalTrace3D_at {η ℓ0 cStar wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hy0 : y0 ≠ 0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax) :
    HasDerivAt (fun c ↦ ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c‖ ^ 2)
      (-(4 / cStar) * ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 cStar‖ ^ 2) cStar := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  have hwMax : 0 ≤ wMax := hwMin.le.trans hw
  have hB0_nonneg : B0set ⊆ Icc 0 wMax := hB0.trans (Icc_subset_Icc hwMin.le le_rfl)
  let C0 : ℝ := η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y0‖ ^ 2) ^ 2
  let κ : ℝ → ℝ := fun c ↦ ((c / cStar) ^ 2 - 1) * (‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar
  let κ' : ℝ → ℝ := fun c ↦ (2 * c / cStar ^ 2) * (‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar
  let β : ℝ → ℝ := fun c ↦ ℓ0 ^ 2 * ((cStar / c) ^ 2 - 1) / (cStar * ‖y0‖)
  let β' : ℝ → ℝ := fun c ↦ ℓ0 ^ 2 * (-2 * cStar ^ 2 / c ^ 3) / (cStar * ‖y0‖)
  let G' : ℝ → ℂ := fun ξ2 ↦ ∫ u in unitCubeTransverse 2,
    cexp (cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)) * (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ))
  let F : ℝ → ℝ → ℂ := fun c w ↦
    ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((w * κ c : ℝ) : ℂ)) *
      fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) ^ 2
  let F' : ℝ → ℝ → ℂ := fun c w ↦
    ((w ^ 2 : ℝ) : ℂ) *
      (cexp (cI * ((w * κ c : ℝ) : ℂ)) * (cI * ((w * κ' c : ℝ) : ℂ)) *
          fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) ^ 2 +
        cexp (cI * ((w * κ c : ℝ) : ℂ)) *
          (2 * fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) *
            (G' (w * β c) * ((w * β' c : ℝ) : ℂ))))
  let s : Set ℝ := Ioo (cStar / 2) (3 * cStar / 2)
  have hs_nhds : s ∈ 𝓝 cStar := Ioo_mem_nhds (by linarith) (by linarith)
  let μB : Measure ℝ := volume.restrict B0set
  have hB0_vol : volume B0set < ⊤ :=
    (measure_mono hB0_nonneg).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have _ : IsFiniteMeasure μB := ⟨by simp [μB, hB0_vol]⟩
  have h_in_Icc : ∀ᵐ w ∂μB, w ∈ Icc wMin wMax :=
    ae_mono (Measure.restrict_mono hB0 le_rfl) (ae_restrict_mem measurableSet_Icc)
  have hκ_der : ∀ c : ℝ, HasDerivAt κ (κ' c) c := fun c ↦ by
    have h1 := ((((hasDerivAt_id c).div_const cStar).pow 2).sub_const 1).mul_const
      ((‖rTr η y0‖ ^ 2 / ‖y0‖) / cStar)
    refine h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [κ]; simp only [Pi.pow_apply, id_eq]; ring
    · dsimp only [κ']; simp only [id_eq]; ring
  have hβ_der : ∀ {c : ℝ}, c ≠ 0 → HasDerivAt β (β' c) c := fun {c} hc ↦ by
    have h1 := (((((hasDerivAt_inv hc).const_mul cStar).pow 2).sub_const 1).const_mul
      (ℓ0 ^ 2 / (cStar * ‖y0‖)))
    refine h1.congr_of_eventuallyEq (.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp only [β]; simp only [Pi.pow_apply]; ring
    · dsimp only [β']
      simp only [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      push_cast
      field_simp [hc, hcStar.ne', hy0_pos.ne']
  have hF_cont : ∀ c : ℝ, Continuous (F c) := fun c ↦
    ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const))))).mul
      ((continuous_fresnelAperture_comp continuous_const
        (continuous_id.mul continuous_const)).pow 2)
  have hβ_zero : β cStar = 0 := by dsimp only [β]; simp [hcStar.ne']
  have hκ_zero : κ cStar = 0 := by dsimp only [κ]; simp [hcStar.ne']
  have hF'_meas : AEStronglyMeasurable (F' cStar) μB := by
    have hcont : Continuous (F' cStar) := by
      have heq : F' cStar = fun w ↦ ((w ^ 2 : ℝ) : ℂ) *
          ((cI * ((w * κ' cStar : ℝ) : ℂ)) * 16 +
            2 * 4 * (G' 0 * ((w * β' cStar : ℝ) : ℂ))) := by
        ext w
        simp only [F', hκ_zero, hβ_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
          fresnelAperture_zero, one_mul]
        ring
      rw [heq]
      have h1 : Continuous fun w : ℝ ↦ cI * ((w * κ' cStar : ℝ) : ℂ) * 16 :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))).mul continuous_const
      have h2 : Continuous fun w : ℝ ↦ 2 * 4 * (G' 0 * ((w * β' cStar : ℝ) : ℂ)) :=
        continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))
      exact (Complex.continuous_ofReal.comp (continuous_pow 2)).mul (h1.add h2)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F cStar) μB :=
    ((hF_cont cStar).continuousOn.integrableOn_Icc.mono_set hB0).integrable
  let Mκ' := (3 / cStar ^ 2) * (‖rTr η y0‖ ^ 2 / ‖y0‖)
  let Mβ' := 16 * ℓ0 ^ 2 / (cStar ^ 2 * ‖y0‖)
  let M_bound := wMax ^ 3 * (16 * Mκ' + 32 * Mβ')
  have hM_bound : ∀ᵐ w ∂μB, ∀ c ∈ s, ‖F' c w‖ ≤ M_bound := by
    filter_upwards [h_in_Icc] with w hw c hc
    have hc_pos : 0 < c := by dsimp only [s] at hc; linarith [hc.1]
    have hc_gt : cStar / 2 < c := hc.1
    have hc_lt : c < 3 * cStar / 2 := hc.2
    have hw_nn : 0 ≤ w := hwMin.le.trans hw.1
    have hw_le : w ≤ wMax := hw.2
    have hκ'_le : |κ' c| ≤ Mκ' := by
      dsimp only [κ', Mκ']
      rw [abs_div, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hc_pos, abs_of_pos (sq_pos_of_pos hcStar), abs_of_pos hcStar,
        abs_of_nonneg (div_nonneg (sq_nonneg _) hy0_pos.le)]
      have h1 : 2 * c / cStar ^ 2 ≤ 3 / cStar := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hcStar) hcStar]
        nlinarith [sq_nonneg cStar]
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (div_nonneg (sq_nonneg ‖rTr η y0‖) hy0_pos.le))
        hcStar.le
      exact h2.trans_eq (by field_simp [hcStar.ne'])
    have hβ'_le : |β' c| ≤ Mβ' := by
      dsimp only [β', Mβ']
      simp only [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hcStar), abs_of_pos (pow_pos hc_pos 3),
        abs_of_pos (sq_pos_of_pos hℓ0), abs_of_pos hcStar, abs_of_pos hy0_pos]
      have hc3 : (cStar / 2) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hc_gt.le 3
      have h1 : 2 * cStar ^ 2 / c ^ 3 ≤ 16 / cStar := by
        rw [div_le_div_iff₀ (pow_pos hc_pos 3) hcStar]
        have : (cStar / 2) ^ 3 = cStar ^ 3 / 8 := by ring
        nlinarith [sq_nonneg cStar]
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg ℓ0)) (mul_pos hcStar hy0_pos).le
      exact h2.trans_eq (by field_simp [hcStar.ne', hy0_pos.ne'])
    have hG_bd : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c)‖ ≤ 4 :=
      (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hG'_bd : ‖G' (w * β c)‖ ≤ 4 := norm_fresnelAperture_zero_deriv_le (w * β c)
    dsimp only [F']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
    have hsum_le : ‖cexp (cI * ((w * κ c : ℝ) : ℂ)) * (cI * ((w * κ' c : ℝ) : ℂ)) *
          fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) ^ 2 +
        cexp (cI * ((w * κ c : ℝ) : ℂ)) *
          (2 * fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) *
            (G' (w * β c) * ((w * β' c : ℝ) : ℂ)))‖ ≤
        wMax * (16 * Mκ' + 32 * Mβ') := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_cexp_I, one_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_mul, abs_of_nonneg hw_nn,
        norm_mul, norm_cexp_I, one_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hG2 : ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c)‖ ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (norm_nonneg _) hG_bd 2).trans_eq (by norm_num)
      have ht1 : w * |κ' c| * ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c)‖ ^ 2 ≤
          wMax * Mκ' * 16 :=
        mul_le_mul (mul_le_mul hw_le hκ'_le (abs_nonneg _) hwMax) hG2
          (by positivity) (by positivity)
      have ht2 : 2 * ‖fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c)‖ *
          (‖G' (w * β c)‖ * (w * |β' c|)) ≤ 2 * 4 * (4 * (wMax * Mβ')) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hG_bd (by norm_num))
          (mul_le_mul hG'_bd (mul_le_mul hw_le hβ'_le (abs_nonneg _) hwMax)
            (by positivity) (by positivity))
          (by positivity) (by positivity)
      linarith
    have hw2_le : w ^ 2 ≤ wMax ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
    calc w ^ 2 * ‖_‖ ≤ wMax ^ 2 * (wMax * (16 * Mκ' + 32 * Mβ')) :=
          mul_le_mul hw2_le hsum_le (norm_nonneg _) (by positivity)
      _ = M_bound := by dsimp only [M_bound]; ring
  have hF_diff : ∀ᵐ w ∂μB, ∀ c ∈ s, HasDerivAt (fun t ↦ F t w) (F' c w) c := by
    refine .of_forall fun w c hc ↦ ?_
    have hc_ne : c ≠ 0 := by dsimp only [s] at hc; linarith [hc.1]
    have hExp : HasDerivAt (fun t ↦ cexp (cI * ((w * κ t : ℝ) : ℂ)))
        (cexp (cI * ((w * κ c : ℝ) : ℂ)) * (cI * ((w * κ' c : ℝ) : ℂ))) c := by
      have hlin := ((((hκ_der c).const_mul w).ofReal_comp).const_mul cI)
      exact ((Complex.hasDerivAt_exp _).comp c hlin).congr_deriv (by push_cast; ring)
    have hFres : HasDerivAt (fun t ↦ fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β t) ^ 2)
        (2 * fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) *
          (G' (w * β c) * ((w * β' c : ℝ) : ℂ))) c := by
      have h1 := (fresnelAperture_zero_hasDerivAt (w * β c)).scomp c ((hβ_der hc_ne).const_mul w)
      exact (h1.pow 2).congr_deriv (by
        change (2 : ℂ) * fresnelAperture (0 : EuclideanSpace ℝ (Fin 2)) (w * β c) ^ 1 *
          ((w * β' c : ℝ) • G' (w * β c)) = _
        rw [pow_one, Complex.real_smul]; ring)
    exact (((hExp.fun_mul hFres).const_mul ((w ^ 2 : ℝ) : ℂ)).congr_of_eventuallyEq
      (.of_forall fun t ↦ by dsimp only [F]; ring)).congr_deriv (by dsimp only [F'])
  have hg_der : HasDerivAt (fun c ↦ ∫ w in B0set, F c w) (∫ w in B0set, F' cStar w) cStar :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ M_bound) hs_nhds (.of_forall fun c ↦ (hF_cont c).aestronglyMeasurable)
      hF_int hF'_meas hM_bound (integrable_const M_bound) hF_diff).2
  let g : ℝ → ℂ := fun c ↦ ∫ w in B0set, F c w
  let g' : ℂ := ∫ w in B0set, F' cStar w
  have hg0_im : (g cStar).im = 0 := by
    have heq : g cStar = ((16 * ∫ w in B0set, w ^ 2 : ℝ) : ℂ) := by
      dsimp only [g]
      have hcon : (fun w : ℝ ↦ F cStar w) = fun w ↦ ((16 * w ^ 2 : ℝ) : ℂ) := by
        ext w
        simp only [F, hκ_zero, hβ_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
          mul_one, fresnelAperture_zero, show ((2 : ℂ) ^ 2) ^ 2 = (16 : ℂ) by norm_num]
        push_cast; ring
      rw [hcon, complex_integral_ofReal, integral_const_mul]
    rw [heq, Complex.ofReal_im]
  have hg'_re : g'.re = 0 := by
    let rG : ℝ := ∫ u in unitCubeTransverse 2, ‖u‖ ^ 2 / 2
    have hG'0 : G' 0 = cI * (rG : ℂ) := by
      have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          cexp (cI * ((‖u‖ ^ 2 / 2 * 0 : ℝ) : ℂ)) * (cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ))) =
          fun u ↦ cI * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ) := by
        ext u; simp
      dsimp only [G', rG]
      rw [heq, integral_const_mul, complex_integral_ofReal]
    have hF'eq : (fun w ↦ F' cStar w) =
        fun w ↦ cI * ((w ^ 2 * (16 * (w * κ' cStar) + 8 * rG * (w * β' cStar)) : ℝ) : ℂ) := by
      ext w
      simp only [F', hκ_zero, hβ_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        fresnelAperture_zero, one_mul, hG'0]
      push_cast; ring
    have heq : g' = cI * ((∫ w in B0set,
        w ^ 2 * (16 * (w * κ' cStar) + 8 * rG * (w * β' cStar)) : ℝ) : ℂ) := by
      dsimp only [g']
      rw [hF'eq, integral_const_mul, complex_integral_ofReal]
    rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hg_sq_der : HasDerivAt (fun c ↦ ‖g c‖ ^ 2) 0 cStar := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt cStar hg_der
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt cStar hg_der
    have hsq := (hre.pow 2).add (him.pow 2)
    refine hsq.congr_of_eventuallyEq (.of_forall fun c ↦ ?_) |>.congr_deriv ?_
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Pi.add_apply, sq]
      rfl
    · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      dsimp only [g, g'] at hg0_im hg'_re
      rw [hg0_im, hg'_re]
      ring
  have hpre_der : HasDerivAt (fun c ↦ C0 ^ 2 * (cStar / c) ^ 4)
      (C0 ^ 2 * (-(4 / cStar))) cStar := by
    have h1 := (((hasDerivAt_inv hcStar.ne').const_mul cStar).pow 4).const_mul (C0 ^ 2)
    refine h1.congr_of_eventuallyEq (.of_forall fun c ↦ ?_) |>.congr_deriv ?_
    · simp only [div_eq_mul_inv, Pi.pow_apply]
    · field_simp [hcStar.ne']; ring
  have hprod := hpre_der.mul hg_sq_der
  have htrace_eq : ∀ c ∈ s, ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c‖ ^ 2 =
      C0 ^ 2 * (cStar / c) ^ 4 * ‖g c‖ ^ 2 := fun c hc ↦ by
    have hc_pos : 0 < c := by dsimp only [s] at hc; linarith [hc.1]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have h1 : paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c =
        (((cStar / c) ^ 2 : ℝ) : ℂ) * normalizedParaxialTrace η ℓ0 B0set cStar y0 c := by
      rw [normalizedParaxialTrace_apply]
      have hc2 : (((cStar / c) ^ 2 : ℝ) : ℂ) * ((c / cStar) ^ 2 : ℂ) = 1 := by
        push_cast; field_simp [hc_ne, hcStar.ne']
      rw [← mul_assoc, hc2, one_mul]
    rw [h1, normalizedParaxialTrace_eq hcStar.ne' hc_ne, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
    dsimp only [C0, g, κ, β]
    ring
  refine hprod.congr_of_eventuallyEq (Filter.eventually_of_mem hs_nhds htrace_eq) |>.congr_deriv ?_
  have hself := htrace_eq cStar (mem_of_mem_nhds hs_nhds)
  rw [hself, div_self hcStar.ne', one_pow, mul_one]
  ring

/-- Counterexample refuting the literal unnormalized `prop:amplitude` claim: whenever
$\int_{B_0} \omega^2\,\mathrm{d}\omega > 0$, there exists $c \in (0, c^\star)$ with strictly
larger unnormalized paraxial confocal amplitude $\lVert \mathcal{F}_{y_0}^{\mathrm{par}}(c) \rVert >
\lVert \mathcal{F}_{y_0}^{\mathrm{par}}(c^\star) \rVert$. -/
theorem exists_lt_norm_paraxialConfocalTrace3D {η ℓ0 cStar wMin wMax : ℝ}
    {B0set : Set ℝ} {y0 : EuclideanSpace ℝ (Fin 3)}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hcStar : 0 < cStar) (hy0 : y0 ≠ 0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hB0_pos : 0 < ∫ w in B0set, w ^ 2) :
    ∃ c ∈ Ioo 0 cStar,
      ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 cStar‖ <
        ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c‖ := by
  have hy0_pos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
  have hself_ne : paraxialConfocalTrace3D η ℓ0 B0set cStar y0 cStar ≠ 0 := by
    have hnorm := normalizedParaxialTrace_self η ℓ0 cStar hcStar.ne' B0set y0
    rw [normalizedParaxialTrace_apply, div_self (Complex.ofReal_ne_zero.mpr hcStar.ne'),
      one_pow, one_mul] at hnorm
    rw [hnorm, ne_eq, Complex.ofReal_eq_zero]
    positivity
  let f : ℝ → ℝ := fun c ↦ ‖paraxialConfocalTrace3D η ℓ0 B0set cStar y0 c‖ ^ 2
  have hder := hasDerivAt_norm_sq_paraxialConfocalTrace3D_at hη hℓ0 hcStar hy0 hwMin hw hB0
  have hneg : -(4 / cStar) * f cStar < 0 := by
    have hpos : 0 < f cStar := sq_pos_of_pos (norm_pos_iff.mpr hself_ne)
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) hcStar]
  have htend := hder.tendsto_slope_zero_left
  have hev1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (f (cStar + t) - f cStar) < 0 :=
    htend.eventually (gt_mem_nhds hneg)
  have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < cStar + t :=
    ((tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by linarith : (0 : ℝ) < cStar + 0))
  have hev3 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
  have hsq_lt : f cStar < f (cStar + t) := by
    have h1 : 0 < t * (t⁻¹ * (f (cStar + t) - f cStar)) := mul_pos_of_neg_of_neg ht3 ht1
    have h2 : t * (t⁻¹ * (f (cStar + t) - f cStar)) = f (cStar + t) - f cStar := by
      field_simp [ht3.ne]
    linarith
  refine ⟨cStar + t, ⟨ht2, by linarith⟩, ?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

end Papers.arxiv_2505_07566
