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

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paraxial Shift Symmetry of the Point Spread Function (`lem:symF`)

Establishes the $O(\eta^{-1/2})$ paraxial shift symmetry (`lem:symF`) for both the leading-order
paraxial PSF (`paraxialPSF3D`) and the full Helmholtz PSF (`pointSpreadFunction3D`), along with
the specialization to the paraxial focal region around $y_0$.

## Main declarations

* `abs_axialCoord_le_norm`, `norm_transverseProj_le_norm`, `rescaledTransverse_add`,
  `rescaledTransverse_paraxialMap`, `rescaledTransverse_add_smul`, `norm_paraxialMapInv_le`,
  `paraxialPt_rescaledTransverse_axial`: reusable coordinate and paraxial-map estimates.
* `lem_symF_paraxial`, `lem_symF`, `lem_symF_focalRegion`: $O(\eta^{-1/2})$ paraxial shift
  symmetry $F^c(\varphi_c(y_0) + \eta \Delta z, y) = F^c(\varphi_c(y_0), y -
  \varphi_c^{-1}(\eta \Delta z)) + O(\eta^{-1/2})$.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 4.4, Lemma `\label{lem:symF}` (`L995--1049`).
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate RealInnerProductSpace

local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "pInv" => paraxialMapInv
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-- Axial coordinate magnitude bound $|v^\parallel| \le \lVert v \rVert$. -/
theorem abs_axialCoord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    |axialCoord v| ≤ ‖v‖ := by
  simpa [axialCoord_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v (Fin.last d)

/-- Transverse projection norm bound $\lVert \mathbf{P}^\perp v \rVert \le \lVert v \rVert$. -/
theorem norm_transverseProj_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖transverseProj v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← fromTransverseAxial_eta v, norm_sq_fromTransverseAxial]
  simp [sq_nonneg]

/-- Additivity of `rescaledTransverse`. -/
theorem rescaledTransverse_add {η : ℝ} (x y : EuclideanSpace ℝ (Fin 3)) :
    rTr η (x + y) = rTr η x + rTr η y := by
  simp only [rescaledTransverse_apply, transverseProj_add, smul_add]

/-- Action of `rescaledTransverse` on `paraxialMap c cStar y0`. -/
theorem rescaledTransverse_paraxialMap (η c cStar : ℝ) (y0 : EuclideanSpace ℝ (Fin 3)) :
    rTr η (pMap c cStar y0) = (c / cStar) ^ 2 • rTr η y0 := by
  rw [rescaledTransverse_apply, transverseProj_paraxialMap, smul_comm,
    ← rescaledTransverse_apply]

/-- Action of `rescaledTransverse` under an $\eta$-scaled translation `p + η • v`. -/
theorem rescaledTransverse_add_smul {η : ℝ} (hη : 0 < η) (p v : EuclideanSpace ℝ (Fin 3)) :
    rTr η (p + η • v) = rTr η p + Real.sqrt η • transverseProj v := by
  rw [rescaledTransverse_apply, transverseProj_add, transverseProj_smul, smul_add, smul_smul,
    ← rescaledTransverse_apply, show (Real.sqrt η)⁻¹ * η = Real.sqrt η by
      rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hη), Real.mul_self_sqrt hη.le]]

/-- Operator norm bound for `paraxialMapInv`. -/
theorem norm_paraxialMapInv_le {c cStar ΔR : ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hΔR : 0 ≤ ΔR)
    {Δz : EuclideanSpace ℝ (Fin 3)} (hΔz : ‖Δz‖ ≤ ΔR) :
    ‖pInv c cStar Δz‖ ≤ ((cStar / c) ^ 2 + cStar / c) * ΔR := by
  set v := pInv c cStar Δz
  have htr : ‖transverseProj v‖ ≤ (cStar / c) ^ 2 * ΔR := by
    simp only [v, paraxialMapInv_apply, transverseProj_paraxialMap, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_transverseProj_le_norm Δz).trans hΔz) (sq_nonneg _)
  have hax : |axialCoord v| ≤ (cStar / c) * ΔR := by
    simp only [v, paraxialMapInv_apply, axialCoord_paraxialMap, abs_mul,
      abs_of_pos (div_pos hcStar hc)]
    exact mul_le_mul_of_nonneg_left ((abs_axialCoord_le_norm Δz).trans hΔz) (div_pos hcStar hc).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← fromTransverseAxial_eta v, norm_sq_fromTransverseAxial, ← sq_abs (axialCoord v)]
  have htr2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
  have hax2 := pow_le_pow_left₀ (abs_nonneg _) hax 2
  have hcross : 0 ≤ 2 * ((cStar / c) ^ 2 * ΔR) * ((cStar / c) * ΔR) := by positivity
  nlinarith

/-- Reconstruction identity `paraxialPt η (rTr η q) (axialCoord q) = q` for $\eta > 0$. -/
theorem paraxialPt_rescaledTransverse_axial {η : ℝ} (hη : 0 < η)
    (q : EuclideanSpace ℝ (Fin 3)) :
    paraxialPt η (rTr η q) (axialCoord q) = q := by
  rw [paraxialPt_apply, rescaledTransverse_apply, smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr hη),
    fromTransverseAxial_eta]

private lemma norm_paraxial_shift_step {η m R V : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : 0 < m) (hR : 0 ≤ R) (hV : 0 ≤ V) {p v : EuclideanSpace ℝ (Fin 3)}
    (hpPerp : ‖rTr η p‖ ≤ R) (hpPar : m ≤ axialCoord p) (hv : ‖v‖ ≤ V)
    (hstep : η * V ≤ m / 2) :
    m / 2 ≤ axialCoord (p + η • v) ∧ m / 2 ≤ ‖p + η • v‖ ∧ m ≤ ‖p‖ ∧
      rTr η (p + η • v) = rTr η p + Real.sqrt η • transverseProj v ∧
      ‖rTr η (p + η • v)‖ ≤ R + V ∧ |‖p + η • v‖ - ‖p‖| ≤ V * η ∧
      |‖p + η • v‖ - ‖p‖ - η * axialCoord v| ≤
        (2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) / m * (η * Real.sqrt η) := by
  have hv_ax : |axialCoord v| ≤ V := (abs_axialCoord_le_norm v).trans hv
  have hv_tr : ‖transverseProj v‖ ≤ V := (norm_transverseProj_le_norm v).trans hv
  have hax_ge : m / 2 ≤ axialCoord (p + η • v) := by
    rw [axialCoord_add, axialCoord_smul]
    nlinarith [(abs_le.mp hv_ax).1]
  have hp_ge : m ≤ ‖p‖ := hpPar.trans ((le_abs_self _).trans (abs_axialCoord_le_norm p))
  have hq_ge : m / 2 ≤ ‖p + η • v‖ :=
    hax_ge.trans ((le_abs_self _).trans (abs_axialCoord_le_norm _))
  have hrTr_eq := rescaledTransverse_add_smul hη0 p v
  have hs_le1 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hrTr_norm : ‖rTr η (p + η • v)‖ ≤ R + V := by
    rw [hrTr_eq]
    refine (norm_add_le _ _).trans (add_le_add hpPerp ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η)]
    exact (mul_le_mul hs_le1 hv_tr (norm_nonneg _) zero_le_one).trans_eq (one_mul V)
  have hdiff_le : |‖p + η • v‖ - ‖p‖| ≤ V * η := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hη0.le, mul_comm η]
    exact mul_le_mul_of_nonneg_right hv hη0.le
  have hη_le_sq : η ≤ Real.sqrt η := by
    simpa [Real.mul_self_sqrt hη0.le] using
      mul_le_mul_of_nonneg_left hs_le1 (Real.sqrt_nonneg η)
  have hden : m ≤ ‖p + η • v‖ + ‖p‖ := by linarith
  have hp_eq : p = paraxialPt η (rTr η p) (axialCoord p) :=
    (paraxialPt_rescaledTransverse_axial hη0 p).symm
  have hpar_diff : 0 ≤ ‖p‖ - axialCoord p ∧ ‖p‖ - axialCoord p ≤ R ^ 2 / (2 * m) * η := by
    refine ⟨sub_nonneg.mpr ((le_abs_self _).trans (abs_axialCoord_le_norm p)), ?_⟩
    have hsq : ‖p‖ ^ 2 - axialCoord p ^ 2 = η * ‖rTr η p‖ ^ 2 := by
      conv_lhs =>
        rw [hp_eq, paraxialPt_apply, norm_sq_fromTransverseAxial, axialCoord_fromTransverseAxial]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη0.le]
      ring
    have heq : ‖p‖ - axialCoord p = η * ‖rTr η p‖ ^ 2 / (‖p‖ + axialCoord p) := by
      rw [← hsq]
      field_simp [(show 0 < ‖p‖ + axialCoord p by linarith).ne']
      ring
    rw [heq]
    calc η * ‖rTr η p‖ ^ 2 / (‖p‖ + axialCoord p)
        ≤ η * R ^ 2 / (2 * m) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hpPerp 2) hη0.le) (by positivity) (by linarith)
      _ = R ^ 2 / (2 * m) * η := by ring
  have herr : |‖p + η • v‖ - ‖p‖ - η * axialCoord v| ≤
      (2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) / m * (η * Real.sqrt η) := by
    have hinner : inner ℝ p v = Real.sqrt η * inner ℝ (rTr η p) (transverseProj v) +
        axialCoord p * axialCoord v := by
      conv_lhs =>
        rw [hp_eq, paraxialPt_apply, ← fromTransverseAxial_eta v, inner_fromTransverseAxial,
          real_inner_smul_left]
    have hsq_diff : ‖p + η • v‖ ^ 2 - ‖p‖ ^ 2 = 2 * η * inner ℝ p v + η ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη0.le, real_inner_smul_right]
      ring
    have hab : ‖p + η • v‖ - ‖p‖ - η * axialCoord v =
        (2 * η * Real.sqrt η * inner ℝ (rTr η p) (transverseProj v) -
          2 * η * (‖p‖ - axialCoord p) * axialCoord v -
          η * axialCoord v * (‖p + η • v‖ - ‖p‖) + η ^ 2 * ‖v‖ ^ 2) /
          (‖p + η • v‖ + ‖p‖) := by
      have hden_pos : 0 < ‖p + η • v‖ + ‖p‖ := by linarith
      rw [eq_div_iff hden_pos.ne']
      have hnum : (‖p + η • v‖ - ‖p‖ - η * axialCoord v) * (‖p + η • v‖ + ‖p‖) =
          (‖p + η • v‖ ^ 2 - ‖p‖ ^ 2) - η * axialCoord v * (‖p + η • v‖ - ‖p‖) -
            2 * η * ‖p‖ * axialCoord v := by ring
      rw [hnum, hsq_diff, hinner]
      ring
    rw [hab, abs_div, abs_of_pos (show 0 < ‖p + η • v‖ + ‖p‖ by linarith [hden, hm])]
    have h1 : |2 * η * Real.sqrt η * inner ℝ (rTr η p) (transverseProj v)| ≤
        2 * R * V * (η * Real.sqrt η) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hpPerp hv_tr (norm_nonneg _) hR)) (by positivity)).trans_eq (by ring)
    have h2 : |2 * η * (‖p‖ - axialCoord p) * axialCoord v| ≤
        (R ^ 2 * V / m) * (η * Real.sqrt η) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hpar_diff.1]
      calc 2 * η * (‖p‖ - axialCoord p) * |axialCoord v|
          ≤ 2 * η * (R ^ 2 / (2 * m) * η) * V := by gcongr; exact hpar_diff.2
        _ = (R ^ 2 * V / m) * (η * η) := by field_simp [hm.ne']
        _ ≤ (R ^ 2 * V / m) * (η * Real.sqrt η) := by gcongr
    have h3 : |η * axialCoord v * (‖p + η • v‖ - ‖p‖)| ≤ V ^ 2 * (η * Real.sqrt η) := by
      rw [abs_mul, abs_mul, abs_of_pos hη0]
      calc η * |axialCoord v| * |‖p + η • v‖ - ‖p‖| ≤ η * V * (V * η) := by gcongr
        _ = V ^ 2 * (η * η) := by ring
        _ ≤ V ^ 2 * (η * Real.sqrt η) := by gcongr
    have h4 : |η ^ 2 * ‖v‖ ^ 2| ≤ V ^ 2 * (η * Real.sqrt η) := by
      rw [abs_of_nonneg (by positivity)]
      calc η ^ 2 * ‖v‖ ^ 2 ≤ (η * Real.sqrt η) * V ^ 2 :=
            mul_le_mul (by nlinarith [hη_le_sq, hη0.le])
              (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity) (by positivity)
        _ = V ^ 2 * (η * Real.sqrt η) := by ring
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)
    have hnum_le : |2 * η * Real.sqrt η * inner ℝ (rTr η p) (transverseProj v) -
        2 * η * (‖p‖ - axialCoord p) * axialCoord v -
        η * axialCoord v * (‖p + η • v‖ - ‖p‖) + η ^ 2 * ‖v‖ ^ 2| ≤
        (2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) * (η * Real.sqrt η) := by
      calc _ ≤ 2 * R * V * (η * Real.sqrt η) + R ^ 2 * V / m * (η * Real.sqrt η) +
            V ^ 2 * (η * Real.sqrt η) + V ^ 2 * (η * Real.sqrt η) := htri
        _ = (2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) * (η * Real.sqrt η) := by ring
    calc |2 * η * Real.sqrt η * inner ℝ (rTr η p) (transverseProj v) -
          2 * η * (‖p‖ - axialCoord p) * axialCoord v -
          η * axialCoord v * (‖p + η • v‖ - ‖p‖) + η ^ 2 * ‖v‖ ^ 2| / (‖p + η • v‖ + ‖p‖)
        ≤ ((2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) * (η * Real.sqrt η)) / m :=
          div_le_div₀ (by positivity) hnum_le hm hden
      _ = (2 * R * V + R ^ 2 * V / m + 2 * V ^ 2) / m * (η * Real.sqrt η) := by ring
  exact ⟨hax_ge, hq_ge, hp_ge, hrTr_eq, hrTr_norm, hdiff_le, herr⟩

private lemma norm_prod4_sub_le {D1 D2 M_D dD dE dQ dG : ℝ} {E1 E2 Q1 Q2 G1 G2 : ℂ}
    (hD2 : D2 ^ 2 ≤ M_D ^ 2) (hD_sq : |D1 ^ 2 - D2 ^ 2| ≤ dD)
    (hE1 : ‖E1‖ = 1) (hE2 : ‖E2‖ = 1) (hQ1 : ‖Q1‖ = 1) (hQ2 : ‖Q2‖ = 1)
    (hG1 : ‖G1‖ ^ 2 ≤ 16) (hE : ‖E1 - E2‖ ≤ dE) (hQ : ‖Q1 - Q2‖ ≤ dQ)
    (hG : ‖G1 ^ 2 - G2 ^ 2‖ ≤ dG) (hdD : 0 ≤ dD) (hdE : 0 ≤ dE) (hdQ : 0 ≤ dQ) :
    ‖(D1 ^ 2 : ℂ) * E1 * Q1 * G1 ^ 2 - (D2 ^ 2 : ℂ) * E2 * Q2 * G2 ^ 2‖ ≤
      16 * dD + M_D ^ 2 * (16 * dE + 16 * dQ + dG) := by
  rw [show (D1 ^ 2 : ℂ) * E1 * Q1 * G1 ^ 2 - (D2 ^ 2 : ℂ) * E2 * Q2 * G2 ^ 2 =
    ((D1 ^ 2 - D2 ^ 2 : ℝ) : ℂ) * (E1 * Q1 * G1 ^ 2) + ((D2 ^ 2 : ℝ) : ℂ) *
      ((E1 - E2) * Q1 * G1 ^ 2 + E2 * ((Q1 - Q2) * G1 ^ 2 + Q2 * (G1 ^ 2 - G2 ^ 2))) by
    push_cast; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_pow,
      hE1, hQ1, one_mul, one_mul]
    exact (mul_le_mul hD_sq hG1 (by positivity) hdD).trans_eq (by ring)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg D2)]
    have hin : ‖(E1 - E2) * Q1 * G1 ^ 2 +
        E2 * ((Q1 - Q2) * G1 ^ 2 + Q2 * (G1 ^ 2 - G2 ^ 2))‖ ≤ 16 * dE + 16 * dQ + dG := by
      have h1 : ‖(E1 - E2) * Q1 * G1 ^ 2‖ ≤ 16 * dE := by
        rw [norm_mul, norm_mul, norm_pow, hQ1, mul_one]
        exact (mul_le_mul hE hG1 (by positivity) hdE).trans_eq (by ring)
      have h2 : ‖E2 * ((Q1 - Q2) * G1 ^ 2 + Q2 * (G1 ^ 2 - G2 ^ 2))‖ ≤ 16 * dQ + dG := by
        rw [norm_mul, hE2, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_pow]
          exact (mul_le_mul hQ hG1 (by positivity) hdQ).trans_eq (by ring)
        · rw [norm_mul, hQ2, one_mul]; exact hG
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact (mul_le_mul hD2 hin (norm_nonneg _) (sq_nonneg M_D)).trans_eq (by ring)

/-- **Leading-order paraxial PSF shift symmetry** (`lem:symF`, paraxial level): shifting the
observation point $z = \varphi_c(y_0) + \eta \Delta z$ transfers to the physical scatterer shift
$y - \varphi_c^{-1}(\eta \Delta z)$ up to $O(\eta^{-1/2})$, uniformly over bounded frequency bands
`B0set ⊆ Icc 0 w_max` and bounded paraxial points with axial coordinate $\ge y_{\min} > 0$. -/
theorem lem_symF_paraxial {c cStar ℓ0 w_max yMin R ΔR : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hw_max : 0 ≤ w_max) (hyMin : 0 < yMin) (hR : 0 ≤ R) (hΔR : 0 ≤ ΔR) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ η0 ≤ 1 ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max →
      ∀ η ∈ Ioo 0 η0, ∀ (Δz y0 y : EuclideanSpace ℝ (Fin 3)),
        ‖Δz‖ ≤ ΔR → ‖rTr η y0‖ ≤ R → ‖rTr η y‖ ≤ R →
        yMin ≤ axialCoord y0 → yMin ≤ axialCoord y →
          ‖paraxialPSF3D η ℓ0 B0set cStar c (pMap c cStar y0 + η • Δz) y -
            paraxialPSF3D η ℓ0 B0set cStar c (pMap c cStar y0)
              (y - pInv c cStar (η • Δz))‖ ≤ C * η ^ (-(1 / 2 : ℝ)) := by
  let V := ((cStar / c) ^ 2 + cStar / c) * ΔR
  let η0 := min 1 ((min (yMin / 2) ((c / cStar) * yMin / 2)) / max (max V ΔR) 1)
  let m := yMin / 2; let R' := R + V
  let Cstep := (2 * R * V + R ^ 2 * V / yMin + 2 * V ^ 2) / yMin
  let M_D := (16 * Real.pi ^ 2 * m ^ 2)⁻¹
  let C_D := (16 * Real.pi ^ 2)⁻¹ * (2 * V / m ^ 3)
  let C_E := 4 * w_max * Cstep / cStar
  let C_Q := w_max / cStar * |(c / cStar) ^ 2 - 1| * (R' ^ 2 * V / m ^ 2 + 2 * R' * V / m)
  let C_xi := V / m + V * R / m ^ 2
  let C_G := 4 * (4 * w_max * ℓ0 / cStar * C_xi +
    w_max * ℓ0 ^ 2 / cStar * (((cStar / c) ^ 2 + 1) * V / m ^ 2))
  let C_term := 16 * (2 * M_D * C_D) + M_D ^ 2 * (16 * C_E + 16 * C_Q + 8 * C_G)
  let C_tot := w_max ^ 3 * (cStar / c) ^ 2 * ℓ0 ^ 4 * C_term
  refine ⟨C_tot, η0, by positivity, lt_min one_pos (div_pos (lt_min (by positivity) (by positivity))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))), min_le_left _ _,
    fun B0set hB0 η hη Δz y0 y hΔz hy0P hyP hy0A hyA ↦ ?_⟩
  have hη0 : 0 < η := hη.1
  have hV0 : 0 ≤ V := by positivity
  have hη1 : η ≤ 1 := hη.2.le.trans (min_le_left _ _)
  have hη_le_sq : η ≤ Real.sqrt η := by
    simpa [Real.mul_self_sqrt hη0.le] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hη1) (Real.sqrt_nonneg η)
  have hm_pos : 0 < m := by positivity
  let v := pInv c cStar Δz
  have hv_le : ‖v‖ ≤ V := norm_paraxialMapInv_le hc hcStar hΔR hΔz
  have hmx : 0 < max (max V ΔR) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hstepV : η * V ≤ yMin / 2 := calc
    η * V ≤ ((yMin / 2) / max (max V ΔR) 1) * max (max V ΔR) 1 := by
      have h1 : η ≤ (yMin / 2) / max (max V ΔR) 1 := hη.2.le.trans
        ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) hmx.le))
      have h2 : V ≤ max (max V ΔR) 1 := (le_max_left V ΔR).trans (le_max_left (max V ΔR) 1)
      gcongr
    _ = yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hpos := norm_paraxial_shift_step hη0 hη1 hyMin hR hV0 hy0P hy0A hv_le hstepV
  have hneg := norm_paraxial_shift_step hη0 hη1 hyMin hR hV0 hyP hyA (v := -v)
    (by simpa [norm_neg] using hv_le) hstepV
  have hpInv_z1 : pInv c cStar (pMap c cStar y0 + η • Δz) = y0 + η • v := by
    rw [paraxialMapInv_apply, paraxialMap_add, ← paraxialMapInv_apply,
      paraxialMapInv_paraxialMap hc.ne' hcStar.ne', paraxialMap_smul, ← paraxialMapInv_apply]
  have hy2_eq : y - pInv c cStar (η • Δz) = y + η • (-v) := by
    rw [paraxialMapInv_apply, paraxialMap_smul, ← paraxialMapInv_apply, smul_neg, sub_eq_add_neg]
  have hpInv_z2 : pInv c cStar (pMap c cStar y0) = y0 :=
    paraxialMapInv_paraxialMap hc.ne' hcStar.ne' y0
  let q1 := y0 + η • v; let y1 := y; let q2 := y0; let y2 := y + η • (-v)
  have hq1_ge : m ≤ ‖q1‖ := hpos.2.1
  have hq2_ge : m ≤ ‖q2‖ := by dsimp only [m, q2]; linarith [hpos.2.2.1]
  have hy1_ge : m ≤ ‖y1‖ := by dsimp only [m, y1]; linarith [hneg.2.2.1]
  have hy2_ge : m ≤ ‖y2‖ := hneg.2.1
  have hr1_le : ‖rTr η q1‖ ≤ R' := hpos.2.2.2.2.1
  have hr2_le : ‖rTr η q2‖ ≤ R' := hy0P.trans (le_add_of_nonneg_right hV0)
  let D_ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun q y' ↦
    (16 * Real.pi ^ 2 * ‖y'‖ * ‖q‖)⁻¹
  let E_ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ := fun q y' w ↦
    cexp (cI * ((w * (2 / (η * cStar) * (‖q‖ - ‖y'‖)) : ℝ) : ℂ))
  let Q_ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ := fun q w ↦
    cexp (cI * ((w * (cStar⁻¹ * ((c / cStar) ^ 2 - 1) * (‖rTr η q‖ ^ 2 / ‖q‖)) : ℝ) : ℂ))
  let G_ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ := fun q y' w ↦
    fresnelAperture ((w * ℓ0 / cStar) • (‖q‖⁻¹ • rTr η q - ‖y'‖⁻¹ • rTr η y'))
      (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y'‖))
  have hD_le : ∀ {a b : ℝ}, m ≤ a → m ≤ b → (16 * Real.pi ^ 2 * a * b)⁻¹ ≤ M_D :=
      fun {a b} ha hb ↦ by
    have ha0 : 0 ≤ a := hm_pos.le.trans ha
    have hb0 : 0 ≤ b := hm_pos.le.trans hb
    exact inv_anti₀ (by positivity) (by
      calc 16 * Real.pi ^ 2 * m ^ 2 = 16 * Real.pi ^ 2 * (m * m) := by ring
        _ ≤ 16 * Real.pi ^ 2 * (a * b) := by gcongr
        _ = 16 * Real.pi ^ 2 * a * b := by ring)
  have hq_inv : |‖q1‖⁻¹ - ‖q2‖⁻¹| ≤ V / m ^ 2 * η :=
    ((abs_inv_sub_inv_le hm_pos hq1_ge hq2_ge).trans
      (div_le_div_of_nonneg_right hpos.2.2.2.2.2.1 (sq_nonneg m))).trans_eq (by ring)
  have hy_inv : |‖y1‖⁻¹ - ‖y2‖⁻¹| ≤ V / m ^ 2 * η := by
    rw [abs_sub_comm ‖y1‖⁻¹ ‖y2‖⁻¹]
    exact ((abs_inv_sub_inv_le hm_pos hy2_ge hy1_ge).trans
      (div_le_div_of_nonneg_right hneg.2.2.2.2.2.1 (sq_nonneg m))).trans_eq (by ring)
  have hD_sq : |D_ q1 y1 ^ 2 - D_ q2 y2 ^ 2| ≤ 2 * M_D * C_D * Real.sqrt η := by
    have hCD0 : 0 ≤ C_D := by dsimp only [C_D]; positivity
    have hD_diff : |D_ q1 y1 - D_ q2 y2| ≤ C_D * η := by
      rw [show D_ q1 y1 - D_ q2 y2 = (16 * Real.pi ^ 2)⁻¹ * ((‖y1‖⁻¹ - ‖y2‖⁻¹) * ‖q1‖⁻¹ +
          ‖y2‖⁻¹ * (‖q1‖⁻¹ - ‖q2‖⁻¹)) by dsimp only [D_]; ring, abs_mul,
        abs_of_nonneg (by positivity)]
      have h1 : |‖y1‖⁻¹ - ‖y2‖⁻¹| * ‖q1‖⁻¹ ≤ V / m ^ 2 * η * m⁻¹ :=
        mul_le_mul hy_inv (inv_anti₀ hm_pos hq1_ge) (by positivity) (by positivity)
      have h2 : ‖y2‖⁻¹ * |‖q1‖⁻¹ - ‖q2‖⁻¹| ≤ m⁻¹ * (V / m ^ 2 * η) :=
        mul_le_mul (inv_anti₀ hm_pos hy2_ge) hq_inv (by positivity) (by positivity)
      have hsum : |(‖y1‖⁻¹ - ‖y2‖⁻¹) * ‖q1‖⁻¹ + ‖y2‖⁻¹ * (‖q1‖⁻¹ - ‖q2‖⁻¹)| ≤
          (2 * V / m ^ 3) * η := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        calc _ ≤ V / m ^ 2 * η * m⁻¹ + m⁻¹ * (V / m ^ 2 * η) := add_le_add h1 h2
          _ = (2 * V / m ^ 3) * η := by ring
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C_D]; ring)
    rw [show D_ q1 y1 ^ 2 - D_ q2 y2 ^ 2 = (D_ q1 y1 - D_ q2 y2) * (D_ q1 y1 + D_ q2 y2) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ D_ q1 y1 + D_ q2 y2 by dsimp only [D_]; positivity)]
    calc |D_ q1 y1 - D_ q2 y2| * (D_ q1 y1 + D_ q2 y2) ≤ (C_D * η) * (M_D + M_D) :=
          mul_le_mul hD_diff (add_le_add (hD_le hy1_ge hq1_ge) (hD_le hy2_ge hq2_ge))
            (by dsimp only [D_]; positivity) (mul_nonneg hCD0 hη0.le)
      _ = 2 * M_D * C_D * η := by ring
      _ ≤ 2 * M_D * C_D * Real.sqrt η := mul_le_mul_of_nonneg_left hη_le_sq (by positivity)
  have hcont : ∀ q y' : EuclideanSpace ℝ (Fin 3), Continuous fun w : ℝ ↦
      ((w ^ 2 : ℝ) : ℂ) * (D_ q y' ^ 2 : ℂ) * E_ q y' w * Q_ q w * G_ q y' w ^ 2 := fun q y' ↦ by
    have hce : ∀ a : ℝ, Continuous fun w : ℝ ↦ cexp (cI * ((w * a : ℝ) : ℂ)) := fun a ↦
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    exact ((((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).mul
      (hce _)).mul (hce _)).mul ((continuous_fresnelAperture_comp
        (((continuous_id.mul continuous_const).div_const _).smul continuous_const)
        (((continuous_id.mul continuous_const).div_const _).mul continuous_const)).pow 2)
  rw [paraxialPSF3D_apply, paraxialPSF3D_apply, hy2_eq]
  change _ = _ at hpInv_z1; change _ = _ at hpInv_z2
  rw [hpInv_z1, hpInv_z2]
  have hfac : ∀ q y' : EuclideanSpace ℝ (Fin 3),
      (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y'‖ * ‖q‖) ^ 2 : ℝ)) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((2 * w / (η * cStar) *
          (‖q‖ - ‖y'‖) : ℝ) : ℂ)) * cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) *
          (‖rTr η q‖ ^ 2 / ‖q‖) : ℝ) : ℂ)) * fresnelAperture ((w * ℓ0 / cStar) •
          (‖q‖⁻¹ • rTr η q - ‖y'‖⁻¹ • rTr η y')) (w * ℓ0 ^ 2 / cStar *
          ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y'‖)) ^ 2 =
      ((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 : ℝ) : ℂ) * ∫ w in B0set,
        ((w ^ 2 : ℝ) : ℂ) * (D_ q y' ^ 2 : ℂ) * E_ q y' w * Q_ q w * G_ q y' w ^ 2 := by
    intro q y'
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [D_, E_, Q_, G_]; push_cast; ring
  change ‖_ - _‖ ≤ _
  rw [show ((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖y‖ * ‖y0 + η • v‖) ^ 2 : ℝ) :
        ℂ) * _ - _ = ((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 : ℝ) : ℂ) *
      ((∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_ q1 y1 ^ 2 : ℂ) * E_ q1 y1 w * Q_ q1 w *
          G_ q1 y1 w ^ 2) -
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_ q2 y2 ^ 2 : ℂ) * E_ q2 y2 w * Q_ q2 w *
          G_ q2 y2 w ^ 2) by rw [hfac q1 y1, hfac q2 y2, mul_sub],
    ← integral_sub (integrableOn_B0set_of_continuous hB0 (hcont q1 y1))
      (integrableOn_B0set_of_continuous hB0 (hcont q2 y2)),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint := norm_setIntegral_B0set_le (f := fun w ↦
    ((w ^ 2 : ℝ) : ℂ) * (D_ q1 y1 ^ 2 : ℂ) * E_ q1 y1 w * Q_ q1 w * G_ q1 y1 w ^ 2 -
    ((w ^ 2 : ℝ) : ℂ) * (D_ q2 y2 ^ 2 : ℂ) * E_ q2 y2 w * Q_ q2 w * G_ q2 y2 w ^ 2)
    hB0 hw_max (C := w_max ^ 2 * C_term * Real.sqrt η) (by positivity) fun w hw ↦ ?_
  · calc (η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4) * _
        ≤ (η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4) * (w_max * (w_max ^ 2 * C_term * Real.sqrt η)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_tot * (η⁻¹ * Real.sqrt η) := by dsimp only [C_tot]; ring
      _ = C_tot * η ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hη0]; norm_num
  · have hw_mem := hB0 hw
    have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ w_max ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
      exact pow_le_pow_left₀ hw_mem.1 hw_mem.2 2
    have hE1_n : ‖E_ q1 y1 w‖ = 1 := by
      dsimp only [E_]; rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
    have hE2_n : ‖E_ q2 y2 w‖ = 1 := by
      dsimp only [E_]; rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
    have hQ1_n : ‖Q_ q1 w‖ = 1 := by
      dsimp only [Q_]; rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
    have hQ2_n : ‖Q_ q2 w‖ = 1 := by
      dsimp only [Q_]; rw [mul_comm cI, Complex.norm_exp_ofReal_mul_I]
    have hG1_n : ‖G_ q1 y1 w‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hG2_n : ‖G_ q2 y2 w‖ ≤ 4 := (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hE_diff : ‖E_ q1 y1 w - E_ q2 y2 w‖ ≤ C_E * Real.sqrt η := by
      refine (norm_cexp_I_mul_sub_le _ _).trans ?_
      have hax_neg : axialCoord (-v) = -axialCoord v := by simp [axialCoord_apply]
      rw [show w * (2 / (η * cStar) * (‖q1‖ - ‖y1‖)) - w * (2 / (η * cStar) * (‖q2‖ - ‖y2‖)) =
          2 * w / (η * cStar) * ((‖q1‖ - ‖q2‖ - η * axialCoord v) +
            (‖y2‖ - ‖y1‖ - η * axialCoord (-v))) by rw [hax_neg]; ring,
        abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hw_mem.1) (by positivity))]
      have hsum : |(‖q1‖ - ‖q2‖ - η * axialCoord v) + (‖y2‖ - ‖y1‖ - η * axialCoord (-v))| ≤
          2 * Cstep * (η * Real.sqrt η) :=
        (abs_add_le _ _).trans (by linarith [hpos.2.2.2.2.2.2, hneg.2.2.2.2.2.2])
      calc 2 * w / (η * cStar) * _ ≤ 2 * w_max / (η * cStar) * (2 * Cstep * (η * Real.sqrt η)) :=
            mul_le_mul (by gcongr; exact hw_mem.2) hsum (abs_nonneg _) (by positivity)
        _ = C_E * Real.sqrt η := by
            dsimp only [C_E]; field_simp [hη0.ne', hcStar.ne']; ring
    have hr_diff : ‖rTr η q1 - rTr η q2‖ ≤ V * Real.sqrt η := by
      rw [show rTr η q1 - rTr η q2 = Real.sqrt η • transverseProj v by
          dsimp only [q1, q2]; rw [hpos.2.2.2.1]; abel,
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_transverseProj_le_norm v).trans hv_le)
        (Real.sqrt_nonneg η)
    have hry_diff : ‖rTr η y1 - rTr η y2‖ ≤ V * Real.sqrt η := by
      rw [show rTr η y1 - rTr η y2 = -(Real.sqrt η • transverseProj (-v)) by
          dsimp only [y1, y2]; rw [hneg.2.2.2.1]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_transverseProj_le_norm _).trans
        (by simpa [norm_neg] using hv_le)) (Real.sqrt_nonneg η)
    have hQ_diff : ‖Q_ q1 w - Q_ q2 w‖ ≤ C_Q * Real.sqrt η := by
      refine (norm_cexp_I_mul_sub_le _ _).trans ?_
      have hr2_sub : |‖rTr η q1‖ ^ 2 - ‖rTr η q2‖ ^ 2| ≤ 2 * R' * V * Real.sqrt η := by
        rw [show ‖rTr η q1‖ ^ 2 - ‖rTr η q2‖ ^ 2 = (‖rTr η q1‖ - ‖rTr η q2‖) *
            (‖rTr η q1‖ + ‖rTr η q2‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        calc _ ≤ (V * Real.sqrt η) * (R' + R') := mul_le_mul ((abs_norm_sub_norm_le _ _).trans
              hr_diff) (add_le_add hr1_le hr2_le) (by positivity) (by positivity)
          _ = 2 * R' * V * Real.sqrt η := by ring
      have hterm : |‖rTr η q1‖ ^ 2 / ‖q1‖ - ‖rTr η q2‖ ^ 2 / ‖q2‖| ≤
          (R' ^ 2 * V / m ^ 2 + 2 * R' * V / m) * Real.sqrt η := by
        rw [show ‖rTr η q1‖ ^ 2 / ‖q1‖ - ‖rTr η q2‖ ^ 2 / ‖q2‖ = (‖rTr η q1‖ ^ 2 - ‖rTr η q2‖ ^ 2) *
          ‖q1‖⁻¹ + ‖rTr η q2‖ ^ 2 * (‖q1‖⁻¹ - ‖q2‖⁻¹) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          abs_of_nonneg (sq_nonneg ‖rTr η q2‖)]
        have t1 : |‖rTr η q1‖ ^ 2 - ‖rTr η q2‖ ^ 2| * ‖q1‖⁻¹ ≤ 2 * R' * V / m * Real.sqrt η :=
          (mul_le_mul hr2_sub (inv_anti₀ hm_pos hq1_ge) (by positivity) (by positivity)).trans_eq
            (by ring)
        have t2 : ‖rTr η q2‖ ^ 2 * |‖q1‖⁻¹ - ‖q2‖⁻¹| ≤ R' ^ 2 * V / m ^ 2 * Real.sqrt η :=
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr2_le 2) (hq_inv.trans
            (mul_le_mul_of_nonneg_left hη_le_sq (by positivity))) (abs_nonneg _)
            (by positivity)).trans_eq (by ring)
        linarith
      rw [show w * (cStar⁻¹ * ((c / cStar) ^ 2 - 1) * (‖rTr η q1‖ ^ 2 / ‖q1‖)) -
          w * (cStar⁻¹ * ((c / cStar) ^ 2 - 1) * (‖rTr η q2‖ ^ 2 / ‖q2‖)) =
          w / cStar * ((c / cStar) ^ 2 - 1) * (‖rTr η q1‖ ^ 2 / ‖q1‖ - ‖rTr η q2‖ ^ 2 / ‖q2‖) by
          ring, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hw_mem.1 hcStar.le)]
      calc w / cStar * |(c / cStar) ^ 2 - 1| * _ ≤ w_max / cStar * |(c / cStar) ^ 2 - 1| *
            ((R' ^ 2 * V / m ^ 2 + 2 * R' * V / m) * Real.sqrt η) := by
            gcongr; exact hw_mem.2
        _ = C_Q * Real.sqrt η := by dsimp only [C_Q]; ring
    have hG_diff : ‖G_ q1 y1 w - G_ q2 y2 w‖ ≤ C_G * Real.sqrt η := by
      refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
      have htr_sub : ∀ (a1 a2 : EuclideanSpace ℝ (Fin 2)) (n1 n2 : ℝ), m ≤ n1 → m ≤ n2 →
          ‖a2‖ ≤ R → ‖a1 - a2‖ ≤ V * Real.sqrt η → |n1⁻¹ - n2⁻¹| ≤ V / m ^ 2 * η →
          ‖n1⁻¹ • a1 - n2⁻¹ • a2‖ ≤ C_xi * Real.sqrt η := fun a1 a2 n1 n2 hn1 hn2 ha2 hda hdn ↦ by
        rw [show n1⁻¹ • a1 - n2⁻¹ • a2 = n1⁻¹ • (a1 - a2) + (n1⁻¹ - n2⁻¹) • a2 by
          rw [smul_sub, sub_smul]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hm_pos.le.trans hn1)),
          Real.norm_eq_abs]
        have t1 := (mul_le_mul (inv_anti₀ hm_pos hn1) hda (norm_nonneg _) (by positivity)).trans_eq
          (show m⁻¹ * (V * Real.sqrt η) = V / m * Real.sqrt η by ring)
        have t2 := (mul_le_mul (hdn.trans (mul_le_mul_of_nonneg_left hη_le_sq (by positivity))) ha2
          (norm_nonneg _) (by positivity)).trans_eq
          (show V / m ^ 2 * Real.sqrt η * R = V * R / m ^ 2 * Real.sqrt η by ring)
        dsimp only [C_xi]; linarith
      have harg1 : ‖(w * ℓ0 / cStar) • (‖q1‖⁻¹ • rTr η q1 - ‖y1‖⁻¹ • rTr η y1) -
          (w * ℓ0 / cStar) • (‖q2‖⁻¹ • rTr η q2 - ‖y2‖⁻¹ • rTr η y2)‖ ≤
          2 * (w_max * ℓ0 / cStar) * C_xi * Real.sqrt η := by
        rw [← smul_sub, norm_smul,
          Real.norm_of_nonneg (div_nonneg (mul_nonneg hw_mem.1 hℓ0.le) hcStar.le),
          show (‖q1‖⁻¹ • rTr η q1 - ‖y1‖⁻¹ • rTr η y1) - (‖q2‖⁻¹ • rTr η q2 - ‖y2‖⁻¹ • rTr η y2) =
            (‖q1‖⁻¹ • rTr η q1 - ‖q2‖⁻¹ • rTr η q2) - (‖y1‖⁻¹ • rTr η y1 - ‖y2‖⁻¹ • rTr η y2) by
            abel]
        have hq := htr_sub (rTr η q1) (rTr η q2) ‖q1‖ ‖q2‖ hq1_ge hq2_ge hy0P hr_diff hq_inv
        have hy : ‖‖y1‖⁻¹ • rTr η y1 - ‖y2‖⁻¹ • rTr η y2‖ ≤ C_xi * Real.sqrt η :=
          (norm_sub_rev _ _).trans_le (htr_sub (rTr η y2) (rTr η y1) ‖y2‖ ‖y1‖ hy2_ge hy1_ge hyP
            (by rw [norm_sub_rev]; exact hry_diff) (by rw [abs_sub_comm]; exact hy_inv))
        calc w * ℓ0 / cStar * _
            ≤ (w_max * ℓ0 / cStar) * (C_xi * Real.sqrt η + C_xi * Real.sqrt η) :=
              mul_le_mul (by gcongr; exact hw_mem.2) ((norm_sub_le _ _).trans (add_le_add hq hy))
                (norm_nonneg _) (by positivity)
          _ = 2 * (w_max * ℓ0 / cStar) * C_xi * Real.sqrt η := by ring
      have harg2 : |w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q1‖ - 1 / ‖y1‖) -
          w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q2‖ - 1 / ‖y2‖)| ≤
          w_max * ℓ0 ^ 2 / cStar * (((cStar / c) ^ 2 + 1) * V / m ^ 2) * Real.sqrt η := by
        rw [show w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q1‖ - 1 / ‖y1‖) -
            w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q2‖ - 1 / ‖y2‖) = w * ℓ0 ^ 2 / cStar *
          ((cStar / c) ^ 2 * (‖q1‖⁻¹ - ‖q2‖⁻¹) - (‖y1‖⁻¹ - ‖y2‖⁻¹)) by ring, abs_mul,
          abs_of_nonneg (div_nonneg (mul_nonneg hw_mem.1 (sq_nonneg ℓ0)) hcStar.le)]
        have hb : |(cStar / c) ^ 2 * (‖q1‖⁻¹ - ‖q2‖⁻¹) - (‖y1‖⁻¹ - ‖y2‖⁻¹)| ≤
            ((cStar / c) ^ 2 + 1) * V / m ^ 2 * Real.sqrt η := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          have h1 := mul_le_mul_of_nonneg_left (hq_inv.trans (mul_le_mul_of_nonneg_left hη_le_sq
            (by positivity))) (sq_nonneg (cStar / c))
          have h2 := hy_inv.trans (mul_le_mul_of_nonneg_left hη_le_sq (by positivity))
          exact (add_le_add h1 h2).trans_eq (by ring)
        calc w * ℓ0 ^ 2 / cStar * _ ≤ (w_max * ℓ0 ^ 2 / cStar) * _ :=
              mul_le_mul (by gcongr; exact hw_mem.2) hb (abs_nonneg _) (by positivity)
          _ = w_max * ℓ0 ^ 2 / cStar * (((cStar / c) ^ 2 + 1) * V / m ^ 2) * Real.sqrt η := by
              ring
      calc 4 * (2 * ‖(w * ℓ0 / cStar) • (‖q1‖⁻¹ • rTr η q1 - ‖y1‖⁻¹ • rTr η y1) -
            (w * ℓ0 / cStar) • (‖q2‖⁻¹ • rTr η q2 - ‖y2‖⁻¹ • rTr η y2)‖ +
            |w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q1‖ - 1 / ‖y1‖) -
              w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q2‖ - 1 / ‖y2‖)|)
          ≤ 4 * (2 * (2 * (w_max * ℓ0 / cStar) * C_xi * Real.sqrt η) +
              w_max * ℓ0 ^ 2 / cStar * (((cStar / c) ^ 2 + 1) * V / m ^ 2) * Real.sqrt η) := by
            gcongr
        _ = C_G * Real.sqrt η := by dsimp only [C_G]; ring
    have hG_sq : ‖G_ q1 y1 w ^ 2 - G_ q2 y2 w ^ 2‖ ≤ 8 * C_G * Real.sqrt η := by
      rw [show G_ q1 y1 w ^ 2 - G_ q2 y2 w ^ 2 = (G_ q1 y1 w - G_ q2 y2 w) *
        (G_ q1 y1 w + G_ q2 y2 w) by ring, norm_mul]
      exact (mul_le_mul hG_diff ((norm_add_le _ _).trans (add_le_add hG1_n hG2_n)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hG4 : ‖G_ q1 y1 w‖ ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (norm_nonneg _) hG1_n 2).trans_eq (by norm_num)
    have hD2_nonneg : 0 ≤ D_ q2 y2 := by dsimp only [D_]; positivity
    have hD2_sq : D_ q2 y2 ^ 2 ≤ M_D ^ 2 := pow_le_pow_left₀ hD2_nonneg (hD_le hy2_ge hq2_ge) 2
    have hinner : ‖(D_ q1 y1 ^ 2 : ℂ) * E_ q1 y1 w * Q_ q1 w * G_ q1 y1 w ^ 2 -
        (D_ q2 y2 ^ 2 : ℂ) * E_ q2 y2 w * Q_ q2 w * G_ q2 y2 w ^ 2‖ ≤ C_term * Real.sqrt η :=
      (norm_prod4_sub_le hD2_sq hD_sq hE1_n hE2_n hQ1_n hQ2_n hG4 hE_diff hQ_diff
        hG_sq (by positivity) (by positivity) (by positivity)).trans_eq
        (by dsimp only [C_term]; ring)
    rw [show ((w ^ 2 : ℝ) : ℂ) * (D_ q1 y1 ^ 2 : ℂ) * E_ q1 y1 w * Q_ q1 w * G_ q1 y1 w ^ 2 -
        ((w ^ 2 : ℝ) : ℂ) * (D_ q2 y2 ^ 2 : ℂ) * E_ q2 y2 w * Q_ q2 w * G_ q2 y2 w ^ 2 =
        ((w ^ 2 : ℝ) : ℂ) * ((D_ q1 y1 ^ 2 : ℂ) * E_ q1 y1 w * Q_ q1 w * G_ q1 y1 w ^ 2 -
          (D_ q2 y2 ^ 2 : ℂ) * E_ q2 y2 w * Q_ q2 w * G_ q2 y2 w ^ 2) by ring, norm_mul]
    exact (mul_le_mul hw2 hinner (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Full PSF shift symmetry (`lem:symF`)**: combines `lem_symF_paraxial` with the uniform $O(1)$
paraxial error bound (`lem_psf_paraxial_of_nonneg`) to obtain the $O(\eta^{-1/2})$ shift symmetry
for `pointSpreadFunction3D`. -/
theorem lem_symF {c cStar ℓ0 w_max yMin R ΔR : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hw_max : 0 ≤ w_max) (hyMin : 0 < yMin) (hR : 0 ≤ R) (hΔR : 0 ≤ ΔR) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ η0 ≤ 1 ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max →
      ∀ η ∈ Ioo 0 η0, ∀ (Δz y0 y : EuclideanSpace ℝ (Fin 3)),
        ‖Δz‖ ≤ ΔR → ‖rTr η y0‖ ≤ R → ‖rTr η y‖ ≤ R →
        yMin ≤ axialCoord y0 → yMin ≤ axialCoord y →
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (pMap c cStar y0 + η • Δz) y -
            pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (pMap c cStar y0) (y - pInv c cStar (η • Δz))‖ ≤ C * η ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cp, η1, hCp, hη1, hη1_le, hpar⟩ := lem_symF_paraxial hc hcStar hℓ0 hw_max hyMin hR hΔR
  let V := ((cStar / c) ^ 2 + cStar / c) * ΔR
  let Rbig := max ((c / cStar) ^ 2 * R + ΔR) (R + V)
  let zMin' := (c / cStar) * yMin / 2; let yMin' := yMin / 2
  obtain ⟨C1, hC1, hpsf⟩ := lem_psf_paraxial_of_nonneg hc hcStar hℓ0 hw_max
    (show 0 < yMin' by positivity) (show 0 < zMin' by positivity) (show 0 ≤ Rbig by positivity)
  let η0 := min η1 ((min (yMin / 2) ((c / cStar) * yMin / 2)) / max (max V ΔR) 1)
  refine ⟨Cp + 2 * C1, η0, by positivity, lt_min hη1 (div_pos (lt_min (by positivity)
    (by positivity)) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))),
    (min_le_left _ _).trans hη1_le,
    fun B0set hB0 η hη Δz y0 y hΔz hy0P hyP hy0A hyA ↦ ?_⟩
  have hη0 : 0 < η := hη.1
  have hη_in1 : η ∈ Ioo 0 η1 := ⟨hη0, hη.2.trans_le (min_le_left _ _)⟩
  have hη_lt1 : η < 1 := hη.2.trans_le ((min_le_left _ _).trans hη1_le)
  have hmx : 0 < max (max V ΔR) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη_le := hη.2.le.trans (min_le_right _ _)
  have hηV : η * V ≤ yMin / 2 := by
    have h1 : η ≤ (yMin / 2) / max (max V ΔR) 1 :=
      hη_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) hmx.le)
    have h2 : V ≤ max (max V ΔR) 1 := (le_max_left V ΔR).trans (le_max_left (max V ΔR) 1)
    calc η * V ≤ ((yMin / 2) / max (max V ΔR) 1) * max (max V ΔR) 1 := by gcongr
      _ = yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hηΔ : η * ΔR ≤ (c / cStar) * yMin / 2 := by
    have h1 : η ≤ ((c / cStar) * yMin / 2) / max (max V ΔR) 1 :=
      hη_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) hmx.le)
    have h2 : ΔR ≤ max (max V ΔR) 1 := (le_max_right V ΔR).trans (le_max_left (max V ΔR) 1)
    calc η * ΔR ≤ (((c / cStar) * yMin / 2) / max (max V ΔR) 1) * max (max V ΔR) 1 := by gcongr
      _ = (c / cStar) * yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hη_rpow : 1 ≤ η ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη_lt1.le (by norm_num)
  let z1 := pMap c cStar y0 + η • Δz; let z2 := pMap c cStar y0
  let y2 := y - pInv c cStar (η • Δz)
  have hz1_tr : ‖rTr η z1‖ ≤ Rbig := by
    rw [show rTr η z1 = (c / cStar) ^ 2 • rTr η y0 + Real.sqrt η • transverseProj Δz by
      dsimp only [z1]; rw [rescaledTransverse_add_smul hη0, rescaledTransverse_paraxialMap]]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (le_max_left _ _))
    · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hy0P (sq_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η)]
      exact (mul_le_mul (Real.sqrt_le_one.mpr hη_lt1.le)
        ((norm_transverseProj_le_norm Δz).trans hΔz) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  have hz1_ax : zMin' ≤ axialCoord z1 := by
    simp only [z1, axialCoord_add, axialCoord_paraxialMap, axialCoord_smul]
    have h1 := mul_le_mul_of_nonneg_left hy0A (div_pos hc hcStar).le
    have h2 := mul_le_mul_of_nonneg_left
      (abs_le.mp ((abs_axialCoord_le_norm Δz).trans hΔz)).1 hη0.le
    dsimp only [zMin']; linarith
  have hz2_tr : ‖rTr η z2‖ ≤ Rbig := by
    rw [show rTr η z2 = (c / cStar) ^ 2 • rTr η y0 from rescaledTransverse_paraxialMap η c cStar y0,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hy0P (sq_nonneg _)).trans
      (le_trans (le_add_of_nonneg_right hΔR) (le_max_left _ _))
  have hz2_ax : zMin' ≤ axialCoord z2 := by
    simp only [z2, axialCoord_paraxialMap]
    dsimp only [zMin']
    nlinarith [mul_le_mul_of_nonneg_left hy0A (div_pos hc hcStar).le, div_pos hc hcStar, hyMin]
  have hy_tr : ‖rTr η y‖ ≤ Rbig := hyP.trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_max_right _ _))
  have hy2_eq : y2 = y + η • (-pInv c cStar Δz) := by
    simp only [y2, paraxialMapInv_apply, paraxialMap_smul, smul_neg, sub_eq_add_neg]
  have hneg := norm_paraxial_shift_step hη0 hη_lt1.le hyMin hR (by positivity) hyP hyA
    (by rw [norm_neg]; exact norm_paraxialMapInv_le hc hcStar hΔR hΔz) hηV
  have ha1 := hpsf B0set hB0 η ⟨hη0, hη_lt1⟩ (rTr η y) (rTr η z1) (axialCoord y) (axialCoord z1)
    hy_tr hz1_tr (by dsimp only [yMin']; linarith) hz1_ax
  have ha2 := hpsf B0set hB0 η ⟨hη0, hη_lt1⟩ (rTr η y2) (rTr η z2) (axialCoord y2) (axialCoord z2)
    (by rw [hy2_eq]; exact hneg.2.2.2.2.1.trans (le_max_right _ _)) hz2_tr
    (by rw [hy2_eq]; exact hneg.1) hz2_ax
  rw [paraxialPt_rescaledTransverse_axial hη0 y, paraxialPt_rescaledTransverse_axial hη0 z1] at ha1
  rw [paraxialPt_rescaledTransverse_axial hη0 y2,
    paraxialPt_rescaledTransverse_axial hη0 z2] at ha2
  have hp := hpar B0set hB0 η hη_in1 Δz y0 y hΔz hy0P hyP hy0A hyA
  have h12 := norm_sub_le_norm_sub_add_norm_sub
    (pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z1 y)
    (paraxialPSF3D η ℓ0 B0set cStar c z1 y) (paraxialPSF3D η ℓ0 B0set cStar c z2 y2)
  have h23 := norm_sub_le_norm_sub_add_norm_sub
    (pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z1 y)
    (paraxialPSF3D η ℓ0 B0set cStar c z2 y2)
    (pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z2 y2)
  rw [norm_sub_rev (pointSpreadFunction3D _ _ _ _ z2 y2)] at ha2
  calc _ ≤ C1 + Cp * η ^ (-(1 / 2 : ℝ)) + C1 := by linarith
    _ ≤ C1 * η ^ (-(1 / 2 : ℝ)) + Cp * η ^ (-(1 / 2 : ℝ)) + C1 * η ^ (-(1 / 2 : ℝ)) := by
        gcongr <;> exact le_mul_of_one_le_right hC1 hη_rpow
    _ = (Cp + 2 * C1) * η ^ (-(1 / 2 : ℝ)) := by ring

/-- Specialization of `lem_symF` to the paraxial focal region
$y = y_0 + (\eta^{1/2} w^\perp, \eta w^\parallel)$ around $y_0$. -/
theorem lem_symF_focalRegion {c cStar ℓ0 w_max yMin R R1 ΔR : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0) (hw_max : 0 ≤ w_max)
    (hyMin : 0 < yMin) (hR : 0 ≤ R) (hR1 : 0 ≤ R1) (hΔR : 0 ≤ ΔR) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ η0 ≤ 1 ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max →
      ∀ η ∈ Ioo 0 η0, ∀ (Δz y0 : EuclideanSpace ℝ (Fin 3))
        (wPerp : EuclideanSpace ℝ (Fin 2)) (wPar : ℝ),
        ‖Δz‖ ≤ ΔR → ‖rTr η y0‖ ≤ R → yMin ≤ axialCoord y0 → ‖wPerp‖ ≤ R1 → |wPar| ≤ R1 →
          let y := y0 + focalShift η wPerp wPar
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (pMap c cStar y0 + η • Δz) y -
            pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (pMap c cStar y0) (y - pInv c cStar (η • Δz))‖ ≤ C * η ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, η1, hC, hη1, hη1_le, hsym⟩ :=
    lem_symF hc hcStar hℓ0 hw_max (show 0 < yMin / 2 by positivity) (add_nonneg hR hR1) hΔR
  let η0 := min η1 ((yMin / 2) / max R1 1)
  refine ⟨C, η0, hC, lt_min hη1 (div_pos (by positivity) (lt_of_lt_of_le zero_lt_one
    (le_max_right _ _))), (min_le_left _ _).trans hη1_le,
    fun B0set hB0 η hη Δz y0 wPerp wPar hΔz hy0P hy0A hwP hwA ↦ ?_⟩
  have hmx : 0 < max R1 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hηR1 : η * R1 ≤ yMin / 2 := calc
    η * R1 ≤ ((yMin / 2) / max R1 1) * max R1 1 := by
      have h1 : η ≤ (yMin / 2) / max R1 1 := hη.2.le.trans (min_le_right _ _)
      have h2 : R1 ≤ max R1 1 := le_max_left R1 1
      gcongr
    _ = yMin / 2 := div_mul_cancel₀ _ hmx.ne'
  have hyP : ‖rTr η (y0 + focalShift η wPerp wPar)‖ ≤ R + R1 := by
    have htr : rTr η (y0 + focalShift η wPerp wPar) = rTr η y0 + wPerp := by
      rw [rescaledTransverse_add, rescaledTransverse_apply, rescaledTransverse_apply,
        focalShift_apply, transverseProj_fromTransverseAxial, smul_smul,
        inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hη.1), one_smul]
    rw [htr]; exact (norm_add_le _ _).trans (add_le_add hy0P hwP)
  have hyA : yMin / 2 ≤ axialCoord (y0 + focalShift η wPerp wPar) := by
    simp only [axialCoord_add, focalShift_apply, axialCoord_fromTransverseAxial]
    nlinarith [(abs_le.mp hwA).1, hη.1.le]
  exact hsym B0set hB0 η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩ Δz y0
    (y0 + focalShift η wPerp wPar) hΔz (hy0P.trans (le_add_of_nonneg_right hR1)) hyP
    (by linarith) hyA

end Papers.arxiv_2505_07566

end
