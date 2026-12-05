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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Paraxial Point Spread Function Expansions

Establishes the uniform $O(1)$ paraxial asymptotic expansions (`lem:PSFparaxial`, `eq:PSF2`,
`eq:PSF2bis`) for the 3D confocal point spread function (`arXiv:2505.07566`) under standard
Lean axioms.

## Main declarations

* `lem_psf_paraxial_of_nonneg`, `lem_psf_paraxial`: uniform $O(1)$ approximation of
  `pointSpreadFunction3D` by `paraxialPSF3D` (`eq:PSF2`).
* `lem_psf_paraxial_bis`: uniform $O(1)$ approximation of `pointSpreadFunction3D` by
  `paraxialPSF3DBis` (`eq:PSF2bis`).

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 3.3.2, Lemma `\label{lem:PSFparaxial}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2505_07566
open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace Topology

local notation "cexp" => Complex.exp
local notation "cI" => Complex.I
local notation "hg3" => HelmholtzPDE.helmholtzGreen3D
local notation "pInv" => paraxialMapInv
local notation "pMap" => paraxialMap
local notation "rTr" => rescaledTransverse

/-! ### 1. Geometric, Algebraic, and Fresnel Kernel Bounds -/

/-- Complex phase Lipschitz bound $\lVert e^{ia} - e^{ib} \rVert \le |a - b|$. -/
theorem norm_cexp_I_mul_sub_le (a b : ℝ) :
    ‖cexp (cI * (a : ℂ)) - cexp (cI * (b : ℂ))‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t ↦ cexp (cI * (t : ℂ))
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivAt f (f t * cI) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ cI * (s : ℂ)) cI t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul cI)
    exact (Complex.hasDerivAt_exp _).comp t hlin
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖f t * cI‖ ≤ (1 : ℝ) := fun t _ ↦ by
    dsimp only [f]
    rw [norm_mul, Complex.norm_I, mul_one,
      show cI * (t : ℂ) = (t : ℂ) * cI by ring, Complex.norm_exp_ofReal_mul_I]
  simpa [f, Real.dist_eq, Complex.dist_eq] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (mem_univ b) (mem_univ a)

private lemma norm_cexp_I_mul (a : ℝ) : ‖cexp (cI * (a : ℂ))‖ = 1 := by
  rw [show cI * (a : ℂ) = (a : ℂ) * cI by ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sq_unitCubeTransverse_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCubeTransverse 2) : ‖u‖ ^ 2 ≤ 2 := by
  rw [mem_unitCubeTransverse_iff] at hu
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 : u 0 ^ 2 ≤ 1 := by nlinarith [(hu 0).1, (hu 0).2]
  have h1 : u 1 ^ 2 ≤ 1 := by nlinarith [(hu 1).1, (hu 1).2]
  linarith

private lemma norm_unitCubeTransverse_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ unitCubeTransverse 2) : ‖u‖ ≤ 2 := by
  nlinarith [norm_nonneg u, norm_sq_unitCubeTransverse_le hu]

private lemma volume_unitCubeTransverse_lt_top (d : ℕ) :
    volume (unitCubeTransverse d) < ⊤ :=
  (volume_unitCubeTransverse d).trans_lt (ENNReal.pow_lt_top (by norm_num))

private lemma measurableSet_unitCubeTransverse (d : ℕ) :
    MeasurableSet (unitCubeTransverse d) := by
  have hcl : IsClosed (unitCubeTransverse d) := by
    rw [show unitCubeTransverse d = ⋂ i : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) ⁻¹'
      Icc (-1 : ℝ) 1 by ext u; simp [mem_unitCubeTransverse_iff]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  exact hcl.measurableSet

private lemma continuous_fresnel_integrand (ξ1 : EuclideanSpace ℝ (Fin 2)) (ξ2 : ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_id.inner continuous_const)))).add (continuous_const.mul
    (Complex.continuous_ofReal.comp (((continuous_norm.pow 2).div_const 2).mul continuous_const))))

private lemma integrableOn_unitCubeTransverse_of_bound {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ u ∈ unitCubeTransverse 2, ‖f u‖ ≤ C) :
    IntegrableOn f (unitCubeTransverse 2) := by
  have : IsFiniteMeasure (volume.restrict (unitCubeTransverse 2)) :=
    ⟨by simp [volume_unitCubeTransverse_lt_top]⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem (measurableSet_unitCubeTransverse 2)).mono hC)

/-- Quantitative Lipschitz estimate for `fresnelAperture` in 2D. -/
theorem norm_fresnelAperture_sub_le (ξ1 ξ1' : EuclideanSpace ℝ (Fin 2)) (ξ2 ξ2' : ℝ) :
    ‖fresnelAperture ξ1 ξ2 - fresnelAperture ξ1' ξ2'‖ ≤
      4 * (2 * ‖ξ1 - ξ1'‖ + |ξ2 - ξ2'|) := by
  rw [fresnelAperture_apply, fresnelAperture_apply]
  have hint1 : IntegrableOn (fun u ↦
      cexp (-cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ)))
      (unitCubeTransverse 2) :=
    integrableOn_unitCubeTransverse_of_bound (continuous_fresnel_integrand ξ1 ξ2) 1 fun u _ ↦ by
      rw [show -cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) =
        cI * ((-(⟪u, ξ1⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]
  have hint2 : IntegrableOn (fun u ↦
      cexp (-cI * ((⟪u, ξ1'⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2' : ℝ) : ℂ)))
      (unitCubeTransverse 2) :=
    integrableOn_unitCubeTransverse_of_bound (continuous_fresnel_integrand ξ1' ξ2') 1 fun u _ ↦ by
      rw [show -cI * ((⟪u, ξ1'⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2' : ℝ) : ℂ) =
        cI * ((-(⟪u, ξ1'⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2' : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]
  rw [← integral_sub hint1 hint2]
  refine (norm_setIntegral_le_of_norm_le_const (volume_unitCubeTransverse_lt_top 2)
    (C := 2 * ‖ξ1 - ξ1'‖ + |ξ2 - ξ2'|) fun u hu ↦ ?_).trans_eq ?_
  · rw [show -cI * ((⟪u, ξ1⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) =
      cI * ((-(⟪u, ξ1⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2 : ℝ) : ℂ) by push_cast; ring,
      show -cI * ((⟪u, ξ1'⟫_ℝ : ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * ξ2' : ℝ) : ℂ) =
      cI * ((-(⟪u, ξ1'⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2' : ℝ) : ℂ) by push_cast; ring]
    refine (norm_cexp_I_mul_sub_le _ _).trans ?_
    have hphase : -(⟪u, ξ1⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2 - (-(⟪u, ξ1'⟫_ℝ) + ‖u‖ ^ 2 / 2 * ξ2') =
        -⟪u, ξ1 - ξ1'⟫_ℝ + ‖u‖ ^ 2 / 2 * (ξ2 - ξ2') := by
      rw [inner_sub_right]; ring
    rw [hphase]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg ‖u‖) zero_le_two)]
    have h1 : |⟪u, ξ1 - ξ1'⟫_ℝ| ≤ 2 * ‖ξ1 - ξ1'‖ :=
      (abs_real_inner_le_norm u (ξ1 - ξ1')).trans
        (mul_le_mul_of_nonneg_right (norm_unitCubeTransverse_le hu) (norm_nonneg _))
    have h2 : ‖u‖ ^ 2 / 2 * |ξ2 - ξ2'| ≤ |ξ2 - ξ2'| := by
      nlinarith [norm_sq_unitCubeTransverse_le hu, abs_nonneg (ξ2 - ξ2')]
    linarith [abs_le.mp h1]
  · rw [volume_real_unitCubeTransverse]; norm_num; ring

/-- Continuity of `fresnelAperture` composed with continuous maps. -/
theorem continuous_fresnelAperture_comp {α : Type*} [TopologicalSpace α]
    {g1 : α → EuclideanSpace ℝ (Fin 2)} {g2 : α → ℝ}
    (hg1 : Continuous g1) (hg2 : Continuous g2) :
    Continuous (fun x ↦ fresnelAperture (g1 x) (g2 x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  dsimp only [ContinuousAt]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun y ↦ norm_fresnelAperture_sub_le (g1 y) (g1 x) (g2 y) (g2 x)) ?_
  have h1 : Tendsto (fun y ↦ ‖g1 y - g1 x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg1.continuousAt
  have h2 : Tendsto (fun y ↦ |g2 y - g2 x|) (𝓝 x) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hg2.continuousAt
  simpa using ((h1.const_mul 2).add h2).const_mul 4

/-- Difference-of-reciprocals bound $|a^{-1} - b^{-1}| \le |a - b| / m^2$ for $a, b \ge m > 0$. -/
theorem abs_inv_sub_inv_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a⁻¹ - b⁻¹| ≤ |a - b| / m ^ 2 := by
  have ha0 : a ≠ 0 := (hm.trans_le ha).ne'
  have hb0 : b ≠ 0 := (hm.trans_le hb).ne'
  rw [inv_sub_inv ha0 hb0, abs_div, abs_sub_comm,
    abs_of_pos (mul_pos (hm.trans_le ha) (hm.trans_le hb))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

/-- Algebraic Taylor bound around the right endpoint $b$:
$|(a - b) - (a^2 - b^2)/(2b)| \le (a^2 - b^2)^2 / (2 b (a + b)^2)$. -/
theorem sqrt_diff_error_right_le {a b D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hD : a ^ 2 - b ^ 2 = D) : |(a - b) - D / (2 * b)| ≤ D ^ 2 / (2 * b * (a + b) ^ 2) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h : (a - b) - D / (2 * b) = -(D ^ 2 / (2 * b * (a + b) ^ 2)) := by
    rw [← hD]; field_simp [hb.ne', hab]; ring
  rw [h, abs_neg, abs_of_nonneg (by positivity)]

private lemma sqrt_diff_error_left_le {a b D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hD : a ^ 2 - b ^ 2 = D) : |(a - b) - D / (2 * a)| ≤ D ^ 2 / (2 * a * (a + b) ^ 2) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h : (a - b) - D / (2 * a) = D ^ 2 / (2 * a * (a + b) ^ 2) := by
    rw [← hD]; field_simp [ha.ne', hab]; ring
  rw [h, abs_of_nonneg (by positivity)]

/-- Axial lower bound $v^\parallel \le \lVert (\eta^{1/2} v^\perp, v^\parallel) \rVert$. -/
theorem norm_paraxialPt_ge (η : ℝ) (vPerp : EuclideanSpace ℝ (Fin 2)) (vPar : ℝ) :
    vPar ≤ ‖paraxialPt η vPerp vPar‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [paraxialPt_apply, norm_sq_fromTransverseAxial]
  nlinarith [sq_nonneg ‖Real.sqrt η • vPerp‖]

private lemma norm_paraxialPt_sub_probeEmbed_ge (η : ℝ) (vPerp : EuclideanSpace ℝ (Fin 2))
    (vPar : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vPar ≤ ‖paraxialPt η vPerp vPar - probeEmbed u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [paraxialPt_apply, probeEmbed_apply, ← fromTransverseAxial_sub, sub_zero,
    norm_sq_fromTransverseAxial]
  nlinarith [sq_nonneg ‖Real.sqrt η • vPerp - u‖]

private lemma paraxialPt_sub_probeEmbed_norm_sq {η : ℝ} (hη : 0 ≤ η)
    (vPerp u' : EuclideanSpace ℝ (Fin 2)) (vPar : ℝ) :
    ‖paraxialPt η vPerp vPar - probeEmbed (Real.sqrt η • u')‖ ^ 2 -
        ‖paraxialPt η vPerp vPar‖ ^ 2 =
      η * (‖u'‖ ^ 2 - 2 * ⟪vPerp, u'⟫_ℝ) := by
  rw [paraxialPt_apply, probeEmbed_apply, ← fromTransverseAxial_sub, sub_zero,
    ← smul_sub, norm_sq_fromTransverseAxial, norm_sq_fromTransverseAxial,
    norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, mul_pow,
    Real.sq_sqrt hη, norm_sub_sq_real]
  ring

private lemma paraxialPt_sub_probeEmbed_expansion {η R ℓ0 vMin : ℝ}
    (hη : 0 < η) (hℓ0 : 0 ≤ ℓ0) (hvMin : 0 < vMin) (hR : 0 ≤ R)
    {vPerp u : EuclideanSpace ℝ (Fin 2)} {vPar : ℝ}
    (hvPerp : ‖vPerp‖ ≤ R) (hvPar : vMin ≤ vPar) (hu : u ∈ unitCubeTransverse 2) :
    let p := paraxialPt η vPerp vPar
    let xr := probeEmbed ((Real.sqrt η * ℓ0) • u)
    let lin := (ℓ0 ^ 2 * ‖u‖ ^ 2 / 2 - ℓ0 * ⟪vPerp, u⟫_ℝ) / ‖p‖
    |‖p - xr‖ - ‖p‖ - η * lin| ≤ (4 * ℓ0 ^ 2 + 4 * R * ℓ0) ^ 2 / (8 * vMin ^ 3) * η ^ 2 ∧
      |‖p - xr‖ - ‖p‖| ≤ (4 * ℓ0 ^ 2 + 4 * R * ℓ0) / (2 * vMin) * η := by
  intro p xr lin
  have hp_pos : vMin ≤ ‖p‖ := hvPar.trans (norm_paraxialPt_ge η vPerp vPar)
  have hxr_pos : vMin ≤ ‖p - xr‖ := by
    simpa [p, xr] using hvPar.trans (norm_paraxialPt_sub_probeEmbed_ge η vPerp vPar _)
  have hp0 : 0 < ‖p‖ := hvMin.trans_le hp_pos
  have hxr0 : 0 < ‖p - xr‖ := hvMin.trans_le hxr_pos
  have hsq : ‖p - xr‖ ^ 2 - ‖p‖ ^ 2 = η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ) := by
    simpa [p, xr, mul_smul] using paraxialPt_sub_probeEmbed_norm_sq hη.le vPerp (ℓ0 • u) vPar
  have hD_eq : η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ) / (2 * ‖p‖) = η * lin := by
    simp only [lin, norm_smul, Real.norm_of_nonneg hℓ0, mul_pow, real_inner_smul_right]
    ring
  have hu2 : ‖u‖ ≤ 2 := norm_unitCubeTransverse_le hu
  have husq : ‖u‖ ^ 2 ≤ 2 := norm_sq_unitCubeTransverse_le hu
  have hB : |‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ| ≤ 4 * ℓ0 ^ 2 + 4 * R * ℓ0 := by
    rw [norm_smul, Real.norm_of_nonneg hℓ0, mul_pow, real_inner_smul_right]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hℓ0]
    have hin : |⟪vPerp, u⟫_ℝ| ≤ 2 * R := (abs_real_inner_le_norm vPerp u).trans (by
      calc ‖vPerp‖ * ‖u‖ ≤ R * 2 := mul_le_mul hvPerp hu2 (norm_nonneg _) hR
        _ = 2 * R := by ring)
    nlinarith [sq_nonneg ℓ0]
  have hD_le : |η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)| ≤
      (4 * ℓ0 ^ 2 + 4 * R * ℓ0) * η := by
    rw [abs_mul, abs_of_pos hη, mul_comm η]
    exact mul_le_mul_of_nonneg_right hB hη.le
  have herr := sqrt_diff_error_right_le hxr0 hp0 hsq
  rw [hD_eq] at herr
  have hsum_ge : 2 * vMin ≤ ‖p - xr‖ + ‖p‖ := by linarith
  have hsum_sq : (2 * vMin) ^ 2 ≤ (‖p - xr‖ + ‖p‖) ^ 2 := by nlinarith
  have hden : 8 * vMin ^ 3 ≤ 2 * ‖p‖ * (‖p - xr‖ + ‖p‖) ^ 2 := by nlinarith
  have herr2 : |‖p - xr‖ - ‖p‖ - η * lin| ≤
      (4 * ℓ0 ^ 2 + 4 * R * ℓ0) ^ 2 / (8 * vMin ^ 3) * η ^ 2 := by
    refine herr.trans ?_
    have hsqD : (η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)) ^ 2 ≤
        ((4 * ℓ0 ^ 2 + 4 * R * ℓ0) * η) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp hD_le).1 (abs_le.mp hD_le).2
    calc (η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)) ^ 2 / (2 * ‖p‖ * (‖p - xr‖ + ‖p‖) ^ 2)
        ≤ ((4 * ℓ0 ^ 2 + 4 * R * ℓ0) * η) ^ 2 / (8 * vMin ^ 3) :=
          div_le_div₀ (by positivity) hsqD (by positivity) hden
      _ = (4 * ℓ0 ^ 2 + 4 * R * ℓ0) ^ 2 / (8 * vMin ^ 3) * η ^ 2 := by ring
  have hdiff : |‖p - xr‖ - ‖p‖| ≤ (4 * ℓ0 ^ 2 + 4 * R * ℓ0) / (2 * vMin) * η := by
    have hab_eq : |‖p - xr‖ - ‖p‖| =
        |η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)| / (‖p - xr‖ + ‖p‖) := by
      have : ‖p - xr‖ - ‖p‖ =
          (η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)) / (‖p - xr‖ + ‖p‖) := by
        rw [← hsq]; field_simp [(add_pos hxr0 hp0).ne']; ring
      rw [this, abs_div, abs_of_pos (add_pos hxr0 hp0)]
    rw [hab_eq]
    calc |η * (‖ℓ0 • u‖ ^ 2 - 2 * ⟪vPerp, ℓ0 • u⟫_ℝ)| / (‖p - xr‖ + ‖p‖)
        ≤ ((4 * ℓ0 ^ 2 + 4 * R * ℓ0) * η) / (2 * vMin) :=
          div_le_div₀ (by positivity) hD_le (by positivity) hsum_ge
      _ = (4 * ℓ0 ^ 2 + 4 * R * ℓ0) / (2 * vMin) * η := by ring
  exact ⟨herr2, hdiff⟩

/-- Paraxial norm expansion for `paraxialMap a b` applied to `paraxialPt η vPerp vPar`. -/
theorem paraxialMap_norm_expansion {η R a b vMin : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hvMin : 0 < vMin) (hR : 0 ≤ R)
    {vPerp : EuclideanSpace ℝ (Fin 2)} {vPar : ℝ} (hvPerp : ‖vPerp‖ ≤ R) (hvPar : vMin ≤ vPar) :
    let p := paraxialPt η vPerp vPar
    let q := paraxialMap a b p
    let corr := (1 - (b / a) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖)
    let Cq := (a / b) ^ 2 * |(a / b) ^ 2 - 1| * R ^ 2
    |‖q‖ - (a / b) * ‖p‖ - η / 2 * corr| ≤
        Cq ^ 2 / (8 * ((a / b) * vMin) ^ 3) * η ^ 2 ∧
      |‖q‖ - (a / b) * ‖p‖| ≤ Cq / (2 * (a / b) * vMin) * η := by
  intro p q corr Cq
  have hp_pos : vMin ≤ ‖p‖ := hvPar.trans (norm_paraxialPt_ge η vPerp vPar)
  have hq_eq : q = paraxialPt η ((a / b) ^ 2 • vPerp) ((a / b) * vPar) := by
    simp [q, p, paraxialMap_paraxialPt]
  have hq_pos : (a / b) * vMin ≤ ‖q‖ := by
    rw [hq_eq]
    exact (mul_le_mul_of_nonneg_left hvPar (div_pos ha hb).le).trans (norm_paraxialPt_ge η _ _)
  have hp0 : 0 < (a / b) * ‖p‖ := mul_pos (div_pos ha hb) (hvMin.trans_le hp_pos)
  have hq0 : 0 < ‖q‖ := (mul_pos (div_pos ha hb) hvMin).trans_le hq_pos
  have hrTr_q : rTr η q = (a / b) ^ 2 • vPerp := by
    rw [hq_eq, rescaledTransverse_paraxialPt hη]
  have hsq : ‖q‖ ^ 2 - ((a / b) * ‖p‖) ^ 2 =
      η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2) := by
    rw [hq_eq, show p = paraxialPt η vPerp vPar from rfl]
    simp only [paraxialPt_apply, mul_pow, norm_sq_fromTransverseAxial, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg η), Real.norm_of_nonneg (sq_nonneg (a / b)),
      Real.sq_sqrt hη.le]
    ring
  have hD_eq : η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2) / (2 * ‖q‖) =
      η / 2 * corr := by
    simp only [corr, hrTr_q, norm_smul, Real.norm_of_nonneg (sq_nonneg (a / b)), mul_pow]
    field_simp [ha.ne', hb.ne', hq0.ne']
  have hD_le : |η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)| ≤ Cq * η := by
    rw [abs_mul, abs_of_pos hη, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (a / b)),
      abs_of_nonneg (sq_nonneg ‖vPerp‖)]
    have hv_sq : ‖vPerp‖ ^ 2 ≤ R ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [norm_nonneg vPerp]) hvPerp
    calc η * ((a / b) ^ 2 * |(a / b) ^ 2 - 1| * ‖vPerp‖ ^ 2)
        ≤ η * ((a / b) ^ 2 * |(a / b) ^ 2 - 1| * R ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_sq (by positivity)) hη.le
      _ = Cq * η := by simp [Cq]; ring
  have herr := sqrt_diff_error_left_le hq0 hp0 hsq
  rw [hD_eq] at herr
  have hp_scaled : (a / b) * vMin ≤ (a / b) * ‖p‖ :=
    mul_le_mul_of_nonneg_left hp_pos (div_pos ha hb).le
  have hsum_ge : 2 * ((a / b) * vMin) ≤ ‖q‖ + (a / b) * ‖p‖ := by linarith
  have hsum_pos : 0 < (a / b) * vMin := mul_pos (div_pos ha hb) hvMin
  have hsum_sq : (2 * ((a / b) * vMin)) ^ 2 ≤ (‖q‖ + (a / b) * ‖p‖) ^ 2 := by nlinarith
  have hden : 8 * ((a / b) * vMin) ^ 3 ≤ 2 * ‖q‖ * (‖q‖ + (a / b) * ‖p‖) ^ 2 := by
    nlinarith
  have herr2 : |‖q‖ - (a / b) * ‖p‖ - η / 2 * corr| ≤
      Cq ^ 2 / (8 * ((a / b) * vMin) ^ 3) * η ^ 2 := by
    refine herr.trans ?_
    have hsqD : (η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)) ^ 2 ≤ (Cq * η) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp hD_le).1 (abs_le.mp hD_le).2
    calc (η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)) ^ 2 /
            (2 * ‖q‖ * (‖q‖ + (a / b) * ‖p‖) ^ 2)
        ≤ (Cq * η) ^ 2 / (8 * ((a / b) * vMin) ^ 3) :=
          div_le_div₀ (by positivity) hsqD (by positivity) hden
      _ = Cq ^ 2 / (8 * ((a / b) * vMin) ^ 3) * η ^ 2 := by ring
  have hdiff : |‖q‖ - (a / b) * ‖p‖| ≤ Cq / (2 * (a / b) * vMin) * η := by
    have hab_eq : |‖q‖ - (a / b) * ‖p‖| =
        |η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)| / (‖q‖ + (a / b) * ‖p‖) := by
      have : ‖q‖ - (a / b) * ‖p‖ =
          (η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)) / (‖q‖ + (a / b) * ‖p‖) := by
        rw [← hsq]; field_simp [(add_pos hq0 hp0).ne']; ring
      rw [this, abs_div, abs_of_pos (add_pos hq0 hp0)]
    rw [hab_eq]
    calc |η * ((a / b) ^ 2 * ((a / b) ^ 2 - 1) * ‖vPerp‖ ^ 2)| / (‖q‖ + (a / b) * ‖p‖)
        ≤ (Cq * η) / (2 * ((a / b) * vMin)) :=
          div_le_div₀ (by positivity) hD_le (by positivity) hsum_ge
      _ = Cq / (2 * (a / b) * vMin) * η := by ring
  exact ⟨herr2, hdiff⟩

/-! ### 2. Rescaling and Paraxial PSF Expansions (`lem:PSFparaxial`) -/

private lemma pointSpreadFunction3D_paraxial_rescale {η ℓ0 c cStar yPar zPar : ℝ}
    (hη : 0 < η) (hℓ0 : 0 < ℓ0) (hyPar : 0 < yPar) (hzPar : 0 < zPar)
    (B0set : Set ℝ) (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) :
    let y := paraxialPt η yPerp yPar
    let z := paraxialPt η zPerp zPar
    pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c z y =
      ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) * ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
        (∫ u in unitCubeTransverse 2,
          cexp (cI * ((w / η * ((‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖z‖) / c -
            (‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖y‖) / cStar) : ℝ) : ℂ)) *
          (((16 * Real.pi ^ 2 * ‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ *
            ‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖)⁻¹ : ℝ) : ℂ)) ^ 2 := by
  intro y z
  have hsℓ : 0 < Real.sqrt η * ℓ0 := mul_pos (Real.sqrt_pos.mpr hη) hℓ0
  have hB_eq : (fun w ↦ w / η) '' B0set = (η⁻¹ : ℝ) • B0set := by
    ext w
    simp only [mem_image, mem_smul_set, smul_eq_mul, div_eq_inv_mul]
  have hP_eq : probeCube 2 (Real.sqrt η * ℓ0) = (Real.sqrt η * ℓ0) • unitCubeTransverse 2 := by
    ext u
    rw [mem_smul_set_iff_inv_smul_mem₀ hsℓ.ne', mem_probeCube_iff, mem_unitCubeTransverse_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor
    · rw [le_inv_mul_iff₀ hsℓ]; linarith
    · rw [inv_mul_le_iff₀ hsℓ]; linarith
    · rw [le_inv_mul_iff₀ hsℓ] at h1; linarith
    · rw [inv_mul_le_iff₀ hsℓ] at h2; linarith
  rw [pointSpreadFunction3D_apply, hB_eq]
  have hscale_w := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (fun w ↦ ((w ^ 2 : ℝ) : ℂ) * (∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
      hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2)
    B0set (inv_pos.mpr hη)
  rw [Module.finrank_self, pow_one, inv_inv] at hscale_w
  have houter : ∫ w in (η⁻¹ : ℝ) • B0set, ((w ^ 2 : ℝ) : ℂ) *
      (∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
        hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2 =
      η⁻¹ • ∫ w in B0set, (((w / η) ^ 2 : ℝ) : ℂ) *
        (∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
          hg3 (w / η / c) z (probeEmbed xr) *
            starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed xr))) ^ 2 := by
    rw [← inv_smul_smul₀ hη.ne' (∫ w in (η⁻¹ : ℝ) • B0set, ((w ^ 2 : ℝ) : ℂ) *
      (∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
        hg3 (w / c) z (probeEmbed xr) * starRingEnd ℂ (hg3 (w / cStar) y (probeEmbed xr))) ^ 2),
      ← hscale_w]
    congr 1
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    have hw_eq : η⁻¹ • w = w / η := by rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
    rw [hw_eq]
  rw [houter, Complex.real_smul]
  have hinner_eq : ∀ w : ℝ, (∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
      hg3 (w / η / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed xr))) ^ 2 =
      ((η ^ 2 * ℓ0 ^ 4 : ℝ) : ℂ) *
        (cexp (cI * ((w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
        ∫ u in unitCubeTransverse 2,
          cexp (cI * ((w / η * ((‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖z‖) / c -
            (‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖y‖) / cStar) : ℝ) : ℂ)) *
          (((16 * Real.pi ^ 2 * ‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ *
            ‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖)⁻¹ : ℝ) : ℂ)) ^ 2 := fun w ↦ by
    have hscale_u := Measure.setIntegral_comp_smul_of_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun xr ↦ hg3 (w / η / c) z (probeEmbed xr) *
        starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed xr)))
      (unitCubeTransverse 2) hsℓ
    rw [finrank_euclideanSpace_fin, ← hP_eq] at hscale_u
    have hinner : ∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
        hg3 (w / η / c) z (probeEmbed xr) *
          starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed xr)) =
        ((η * ℓ0 ^ 2 : ℝ) : ℂ) * ∫ u in unitCubeTransverse 2,
          hg3 (w / η / c) z (probeEmbed ((Real.sqrt η * ℓ0) • u)) *
            starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed ((Real.sqrt η * ℓ0) • u))) := by
      have hsqℓ : (Real.sqrt η * ℓ0) ^ 2 = η * ℓ0 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hη.le]
      rw [hsqℓ] at hscale_u
      have hmul : ∫ xr in probeCube 2 (Real.sqrt η * ℓ0),
          hg3 (w / η / c) z (probeEmbed xr) *
            starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed xr)) =
          (η * ℓ0 ^ 2) • ∫ u in unitCubeTransverse 2,
            hg3 (w / η / c) z (probeEmbed ((Real.sqrt η * ℓ0) • u)) *
              starRingEnd ℂ (hg3 (w / η / cStar) y (probeEmbed ((Real.sqrt η * ℓ0) • u))) := by
        rw [hscale_u, smul_inv_smul₀ (mul_pos hη (sq_pos_of_pos hℓ0)).ne']
      simpa [Complex.real_smul] using hmul
    rw [hinner, mul_pow, ← Complex.ofReal_pow, show (η * ℓ0 ^ 2) ^ 2 = η ^ 2 * ℓ0 ^ 4 by ring]
    congr 1
    rw [← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hz_ne : z ≠ probeEmbed ((Real.sqrt η * ℓ0) • u) := fun h ↦ by
      have hax := congrArg axialCoord h
      simp [z, axialCoord_paraxialPt, probeEmbed_apply] at hax
      linarith
    have hy_ne : y ≠ probeEmbed ((Real.sqrt η * ℓ0) • u) := fun h ↦ by
      have hax := congrArg axialCoord h
      simp [y, axialCoord_paraxialPt, probeEmbed_apply] at hax
      linarith
    rw [HelmholtzPDE.helmholtzGreen3D_eq_of_ne _ hz_ne,
      HelmholtzPDE.helmholtzGreen3D_eq_of_ne _ hy_ne, map_div₀, ← Complex.exp_conj,
      map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
      map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal,
      div_mul_div_comm, ← Complex.exp_add, ← mul_assoc (cexp _), ← Complex.exp_add]
    have hexp_eq : cI * ((w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ) +
        cI * ((w / η * ((‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖z‖) / c -
          (‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ - ‖y‖) / cStar) : ℝ) : ℂ) =
        cI * ((w / η / c : ℝ) : ℂ) * (‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ : ℂ) +
          -cI * ((w / η / cStar : ℝ) : ℂ) *
            (‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ : ℂ) := by
      push_cast; ring
    have hden_eq : (((16 * Real.pi ^ 2 * ‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ *
        ‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖)⁻¹ : ℝ) : ℂ) =
        1 / ((4 * (Real.pi : ℂ) * (‖z - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ : ℂ)) *
          (4 * (Real.pi : ℂ) * (‖y - probeEmbed ((Real.sqrt η * ℓ0) • u)‖ : ℂ))) := by
      push_cast; ring
    rw [hexp_eq, hden_eq, mul_one_div]
  simp_rw [hinner_eq]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  have hexp_sq : cexp (cI * ((w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) ^ 2 =
      cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) := by
    rw [sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [mul_pow, hexp_sq]
  have hpre : ((η⁻¹ : ℝ) : ℂ) * (((w / η) ^ 2 : ℝ) : ℂ) * ((η ^ 2 * ℓ0 ^ 4 : ℝ) : ℂ) =
      ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) * ((w ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hη.ne']
  rw [← mul_assoc ((η⁻¹ : ℝ) : ℂ), ← mul_assoc (((η⁻¹ : ℝ) : ℂ) * (((w / η) ^ 2 : ℝ) : ℂ)), hpre]
  ring

private def paraxialPSF3DRaw (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖) ^ 2 : ℝ)) : ℂ) *
    ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
      fresnelAperture ((w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y))
        (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹)) ^ 2

/-- Integrability of a continuous complex function on a subset `B0set ⊆ Icc 0 w_max`. -/
theorem integrableOn_B0set_of_continuous {w_max : ℝ} {B0set : Set ℝ}
    (hB0 : B0set ⊆ Icc 0 w_max) {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn f B0set :=
  hf.continuousOn.integrableOn_Icc.mono_set hB0

/-- Norm bound for a set integral over `B0set ⊆ Icc 0 w_max`. -/
theorem norm_setIntegral_B0set_le {w_max : ℝ} {B0set : Set ℝ}
    (hB0 : B0set ⊆ Icc 0 w_max) (hw_max : 0 ≤ w_max) {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ w ∈ B0set, ‖f w‖ ≤ C) : ‖∫ w in B0set, f w‖ ≤ w_max * C := by
  have hvol_lt : volume B0set < ⊤ :=
    (measure_mono hB0).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  refine (norm_setIntegral_le_of_norm_le_const hvol_lt hle).trans ?_
  have hreal_le : volume.real B0set ≤ w_max := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hw_max]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_
    calc volume B0set ≤ volume (Icc (0 : ℝ) w_max) := measure_mono hB0
      _ = ENNReal.ofReal w_max := by rw [Real.volume_Icc, sub_zero]
  rw [mul_comm C (volume.real B0set)]
  exact mul_le_mul_of_nonneg_right hreal_le hC

private lemma lem_psf_paraxial_raw_aux {c cStar ℓ0 w_max yMin zMin R : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hw_max : 0 ≤ w_max) (hyMin : 0 < yMin) (hzMin : 0 < zMin) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max → ∀ η ∈ Ioo 0 (1 : ℝ),
      ∀ (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) (yPar zPar : ℝ),
        ‖yPerp‖ ≤ R → ‖zPerp‖ ≤ R → yMin ≤ yPar → zMin ≤ zPar →
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
            (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar) -
            paraxialPSF3DRaw η ℓ0 B0set cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar)‖ ≤ C := by
  let L := 4 * ℓ0 ^ 2 + 4 * R * ℓ0
  let C_phase := w_max * (L ^ 2 / (8 * zMin ^ 3 * c) + L ^ 2 / (8 * yMin ^ 3 * cStar))
  let M_D := (16 * Real.pi ^ 2 * zMin * yMin)⁻¹
  let C_D := (16 * Real.pi ^ 2)⁻¹ *
    (L / (2 * zMin) / (zMin ^ 2 * yMin) + L / (2 * yMin) / (zMin * yMin ^ 2))
  let C_J := 4 * (C_D + M_D * C_phase)
  let C_tot := w_max ^ 3 * ℓ0 ^ 4 * (8 * M_D * C_J)
  refine ⟨C_tot, by positivity,
    fun B0set hB0 η hη yPerp zPerp yPar zPar hyPerp hzPerp hyPar hzPar ↦ ?_⟩
  have hη0 : 0 < η := hη.1
  have hy0 : 0 < yPar := hyMin.trans_le hyPar
  have hz0 : 0 < zPar := hzMin.trans_le hzPar
  let y := paraxialPt η yPerp yPar
  let z := paraxialPt η zPerp zPar
  have hy_ge : yMin ≤ ‖y‖ := hyPar.trans (norm_paraxialPt_ge η yPerp yPar)
  have hz_ge : zMin ≤ ‖z‖ := hzPar.trans (norm_paraxialPt_ge η zPerp zPar)
  have hy_pos : 0 < ‖y‖ := hyMin.trans_le hy_ge
  have hz_pos : 0 < ‖z‖ := hzMin.trans_le hz_ge
  have hrTr_y : rTr η y = yPerp := rescaledTransverse_paraxialPt hη0 yPerp yPar
  have hrTr_z : rTr η z = zPerp := rescaledTransverse_paraxialPt hη0 zPerp zPar
  rw [pointSpreadFunction3D_paraxial_rescale hη0 hℓ0 hy0 hz0 B0set yPerp zPerp, paraxialPSF3DRaw]
  let xr : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun u ↦ probeEmbed ((Real.sqrt η * ℓ0) • u)
  let fExact : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun w u ↦
    cexp (cI * ((w / η * ((‖z - xr u‖ - ‖z‖) / c - (‖y - xr u‖ - ‖y‖) / cStar) : ℝ) : ℂ)) *
      (((16 * Real.pi ^ 2 * ‖z - xr u‖ * ‖y - xr u‖)⁻¹ : ℝ) : ℂ)
  let Jexact : ℝ → ℂ := fun w ↦ ∫ u in unitCubeTransverse 2, fExact w u
  let fApprox : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun w u ↦
    (((16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹ : ℝ) : ℂ) *
      cexp (-cI * ((⟪u, (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y)⟫_ℝ :
        ℝ) : ℂ) + cI * ((‖u‖ ^ 2 / 2 * (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ -
          (cStar * ‖y‖)⁻¹)) : ℝ) : ℂ))
  let Japprox : ℝ → ℂ := fun w ↦
    (((16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹ : ℝ) : ℂ) *
      fresnelAperture ((w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y))
        (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹))
  have hprobe_cont : Continuous xr :=
    (isometry_probeEmbed 2).continuous.comp (continuous_const_smul (Real.sqrt η * ℓ0))
  have hzx_ge : ∀ u, zMin ≤ ‖z - xr u‖ := fun u ↦
    hzPar.trans (norm_paraxialPt_sub_probeEmbed_ge η zPerp zPar _)
  have hyx_ge : ∀ u, yMin ≤ ‖y - xr u‖ := fun u ↦
    hyPar.trans (norm_paraxialPt_sub_probeEmbed_ge η yPerp yPar _)
  have hfExact_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ fExact p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        p.1 / η * ((‖z - xr p.2‖ - ‖z‖) / c - (‖y - xr p.2‖ - ‖y‖) / cStar)) :=
      (continuous_fst.div_const η).mul ((((continuous_const.sub (hprobe_cont.comp
        continuous_snd)).norm.sub continuous_const).div_const c).sub
        (((continuous_const.sub (hprobe_cont.comp continuous_snd)).norm.sub
          continuous_const).div_const cStar))
    have h2 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
        (((16 * Real.pi ^ 2 * ‖z - xr u‖ * ‖y - xr u‖)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Continuous.inv₀
        ((continuous_const.mul (continuous_const.sub hprobe_cont).norm).mul
          (continuous_const.sub hprobe_cont).norm)
        fun u ↦ by
          have hzux : 0 < ‖z - xr u‖ := hzMin.trans_le (hzx_ge u)
          have hyux : 0 < ‖y - xr u‖ := hyMin.trans_le (hyx_ge u)
          positivity)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp h1))).mul (h2.comp continuous_snd)
  have hJexact_cont : Continuous Jexact := by
    have : IsFiniteMeasure (volume.restrict (unitCubeTransverse 2)) :=
      ⟨by simp [volume_unitCubeTransverse_lt_top]⟩
    refine continuous_of_dominated (μ := volume.restrict (unitCubeTransverse 2))
      (bound := fun _ ↦ M_D) ?_ ?_ (integrable_const M_D) ?_
    · exact fun w ↦ (hfExact_cont.comp (Continuous.prodMk_right w)).aestronglyMeasurable
    · refine fun w ↦ .of_forall fun u ↦ ?_
      dsimp only [fExact]
      rw [norm_mul, norm_cexp_I_mul, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hzx_ge u)
        (by positivity)) (hyx_ge u) hyMin.le (by positivity))
    · exact .of_forall fun u ↦ hfExact_cont.comp (Continuous.prodMk_left u)
  have hJapprox_cont : Continuous Japprox := continuous_const.mul
    (continuous_fresnelAperture_comp ((continuous_id.mul_const ℓ0).smul continuous_const)
      ((continuous_id.mul continuous_const).mul continuous_const))
  have hraw_rewrite : (((η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖) ^ 2 : ℝ)) : ℂ) *
      ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
        fresnelAperture ((w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y))
          (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹)) ^ 2 =
      ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) * ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) * Japprox w ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [Japprox]
    rw [mul_pow]; push_cast; ring
  rw [hraw_rewrite, ← mul_sub]
  have hcont_left : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) * Jexact w ^ 2) :=
    ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const η |>.mul continuous_const))))).mul
      (hJexact_cont.pow 2)
  have hcont_right : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) *
      cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) * Japprox w ^ 2) :=
    ((Complex.continuous_ofReal.comp (continuous_pow 2)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const η |>.mul continuous_const))))).mul
      (hJapprox_cont.pow 2)
  rw [← integral_sub (integrableOn_B0set_of_continuous hB0 hcont_left)
    (integrableOn_B0set_of_continuous hB0 hcont_right), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hJ_bound : ∀ w ∈ B0set, ‖Jexact w‖ ≤ 4 * M_D ∧ ‖Japprox w‖ ≤ 4 * M_D ∧
      ‖Jexact w - Japprox w‖ ≤ C_J * η := fun w hw ↦ by
    have hw_mem := hB0 hw
    have hJe : ‖Jexact w‖ ≤ 4 * M_D := by
      have hle := norm_setIntegral_le_of_norm_le_const (volume_unitCubeTransverse_lt_top 2)
        (C := M_D) (f := fExact w) fun u _ ↦ by
          dsimp only [fExact]
          rw [norm_mul, norm_cexp_I_mul, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hzx_ge u)
            (by positivity)) (hyx_ge u) hyMin.le (by positivity))
      rw [volume_real_unitCubeTransverse] at hle
      norm_num at hle
      linarith
    have hJa : ‖Japprox w‖ ≤ 4 * M_D := by
      dsimp only [Japprox]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hMD : (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹ ≤ M_D := inv_anti₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hz_ge (by positivity)) hy_ge hyMin.le
          (by positivity))
      have hG : ‖fresnelAperture ((w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z -
          (cStar * ‖y‖)⁻¹ • rTr η y)) (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹))‖ ≤ 4 :=
        (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
      calc (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹ * ‖fresnelAperture _ _‖
          ≤ M_D * 4 := mul_le_mul hMD hG (norm_nonneg _) (by positivity)
        _ = 4 * M_D := by ring
    have hJapprox_eq : Japprox w = ∫ u in unitCubeTransverse 2, fApprox w u := by
      dsimp only [Japprox, fApprox]
      rw [fresnelAperture_apply, ← integral_const_mul]
    have hintE : IntegrableOn (fExact w) (unitCubeTransverse 2) :=
      integrableOn_unitCubeTransverse_of_bound (hfExact_cont.comp (Continuous.prodMk_right w))
        M_D fun u _ ↦ by
          dsimp only [fExact]
          rw [norm_mul, norm_cexp_I_mul, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hzx_ge u)
            (by positivity)) (hyx_ge u) hyMin.le (by positivity))
    have hintA : IntegrableOn (fApprox w) (unitCubeTransverse 2) :=
      integrableOn_unitCubeTransverse_of_bound (continuous_const.mul
        (continuous_fresnel_integrand _ _)) M_D fun u _ ↦ by
          dsimp only [fApprox]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hexp : -cI * ((⟪u, (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z -
                (cStar * ‖y‖)⁻¹ • rTr η y)⟫_ℝ : ℝ) : ℂ) +
              cI * ((‖u‖ ^ 2 / 2 * (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ -
                (cStar * ‖y‖)⁻¹)) : ℝ) : ℂ) =
              cI * ((-(⟪u, (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z -
                (cStar * ‖y‖)⁻¹ • rTr η y)⟫_ℝ) +
                ‖u‖ ^ 2 / 2 * (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ -
                  (cStar * ‖y‖)⁻¹)) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hexp, norm_cexp_I_mul, mul_one]
          exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hz_ge
            (by positivity)) hy_ge hyMin.le (by positivity))
    have hJsub : ‖Jexact w - Japprox w‖ ≤ C_J * η := by
      rw [hJapprox_eq, ← integral_sub hintE hintA]
      have hsub := norm_setIntegral_le_of_norm_le_const (volume_unitCubeTransverse_lt_top 2)
        (C := (C_D + M_D * C_phase) * η) (f := fun u ↦ fExact w u - fApprox w u) fun u hu ↦ by
          dsimp only [fExact, fApprox]
          set E1 := cexp (cI * ((w / η * ((‖z - xr u‖ - ‖z‖) / c -
            (‖y - xr u‖ - ‖y‖) / cStar) : ℝ) : ℂ))
          set D1 := (16 * Real.pi ^ 2 * ‖z - xr u‖ * ‖y - xr u‖)⁻¹
          let θ2 := -(⟪u, (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y)⟫_ℝ) +
            ‖u‖ ^ 2 / 2 * (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹))
          set E2 := cexp (cI * (θ2 : ℂ))
          set D2 := (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹
          have hfA : (D2 : ℂ) * cexp (-cI * ((⟪u, (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z -
                (cStar * ‖y‖)⁻¹ • rTr η y)⟫_ℝ : ℝ) : ℂ) +
              cI * ((‖u‖ ^ 2 / 2 * (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ -
                (cStar * ‖y‖)⁻¹)) : ℝ) : ℂ)) = E2 * (D2 : ℂ) := by
            dsimp only [E2, θ2]
            rw [mul_comm (D2 : ℂ)]
            congr 2; push_cast; ring
          rw [hfA]
          have hsplit : E1 * (D1 : ℂ) - E2 * (D2 : ℂ) =
              (E1 - E2) * (D1 : ℂ) + E2 * ((D1 - D2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hsplit]
          have hz_exp := paraxialPt_sub_probeEmbed_expansion hη0 hℓ0.le hzMin hR hzPerp hzPar hu
          have hy_exp := paraxialPt_sub_probeEmbed_expansion hη0 hℓ0.le hyMin hR hyPerp hyPar hu
          have hθ_eq : w / η * ((‖z - xr u‖ - ‖z‖) / c - (‖y - xr u‖ - ‖y‖) / cStar) - θ2 =
              w / (η * c) * (‖z - xr u‖ - ‖z‖ - η * ((ℓ0 ^ 2 * ‖u‖ ^ 2 / 2 -
                ℓ0 * ⟪zPerp, u⟫_ℝ) / ‖z‖)) -
              w / (η * cStar) * (‖y - xr u‖ - ‖y‖ - η * ((ℓ0 ^ 2 * ‖u‖ ^ 2 / 2 -
                ℓ0 * ⟪yPerp, u⟫_ℝ) / ‖y‖)) := by
            dsimp only [θ2]
            rw [hrTr_z, hrTr_y, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_comm u zPerp, real_inner_comm u yPerp]
            field_simp [hη0.ne', hc.ne', hcStar.ne', hz_pos.ne', hy_pos.ne']
            ring
          have hE : ‖E1 - E2‖ ≤ C_phase * η := by
            refine (norm_cexp_I_mul_sub_le _ _).trans ?_
            rw [hθ_eq]
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hw_mem.1 (mul_pos hη0 hc).le),
              abs_of_nonneg (div_nonneg hw_mem.1 (mul_pos hη0 hcStar).le)]
            have h1 := mul_le_mul_of_nonneg_left hz_exp.1
              (div_nonneg hw_mem.1 (mul_pos hη0 hc).le)
            have h2 := mul_le_mul_of_nonneg_left hy_exp.1
              (div_nonneg hw_mem.1 (mul_pos hη0 hcStar).le)
            have h1' : w / (η * c) * (L ^ 2 / (8 * zMin ^ 3) * η ^ 2) ≤
                w_max * (L ^ 2 / (8 * zMin ^ 3 * c)) * η := by
              rw [show w / (η * c) * (L ^ 2 / (8 * zMin ^ 3) * η ^ 2) =
                w * (L ^ 2 / (8 * zMin ^ 3 * c)) * η by field_simp [hη0.ne', hc.ne']]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hw_mem.2 (by positivity)) hη0.le
            have h2' : w / (η * cStar) * (L ^ 2 / (8 * yMin ^ 3) * η ^ 2) ≤
                w_max * (L ^ 2 / (8 * yMin ^ 3 * cStar)) * η := by
              rw [show w / (η * cStar) * (L ^ 2 / (8 * yMin ^ 3) * η ^ 2) =
                w * (L ^ 2 / (8 * yMin ^ 3 * cStar)) * η by
                field_simp [hη0.ne', hcStar.ne']]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hw_mem.2 (by positivity)) hη0.le
            dsimp only [C_phase]
            linarith
          have hD_diff : |D1 - D2| ≤ C_D * η := by
            have hD_eq : D1 - D2 = (16 * Real.pi ^ 2)⁻¹ *
                ((‖z - xr u‖⁻¹ - ‖z‖⁻¹) * ‖y - xr u‖⁻¹ +
                  ‖z‖⁻¹ * (‖y - xr u‖⁻¹ - ‖y‖⁻¹)) := by
              dsimp only [D1, D2]
              ring
            rw [hD_eq, abs_mul, abs_of_nonneg (by positivity)]
            dsimp only [C_D]
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (y - xr u))),
              abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
            have hiz := (abs_inv_sub_inv_le hzMin (hzx_ge u) hz_ge).trans
              (div_le_div_of_nonneg_right hz_exp.2 (by positivity))
            have hiy := (abs_inv_sub_inv_le hyMin (hyx_ge u) hy_ge).trans
              (div_le_div_of_nonneg_right hy_exp.2 (by positivity))
            have hiy_inv : ‖y - xr u‖⁻¹ ≤ yMin⁻¹ := inv_anti₀ hyMin (hyx_ge u)
            have hiz_inv : ‖z‖⁻¹ ≤ zMin⁻¹ := inv_anti₀ hzMin hz_ge
            have ht1 := mul_le_mul hiz hiy_inv (by positivity) (by positivity)
            have ht2 := mul_le_mul hiz_inv hiy (by positivity) (by positivity)
            have hsum_eq : L / (2 * zMin) * η / zMin ^ 2 * yMin⁻¹ +
                zMin⁻¹ * (L / (2 * yMin) * η / yMin ^ 2) =
                (L / (2 * zMin) / (zMin ^ 2 * yMin) + L / (2 * yMin) / (zMin * yMin ^ 2)) * η := by
              ring
            linarith [add_le_add ht1 ht2]
          have hD1 : D1 ≤ M_D :=
            inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left (hzx_ge u)
              (by positivity)) (hyx_ge u) hyMin.le (by positivity))
          have hD1_nonneg : 0 ≤ D1 := by dsimp only [D1]; positivity
          have hE2 : ‖E2‖ = 1 := norm_cexp_I_mul θ2
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hE2, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hD1_nonneg, Real.norm_eq_abs]
          calc ‖E1 - E2‖ * D1 + |D1 - D2|
              ≤ (C_phase * η) * M_D + C_D * η :=
                add_le_add (mul_le_mul hE hD1 hD1_nonneg (by positivity)) hD_diff
            _ = (C_D + M_D * C_phase) * η := by ring
      rw [volume_real_unitCubeTransverse] at hsub
      norm_num at hsub
      calc ‖∫ a in unitCubeTransverse 2, fExact w a - fApprox w a‖
          ≤ (C_D + M_D * C_phase) * η * 4 := hsub
        _ = C_J * η := by dsimp only [C_J]; ring
    exact ⟨hJe, hJa, hJsub⟩
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_B0set_le hB0 hw_max
    (C := w_max ^ 2 * (8 * M_D * C_J * η)) (by positivity) fun w hw ↦ ?_)
    (by positivity)).trans_eq ?_
  · rcases hJ_bound w hw with ⟨hJe, hJa, hJsub⟩
    have hw_mem := hB0 hw
    have hsq_diff : ‖Jexact w ^ 2 - Japprox w ^ 2‖ ≤ 8 * M_D * C_J * η := by
      rw [show Jexact w ^ 2 - Japprox w ^ 2 = (Jexact w - Japprox w) * (Jexact w + Japprox w) by
        ring, norm_mul]
      calc ‖Jexact w - Japprox w‖ * ‖Jexact w + Japprox w‖
          ≤ (C_J * η) * (‖Jexact w‖ + ‖Japprox w‖) :=
            mul_le_mul hJsub (norm_add_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (C_J * η) * (4 * M_D + 4 * M_D) :=
            mul_le_mul_of_nonneg_left (add_le_add hJe hJa) (by positivity)
        _ = 8 * M_D * C_J * η := by ring
    have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ w_max ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
      nlinarith [hw_mem.1, hw_mem.2]
    have hmul_sub : ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) :
        ℝ) : ℂ)) * Jexact w ^ 2 -
        ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
        Japprox w ^ 2 =
        ((w ^ 2 : ℝ) : ℂ) * cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ)) *
        (Jexact w ^ 2 - Japprox w ^ 2) := by ring
    rw [hmul_sub, norm_mul, norm_mul, norm_cexp_I_mul, mul_one]
    exact mul_le_mul hw2 hsq_diff (norm_nonneg _) (by positivity)
  · dsimp only [C_tot]; field_simp [hη0.ne']

private lemma lem_psf_paraxial_from_raw {c cStar ℓ0 w_max yMin zMin R : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hw_max : 0 ≤ w_max) (hyMin : 0 < yMin) (hzMin : 0 < zMin) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max → ∀ η ∈ Ioo 0 (1 : ℝ),
      ∀ (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) (yPar zPar : ℝ),
        ‖yPerp‖ ≤ R → ‖zPerp‖ ≤ R → yMin ≤ yPar → zMin ≤ zPar →
          ‖paraxialPSF3DRaw η ℓ0 B0set cStar c (paraxialPt η zPerp zPar)
              (paraxialPt η yPerp yPar) -
            paraxialPSF3D η ℓ0 B0set cStar c (paraxialPt η zPerp zPar)
              (paraxialPt η yPerp yPar)‖ ≤ C := by
  let Cq := (cStar / c) ^ 2 * |(cStar / c) ^ 2 - 1| * R ^ 2
  let C_q1 := Cq / (2 * (cStar / c) * zMin)
  let C_q2 := Cq ^ 2 / (8 * ((cStar / c) * zMin) ^ 3)
  let M_D := (16 * Real.pi ^ 2 * zMin * yMin)⁻¹
  let C_Dq := (16 * Real.pi ^ 2 * yMin * (cStar / c) * zMin ^ 2)⁻¹ * C_q1
  let C_phase := 2 * w_max * C_q2 / cStar
  let C_xi1 := w_max * ℓ0 * C_q1 / (cStar * zMin ^ 2) * R
  let C_xi2 := w_max * ℓ0 ^ 2 * C_q1 / (cStar * zMin ^ 2)
  let C_G := 4 * (2 * C_xi1 + C_xi2)
  let C_term := 16 * (2 * M_D * C_Dq) + M_D ^ 2 * (16 * C_phase + 8 * C_G)
  let C_tot := w_max ^ 3 * ℓ0 ^ 4 * C_term
  refine ⟨C_tot, by positivity,
    fun B0set hB0 η hη yPerp zPerp yPar zPar hyPerp hzPerp hyPar hzPar ↦ ?_⟩
  have hη0 : 0 < η := hη.1
  let y := paraxialPt η yPerp yPar
  let z := paraxialPt η zPerp zPar
  let q := pInv c cStar z
  have hy_ge : yMin ≤ ‖y‖ := hyPar.trans (norm_paraxialPt_ge η yPerp yPar)
  have hz_ge : zMin ≤ ‖z‖ := hzPar.trans (norm_paraxialPt_ge η zPerp zPar)
  have hq_eq : q = paraxialPt η ((cStar / c) ^ 2 • zPerp) ((cStar / c) * zPar) := by
    simp [q, z, paraxialMapInv_apply, paraxialMap_paraxialPt]
  have hq_ge : (cStar / c) * zMin ≤ ‖q‖ := by
    rw [hq_eq]
    exact (mul_le_mul_of_nonneg_left hzPar (div_pos hcStar hc).le).trans
      (norm_paraxialPt_ge η _ _)
  have hy_pos : 0 < ‖y‖ := hyMin.trans_le hy_ge
  have hz_pos : 0 < ‖z‖ := hzMin.trans_le hz_ge
  have hq_pos : 0 < ‖q‖ := (mul_pos (div_pos hcStar hc) hzMin).trans_le hq_ge
  have hrTr_y : rTr η y = yPerp := rescaledTransverse_paraxialPt hη0 yPerp yPar
  have hrTr_q : rTr η q = (cStar / c) ^ 2 • zPerp := by
    rw [hq_eq, rescaledTransverse_paraxialPt hη0]
  have hrTr_z : rTr η z = zPerp := rescaledTransverse_paraxialPt hη0 zPerp zPar
  have hq_exp := paraxialMap_norm_expansion hη0 hcStar hc hzMin hR hzPerp hzPar
  dsimp only at hq_exp
  rw [← show q = pMap cStar c (paraxialPt η zPerp zPar) from paraxialMapInv_apply c cStar z]
    at hq_exp
  have hq_exp1 : |‖q‖ - cStar / c * ‖z‖ - η / 2 * ((1 - (c / cStar) ^ 2) *
      (‖rTr η q‖ ^ 2 / ‖q‖))| ≤ C_q2 * η ^ 2 := by
    dsimp only [C_q2, Cq]
    exact hq_exp.1
  have hq_exp2 : |‖q‖ - cStar / c * ‖z‖| ≤ C_q1 * η := by
    dsimp only [C_q1, Cq]
    exact hq_exp.2
  let D_raw : ℝ := (16 * Real.pi ^ 2 * ‖z‖ * ‖y‖)⁻¹
  let D_psf : ℝ := (cStar / c) * (16 * Real.pi ^ 2 * ‖y‖ * ‖q‖)⁻¹
  have hD_raw : D_raw ≤ M_D := inv_anti₀ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hz_ge (by positivity)) hy_ge hyMin.le (by positivity))
  have hD_psf : D_psf ≤ M_D := by
    dsimp only [D_psf, M_D]
    have hmul : cStar / c * (16 * Real.pi ^ 2 * ‖y‖ * ‖q‖)⁻¹ =
        (16 * Real.pi ^ 2 * ((c / cStar) * ‖q‖) * ‖y‖)⁻¹ := by
      field_simp [hc.ne', hcStar.ne']
    rw [hmul]
    have hcq : zMin ≤ (c / cStar) * ‖q‖ := by
      have h1 := mul_le_mul_of_nonneg_left hq_ge (div_pos hc hcStar).le
      calc zMin = (c / cStar) * ((cStar / c) * zMin) := by field_simp [hc.ne', hcStar.ne']
        _ ≤ (c / cStar) * ‖q‖ := h1
    exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hcq (by positivity))
      hy_ge hyMin.le (by positivity))
  have hD_diff : |D_raw - D_psf| ≤ C_Dq * η := by
    have hDeq : D_raw - D_psf = (16 * Real.pi ^ 2 * ‖y‖ * ‖z‖ * ‖q‖)⁻¹ *
        (‖q‖ - cStar / c * ‖z‖) := by
      dsimp only [D_raw, D_psf]
      field_simp [Real.pi_ne_zero, hc.ne', hcStar.ne', hy_pos.ne', hz_pos.ne', hq_pos.ne']
    rw [hDeq, abs_mul, abs_of_nonneg (by positivity)]
    have hden_ge : 16 * Real.pi ^ 2 * yMin * (cStar / c) * zMin ^ 2 ≤
        16 * Real.pi ^ 2 * ‖y‖ * ‖z‖ * ‖q‖ := by
      have h1 : yMin * zMin ≤ ‖y‖ * ‖z‖ := mul_le_mul hy_ge hz_ge hzMin.le (by positivity)
      have h2 : yMin * zMin * ((cStar / c) * zMin) ≤ ‖y‖ * ‖z‖ * ‖q‖ :=
        mul_le_mul h1 hq_ge (by positivity) (by positivity)
      calc 16 * Real.pi ^ 2 * yMin * (cStar / c) * zMin ^ 2
          = 16 * Real.pi ^ 2 * (yMin * zMin * ((cStar / c) * zMin)) := by ring
        _ ≤ 16 * Real.pi ^ 2 * (‖y‖ * ‖z‖ * ‖q‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 16 * Real.pi ^ 2 * ‖y‖ * ‖z‖ * ‖q‖ := by ring
    calc (16 * Real.pi ^ 2 * ‖y‖ * ‖z‖ * ‖q‖)⁻¹ * |‖q‖ - cStar / c * ‖z‖|
        ≤ (16 * Real.pi ^ 2 * yMin * (cStar / c) * zMin ^ 2)⁻¹ * (C_q1 * η) :=
          mul_le_mul (inv_anti₀ (by positivity) hden_ge) hq_exp2 (abs_nonneg _) (by positivity)
      _ = C_Dq * η := by dsimp only [C_Dq]; ring
  have hD_sq_diff : |D_raw ^ 2 - D_psf ^ 2| ≤ 2 * M_D * C_Dq * η := by
    rw [show D_raw ^ 2 - D_psf ^ 2 = (D_raw - D_psf) * (D_raw + D_psf) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ D_raw + D_psf by positivity)]
    calc |D_raw - D_psf| * (D_raw + D_psf)
        ≤ (C_Dq * η) * (M_D + M_D) :=
          mul_le_mul hD_diff (add_le_add hD_raw hD_psf) (by positivity) (by positivity)
      _ = 2 * M_D * C_Dq * η := by ring
  rw [paraxialPSF3DRaw, paraxialPSF3D_apply]
  let E_raw : ℝ → ℂ := fun w ↦
    cexp (cI * ((2 * w / η * (‖z‖ / c - ‖y‖ / cStar) : ℝ) : ℂ))
  let G_raw : ℝ → ℂ := fun w ↦
    fresnelAperture ((w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y))
      (w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹))
  let E_psf : ℝ → ℂ := fun w ↦
    cexp (cI * ((2 * w / (η * cStar) * (‖q‖ - ‖y‖) : ℝ) : ℂ)) *
      cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) * (‖rTr η q‖ ^ 2 / ‖q‖) : ℝ) : ℂ))
  let G_psf : ℝ → ℂ := fun w ↦
    fresnelAperture ((w * ℓ0 / cStar) • (‖q‖⁻¹ • rTr η q - ‖y‖⁻¹ • rTr η y))
      (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y‖))
  have hraw_eq : (((η⁻¹ * ℓ0 ^ 4 / (16 * Real.pi ^ 2 * ‖paraxialPt η zPerp zPar‖ *
        ‖paraxialPt η yPerp yPar‖) ^ 2 : ℝ)) : ℂ) *
      ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((2 * w / η * (‖paraxialPt η zPerp zPar‖ / c -
          ‖paraxialPt η yPerp yPar‖ / cStar) : ℝ) : ℂ)) *
        fresnelAperture ((w * ℓ0) • ((c * ‖paraxialPt η zPerp zPar‖)⁻¹ •
            rTr η (paraxialPt η zPerp zPar) -
          (cStar * ‖paraxialPt η yPerp yPar‖)⁻¹ • rTr η (paraxialPt η yPerp yPar)))
          (w * ℓ0 ^ 2 * ((c * ‖paraxialPt η zPerp zPar‖)⁻¹ -
            (cStar * ‖paraxialPt η yPerp yPar‖)⁻¹)) ^ 2 =
      ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_raw ^ 2 : ℂ) * E_raw w * G_raw w ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [D_raw, E_raw, G_raw, y, z]; push_cast; ring
  have hpsf_eq : (((η⁻¹ * (cStar / c) ^ 2 * ℓ0 ^ 4 /
      (16 * Real.pi ^ 2 * ‖paraxialPt η yPerp yPar‖ *
        ‖pInv c cStar (paraxialPt η zPerp zPar)‖) ^ 2 : ℝ)) : ℂ) *
      ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) *
        cexp (cI * ((2 * w / (η * cStar) *
          (‖pInv c cStar (paraxialPt η zPerp zPar)‖ - ‖paraxialPt η yPerp yPar‖) : ℝ) : ℂ)) *
        cexp (cI * ((w / cStar * ((c / cStar) ^ 2 - 1) *
          (‖rTr η (pInv c cStar (paraxialPt η zPerp zPar))‖ ^ 2 /
            ‖pInv c cStar (paraxialPt η zPerp zPar)‖) : ℝ) : ℂ)) *
        fresnelAperture ((w * ℓ0 / cStar) •
          ((‖pInv c cStar (paraxialPt η zPerp zPar)‖⁻¹ •
              rTr η (pInv c cStar (paraxialPt η zPerp zPar))) -
            (‖paraxialPt η yPerp yPar‖⁻¹ • rTr η (paraxialPt η yPerp yPar))))
          (w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 /
            ‖pInv c cStar (paraxialPt η zPerp zPar)‖ - 1 / ‖paraxialPt η yPerp yPar‖)) ^ 2 =
      ((η⁻¹ * ℓ0 ^ 4 : ℝ) : ℂ) *
        ∫ w in B0set, ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf w * G_psf w ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [D_psf, E_psf, G_psf, q, y, z]; push_cast; ring
  rw [hraw_eq, hpsf_eq, ← mul_sub]
  have hcontE_raw : Continuous E_raw := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).div_const η |>.mul
      continuous_const)))
  have hcontE_psf : Continuous E_psf :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).div_const (η * cStar) |>.mul continuous_const)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_id.div_const cStar).mul continuous_const).mul continuous_const))))
  have hcontG_raw : Continuous G_raw := continuous_fresnelAperture_comp
    ((continuous_id.mul continuous_const).smul continuous_const)
    ((continuous_id.mul continuous_const).mul continuous_const)
  have hcontG_psf : Continuous G_psf := continuous_fresnelAperture_comp
    (((continuous_id.mul continuous_const).div_const cStar).smul continuous_const)
    (((continuous_id.mul continuous_const).div_const cStar).mul continuous_const)
  have hcont1 : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) * (D_raw ^ 2 : ℂ) * E_raw w *
      G_raw w ^ 2) :=
    (((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).mul
      hcontE_raw).mul (hcontG_raw.pow 2)
  have hcont2 : Continuous (fun w ↦ ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf w *
      G_psf w ^ 2) :=
    (((Complex.continuous_ofReal.comp (continuous_pow 2)).mul continuous_const).mul
      hcontE_psf).mul (hcontG_psf.pow 2)
  rw [← integral_sub (integrableOn_B0set_of_continuous hB0 hcont1)
    (integrableOn_B0set_of_continuous hB0 hcont2), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_setIntegral_B0set_le hB0 hw_max
    (C := w_max ^ 2 * C_term * η) (by positivity) fun w hw ↦ ?_)
    (by positivity)).trans_eq ?_
  · have hw_mem := hB0 hw
    have hw2 : ‖((w ^ 2 : ℝ) : ℂ)‖ ≤ w_max ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg w)]
      exact pow_le_pow_left₀ hw_mem.1 hw_mem.2 2
    have hE_raw_norm : ‖E_raw w‖ = 1 := norm_cexp_I_mul _
    have hE_psf_eq : E_psf w = cexp (cI * ((2 * w / (η * cStar) * (‖q‖ - ‖y‖) +
        w / cStar * ((c / cStar) ^ 2 - 1) * (‖rTr η q‖ ^ 2 / ‖q‖) : ℝ) : ℂ)) := by
      dsimp only [E_psf]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hE_psf_norm : ‖E_psf w‖ = 1 := by rw [hE_psf_eq, norm_cexp_I_mul]
    have hG_raw_norm : ‖G_raw w‖ ≤ 4 := by
      dsimp only [G_raw]
      exact (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hG_psf_norm : ‖G_psf w‖ ≤ 4 := by
      dsimp only [G_psf]
      exact (norm_fresnelAperture_le (d := 2) _ _).trans_eq (by norm_num)
    have hE_diff : ‖E_raw w - E_psf w‖ ≤ C_phase * η := by
      rw [hE_psf_eq]
      refine (norm_cexp_I_mul_sub_le _ _).trans ?_
      have hph_eq : 2 * w / η * (‖z‖ / c - ‖y‖ / cStar) -
          (2 * w / (η * cStar) * (‖q‖ - ‖y‖) +
            w / cStar * ((c / cStar) ^ 2 - 1) * (‖rTr η q‖ ^ 2 / ‖q‖)) =
          -(2 * w / (η * cStar) *
            (‖q‖ - cStar / c * ‖z‖ -
              η / 2 * ((1 - (c / cStar) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖)))) := by
        field_simp [hη0.ne', hc.ne', hcStar.ne', hq_pos.ne']
        ring
      rw [hph_eq, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity)
        hw_mem.1) (mul_pos hη0 hcStar).le)]
      calc 2 * w / (η * cStar) *
            |‖q‖ - cStar / c * ‖z‖ - η / 2 * ((1 - (c / cStar) ^ 2) * (‖rTr η q‖ ^ 2 / ‖q‖))|
          ≤ 2 * w_max / (η * cStar) * (C_q2 * η ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_mem.2
              (by positivity)) (by positivity)) hq_exp1 (abs_nonneg _) (by positivity)
        _ = C_phase * η := by
            dsimp only [C_phase]; field_simp [hη0.ne', hcStar.ne']
    have hG_diff : ‖G_raw w - G_psf w‖ ≤ C_G * η := by
      dsimp only [G_raw, G_psf]
      refine (norm_fresnelAperture_sub_le _ _ _ _).trans ?_
      have hscal_eq : (c * ‖z‖)⁻¹ - cStar⁻¹ * ‖q‖⁻¹ * (cStar / c) ^ 2 =
          (‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖) := by
        field_simp [hc.ne', hcStar.ne', hz_pos.ne', hq_pos.ne']
      have hxi1_eq : (w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y) -
          (w * ℓ0 / cStar) • (‖q‖⁻¹ • rTr η q - ‖y‖⁻¹ • rTr η y) =
          (w * ℓ0 * ((‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖))) • zPerp := by
        rw [hrTr_z, hrTr_y, hrTr_q, ← hscal_eq]
        ext i
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hcStar.ne']
        ring
      have hxi2_eq : w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹) -
          w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y‖) =
          w * ℓ0 ^ 2 * ((‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖)) := by
        rw [← hscal_eq]
        field_simp [hcStar.ne']
        ring
      have hden_ge : cStar * zMin ^ 2 ≤ c * ‖z‖ * ‖q‖ := by
        calc cStar * zMin ^ 2 = c * (zMin * ((cStar / c) * zMin)) := by
              field_simp [hc.ne']
          _ ≤ c * (‖z‖ * ‖q‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hz_ge hq_ge (by positivity) (by positivity))
                hc.le
          _ = c * ‖z‖ * ‖q‖ := by ring
      have hsc_le : |(‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖)| ≤
          C_q1 / (cStar * zMin ^ 2) * η := by
        rw [abs_div, abs_of_pos (mul_pos (mul_pos hc hz_pos) hq_pos)]
        calc |‖q‖ - cStar / c * ‖z‖| / (c * ‖z‖ * ‖q‖)
            ≤ (C_q1 * η) / (cStar * zMin ^ 2) :=
              div_le_div₀ (by positivity) hq_exp2 (by positivity) hden_ge
          _ = C_q1 / (cStar * zMin ^ 2) * η := by ring
      have h1 : ‖(w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y) -
          (w * ℓ0 / cStar) • (‖q‖⁻¹ • rTr η q - ‖y‖⁻¹ • rTr η y)‖ ≤ C_xi1 * η := by
        rw [hxi1_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hw_mem.1, abs_of_nonneg hℓ0.le]
        calc w * ℓ0 * |(‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖)| * ‖zPerp‖
            ≤ w_max * ℓ0 * (C_q1 / (cStar * zMin ^ 2) * η) * R :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hw_mem.2 hℓ0.le) hsc_le
                (abs_nonneg _) (by positivity)) hzPerp (norm_nonneg _) (by positivity)
          _ = C_xi1 * η := by dsimp only [C_xi1]; ring
      have h2 : |w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹) -
          w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y‖)| ≤ C_xi2 * η := by
        rw [hxi2_eq, abs_mul, abs_of_nonneg (mul_nonneg hw_mem.1 (sq_nonneg ℓ0))]
        calc w * ℓ0 ^ 2 * |(‖q‖ - cStar / c * ‖z‖) / (c * ‖z‖ * ‖q‖)|
            ≤ w_max * ℓ0 ^ 2 * (C_q1 / (cStar * zMin ^ 2) * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_mem.2 (sq_nonneg ℓ0)) hsc_le
                (abs_nonneg _) (by positivity)
          _ = C_xi2 * η := by dsimp only [C_xi2]; ring
      calc 4 * (2 * ‖(w * ℓ0) • ((c * ‖z‖)⁻¹ • rTr η z - (cStar * ‖y‖)⁻¹ • rTr η y) -
            (w * ℓ0 / cStar) • (‖q‖⁻¹ • rTr η q - ‖y‖⁻¹ • rTr η y)‖ +
            |w * ℓ0 ^ 2 * ((c * ‖z‖)⁻¹ - (cStar * ‖y‖)⁻¹) -
              w * ℓ0 ^ 2 / cStar * ((cStar / c) ^ 2 / ‖q‖ - 1 / ‖y‖)|)
          ≤ 4 * (2 * (C_xi1 * η) + C_xi2 * η) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2) (by norm_num)
        _ = C_G * η := by dsimp only [C_G]; ring
    have hG_sq_diff : ‖G_raw w ^ 2 - G_psf w ^ 2‖ ≤ 8 * C_G * η := by
      rw [show G_raw w ^ 2 - G_psf w ^ 2 = (G_raw w - G_psf w) * (G_raw w + G_psf w) by ring,
        norm_mul]
      calc ‖G_raw w - G_psf w‖ * ‖G_raw w + G_psf w‖
          ≤ (C_G * η) * (‖G_raw w‖ + ‖G_psf w‖) :=
            mul_le_mul hG_diff (norm_add_le _ _) (norm_nonneg _) (by positivity)
        _ ≤ (C_G * η) * (4 + 4) :=
            mul_le_mul_of_nonneg_left (add_le_add hG_raw_norm hG_psf_norm) (by positivity)
        _ = 8 * C_G * η := by ring
    have hEG_diff : ‖E_raw w * G_raw w ^ 2 - E_psf w * G_psf w ^ 2‖ ≤
        (16 * C_phase + 8 * C_G) * η := by
      rw [show E_raw w * G_raw w ^ 2 - E_psf w * G_psf w ^ 2 =
        (E_raw w - E_psf w) * G_raw w ^ 2 + E_psf w * (G_raw w ^ 2 - G_psf w ^ 2) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hE_psf_norm, one_mul]
      have hG4 : ‖G_raw w‖ ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (norm_nonneg _) hG_raw_norm 2).trans_eq (by norm_num)
      calc ‖E_raw w - E_psf w‖ * ‖G_raw w‖ ^ 2 + ‖G_raw w ^ 2 - G_psf w ^ 2‖
          ≤ (C_phase * η) * 16 + 8 * C_G * η :=
            add_le_add (mul_le_mul hE_diff hG4 (by positivity) (by positivity)) hG_sq_diff
        _ = (16 * C_phase + 8 * C_G) * η := by ring
    have hDEG_diff : ‖(D_raw ^ 2 : ℂ) * (E_raw w * G_raw w ^ 2) -
        (D_psf ^ 2 : ℂ) * (E_psf w * G_psf w ^ 2)‖ ≤ C_term * η := by
      rw [show (D_raw ^ 2 : ℂ) * (E_raw w * G_raw w ^ 2) -
          (D_psf ^ 2 : ℂ) * (E_psf w * G_psf w ^ 2) =
          ((D_raw ^ 2 - D_psf ^ 2 : ℝ) : ℂ) * (E_raw w * G_raw w ^ 2) +
          ((D_psf ^ 2 : ℝ) : ℂ) * (E_raw w * G_raw w ^ 2 - E_psf w * G_psf w ^ 2) by
        push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, hE_raw_norm, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg D_psf)]
      have hG4 : ‖G_raw w‖ ^ 2 ≤ 16 :=
        (pow_le_pow_left₀ (norm_nonneg _) hG_raw_norm 2).trans_eq (by norm_num)
      have hDp2 : D_psf ^ 2 ≤ M_D ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [D_psf]; positivity) hD_psf 2
      calc |D_raw ^ 2 - D_psf ^ 2| * ‖G_raw w‖ ^ 2 +
            D_psf ^ 2 * ‖E_raw w * G_raw w ^ 2 - E_psf w * G_psf w ^ 2‖
          ≤ (2 * M_D * C_Dq * η) * 16 + M_D ^ 2 * ((16 * C_phase + 8 * C_G) * η) :=
            add_le_add (mul_le_mul hD_sq_diff hG4 (by positivity) (by positivity))
              (mul_le_mul hDp2 hEG_diff (norm_nonneg _) (by positivity))
        _ = C_term * η := by dsimp only [C_term]; ring
    have hfull_eq : ((w ^ 2 : ℝ) : ℂ) * (D_raw ^ 2 : ℂ) * E_raw w * G_raw w ^ 2 -
        ((w ^ 2 : ℝ) : ℂ) * (D_psf ^ 2 : ℂ) * E_psf w * G_psf w ^ 2 =
        ((w ^ 2 : ℝ) : ℂ) * ((D_raw ^ 2 : ℂ) * (E_raw w * G_raw w ^ 2) -
          (D_psf ^ 2 : ℂ) * (E_psf w * G_psf w ^ 2)) := by ring
    rw [hfull_eq, norm_mul]
    exact (mul_le_mul hw2 hDEG_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · dsimp only [C_tot]; field_simp [hη0.ne']

/-- Uniform $O(1)$ paraxial approximation of `pointSpreadFunction3D` by `paraxialPSF3D` (`eq:PSF2`)
for `B0set ⊆ Icc 0 w_max`. -/
theorem lem_psf_paraxial_of_nonneg {c cStar ℓ0 w_max yMin zMin R : ℝ}
    (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hw_max : 0 ≤ w_max) (hyMin : 0 < yMin) (hzMin : 0 < zMin) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B0set : Set ℝ), B0set ⊆ Icc 0 w_max → ∀ η ∈ Ioo 0 (1 : ℝ),
      ∀ (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) (yPar zPar : ℝ),
        ‖yPerp‖ ≤ R → ‖zPerp‖ ≤ R → yMin ≤ yPar → zMin ≤ zPar →
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar) -
            paraxialPSF3D η ℓ0 B0set cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar)‖ ≤ C := by
  rcases lem_psf_paraxial_raw_aux hc hcStar hℓ0 hw_max hyMin hzMin hR with ⟨C1, hC1, h1⟩
  rcases lem_psf_paraxial_from_raw hc hcStar hℓ0 hw_max hyMin hzMin hR with ⟨C2, hC2, h2⟩
  refine ⟨C1 + C2, add_nonneg hC1 hC2,
    fun B0set hB0 η hη yPerp zPerp yPar zPar hyP hzP hyA hzA ↦ ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h1 B0set hB0 η hη yPerp zPerp yPar zPar hyP hzP hyA hzA)
      (h2 B0set hB0 η hη yPerp zPerp yPar zPar hyP hzP hyA hzA))

/-- Uniform $O(1)$ paraxial approximation of `pointSpreadFunction3D` by `paraxialPSF3D`
(`eq:PSF2`) on a bounded positive frequency band and bounded paraxial box. -/
theorem lem_psf_paraxial {c cStar ℓ0 wMin wMax yMin yMax zMin zMax R : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hzMin : 0 < zMin) (hR : 0 ≤ R) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) (yPar zPar : ℝ),
        ‖yPerp‖ ≤ R → ‖zPerp‖ ≤ R → yPar ∈ Icc yMin yMax → zPar ∈ Icc zMin zMax →
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar) -
            paraxialPSF3D η ℓ0 B0set cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar)‖ ≤ C := by
  have hwMax : 0 ≤ wMax := hwMin.le.trans hw
  have hB0' : B0set ⊆ Icc 0 wMax := hB0.trans (Icc_subset_Icc hwMin.le le_rfl)
  rcases lem_psf_paraxial_of_nonneg hc hcStar hℓ0 hwMax hyMin hzMin hR with ⟨C, hC, hbound⟩
  exact ⟨C, 1, hC, one_pos, fun η hη yPerp zPerp yPar zPar hyP hzP hyA hzA ↦
    hbound B0set hB0' η hη yPerp zPerp yPar zPar hyP hzP hyA.1 hzA.1⟩

private lemma conj_fresnelAperture {d : ℕ} (ξ1 : EuclideanSpace ℝ (Fin d)) (ξ2 : ℝ) :
    starRingEnd ℂ (fresnelAperture ξ1 ξ2) = fresnelAperture (-ξ1) (-ξ2) := by
  rw [fresnelAperture_apply, fresnelAperture_apply, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_neg_right]
  push_cast; ring

private lemma conj_paraxialPSF3D (η ℓ0 : ℝ) (B0set : Set ℝ) (cStar c : ℝ)
    (z y : EuclideanSpace ℝ (Fin 3)) :
    starRingEnd ℂ (paraxialPSF3D η ℓ0 B0set c cStar y z) =
      paraxialPSF3DBis η ℓ0 B0set cStar c z y := by
  rw [paraxialPSF3D_apply, paraxialPSF3DBis_apply, map_mul, Complex.conj_ofReal, ← integral_conj,
    paraxialMapInv_apply]
  congr 1
  refine MeasureTheory.integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
    conj_fresnelAperture]
  have he1 : -cI * ((2 * w / (η * c) * (‖pMap c cStar y‖ - ‖z‖) : ℝ) : ℂ) =
      cI * ((2 * w / (η * c) * (‖z‖ - ‖pMap c cStar y‖) : ℝ) : ℂ) := by
    push_cast; ring
  have he2 : -cI * ((w / c * ((cStar / c) ^ 2 - 1) *
      (‖rTr η (pMap c cStar y)‖ ^ 2 / ‖pMap c cStar y‖) : ℝ) : ℂ) =
      cI * ((w / c * (1 - (cStar / c) ^ 2) *
        (‖rTr η (pMap c cStar y)‖ ^ 2 / ‖pMap c cStar y‖) : ℝ) : ℂ) := by
    push_cast; ring
  have hx1 : -((w * ℓ0 / c) •
      (‖pMap c cStar y‖⁻¹ • rTr η (pMap c cStar y) - ‖z‖⁻¹ • rTr η z)) =
      (w * ℓ0 / c) • (‖z‖⁻¹ • rTr η z - ‖pMap c cStar y‖⁻¹ • rTr η (pMap c cStar y)) := by
    rw [← smul_neg, neg_sub]
  have hx2 : -(w * ℓ0 ^ 2 / c * ((c / cStar) ^ 2 / ‖pMap c cStar y‖ - 1 / ‖z‖)) =
      w * ℓ0 ^ 2 / c * (1 / ‖z‖ - (c / cStar) ^ 2 / ‖pMap c cStar y‖) := by
    ring
  rw [he1, he2, hx1, hx2]

/-- Uniform $O(1)$ paraxial approximation of `pointSpreadFunction3D` by `paraxialPSF3DBis`
(`eq:PSF2bis`) on a bounded positive frequency band and bounded paraxial box. -/
theorem lem_psf_paraxial_bis {c cStar ℓ0 wMin wMax yMin yMax zMin zMax R : ℝ}
    {B0set : Set ℝ} (hc : 0 < c) (hcStar : 0 < cStar) (hℓ0 : 0 < ℓ0)
    (hwMin : 0 < wMin) (hw : wMin ≤ wMax) (hB0 : B0set ⊆ Icc wMin wMax)
    (hyMin : 0 < yMin) (hzMin : 0 < zMin) (hR : 0 ≤ R) :
    ∃ C η0 : ℝ, 0 ≤ C ∧ 0 < η0 ∧ ∀ η ∈ Ioo 0 η0,
      ∀ (yPerp zPerp : EuclideanSpace ℝ (Fin 2)) (yPar zPar : ℝ),
        ‖yPerp‖ ≤ R → ‖zPerp‖ ≤ R → yPar ∈ Icc yMin yMax → zPar ∈ Icc zMin zMax →
          ‖pointSpreadFunction3D (Real.sqrt η * ℓ0) ((fun w ↦ w / η) '' B0set) cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar) -
            paraxialPSF3DBis η ℓ0 B0set cStar c
              (paraxialPt η zPerp zPar) (paraxialPt η yPerp yPar)‖ ≤ C := by
  rcases lem_psf_paraxial hcStar hc hℓ0 hwMin hw hB0 hzMin hyMin hR with
    ⟨C, η0, hC, hη0, hbound⟩
  refine ⟨C, η0, hC, hη0, fun η hη yPerp zPerp yPar zPar hyP hzP hyA hzA ↦ ?_⟩
  rw [← conj_pointSpreadFunction3D, ← conj_paraxialPSF3D, ← map_sub, Complex.norm_conj]
  exact hbound η hη zPerp yPerp zPar yPar hzP hyP hzA hyA

end Papers.arxiv_2505_07566
