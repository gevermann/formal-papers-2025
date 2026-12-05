/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.LargeXAsymptotics
public import Papers.arxiv_2504_19428.MRCAGivenT1
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Gumbel.PDF

/-!
# Large-Population MRCA Joint Distribution, Independence, and Mitochondrial Eve Moments

Formalizes the $x \to \infty$ limiting joint distribution of the shifted MRCA time $\tilde{T}_2$
and contemporaneous population size $X_{\mathrm{MRCA}}$, its product-measure factorization into
independent Gumbel and Gamma laws, dimensionless rescalings, and the continuum-scaled
Bienaymé–Galton–Watson (BGW) mean and variance formulas for the generation count and population size
at the most recent common ancestor in Burden and Griffiths, *The Feller diffusion conditioned on a
single ancestral founder* (`arXiv:2504.19428`), proved under standard Lean axioms in
`Papers.«arxiv-2504.19428»`.

## Main declarations

* Limiting MRCA joint distribution, product-measure factorization, and independence:
  `Papers.«arxiv-2504.19428».largeXInfT1MRCAJointDensity`,
  `Papers.«arxiv-2504.19428».tendsto_mrcaInfT1JointDensity_shiftedS_abs`,
  `Papers.«arxiv-2504.19428».tendsto_mrcaInfT1JointDensity_shiftedS`,
  `Papers.«arxiv-2504.19428».largeXInfT1MRCAJointDensity_eq_gumbel_mul_gamma`,
  `Papers.«arxiv-2504.19428».largeXInfT1MRCAJointMeasure`,
  `Papers.«arxiv-2504.19428».largeXInfT1MRCAJointMeasure_eq_prod`,
  `Papers.«arxiv-2504.19428».isProbabilityMeasure_largeXInfT1MRCAJointMeasure`,
  `Papers.«arxiv-2504.19428».indepFun_largeXInfT1MRCA`,
  `Papers.«arxiv-2504.19428».map_mul_gumbel_largeX`,
  `Papers.«arxiv-2504.19428».map_two_mul_gamma_largeX`,
  `Papers.«arxiv-2504.19428».map_mul_gamma_largeX`,
  `Papers.«arxiv-2504.19428».integral_largeXInfT1MRCAJointDensity_eq_one`.
* Dimensionless MRCA moments and continuum-scaled BGW Mitochondrial Eve (`mtE`) moments:
  `Papers.«arxiv-2504.19428».integral_scaled_shiftedT2`,
  `Papers.«arxiv-2504.19428».variance_scaled_shiftedT2`,
  `Papers.«arxiv-2504.19428».integral_scaled_mrcaPopn`,
  `Papers.«arxiv-2504.19428».variance_scaled_mrcaPopn`,
  `Papers.«arxiv-2504.19428».mtEGenerations`,
  `Papers.«arxiv-2504.19428».mtEGenerations_eq_shiftedS`,
  `Papers.«arxiv-2504.19428».integral_mtEGenerations`,
  `Papers.«arxiv-2504.19428».variance_mtEGenerations`,
  `Papers.«arxiv-2504.19428».mtEPopulation`,
  `Papers.«arxiv-2504.19428».integral_mtEPopulation`,
  `Papers.«arxiv-2504.19428».variance_mtEPopulation`.

## Source correspondence

* Section 8 (`\label{sec:LargeXDistribs}`) of
  `paper_SingleFounder_v56_arxiv.tex`:
  - Theorem 11 (`\label{theorem:LargeXDistribs}`, Eq. `\label{jointT2tildeXMRCA}`) and Remark
    (`|\alpha|` extension): `largeXInfT1MRCAJointDensity`,
    `tendsto_mrcaInfT1JointDensity_shiftedS`, `tendsto_mrcaInfT1JointDensity_shiftedS_abs`.
  - Independence and marginal laws of $\alpha \tilde{T}_2 \sim \mathrm{Gumbel}(0, 1)$ and
    $2\alpha X_{\mathrm{MRCA}} \sim \mathrm{Gamma}(2, 1)$ (lines 1210–1212):
    `largeXInfT1MRCAJointDensity_eq_gumbel_mul_gamma`, `largeXInfT1MRCAJointMeasure`,
    `largeXInfT1MRCAJointMeasure_eq_prod`, `isProbabilityMeasure_largeXInfT1MRCAJointMeasure`,
    `indepFun_largeXInfT1MRCA`, `map_mul_gumbel_largeX`, `map_two_mul_gamma_largeX`,
    `integral_largeXInfT1MRCAJointDensity_eq_one`.
* Appendix D.2 (`\label{sec:MRCAfromBSandBS}`, lines 1584–1609, `mtE` calculation):
  - Dimensionless moments (lines 1590–1591): `map_mul_gamma_largeX`, `integral_scaled_shiftedT2`,
    `variance_scaled_shiftedT2`, `integral_scaled_mrcaPopn`, `variance_scaled_mrcaPopn`.
  - Continuum-scaled BGW generation count $N_{\mathrm{mtE}}$ and population $Y_{\mathrm{mtE}}$
    (lines 1594–1608, Eq. `\label{BGWscaling}`): `mtEGenerations`, `mtEGenerations_eq_shiftedS`,
    `integral_mtEGenerations`, `variance_mtEGenerations`, `mtEPopulation`,
    `integral_mtEPopulation`, `variance_mtEPopulation`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Limiting MRCA Joint Density, Product Factorization, and Independence -/

/-- Limiting joint probability density of $(\tilde{T}_2, X_{\mathrm{MRCA}})$ as $x \to \infty$,
supported on $\tilde{s} \in \mathbb{R}$ and $z > 0$:
$$f_{\tilde{T}_2, X_{\mathrm{MRCA}}}^{\mathrm{inf}\,T_1}(\tilde{s}, z) =
|\alpha| e^{-|\alpha|\tilde{s}} e^{-e^{-|\alpha|\tilde{s}}} \cdot
4|\alpha|^2 z e^{-2|\alpha| z}.$$ -/
def largeXInfT1MRCAJointDensity (α sTilde z : ℝ) : ℝ :=
  if 0 < z then
    (|α| * Real.exp (-|α| * sTilde) * Real.exp (-Real.exp (-|α| * sTilde))) *
      (4 * |α| ^ 2 * z * Real.exp (-2 * |α| * z))
  else 0

/-- Definitional unfolding of `largeXInfT1MRCAJointDensity`. -/
theorem largeXInfT1MRCAJointDensity_def (α sTilde z : ℝ) :
    largeXInfT1MRCAJointDensity α sTilde z =
      if 0 < z then
        (|α| * Real.exp (-|α| * sTilde) * Real.exp (-Real.exp (-|α| * sTilde))) *
          (4 * |α| ^ 2 * z * Real.exp (-2 * |α| * z))
      else 0 :=
  (rfl)

/-- Evaluation of `largeXInfT1MRCAJointDensity` for $z > 0$. -/
@[simp, grind =]
theorem largeXInfT1MRCAJointDensity_of_pos (α sTilde : ℝ) {z : ℝ} (hz : 0 < z) :
    largeXInfT1MRCAJointDensity α sTilde z =
      (|α| * Real.exp (-|α| * sTilde) * Real.exp (-Real.exp (-|α| * sTilde))) *
        (4 * |α| ^ 2 * z * Real.exp (-2 * |α| * z)) := by
  simp [largeXInfT1MRCAJointDensity_def, hz]

/-- Supercritical ($\alpha > 0$) evaluation of `largeXInfT1MRCAJointDensity` for $z > 0$. -/
theorem largeXInfT1MRCAJointDensity_of_alpha_pos {α : ℝ} (hα : 0 < α) (sTilde : ℝ) {z : ℝ}
    (hz : 0 < z) :
    largeXInfT1MRCAJointDensity α sTilde z =
      (α * Real.exp (-α * sTilde) * Real.exp (-Real.exp (-α * sTilde))) *
        (4 * α ^ 2 * z * Real.exp (-2 * α * z)) := by
  simp [hz, abs_of_pos hα]

/-- Nonnegativity of `largeXInfT1MRCAJointDensity`. -/
theorem largeXInfT1MRCAJointDensity_nonneg (α sTilde z : ℝ) :
    0 ≤ largeXInfT1MRCAJointDensity α sTilde z := by
  rw [largeXInfT1MRCAJointDensity_def]; split_ifs with hz
  · positivity
  · exact le_rfl

/-- For $\alpha \ne 0$, $\tilde{s} \in \mathbb{R}$, and $z > 0$, `mrcaInfT1JointDensity` evaluated
at $s = \mathrm{shiftedS}\,\alpha\,x\,\tilde{s}$ converges pointwise as $x \to \infty$ to
`largeXInfT1MRCAJointDensity α sTilde z`. -/
theorem tendsto_mrcaInfT1JointDensity_shiftedS_abs {α : ℝ} (hα : α ≠ 0) (sTilde : ℝ) {z : ℝ}
    (hz : 0 < z) :
    Tendsto (fun x ↦ mrcaInfT1JointDensity α x (shiftedS α x sTilde) z) atTop
      (𝓝 (largeXInfT1MRCAJointDensity α sTilde z)) := by
  have hs_pos : ∀ᶠ x : ℝ in atTop, 0 < shiftedS α x sTilde :=
    (tendsto_shiftedS_atTop_of_ne_zero hα sTilde).eventually (eventually_gt_atTop 0)
  have hev : (fun x ↦ mrcaInfT1JointDensity α x (shiftedS α x sTilde) z) =ᶠ[atTop] fun x ↦
      ((x * fellerMu |α| (shiftedS α x sTilde) /
          (2 * fellerBeta |α| (shiftedS α x sTilde))) *
        Real.exp (-x / fellerBeta |α| (shiftedS α x sTilde))) *
        (fellerMu |α| (shiftedS α x sTilde) ^ 2 * z *
          Real.exp (-z * fellerMu |α| (shiftedS α x sTilde))) := by
    filter_upwards [hs_pos] with x hsx
    rw [mrcaInfT1JointDensity_of_pos α x hsx hz]; ring
  refine Tendsto.congr' hev.symm ?_
  rw [largeXInfT1MRCAJointDensity_of_pos α sTilde hz]
  have h1 := (tendsto_rate_shiftedS hα sTilde).mul
    (tendsto_exp_neg_x_div_fellerBeta_shiftedS hα sTilde)
  have hμ := tendsto_fellerMu_shiftedS hα sTilde
  have h2a := (hμ.pow 2).mul_const z
  have h2b : Tendsto (fun x ↦ Real.exp (-z * fellerMu |α| (shiftedS α x sTilde))) atTop
      (𝓝 (Real.exp (-z * (2 * |α|)))) :=
    (Real.continuous_exp.tendsto _).comp (hμ.const_mul (-z))
  convert h1.mul (h2a.mul h2b) using 2
  have hexp_eq : Real.exp (-2 * |α| * z) = Real.exp (-z * (2 * |α|)) := by congr 1; ring
  rw [hexp_eq]; ring

/-- Supercritical ($\alpha > 0$) $x \to \infty$ pointwise limit of `mrcaInfT1JointDensity` under
`shiftedS`. -/
theorem tendsto_mrcaInfT1JointDensity_shiftedS {α : ℝ} (hα : 0 < α) (sTilde : ℝ) {z : ℝ}
    (hz : 0 < z) :
    Tendsto (fun x ↦ mrcaInfT1JointDensity α x (shiftedS α x sTilde) z) atTop
      (𝓝 (largeXInfT1MRCAJointDensity α sTilde z)) :=
  tendsto_mrcaInfT1JointDensity_shiftedS_abs hα.ne' sTilde hz

/-- Pointwise factorization of `largeXInfT1MRCAJointDensity` as the product of
`gumbelPDFReal 0 |α|⁻¹ sTilde` and `gammaPDFReal 2 (2 * |α|) z` for $\alpha \ne 0$ and all
$(\tilde{s}, z) \in \mathbb{R} \times \mathbb{R}$. -/
theorem largeXInfT1MRCAJointDensity_eq_gumbel_mul_gamma {α : ℝ} (hα : α ≠ 0) (sTilde z : ℝ) :
    largeXInfT1MRCAJointDensity α sTilde z =
      gumbelPDFReal 0 |α|⁻¹ sTilde * gammaPDFReal 2 (2 * |α|) z := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have hinv : 0 < |α|⁻¹ := inv_pos.mpr habs
  have hgumbel : gumbelPDFReal 0 |α|⁻¹ sTilde =
      |α| * Real.exp (-|α| * sTilde) * Real.exp (-Real.exp (-|α| * sTilde)) := by
    rw [gumbelPDFReal_of_pos hinv 0 sTilde]
    have harg : -((sTilde - 0) / |α|⁻¹) = -|α| * sTilde := by field_simp [habs.ne']; ring
    rw [harg, div_inv_eq_mul]; ring
  by_cases hz : 0 < z
  · rw [largeXInfT1MRCAJointDensity_of_pos α sTilde hz, hgumbel]
    congr 1
    have hgam := gammaPDFReal_nat_eq (k := 2) (by norm_num) (r := 2 * |α|) hz.le
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, Nat.factorial_one, Nat.cast_one,
      div_one, pow_one] at hgam
    rw [hgam]
    have hexp : Real.exp (-2 * |α| * z) = Real.exp (-(2 * |α| * z)) := by congr 1; ring
    rw [hexp]; ring
  · have hz_le : z ≤ 0 := not_lt.mp hz
    rw [largeXInfT1MRCAJointDensity_def, ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
    rcases eq_or_lt_of_le hz_le with rfl | hz_neg
    · have hgam0 := gammaPDFReal_nat_eq (k := 2) (by norm_num) (r := 2 * |α|) (le_refl (0 : ℝ))
      simp only [Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one, mul_zero, zero_mul] at hgam0
      rw [hgam0, mul_zero]
    · have hgam_neg : gammaPDFReal 2 (2 * |α|) z = 0 := by
        rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr hz_neg) h).elim]
      rw [hgam_neg, mul_zero]

/-- Limiting joint probability measure on $\mathbb{R} \times \mathbb{R}$ induced by
`largeXInfT1MRCAJointDensity α`. -/
def largeXInfT1MRCAJointMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (largeXInfT1MRCAJointDensity α p.1 p.2)

/-- Definitional unfolding of `largeXInfT1MRCAJointMeasure`. -/
theorem largeXInfT1MRCAJointMeasure_def (α : ℝ) :
    largeXInfT1MRCAJointMeasure α =
      volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (largeXInfT1MRCAJointDensity α p.1 p.2) :=
  (rfl)

/-- Measure-level independence factorization: for $\alpha \ne 0$, the joint limiting measure
`largeXInfT1MRCAJointMeasure α` on $\mathbb{R} \times \mathbb{R}$ equals the product measure
`(gumbelMeasure 0 |α|⁻¹).prod (gammaMeasure 2 (2 * |α|))`. -/
theorem largeXInfT1MRCAJointMeasure_eq_prod {α : ℝ} (hα : α ≠ 0) :
    largeXInfT1MRCAJointMeasure α =
      (gumbelMeasure 0 |α|⁻¹).prod (gammaMeasure 2 (2 * |α|)) := by
  rw [gumbelMeasure_eq_withDensity 0 |α|⁻¹, gammaMeasure,
    prod_withDensity (measurable_gumbelPDF 0 |α|⁻¹)
      (TauCeti.Probability.measurable_gammaPDF 2 (2 * |α|)),
    ← Measure.volume_eq_prod, largeXInfT1MRCAJointMeasure_def]
  congr 1
  ext ⟨sTilde, z⟩
  rw [largeXInfT1MRCAJointDensity_eq_gumbel_mul_gamma hα sTilde z,
    ENNReal.ofReal_mul (gumbelPDFReal_nonneg 0 |α|⁻¹ sTilde), gumbelPDF_eq_ofReal, gammaPDF]

/-- `largeXInfT1MRCAJointMeasure α` is a probability measure for $\alpha \ne 0$. -/
theorem isProbabilityMeasure_largeXInfT1MRCAJointMeasure {α : ℝ} (hα : α ≠ 0) :
    IsProbabilityMeasure (largeXInfT1MRCAJointMeasure α) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα]
  let _ := isProbabilityMeasure_gumbelMeasure (inv_pos.mpr habs) 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) (mul_pos two_pos habs)
  infer_instance

/-- Coordinate independence of $\tilde{T}_2$ and $X_{\mathrm{MRCA}}$ under
`largeXInfT1MRCAJointMeasure α` for $\alpha \ne 0$. -/
theorem indepFun_largeXInfT1MRCA {α : ℝ} (hα : α ≠ 0) :
    IndepFun Prod.fst Prod.snd (largeXInfT1MRCAJointMeasure α) := by
  have habs : 0 < |α| := abs_pos.mpr hα
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα]
  let _ := isProbabilityMeasure_gumbelMeasure (inv_pos.mpr habs) 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) (mul_pos two_pos habs)
  exact indepFun_prod₀ aemeasurable_id aemeasurable_id

/-- Rescaling $\tilde{T}_2 \mapsto |\alpha| \tilde{T}_2$ pushes `gumbelMeasure 0 |α|⁻¹` to the
standard Gumbel distribution `gumbelMeasure 0 1` for $\alpha \ne 0$. -/
theorem map_mul_gumbel_largeX {α : ℝ} (hα : α ≠ 0) :
    (gumbelMeasure 0 |α|⁻¹).map (fun sTilde ↦ |α| * sTilde) = gumbelMeasure 0 1 := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have h := map_affine_gumbelMeasure habs 0 0 |α|⁻¹
  simpa [mul_inv_cancel₀ habs.ne'] using h

/-- Rescaling $X_{\mathrm{MRCA}} \mapsto 2|\alpha| X_{\mathrm{MRCA}}$ pushes
`gammaMeasure 2 (2 * |α|)` to `gammaMeasure 2 1` (shape $2$, rate $1$) for $\alpha \ne 0$. -/
theorem map_two_mul_gamma_largeX {α : ℝ} (hα : α ≠ 0) :
    (gammaMeasure 2 (2 * |α|)).map ((2 * |α|) * ·) = gammaMeasure 2 1 := by
  have h2α : 0 < 2 * |α| := mul_pos two_pos (abs_pos.mpr hα)
  rw [gammaMeasure_map_const_mul h2α, div_self h2α.ne']

/-- Rescaling $X_{\mathrm{MRCA}} \mapsto |\alpha| X_{\mathrm{MRCA}}$ pushes
`gammaMeasure 2 (2 * |α|)` to `gammaMeasure 2 2` (shape $2$, rate $2$) for $\alpha \ne 0$. -/
theorem map_mul_gamma_largeX {α : ℝ} (hα : α ≠ 0) :
    (gammaMeasure 2 (2 * |α|)).map (|α| * ·) = gammaMeasure 2 2 := by
  have habs : 0 < |α| := abs_pos.mpr hα
  rw [gammaMeasure_map_const_mul habs, mul_div_cancel_right₀ 2 habs.ne']

/-- Joint normalization of `largeXInfT1MRCAJointDensity` over $\mathbb{R} \times (0, \infty)$ for
$\alpha \ne 0$. -/
theorem integral_largeXInfT1MRCAJointDensity_eq_one {α : ℝ} (hα : α ≠ 0) :
    ∫ sTilde : ℝ, ∫ z in Set.Ioi (0 : ℝ), largeXInfT1MRCAJointDensity α sTilde z = 1 := by
  have habs : 0 < |α| := abs_pos.mpr hα
  have hinv : 0 < |α|⁻¹ := inv_pos.mpr habs
  have h2α : 0 < 2 * |α| := mul_pos two_pos habs
  have hgam_int : ∫ z in Set.Ioi (0 : ℝ), gammaPDFReal 2 (2 * |α|) z = 1 := by
    have h1 : ∫ z : ℝ, gammaPDFReal 2 (2 * |α|) z = 1 := by
      let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) h2α
      have h := TauCeti.Probability.integral_gammaMeasure_eq (by norm_num : (0 : ℝ) < 2) h2α
        (fun _ ↦ (1 : ℝ))
      simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
      exact h.symm
    have hcompl : ∀ z ∉ Set.Ici (0 : ℝ), gammaPDFReal 2 (2 * |α|) z = 0 := fun z hz ↦ by
      rw [gammaPDFReal, ite_eq_right_iff.mpr fun (h : 0 ≤ z) ↦ (hz h).elim]
    rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, h1]
  have hinner : ∀ sTilde : ℝ,
      ∫ z in Set.Ioi (0 : ℝ), largeXInfT1MRCAJointDensity α sTilde z =
        gumbelPDFReal 0 |α|⁻¹ sTilde := fun sTilde ↦ by
    simp_rw [largeXInfT1MRCAJointDensity_eq_gumbel_mul_gamma hα sTilde]
    rw [integral_const_mul, hgam_int, mul_one]
  simp_rw [hinner]
  let _ := isProbabilityMeasure_gumbelMeasure hinv 0
  have hlint : ∫⁻ sTilde : ℝ, ENNReal.ofReal (gumbelPDFReal 0 |α|⁻¹ sTilde) = 1 := by
    have hu : gumbelMeasure 0 |α|⁻¹ Set.univ = 1 := measure_univ
    rw [gumbelMeasure_eq_withDensity 0 |α|⁻¹, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
    simpa only [gumbelPDF_eq_ofReal] using hu
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gumbelPDFReal_nonneg 0 |α|⁻¹))
    (measurable_gumbelPDFReal 0 |α|⁻¹).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-! ### Dimensionless MRCA Moments and Continuum-Scaled BGW Moments -/

/-- Mean of the dimensionless shifted MRCA time for $\alpha > 0$:
$\mathbb{E}[\alpha \tilde{T}_2] = \gamma$, where $\gamma$ is the Euler–Mascheroni constant. -/
theorem integral_scaled_shiftedT2 {α : ℝ} (hα : 0 < α) :
    ∫ p : ℝ × ℝ, α * p.1 ∂largeXInfT1MRCAJointMeasure α = Real.eulerMascheroniConstant := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  let _ := isProbabilityMeasure_gumbelMeasure hinv 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) (mul_pos two_pos hα)
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα.ne', abs_of_pos hα, integral_const_mul]
  have hp : ∫ p : ℝ × ℝ, p.1 ∂(gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α)) =
      ∫ u : ℝ, u ∂gumbelMeasure 0 α⁻¹ := by
    have hm := (measurePreserving_fst (μ := gumbelMeasure 0 α⁻¹)
      (ν := gammaMeasure 2 (2 * α))).map_eq
    have hmap := integral_map (μ := (gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α)))
      measurable_fst.aemeasurable (f := id) aestronglyMeasurable_id
    rw [hm] at hmap
    exact hmap.symm
  rw [hp, integral_id_gumbelMeasure hinv 0, zero_add, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

/-- Variance of the dimensionless shifted MRCA time for $\alpha > 0$:
$\mathrm{Var}(\alpha \tilde{T}_2) = \pi^2 / 6$. -/
theorem variance_scaled_shiftedT2 {α : ℝ} (hα : 0 < α) :
    variance (fun p : ℝ × ℝ ↦ α * p.1) (largeXInfT1MRCAJointMeasure α) = π ^ 2 / 6 := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  let _ := isProbabilityMeasure_gumbelMeasure hinv 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) (mul_pos two_pos hα)
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα.ne', abs_of_pos hα, variance_const_mul]
  have hp : variance (fun p : ℝ × ℝ ↦ p.1)
      ((gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α))) =
      variance id (gumbelMeasure 0 α⁻¹) := by
    simpa using (measurePreserving_fst (μ := gumbelMeasure 0 α⁻¹)
      (ν := gammaMeasure 2 (2 * α))).variance_fun_comp (f := id) aemeasurable_id
  rw [hp, variance_id_gumbelMeasure hinv 0]
  field_simp [hα.ne']

/-- Mean of the dimensionless MRCA population size for $\alpha > 0$:
$\mathbb{E}[\alpha X_{\mathrm{MRCA}}] = 1$. -/
theorem integral_scaled_mrcaPopn {α : ℝ} (hα : 0 < α) :
    ∫ p : ℝ × ℝ, α * p.2 ∂largeXInfT1MRCAJointMeasure α = 1 := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  let _ := isProbabilityMeasure_gumbelMeasure hinv 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) h2α
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα.ne', abs_of_pos hα, integral_const_mul]
  have hp : ∫ p : ℝ × ℝ, p.2 ∂(gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α)) =
      ∫ z : ℝ, z ∂gammaMeasure 2 (2 * α) := by
    have hm := (measurePreserving_snd (μ := gumbelMeasure 0 α⁻¹)
      (ν := gammaMeasure 2 (2 * α))).map_eq
    have hmap := integral_map (μ := (gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α)))
      measurable_snd.aemeasurable (f := id) aestronglyMeasurable_id
    rw [hm] at hmap
    exact hmap.symm
  rw [hp, integral_id_gammaMeasure (by norm_num : (0 : ℝ) < 2) h2α]
  field_simp [hα.ne']

/-- Variance of the dimensionless MRCA population size for $\alpha > 0$:
$\mathrm{Var}(\alpha X_{\mathrm{MRCA}}) = 1 / 2$. -/
theorem variance_scaled_mrcaPopn {α : ℝ} (hα : 0 < α) :
    variance (fun p : ℝ × ℝ ↦ α * p.2) (largeXInfT1MRCAJointMeasure α) = 1 / 2 := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  have h2α : 0 < 2 * α := mul_pos two_pos hα
  let _ := isProbabilityMeasure_gumbelMeasure hinv 0
  let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) h2α
  rw [largeXInfT1MRCAJointMeasure_eq_prod hα.ne', abs_of_pos hα, variance_const_mul]
  have hp : variance (fun p : ℝ × ℝ ↦ p.2)
      ((gumbelMeasure 0 α⁻¹).prod (gammaMeasure 2 (2 * α))) =
      variance id (gammaMeasure 2 (2 * α)) := by
    simpa using (measurePreserving_snd (μ := gumbelMeasure 0 α⁻¹)
      (ν := gammaMeasure 2 (2 * α))).variance_fun_comp (f := id) aemeasurable_id
  rw [hp, variance_id_gammaMeasure (by norm_num : (0 : ℝ) < 2) h2α]
  field_simp [hα.ne']

/-- Continuum-scaled BGW generation count
$N_{\mathrm{mtE}} = (\alpha \tilde{T}_2 + \log(2\alpha x)) / \log\lambda$ since the most recent
common ancestor, guarded on positive terminal population $x > 0$ and positive per-generation
logarithmic growth rate $\log\lambda > 0$. -/
def mtEGenerations (α x logLambda sTilde : ℝ) : ℝ :=
  if 0 < x ∧ 0 < logLambda then (α * sTilde + Real.log (2 * α * x)) / logLambda else 0

/-- Definitional unfolding of `mtEGenerations`. -/
theorem mtEGenerations_def (α x logLambda sTilde : ℝ) :
    mtEGenerations α x logLambda sTilde =
      if 0 < x ∧ 0 < logLambda then (α * sTilde + Real.log (2 * α * x)) / logLambda else 0 :=
  (rfl)

/-- Evaluation of `mtEGenerations` for $x > 0$ and $\log\lambda > 0$. -/
@[simp, grind =]
theorem mtEGenerations_of_pos (α : ℝ) {x logLambda : ℝ} (hx : 0 < x) (hlam : 0 < logLambda)
    (sTilde : ℝ) :
    mtEGenerations α x logLambda sTilde =
      (α * sTilde + Real.log (2 * α * x)) / logLambda := by
  simp [mtEGenerations_def, hx, hlam]

/-- Continuum-scaled BGW contemporaneous population size
$Y_{\mathrm{mtE}} = (\sigma^2 / \log\lambda) \alpha X_{\mathrm{MRCA}}$ at the most recent common
ancestor, guarded on positive offspring variance $\sigma^2 > 0$ and positive per-generation
logarithmic growth rate $\log\lambda > 0$. -/
def mtEPopulation (α sigmaSq logLambda z : ℝ) : ℝ :=
  if 0 < sigmaSq ∧ 0 < logLambda then (sigmaSq / logLambda) * (α * z) else 0

/-- Definitional unfolding of `mtEPopulation`. -/
theorem mtEPopulation_def (α sigmaSq logLambda z : ℝ) :
    mtEPopulation α sigmaSq logLambda z =
      if 0 < sigmaSq ∧ 0 < logLambda then (sigmaSq / logLambda) * (α * z) else 0 :=
  (rfl)

/-- Evaluation of `mtEPopulation` for $\sigma^2 > 0$ and $\log\lambda > 0$. -/
@[simp, grind =]
theorem mtEPopulation_of_pos (α : ℝ) {sigmaSq logLambda : ℝ} (hσ : 0 < sigmaSq)
    (hlam : 0 < logLambda) (z : ℝ) :
    mtEPopulation α sigmaSq logLambda z = (sigmaSq / logLambda) * (α * z) := by
  simp [mtEPopulation_def, hσ, hlam]

/-- Exact continuum BGW scaling relation $N_{\mathrm{mtE}}(\tilde{s}) = \alpha s / \log\lambda$ for
$s = \mathrm{shiftedS}\,\alpha\,x\,\tilde{s}$ when $\alpha > 0$, $x > 0$, and $\log\lambda > 0$. -/
theorem mtEGenerations_eq_shiftedS {α x logLambda : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hlam : 0 < logLambda) (sTilde : ℝ) :
    mtEGenerations α x logLambda sTilde = α * shiftedS α x sTilde / logLambda := by
  rw [mtEGenerations_of_pos α hx hlam sTilde, shiftedS_of_pos hα]
  congr 1
  field_simp [hα.ne']

/-- Mean number of generations since the most recent common ancestor under
`largeXInfT1MRCAJointMeasure α` for $\alpha > 0$, $x > 0$, and $\log\lambda > 0$:
$$\mathbb{E}[N_{\mathrm{mtE}}] = \frac{\gamma + \log(2\alpha x)}{\log\lambda}.$$ -/
theorem integral_mtEGenerations {α x logLambda : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hlam : 0 < logLambda) :
    ∫ p : ℝ × ℝ, mtEGenerations α x logLambda p.1 ∂largeXInfT1MRCAJointMeasure α =
      (Real.eulerMascheroniConstant + Real.log (2 * α * x)) / logLambda := by
  let _ := isProbabilityMeasure_largeXInfT1MRCAJointMeasure hα.ne'
  have hint_fst : Integrable (fun p : ℝ × ℝ ↦ α * p.1) (largeXInfT1MRCAJointMeasure α) := by
    have hinv : 0 < α⁻¹ := inv_pos.mpr hα
    let _ := isProbabilityMeasure_gumbelMeasure hinv 0
    let _ := isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 2) (mul_pos two_pos hα)
    rw [largeXInfT1MRCAJointMeasure_eq_prod hα.ne', abs_of_pos hα]
    exact (((memLp_id_gumbelMeasure 0 α⁻¹ 1).comp_fst
      (gammaMeasure 2 (2 * α))).integrable le_rfl).const_mul α
  have hfun : (fun p : ℝ × ℝ ↦ mtEGenerations α x logLambda p.1) =
      fun p : ℝ × ℝ ↦ logLambda⁻¹ * (α * p.1 + Real.log (2 * α * x)) := by
    ext p; rw [mtEGenerations_of_pos α hx hlam p.1, div_eq_inv_mul]
  rw [hfun, integral_const_mul, integral_add hint_fst (integrable_const _),
    integral_scaled_shiftedT2 hα, integral_const, probReal_univ, one_smul, ← div_eq_inv_mul]

/-- Variance of the number of generations since the most recent common ancestor under
`largeXInfT1MRCAJointMeasure α` for $\alpha > 0$, $x > 0$, and $\log\lambda > 0$:
$$\mathrm{Var}(N_{\mathrm{mtE}}) = \frac{\pi^2}{6 (\log\lambda)^2}.$$ -/
theorem variance_mtEGenerations {α x logLambda : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hlam : 0 < logLambda) :
    variance (fun p : ℝ × ℝ ↦ mtEGenerations α x logLambda p.1)
      (largeXInfT1MRCAJointMeasure α) = π ^ 2 / (6 * logLambda ^ 2) := by
  let _ := isProbabilityMeasure_largeXInfT1MRCAJointMeasure hα.ne'
  have hfun : (fun p : ℝ × ℝ ↦ mtEGenerations α x logLambda p.1) =
      fun p : ℝ × ℝ ↦ logLambda⁻¹ * (α * p.1 + Real.log (2 * α * x)) := by
    ext p; rw [mtEGenerations_of_pos α hx hlam p.1, div_eq_inv_mul]
  have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ α * p.1)
      (largeXInfT1MRCAJointMeasure α) :=
    (measurable_const.mul measurable_fst).aestronglyMeasurable
  rw [hfun, variance_const_mul, variance_add_const haesm, variance_scaled_shiftedT2 hα]
  ring

/-- Mean contemporaneous population size at the most recent common ancestor under
`largeXInfT1MRCAJointMeasure α` for $\alpha > 0$, $\sigma^2 > 0$, and $\log\lambda > 0$:
$$\mathbb{E}[Y_{\mathrm{mtE}}] = \frac{\sigma^2}{\log\lambda}.$$ -/
theorem integral_mtEPopulation {α sigmaSq logLambda : ℝ} (hα : 0 < α) (hσ : 0 < sigmaSq)
    (hlam : 0 < logLambda) :
    ∫ p : ℝ × ℝ, mtEPopulation α sigmaSq logLambda p.2 ∂largeXInfT1MRCAJointMeasure α =
      sigmaSq / logLambda := by
  have hfun : (fun p : ℝ × ℝ ↦ mtEPopulation α sigmaSq logLambda p.2) =
      fun p : ℝ × ℝ ↦ (sigmaSq / logLambda) * (α * p.2) := by
    ext p; exact mtEPopulation_of_pos α hσ hlam p.2
  rw [hfun, integral_const_mul, integral_scaled_mrcaPopn hα, mul_one]

/-- Variance of the contemporaneous population size at the most recent common ancestor under
`largeXInfT1MRCAJointMeasure α` for $\alpha > 0$, $\sigma^2 > 0$, and $\log\lambda > 0$:
$$\mathrm{Var}(Y_{\mathrm{mtE}}) = \frac{1}{2}\left(\frac{\sigma^2}{\log\lambda}\right)^2.$$ -/
theorem variance_mtEPopulation {α sigmaSq logLambda : ℝ} (hα : 0 < α) (hσ : 0 < sigmaSq)
    (hlam : 0 < logLambda) :
    variance (fun p : ℝ × ℝ ↦ mtEPopulation α sigmaSq logLambda p.2)
      (largeXInfT1MRCAJointMeasure α) = (1 / 2) * (sigmaSq / logLambda) ^ 2 := by
  have hfun : (fun p : ℝ × ℝ ↦ mtEPopulation α sigmaSq logLambda p.2) =
      fun p : ℝ × ℝ ↦ (sigmaSq / logLambda) * (α * p.2) := by
    ext p; exact mtEPopulation_of_pos α hσ hlam p.2
  rw [hfun, variance_const_mul, variance_scaled_mrcaPopn hα]
  ring

end Papers.arxiv_2504_19428

end
