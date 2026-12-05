module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.GaussianModel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Polar Gaussian Integrals and Radial Density Bounds

This module develops the scaling maps (`scaleToStd`, `scaleFromStd`, `dirOfStd`), the
unnormalized and normalized radial Gaussian kernels (`radialKernel`, `radialNormConst`,
`radialDensityAt`), the pointwise scale-invariant density bound `radialKernel_mul_div_le`, the
mean projection helpers (`shiftVec`, `meanProjection`), and the spherical-polar Gaussian change of
variables `integral_stdVec_eq_polar`.

## Main declarations

* `Papers.arxiv_2504_05819.scaleToStd`, `scaleFromStd`, `dirOfStd`: covariance standardization and
  directional maps on $\mathbb{R}^J$.
* `Papers.arxiv_2504_05819.radialKernel`, `radialNormConst`, `radialDensityAt`: radial density
  kernel and conditional radial density $p_{J,\delta}(t; w)$.
* `Papers.arxiv_2504_05819.radialKernel_mul_div_le`: pointwise upper bound on
  $t \cdot p_{J,\delta}(t; w)$.
* `Papers.arxiv_2504_05819.integral_stdVec_eq_polar`: spherical-polar integration formula for
  standardized finite-dimensional Gaussian projections.

## Source correspondence

* Section 5 (`main.tex`, lines 403–439): Proof of Proposition 3.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal lp

namespace Papers.arxiv_2504_05819

section PolarGaussianIntegral

/-- Standardizing map $\Lambda^{-1/2} u$ on $\mathbb{R}^J$. -/
def scaleToStd {J : ℕ} (lam : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ (Real.sqrt (lam l.val))⁻¹ * u l

/-- Definitional unfolding of `scaleToStd`. -/
theorem scaleToStd_def {J : ℕ} (lam : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin J)) :
    scaleToStd lam u =
      (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ (Real.sqrt (lam l.val))⁻¹ * u l := by rfl

/-- Unstandardizing map $\Lambda^{1/2} y$ on $\mathbb{R}^J$. -/
def scaleFromStd {J : ℕ} (lam : ℕ → ℝ) (y : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ Real.sqrt (lam l.val) * y l

/-- Definitional unfolding of `scaleFromStd`. -/
theorem scaleFromStd_def {J : ℕ} (lam : ℕ → ℝ) (y : EuclideanSpace ℝ (Fin J)) :
    scaleFromStd lam y =
      (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ Real.sqrt (lam l.val) * y l := by rfl

/-- Directional projection $\Lambda^{1/2} (y / \|y\|)$ on $\mathbb{R}^J$. -/
def dirOfStd {J : ℕ} (lam : ℕ → ℝ) (y : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  scaleFromStd lam (‖y‖⁻¹ • y)

/-- Definitional unfolding of `dirOfStd`. -/
theorem dirOfStd_def {J : ℕ} (lam : ℕ → ℝ) (y : EuclideanSpace ℝ (Fin J)) :
    dirOfStd lam y = scaleFromStd lam (‖y‖⁻¹ • y) := by rfl

theorem norm_scaleToStd {J : ℕ} (lam : ℕ → ℝ) (u : EuclideanSpace ℝ (Fin J)) :
    ‖scaleToStd lam u‖ = gaussianWeightedNorm lam u := by
  rw [EuclideanSpace.norm_eq, gaussianWeightedNorm_apply, weightedCoordNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem scaleFromStd_scaleToStd {J : ℕ} {lam : ℕ → ℝ} (hpos : ∀ j, 0 < lam j)
    (u : EuclideanSpace ℝ (Fin J)) :
    scaleFromStd lam (scaleToStd lam u) = u := by
  ext l
  have hne : Real.sqrt (lam l.val) ≠ 0 := (Real.sqrt_pos.mpr (hpos l.val)).ne'
  change Real.sqrt (lam l.val) * ((Real.sqrt (lam l.val))⁻¹ * u l) = u l
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem normedCoordProj_eq_dirOfStd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {J : ℕ} {lam : ℕ → ℝ} (hpos : ∀ j, 0 < lam j)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (w : H) :
    normedCoordProj (gaussianWeightedNorm lam) x φ w =
      dirOfStd lam (scaleToStd lam (coordProj x φ J w)) := by
  ext l
  have hnorm : gaussianWeightedNorm lam (coordProj x φ J w) =
      ‖scaleToStd lam (coordProj x φ J w)‖ := (norm_scaleToStd lam _).symm
  rw [normedCoordProj_def, dirOfStd]
  change (gaussianWeightedNorm lam (coordProj x φ J w))⁻¹ * coordProj x φ J w l =
    Real.sqrt (lam l.val) *
      (‖scaleToStd lam (coordProj x φ J w)‖⁻¹ * ((Real.sqrt (lam l.val))⁻¹ * coordProj x φ J w l))
  rw [hnorm]
  have hne : Real.sqrt (lam l.val) ≠ 0 := (Real.sqrt_pos.mpr (hpos l.val)).ne'
  field_simp [hne]

theorem dirOfStd_smul_pos {J : ℕ} (lam : ℕ → ℝ) {e : EuclideanSpace ℝ (Fin J)}
    (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    dirOfStd lam (r • e) = scaleFromStd lam e := by
  have hnorm : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
  rw [dirOfStd, hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Unnormalized radial density kernel $F(\delta^2 - \alpha t^2) t^{J-1} e^{-(t - \mu)^2 / 2}$
on $(0, \infty)$. -/
def radialKernel (F : ℝ → ℝ) (J : ℕ) (δ α μ t : ℝ) : ℝ :=
  if 0 < t then F (δ ^ 2 - α * t ^ 2) * t ^ (J - 1) * Real.exp (-(t - μ) ^ 2 / 2) else 0

/-- Definitional unfolding of `radialKernel`. -/
theorem radialKernel_def (F : ℝ → ℝ) (J : ℕ) (δ α μ t : ℝ) :
    radialKernel F J δ α μ t =
      if 0 < t then F (δ ^ 2 - α * t ^ 2) * t ^ (J - 1) * Real.exp (-(t - μ) ^ 2 / 2) else 0 := by
  rfl

/-- Normalizing integral $\int_0^\infty \mathrm{radialKernel}(F, J, \delta, \alpha, \mu, s)\,ds$. -/
def radialNormConst (F : ℝ → ℝ) (J : ℕ) (δ α μ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), radialKernel F J δ α μ s

/-- Definitional unfolding of `radialNormConst`. -/
theorem radialNormConst_def (F : ℝ → ℝ) (J : ℕ) (δ α μ : ℝ) :
    radialNormConst F J δ α μ = ∫ s in Ioi (0 : ℝ), radialKernel F J δ α μ s := by rfl

/-- Conditional radial Lebesgue density $p_{J,\delta}(t; w)$ given direction $w$, with unit-mass
exponential fallback on the null event where the normalizing constant vanishes. -/
def radialDensityAt (F : ℝ → ℝ) (J : ℕ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin J))
    (μ_w t : ℝ) : ℝ :=
  if 0 < radialNormConst F J δ (‖w‖ ^ 2) μ_w then
    radialKernel F J δ (‖w‖ ^ 2) μ_w t / radialNormConst F J δ (‖w‖ ^ 2) μ_w
  else if 0 < t then Real.exp (-t) else 0

/-- Definitional unfolding of `radialDensityAt`. -/
theorem radialDensityAt_def (F : ℝ → ℝ) (J : ℕ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin J))
    (μ_w t : ℝ) :
    radialDensityAt F J δ w μ_w t =
      if 0 < radialNormConst F J δ (‖w‖ ^ 2) μ_w then
        radialKernel F J δ (‖w‖ ^ 2) μ_w t / radialNormConst F J δ (‖w‖ ^ 2) μ_w
      else if 0 < t then Real.exp (-t) else 0 := by rfl

theorem radialKernel_nonneg {F : ℝ → ℝ} (hF : ∀ u, 0 ≤ F u) (J : ℕ) (δ α μ t : ℝ) :
    0 ≤ radialKernel F J δ α μ t := by
  dsimp only [radialKernel]
  split_ifs with ht
  · exact mul_nonneg (mul_nonneg (hF _) (pow_nonneg ht.le _)) (Real.exp_pos _).le
  · exact le_rfl

private theorem integrableOn_pow_mul_exp_gauss (m : ℕ) (μ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-(s - μ) ^ 2 / 2)) (Ioi 0) volume := by
  have hbase : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * s ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  let C : ℝ := (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (μ ^ 2 / 2)
  refine (hbase.const_mul C).integrableOn.mono'
    ((continuous_pow m |>.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const 2))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le)]
  have hpow_le : s ^ m ≤ (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (s ^ 2 / 8) := by
    have h1 : s ^ 2 / (8 * (m + 1 : ℝ)) ≤ Real.exp (s ^ 2 / (8 * (m + 1 : ℝ))) := by
      linarith [Real.add_one_le_exp (s ^ 2 / (8 * (m + 1 : ℝ)))]
    have h2 : (s ^ 2 / (8 * (m + 1 : ℝ))) ^ (m + 1) ≤ Real.exp (s ^ 2 / 8) := by
      calc
        (s ^ 2 / (8 * (m + 1 : ℝ))) ^ (m + 1)
          ≤ (Real.exp (s ^ 2 / (8 * (m + 1 : ℝ)))) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (s ^ 2 / (8 * (m + 1 : ℝ)))) :=
            (Real.exp_nat_mul _ _).symm
        _ = Real.exp (s ^ 2 / 8) := by congr 1; push_cast; field_simp
    have hsm : s ^ m ≤ 1 + (s ^ 2) ^ (m + 1) := by
      rcases le_or_gt s 1 with hs1 | hs1
      · linarith [pow_le_one₀ hs.le hs1 (n := m), pow_nonneg (sq_nonneg s) (m + 1)]
      · calc
          s ^ m ≤ s ^ (2 * (m + 1)) := pow_le_pow_right₀ hs1.le (by omega)
          _ = (s ^ 2) ^ (m + 1) := pow_mul s 2 (m + 1)
          _ ≤ 1 + (s ^ 2) ^ (m + 1) := le_add_of_nonneg_left zero_le_one
    have hdiv : (s ^ 2) ^ (m + 1) = (8 * (m + 1 : ℝ)) ^ (m + 1) *
        (s ^ 2 / (8 * (m + 1 : ℝ))) ^ (m + 1) := by
      rw [div_pow, mul_div_cancel₀ _ (by positivity)]
    have hexp1 : 1 ≤ Real.exp (s ^ 2 / 8) := Real.one_le_exp (by positivity)
    calc
      s ^ m ≤ 1 + (s ^ 2) ^ (m + 1) := hsm
      _ ≤ Real.exp (s ^ 2 / 8) + (8 * (m + 1 : ℝ)) ^ (m + 1) * Real.exp (s ^ 2 / 8) := by
          rw [hdiv]; gcongr
      _ = (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (s ^ 2 / 8) := by ring
  have hexp_split : Real.exp (-(s - μ) ^ 2 / 2) ≤
      Real.exp (μ ^ 2 / 2) * Real.exp (-(s ^ 2 / 4)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - 2 * μ)])
  have hcancel : Real.exp (s ^ 2 / 8) * Real.exp (-(s ^ 2 / 4)) =
      Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    s ^ m * Real.exp (-(s - μ) ^ 2 / 2)
      ≤ ((1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (s ^ 2 / 8)) *
          (Real.exp (μ ^ 2 / 2) * Real.exp (-(s ^ 2 / 4))) :=
        mul_le_mul hpow_le hexp_split (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
        dsimp only [C]
        calc
          (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (s ^ 2 / 8) *
              (Real.exp (μ ^ 2 / 2) * Real.exp (-(s ^ 2 / 4)))
            = (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (μ ^ 2 / 2) *
                (Real.exp (s ^ 2 / 8) * Real.exp (-(s ^ 2 / 4))) := by ring
          _ = (1 + (8 * (m + 1 : ℝ)) ^ (m + 1)) * Real.exp (μ ^ 2 / 2) *
                Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by rw [hcancel]

theorem integrableOn_radialKernel {F : ℝ → ℝ} (hF_meas : Measurable F)
    (hF0 : ∀ u, 0 ≤ F u) (hF1 : ∀ u, F u ≤ 1) (J : ℕ) (δ α μ : ℝ) :
    IntegrableOn (radialKernel F J δ α μ) (Ioi 0) volume := by
  have hmeas : Measurable (radialKernel F J δ α μ) := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact ((hF_meas.comp (measurable_const.sub
      (measurable_const.mul (measurable_id.pow_const 2)))).mul (measurable_id.pow_const _)).mul
      (Real.measurable_exp.comp
        (((measurable_id.sub measurable_const).pow_const 2).neg.div_const 2))
  refine (integrableOn_pow_mul_exp_gauss (J - 1) μ).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (radialKernel_nonneg hF0 J δ α μ s),
    radialKernel, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg hs.le _) (hF1 _)) (Real.exp_pos _).le

/-- Pointwise scale-invariant radial density upper bound (eqs. (3.8)–(3.10) in the proof of
Proposition 3.1): $t \cdot p_{J,\delta}(t; w) \le (1 + 2 c_2^* \max(1, \delta^2)) J$. -/
theorem radialKernel_mul_div_le {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_meas : Measurable F) (hF0 : ∀ u, 0 ≤ F u) (hF1 : ∀ u, F u ≤ 1)
    {J : ℕ} (hJ : 1 ≤ J) {δ α μ c₂Star : ℝ} (hδ : 0 < δ) (hα : 0 ≤ α) (hc₂Star : 0 < c₂Star)
    (hμ : |μ| ≤ Real.sqrt (c₂Star * J) * δ) (_hZ : 0 < radialNormConst F J δ α μ)
    {t : ℝ} (ht : 0 < t) :
    t * radialKernel F J δ α μ t / radialNormConst F J δ α μ ≤
      (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ) := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hc1_ge1 : 1 ≤ 1 + 2 * c₂Star * max 1 (δ ^ 2) := by
    have : 0 ≤ 2 * c₂Star * max 1 (δ ^ 2) := by positivity
    linarith
  rcases eq_or_lt_of_le (hF0 (δ ^ 2 - α * t ^ 2)) with hF_zero | hF_pos
  · rw [radialKernel, ite_eq_left_iff.mpr fun h ↦ absurd ht h, ← hF_zero]
    ring_nf
    positivity
  · set K₀ : ℝ := F (δ ^ 2 - α * t ^ 2)
    have hZ_ge : K₀ * ∫ s in Ioo (0 : ℝ) t, s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2) ≤
        radialNormConst F J δ α μ := by
      have hint_sub : IntegrableOn (radialKernel F J δ α μ) (Ioo 0 t) volume :=
        (integrableOn_radialKernel hF_meas hF0 hF1 J δ α μ).mono_set Ioo_subset_Ioi_self
      have hint_base : IntegrableOn (fun s : ℝ ↦ K₀ * (s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2)))
          (Ioo 0 t) volume :=
        ((integrableOn_pow_mul_exp_gauss (J - 1) μ).mono_set Ioo_subset_Ioi_self).const_mul K₀
      calc
        K₀ * ∫ s in Ioo (0 : ℝ) t, s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2)
          = ∫ s in Ioo (0 : ℝ) t, K₀ * (s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2)) :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ s in Ioo (0 : ℝ) t, radialKernel F J δ α μ s := by
            refine setIntegral_mono_on hint_base hint_sub measurableSet_Ioo fun s hs ↦ ?_
            rw [radialKernel, ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h, mul_assoc]
            refine mul_le_mul_of_nonneg_right (hF_mono ?_)
              (mul_nonneg (pow_nonneg hs.1.le _) (Real.exp_pos _).le)
            have hsq : s ^ 2 ≤ t ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_pos hs.1, abs_of_pos ht]; exact hs.2.le)
            nlinarith
        _ ≤ radialNormConst F J δ α μ :=
            setIntegral_mono_set (integrableOn_radialKernel hF_meas hF0 hF1 J δ α μ)
              (Filter.Eventually.of_forall fun s ↦ radialKernel_nonneg hF0 J δ α μ s)
              Ioo_subset_Ioi_self.eventuallySubset
    let g : ℝ → ℝ := fun u ↦ t * u ^ ((J : ℝ)⁻¹)
    let g' : ℝ → ℝ := fun u ↦ t * (J : ℝ)⁻¹ * u ^ ((J : ℝ)⁻¹ - 1)
    have hg_img : g '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
      ext s; simp only [mem_image, mem_Ioo, g]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨mul_pos ht (Real.rpow_pos_of_pos hu0 _),
          (mul_lt_mul_of_pos_left (Real.rpow_lt_one hu0.le hu1 (inv_pos.mpr hJ_pos)) ht).trans_eq
            (mul_one t)⟩
      · rintro ⟨hs0, hst⟩
        refine ⟨(s / t) ^ (J : ℝ), ⟨Real.rpow_pos_of_pos (div_pos hs0 ht) _,
          Real.rpow_lt_one (div_nonneg hs0.le ht.le) ((div_lt_one ht).mpr hst) hJ_pos⟩, ?_⟩
        rw [← Real.rpow_mul (div_nonneg hs0.le ht.le),
          mul_inv_cancel₀ hJ_pos.ne', Real.rpow_one, mul_div_cancel₀ _ ht.ne']
    have hg_inj : InjOn g (Ioo (0 : ℝ) 1) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ ^ ((J : ℝ)⁻¹) = u₂ ^ ((J : ℝ)⁻¹) := mul_left_cancel₀ ht.ne' heq
      calc
        u₁ = (u₁ ^ ((J : ℝ)⁻¹)) ^ (J : ℝ) := by
            rw [← Real.rpow_mul hu₁.1.le, inv_mul_cancel₀ hJ_pos.ne', Real.rpow_one]
        _ = (u₂ ^ ((J : ℝ)⁻¹)) ^ (J : ℝ) := by rw [h1]
        _ = u₂ := by rw [← Real.rpow_mul hu₂.1.le, inv_mul_cancel₀ hJ_pos.ne', Real.rpow_one]
    have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (g' u) (Ioo 0 1) u := by
      intro u hu
      have hd := (Real.hasDerivAt_rpow_const (p := (J : ℝ)⁻¹) (Or.inl hu.1.ne')).const_mul t
      have hd' : HasDerivAt g (g' u) u := by
        simpa only [g, g', mul_assoc] using hd
      exact hd'.hasDerivWithinAt
    have hcov :
        ∫ s in Ioo (0 : ℝ) t, s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2) =
          ((J : ℝ)⁻¹ * t ^ J) *
            ∫ u in Ioo (0 : ℝ) 1, Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2) := by
      rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hg'_pos : 0 < g' u :=
        mul_pos (mul_pos ht (inv_pos.mpr hJ_pos)) (Real.rpow_pos_of_pos hu.1 _)
      rw [smul_eq_mul, abs_of_pos hg'_pos]
      dsimp only [g, g']
      have hpow_alg : (t * u ^ ((J : ℝ)⁻¹)) ^ (J - 1) * (t * (J : ℝ)⁻¹ * u ^ ((J : ℝ)⁻¹ - 1)) =
          (J : ℝ)⁻¹ * t ^ J := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ ((J : ℝ)⁻¹)), ← Real.rpow_mul hu.1.le,
          mul_comm ((J : ℝ)⁻¹)]
        have hexp0 : ((J - 1 : ℕ) : ℝ) * (J : ℝ)⁻¹ + ((J : ℝ)⁻¹ - 1) = 0 := by
          rw [Nat.cast_sub hJ]; push_cast; field_simp; ring
        calc
          t ^ (J - 1) * u ^ (((J - 1 : ℕ) : ℝ) * (J : ℝ)⁻¹) *
              (t * (J : ℝ)⁻¹ * u ^ ((J : ℝ)⁻¹ - 1))
            = ((J : ℝ)⁻¹ * (t ^ (J - 1) * t)) *
                (u ^ (((J - 1 : ℕ) : ℝ) * (J : ℝ)⁻¹) * u ^ ((J : ℝ)⁻¹ - 1)) := by ring
          _ = ((J : ℝ)⁻¹ * t ^ J) * u ^ (((J - 1 : ℕ) : ℝ) * (J : ℝ)⁻¹ + ((J : ℝ)⁻¹ - 1)) := by
              rw [← pow_succ, Nat.sub_add_cancel hJ, ← Real.rpow_add hu.1]
          _ = (J : ℝ)⁻¹ * t ^ J := by rw [hexp0, Real.rpow_zero, mul_one]
      calc
        g' u * ((t * u ^ ((J : ℝ)⁻¹)) ^ (J - 1) *
            Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2))
          = ((t * u ^ ((J : ℝ)⁻¹)) ^ (J - 1) * g' u) *
              Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2) := by ring
        _ = (J : ℝ)⁻¹ * t ^ J * Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2) := by rw [hpow_alg]
    set I_u : ℝ :=
      ∫ u in Ioo (0 : ℝ) 1, Real.exp (((t - μ) ^ 2 - (t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2) / 2)
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ Real.exp (((t - μ) ^ 2 - (t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2) / 2))
        (Ioo 0 1) volume := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
        (C := Real.exp ((t - μ) ^ 2 / 2))).mono'
        ((Real.continuous_exp.comp (((continuous_const.sub (((continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hJ_pos.le))).sub
          continuous_const).pow 2))).div_const 2)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (t * u ^ ((J : ℝ)⁻¹) - μ)])
    have hI_u_pos : 0 < I_u := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_u]
      have hsupp : Function.support
          (fun u : ℝ ↦ Real.exp (((t - μ) ^ 2 - (t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2) / 2)) = univ := by
        ext u; simp [(Real.exp_pos _).ne']
      rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    have hquot_le :
        t * radialKernel F J δ α μ t / radialNormConst F J δ α μ ≤ (J : ℝ) / I_u := by
      have hnum_eq : t * radialKernel F J δ α μ t =
          K₀ * (t ^ J * Real.exp (-(t - μ) ^ 2 / 2)) := by
        rw [radialKernel, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        calc
          t * (K₀ * t ^ (J - 1) * Real.exp (-(t - μ) ^ 2 / 2))
            = K₀ * ((t ^ (J - 1) * t) * Real.exp (-(t - μ) ^ 2 / 2)) := by ring
          _ = K₀ * (t ^ J * Real.exp (-(t - μ) ^ 2 / 2)) := by
              rw [← pow_succ, Nat.sub_add_cancel hJ]
      have hden_eq :
          K₀ * ∫ s in Ioo (0 : ℝ) t, s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2) =
            K₀ * ((J : ℝ)⁻¹ * t ^ J) * Real.exp (-(t - μ) ^ 2 / 2) * I_u := by
        rw [hcov]
        have hmul_exp :
            Real.exp (-(t - μ) ^ 2 / 2) * I_u =
              ∫ u in Ioo (0 : ℝ) 1, Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2) := by
          dsimp only [I_u]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        calc
          K₀ * ((J : ℝ)⁻¹ * t ^ J *
              ∫ u in Ioo (0 : ℝ) 1, Real.exp (-(t * u ^ ((J : ℝ)⁻¹) - μ) ^ 2 / 2))
            = K₀ * ((J : ℝ)⁻¹ * t ^ J) *
                (Real.exp (-(t - μ) ^ 2 / 2) * I_u) := by rw [hmul_exp]; ring
          _ = K₀ * ((J : ℝ)⁻¹ * t ^ J) * Real.exp (-(t - μ) ^ 2 / 2) * I_u := by ring
      have hden_pos :
          0 < K₀ * ((J : ℝ)⁻¹ * t ^ J) * Real.exp (-(t - μ) ^ 2 / 2) * I_u := by
        have := Real.exp_pos (-(t - μ) ^ 2 / 2)
        positivity
      calc
        t * radialKernel F J δ α μ t / radialNormConst F J δ α μ
          ≤ t * radialKernel F J δ α μ t /
              (K₀ * ∫ s in Ioo (0 : ℝ) t, s ^ (J - 1) * Real.exp (-(s - μ) ^ 2 / 2)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg ht.le (radialKernel_nonneg hF0 J δ α μ t))
              (hden_eq ▸ hden_pos) hZ_ge
        _ = (K₀ * (t ^ J * Real.exp (-(t - μ) ^ 2 / 2))) /
              (K₀ * ((J : ℝ)⁻¹ * t ^ J) * Real.exp (-(t - μ) ^ 2 / 2) * I_u) := by
            rw [hnum_eq, hden_eq]
        _ = (J : ℝ) / I_u := by
            have hK_ne : K₀ ≠ 0 := hF_pos.ne'
            have htJ_ne : t ^ J ≠ 0 := (pow_pos ht J).ne'
            have hexp_ne : Real.exp (-(t - μ) ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
            have hI_ne : I_u ≠ 0 := hI_u_pos.ne'
            field_simp [hK_ne, htJ_ne, hexp_ne, hI_ne]
    refine hquot_le.trans ?_
    by_cases ht_small : t ≤ 2 * Real.sqrt (c₂Star * J) * δ
    · let a : ℝ := 2 * c₂Star * max 1 (δ ^ 2)
      have ha_nonneg : 0 ≤ a := by positivity
      have hI_ge : (1 + a)⁻¹ ≤ I_u := by
        have hint_rpow : IntegrableOn (fun u : ℝ ↦ u ^ a) (Ioo 0 1) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
        have hpow_int : ∫ u in Ioo (0 : ℝ) 1, u ^ a = (1 + a)⁻¹ := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          simp only [Real.zero_rpow (by linarith : a + 1 ≠ 0), Real.one_rpow, sub_zero]
          ring
        rw [← hpow_int]
        refine setIntegral_mono_on hint_rpow hint_u measurableSet_Ioo fun u hu ↦ ?_
        set r : ℝ := u ^ ((J : ℝ)⁻¹)
        have hr0 : 0 < r := Real.rpow_pos_of_pos hu.1 _
        have hr1 : r < 1 := Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hJ_pos)
        have h1r : 1 - r ≤ -(J : ℝ)⁻¹ * Real.log u := by
          have hlog : Real.log r = (J : ℝ)⁻¹ * Real.log u := Real.log_rpow hu.1 _
          have hexp : 1 - r ≤ -Real.log r := by
            have := Real.add_one_le_exp (r - 1)
            have hlog_le := Real.log_le_log hr0 (by linarith : r ≤ Real.exp (r - 1))
            rw [Real.log_exp] at hlog_le
            linarith
          linarith
        have hμ_le : μ ≤ Real.sqrt (c₂Star * J) * δ := le_trans (le_abs_self μ) hμ
        have hprod_le : t * (1 - r) * μ ≤ a * (-Real.log u) := by
          have h1 : t * (1 - r) * μ ≤
              (2 * Real.sqrt (c₂Star * J) * δ) * (-(J : ℝ)⁻¹ * Real.log u) *
                (Real.sqrt (c₂Star * J) * δ) := by
            refine (mul_le_mul_of_nonneg_left hμ_le (mul_nonneg ht.le (by linarith))).trans ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ht_small h1r (by linarith) (by positivity)) (by positivity)
          have h2 : (2 * Real.sqrt (c₂Star * J) * δ) * (-(J : ℝ)⁻¹ * Real.log u) *
              (Real.sqrt (c₂Star * J) * δ) = (2 * c₂Star * δ ^ 2) * (-Real.log u) := by
            have hsq : Real.sqrt (c₂Star * J) * Real.sqrt (c₂Star * J) = c₂Star * J :=
              Real.mul_self_sqrt (by positivity)
            calc
              (2 * Real.sqrt (c₂Star * J) * δ) * (-(J : ℝ)⁻¹ * Real.log u) *
                  (Real.sqrt (c₂Star * J) * δ)
                = 2 * (Real.sqrt (c₂Star * J) * Real.sqrt (c₂Star * J)) * δ ^ 2 *
                    (J : ℝ)⁻¹ * (-Real.log u) := by ring
              _ = (2 * c₂Star * δ ^ 2) * ((J : ℝ) * (J : ℝ)⁻¹) * (-Real.log u) := by
                  rw [hsq]; ring
              _ = (2 * c₂Star * δ ^ 2) * (-Real.log u) := by
                  rw [mul_inv_cancel₀ hJ_pos.ne', mul_one]
          have hlog_neg : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)
          have h3 : (2 * c₂Star * δ ^ 2) * (-Real.log u) ≤ a * (-Real.log u) := by
            dsimp only [a]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right 1 (δ ^ 2)) (by positivity)) hlog_neg
          linarith
        have hexp_ge : a * Real.log u ≤ ((t - μ) ^ 2 - (t * r - μ) ^ 2) / 2 := by
          have hid : ((t - μ) ^ 2 - (t * r - μ) ^ 2) / 2 =
              t * (1 - r) * (t * (1 + r) / 2) - t * (1 - r) * μ := by ring
          rw [hid]
          have : 0 ≤ t * (1 - r) * (t * (1 + r) / 2) := by
            have : 0 ≤ 1 - r := by linarith
            have : 0 ≤ 1 + r := by linarith
            positivity
          linarith
        rw [Real.rpow_def_of_pos hu.1, mul_comm (Real.log u) a]
        exact Real.exp_le_exp.mpr hexp_ge
      calc
        (J : ℝ) / I_u ≤ (J : ℝ) / (1 + 2 * c₂Star * max 1 (δ ^ 2))⁻¹ :=
          div_le_div_of_nonneg_left hJ_pos.le (inv_pos.mpr (by positivity)) hI_ge
        _ = (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ) := by rw [div_inv_eq_mul, mul_comm]
    · have hI_ge1 : 1 ≤ I_u := by
        have h1_eq : ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
        rw [← h1_eq]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          hint_u measurableSet_Ioo fun u hu ↦ ?_
        set r : ℝ := u ^ ((J : ℝ)⁻¹)
        have hr0 : 0 < r := Real.rpow_pos_of_pos hu.1 _
        have hr1 : r < 1 := Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hJ_pos)
        have hμ_le : μ ≤ Real.sqrt (c₂Star * J) * δ := le_trans (le_abs_self μ) hμ
        have htr_pos : 0 < t * r := mul_pos ht hr0
        refine Real.one_le_exp ?_
        have hid : ((t - μ) ^ 2 - (t * r - μ) ^ 2) / 2 =
            t * (1 - r) * (t * (1 + r) / 2 - μ) := by ring
        rw [hid]
        exact mul_nonneg (mul_nonneg ht.le (by linarith)) (by linarith)
      calc
        (J : ℝ) / I_u ≤ (J : ℝ) / 1 := div_le_div_of_nonneg_left hJ_pos.le zero_lt_one hI_ge1
        _ = (J : ℝ) := div_one _
        _ ≤ (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ) := le_mul_of_one_le_left hJ_pos.le hc1_ge1

private theorem gaussianPDFReal_std_eq (t : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 t =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (by positivity)]

private theorem integrable_pi_gaussianDensity :
    ∀ (J : ℕ),
      Integrable (fun x : Fin J → ℝ ↦
        (2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, x l ^ 2) / 2)) volume
  | 0 => by
      have hvp : (volume : Measure (Fin 0 → ℝ)) =
          Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ) := volume_pi.symm
      have hfin : IsFiniteMeasure (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) :=
        ⟨by rw [Measure.pi_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))]; simp⟩
      rw [hvp]
      simp
  | J + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J + 1) ↦ ℝ) 0
      have hmp_vol : MeasurePreserving e (volume : Measure (Fin (J + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (J + 1) ↦ ℝ) 0
      have hprod :
          Integrable (fun p : ℝ × (Fin J → ℝ) ↦
            ProbabilityTheory.gaussianPDFReal 0 1 p.1 *
              ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, p.2 l ^ 2) / 2)))
            ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) :=
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mul_prod
          (integrable_pi_gaussianDensity J)
      have heq :
          Integrable (fun p : ℝ × (Fin J → ℝ) ↦
            (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(∑ l : Fin (J + 1), (e.symm p) l ^ 2) / 2))
            ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) := by
        refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        rcases p with ⟨t, y⟩
        have hsum : ∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2 = t ^ 2 + ∑ l : Fin J, y l ^ 2 := by
          rw [Fin.sum_univ_succ]
          simp [e, MeasurableEquiv.piFinSuccAbove]
        change ProbabilityTheory.gaussianPDFReal 0 1 t *
            ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2)) =
          (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2) / 2)
        rw [gaussianPDFReal_std_eq]
        have hrpow : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(J : ℝ) / 2) =
            (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1; push_cast; ring
        have hexp_sum : Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2) =
            Real.exp (-(∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2) / 2) := by
          rw [← Real.exp_add, hsum]; congr 1; ring
        calc
          (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) *
              ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2))
            = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(J : ℝ) / 2)) *
                (Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2)) := by ring
          _ = (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2) / 2) := by
              rw [hrpow, hexp_sum]
      have hemb := (hmp_vol.symm.integrable_comp_emb e.symm.measurableEmbedding
        (g := fun x : Fin (J + 1) → ℝ ↦
          (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ l : Fin (J + 1), x l ^ 2) / 2))).mp
      exact hemb (by simpa [Function.comp_def] using heq)

private theorem integral_pi_gaussianReal_std :
    ∀ (J : ℕ) (g : (Fin J → ℝ) → ℝ),
      Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∫ x : Fin J → ℝ, g x ∂(Measure.pi fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1) =
        ∫ x : Fin J → ℝ,
          g x * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, x l ^ 2) / 2))
            ∂volume
  | 0, g, _, _ => by
      rw [integral_unique, integral_unique]
      have hpi0 :
          (Measure.pi fun _ : Fin 0 ↦ ProbabilityTheory.gaussianReal 0 1).real univ = 1 := by
        rw [Measure.real, measure_univ, ENNReal.toReal_one]
      have hvol0 : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
        have hvp : (volume : Measure (Fin 0 → ℝ)) =
            Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ) := volume_pi.symm
        rw [Measure.real, hvp, Measure.pi_univ]
        simp
      rw [hpi0, hvol0]
      simp
  | J + 1, g, hg, ⟨C, hC⟩ => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (J + 1) ↦ ℝ) 0
      have hmp_pi : MeasurePreserving e
          (Measure.pi fun _ : Fin (J + 1) ↦ ProbabilityTheory.gaussianReal 0 1)
          ((ProbabilityTheory.gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1)) :=
        measurePreserving_piFinSuccAbove
          (fun _ : Fin (J + 1) ↦ ProbabilityTheory.gaussianReal 0 1) 0
      have hmp_vol : MeasurePreserving e (volume : Measure (Fin (J + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (J + 1) ↦ ℝ) 0
      have hint_g_pi : Integrable (fun p : ℝ × (Fin J → ℝ) ↦ g (e.symm p))
          ((ProbabilityTheory.gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1)) :=
        Integrable.of_bound (hg.comp e.symm.measurable).aestronglyMeasurable C
          (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hC _)
      have hint_g_vol : Integrable (fun p : ℝ × (Fin J → ℝ) ↦
          g (e.symm p) * ((2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ l : Fin (J + 1), (e.symm p) l ^ 2) / 2)))
          ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) := by
        have hdens : Integrable (fun p : ℝ × (Fin J → ℝ) ↦
            (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(∑ l : Fin (J + 1), (e.symm p) l ^ 2) / 2))
            ((volume : Measure ℝ).prod (volume : Measure (Fin J → ℝ))) :=
          (hmp_vol.symm.integrable_comp_emb e.symm.measurableEmbedding
            (g := fun x : Fin (J + 1) → ℝ ↦
              (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
                Real.exp (-(∑ l : Fin (J + 1), x l ^ 2) / 2))).mpr
            (integrable_pi_gaussianDensity (J + 1))
        refine (hdens.const_mul (max C 0)).mono'
          (((hg.comp e.symm.measurable).mul (measurable_const.mul (Real.measurable_exp.comp
            (((Finset.measurable_sum _ fun l _ ↦
              ((measurable_pi_apply l).comp e.symm.measurable).pow_const 2)).neg.div_const
              2)))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        have hcoeff_nn : 0 ≤ (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ l : Fin (J + 1), (e.symm p) l ^ 2) / 2) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn]
        exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) hcoeff_nn
      rw [← hmp_pi.symm.integral_comp' (g := g), ← hmp_vol.symm.integral_comp'
        (g := fun x : Fin (J + 1) → ℝ ↦
          g x * ((2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ l : Fin (J + 1), x l ^ 2) / 2)))]
      rw [integral_prod _ hint_g_pi, integral_prod _ hint_g_vol]
      have hinner : ∀ t : ℝ,
          (∫ y : Fin J → ℝ, g (e.symm (t, y))
              ∂(Measure.pi fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1)) =
            ∫ y : Fin J → ℝ, g (e.symm (t, y)) *
              ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2))
              ∂volume := fun t ↦
        integral_pi_gaussianReal_std J (fun y ↦ g (e.symm (t, y)))
          (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
          ⟨C, fun y ↦ hC _⟩
      simp_rw [hinner]
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hsum : ∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2 = t ^ 2 + ∑ l : Fin J, y l ^ 2 := by
        rw [Fin.sum_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [gaussianPDFReal_std_eq]
      have hrpow : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(J : ℝ) / 2) =
          (2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
      have hexp_sum : Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2) =
          Real.exp (-(∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2) / 2) := by
        rw [← Real.exp_add, hsum]; congr 1; ring
      calc
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / 2) *
            (g (e.symm (t, y)) *
              ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2)))
          = g (e.symm (t, y)) * (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(J : ℝ) / 2)) *
              (Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ l : Fin J, y l ^ 2) / 2))) := by ring
        _ = g (e.symm (t, y)) * ((2 * Real.pi) ^ (-((J + 1 : ℕ) : ℝ) / 2) *
              Real.exp (-(∑ l : Fin (J + 1), (e.symm (t, y)) l ^ 2) / 2)) := by
            rw [hrpow, hexp_sum]

/-- Standardized shift vector $\Lambda^{-1/2} \mathbf{z} \in \mathbb{R}^J$. -/
def shiftVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) :
    EuclideanSpace ℝ (Fin J) :=
  (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦ ⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val)

/-- Definitional unfolding of `shiftVec`. -/
theorem shiftVec_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) :
    shiftVec G x J =
      (WithLp.equiv 2 (Fin J → ℝ)).symm fun l ↦
        ⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val) := by rfl

/-- Directional mean projection $\mathbf{z}^\dagger \Lambda^{-1} w$. -/
def meanProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ}
    (w : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ∑ l : Fin J, (⟪G.y - x, φ l.val⟫_ℝ / G.lam l.val) * w l

/-- Definitional unfolding of `meanProjection`. -/
theorem meanProjection_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ}
    (w : EuclideanSpace ℝ (Fin J)) :
    meanProjection G x w = ∑ l : Fin J, (⟪G.y - x, φ l.val⟫_ℝ / G.lam l.val) * w l := by rfl

theorem meanProjection_scaleFromStd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ}
    (e : EuclideanSpace ℝ (Fin J)) :
    meanProjection G x (scaleFromStd G.lam e) = ⟪shiftVec G x J, e⟫_ℝ := by
  rw [PiLp.inner_apply, meanProjection]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpos := G.lam_pos l.val
  have hne : Real.sqrt (G.lam l.val) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  change (⟪G.y - x, φ l.val⟫_ℝ / G.lam l.val) * (Real.sqrt (G.lam l.val) * e l) =
    e l * (⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val))
  calc
    (⟪G.y - x, φ l.val⟫_ℝ / G.lam l.val) * (Real.sqrt (G.lam l.val) * e l)
      = (⟪G.y - x, φ l.val⟫_ℝ / (Real.sqrt (G.lam l.val) * Real.sqrt (G.lam l.val))) *
          (Real.sqrt (G.lam l.val) * e l) := by rw [Real.mul_self_sqrt hpos.le]
    _ = e l * (⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val)) := by field_simp [hne]

theorem abs_meanProjection_dirOfStd_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ}
    {c₂Star δ : ℝ} (hc₂Star : 0 < c₂Star) (hδ : 0 < δ)
    (hz : ∀ j : ℕ, ⟪G.y - x, φ j⟫_ℝ ^ 2 / G.lam j ≤ c₂Star * δ ^ 2)
    (y : EuclideanSpace ℝ (Fin J)) :
    |meanProjection G x (dirOfStd G.lam y)| ≤ Real.sqrt (c₂Star * J) * δ := by
  rw [dirOfStd, meanProjection_scaleFromStd]
  have hcs : |⟪shiftVec G x J, ‖y‖⁻¹ • y⟫_ℝ| ≤ ‖shiftVec G x J‖ * ‖‖y‖⁻¹ • y‖ :=
    abs_real_inner_le_norm _ _
  have hunit : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hζ_norm : ‖shiftVec G x J‖ ≤ Real.sqrt (c₂Star * J) * δ := by
    have hsq : ‖shiftVec G x J‖ ^ 2 ≤ (Real.sqrt (c₂Star * J) * δ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ l : Fin J, ‖(shiftVec G x J) l‖ ^ 2
          = ∑ l : Fin J, ⟪G.y - x, φ l.val⟫_ℝ ^ 2 / G.lam l.val := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Real.norm_eq_abs, sq_abs]
              change (⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val)) ^ 2 =
                ⟪G.y - x, φ l.val⟫_ℝ ^ 2 / G.lam l.val
              rw [div_pow, Real.sq_sqrt (G.lam_pos l.val).le]
        _ ≤ ∑ _ : Fin J, c₂Star * δ ^ 2 := Finset.sum_le_sum fun l _ ↦ hz l.val
        _ = (Real.sqrt (c₂Star * J) * δ) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hpos_r : 0 ≤ Real.sqrt (c₂Star * J) * δ := by positivity
    nlinarith [norm_nonneg (shiftVec G x J)]
  calc
    |⟪shiftVec G x J, ‖y‖⁻¹ • y⟫_ℝ| ≤ ‖shiftVec G x J‖ * ‖‖y‖⁻¹ • y‖ := hcs
    _ ≤ ‖shiftVec G x J‖ * 1 := mul_le_mul_of_nonneg_left hunit (norm_nonneg _)
    _ = ‖shiftVec G x J‖ := mul_one _
    _ ≤ Real.sqrt (c₂Star * J) * δ := hζ_norm

theorem integral_stdVec_eq_polar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H)
    {J : ℕ} (hJ : 1 ≤ J) (Φ : EuclideanSpace ℝ (Fin J) → ℝ)
    (hΦ_meas : Measurable Φ) (hΦ_bound : ∃ C : ℝ, ∀ y, |Φ y| ≤ C) :
    ∫ ω, Φ (scaleToStd G.lam (coordProj x φ J (G.X₁ ω))) ∂P =
      ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1,
        (2 * Real.pi) ^ (-(J : ℝ) / 2) *
          Real.exp (-(‖shiftVec G x J‖ ^ 2 - ⟪shiftVec G x J, e.1⟫_ℝ ^ 2) / 2) *
          ∫ r in Ioi (0 : ℝ),
            r ^ (J - 1) * Real.exp (-(r - ⟪shiftVec G x J, e.1⟫_ℝ) ^ 2 / 2) * Φ (r • e.1)
              ∂volume ∂volume.toSphere := by
  let ζ := shiftVec G x J
  let ηVec : Ω → (Fin J → ℝ) := fun ω l ↦ G.eta l.val ω
  have hη_meas : Measurable ηVec := measurable_pi_iff.mpr fun l : Fin J ↦ G.eta_measurable l.val
  have hη_map : P.map ηVec = Measure.pi fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1 := by
    have hind : iIndepFun (fun l : Fin J ↦ G.eta l.val) P :=
      G.eta_indep.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun l : Fin J ↦ (G.eta_measurable l.val).aemeasurable)).mp
      hind]
    have hfun : (fun l : Fin J ↦ P.map (G.eta l.val)) =
        fun _ : Fin J ↦ ProbabilityTheory.gaussianReal 0 1 :=
      funext fun l ↦ (G.eta_law l.val).map_eq
    rw [hfun]
  have hstd_eq : ∀ ω, scaleToStd G.lam (coordProj x φ J (G.X₁ ω)) =
      (fun u : Fin J → ℝ ↦ ζ + WithLp.toLp 2 u) (ηVec ω) := by
    intro ω
    ext l
    have hpos := G.lam_pos l.val
    have hne : Real.sqrt (G.lam l.val) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    change (Real.sqrt (G.lam l.val))⁻¹ * coordProj x φ J (G.X₁ ω) l =
      ζ l + (WithLp.toLp 2 (ηVec ω)) l
    rw [coordProj_apply, G.coord_sub_eq]
    change (Real.sqrt (G.lam l.val))⁻¹ *
        (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω) =
      ⟪G.y - x, φ l.val⟫_ℝ / Real.sqrt (G.lam l.val) + G.eta l.val ω
    field_simp [hne]
  have hcont_shift : Continuous (fun u : Fin J → ℝ ↦ ζ + WithLp.toLp 2 u) :=
    continuous_const.add (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ))
  have hmap_lhs :
      ∫ ω, Φ ((fun u : Fin J → ℝ ↦ ζ + WithLp.toLp 2 u) (ηVec ω)) ∂P =
        ∫ u : Fin J → ℝ, Φ (ζ + WithLp.toLp 2 u) ∂(P.map ηVec) :=
    (integral_map hη_meas.aemeasurable
      (hΦ_meas.comp hcont_shift.measurable).aestronglyMeasurable).symm
  rw [show (fun ω ↦ Φ (scaleToStd G.lam (coordProj x φ J (G.X₁ ω)))) =
      fun ω ↦ Φ ((fun u : Fin J → ℝ ↦ ζ + WithLp.toLp 2 u) (ηVec ω)) from
    funext fun ω ↦ congrArg Φ (hstd_eq ω)]
  rw [hmap_lhs, hη_map, integral_pi_gaussianReal_std J (fun u ↦ Φ (ζ + WithLp.toLp 2 u))
    (hΦ_meas.comp hcont_shift.measurable) ⟨hΦ_bound.choose, fun u ↦ hΦ_bound.choose_spec _⟩]
  have hvol_toLp :
      ∫ u : Fin J → ℝ,
          Φ (ζ + WithLp.toLp 2 u) *
            ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, u l ^ 2) / 2)) ∂volume =
        ∫ z : EuclideanSpace ℝ (Fin J),
          Φ (ζ + z) * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume := by
    have hcomp := (PiLp.volume_preserving_ofLp (Fin J)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin J → ℝ)).symm.measurableEmbedding
      (fun u : Fin J → ℝ ↦
        Φ (ζ + WithLp.toLp 2 u) *
          ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-(∑ l : Fin J, u l ^ 2) / 2)))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hnorm_z : ∑ l : Fin J, (WithLp.ofLp z) l ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    simp [hnorm_z]
  rw [hvol_toLp]
  have htrans :
      ∫ z : EuclideanSpace ℝ (Fin J),
          Φ (ζ + z) * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume =
        ∫ y : EuclideanSpace ℝ (Fin J),
          Φ y * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2)) ∂volume := by
    have hmap_add : Measure.map (fun z : EuclideanSpace ℝ (Fin J) ↦ ζ + z) volume = volume :=
      map_add_left_eq_self volume ζ
    have hmeas_y : Measurable (fun y : EuclideanSpace ℝ (Fin J) ↦
        Φ y * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2))) :=
      hΦ_meas.mul (measurable_const.mul (Real.measurable_exp.comp
        (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.div_const 2)))
    have hcont_add : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ζ + z) :=
      continuous_const.add continuous_id
    have hcomp_int := integral_map (μ := volume)
      (φ := fun z : EuclideanSpace ℝ (Fin J) ↦ ζ + z)
      hcont_add.measurable.aemeasurable hmeas_y.aestronglyMeasurable
    rw [hmap_add] at hcomp_int
    rw [hcomp_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [add_sub_cancel_left]
  rw [htrans]
  have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp (by omega)
  let Ψ : EuclideanSpace ℝ (Fin J) → ℝ := fun y ↦
    Φ y * ((2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2))
  have hint_Ψ : Integrable Ψ volume := by
    have hdens_y : Integrable (fun y : EuclideanSpace ℝ (Fin J) ↦
        (2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2)) volume := by
      have hmap_add : Measure.map (fun z : EuclideanSpace ℝ (Fin J) ↦ ζ + z) volume = volume :=
        map_add_left_eq_self volume ζ
      have hg_meas : Measurable (fun y : EuclideanSpace ℝ (Fin J) ↦
          (2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2)) :=
        measurable_const.mul (Real.measurable_exp.comp
          (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.div_const 2))
      have hcont_add : Continuous (fun z : EuclideanSpace ℝ (Fin J) ↦ ζ + z) :=
        continuous_const.add continuous_id
      rw [← hmap_add, integrable_map_measure hg_meas.aestronglyMeasurable
        hcont_add.measurable.aemeasurable]
      have hmp_toLp := (PiLp.volume_preserving_toLp (Fin J)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin J → ℝ)).measurableEmbedding
        (g := (fun y : EuclideanSpace ℝ (Fin J) ↦
          (2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2)) ∘
            fun z ↦ ζ + z)
      rw [← hmp_toLp]
      refine (integrable_pi_gaussianDensity J).congr (Filter.Eventually.of_forall fun u ↦ ?_)
      have hnorm_u : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ l : Fin J, u l ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      simp [hnorm_u]
    refine (hdens_y.const_mul (max hΦ_bound.choose 0)).mono'
      ((hΦ_meas.mul (measurable_const.mul (Real.measurable_exp.comp
        (((continuous_id.sub continuous_const).norm.pow 2).measurable.neg.div_const
          2)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hcoeff_nn : 0 ≤ (2 * Real.pi) ^ (-(J : ℝ) / 2) * Real.exp (-‖y - ζ‖ ^ 2 / 2) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_right ((hΦ_bound.choose_spec y).trans (le_max_left _ _)) hcoeff_nn
  have hcompl0 : ∫ y : EuclideanSpace ℝ (Fin J), Ψ y ∂volume =
      ∫ y in ({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ, Ψ y ∂volume := by
    rw [← integral_add_compl (measurableSet_singleton 0) hint_Ψ,
      setIntegral_measure_zero _ (measure_singleton 0), zero_add]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin J)) - 1 = J - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hmp_polar :=
    Measure.measurePreserving_homeomorphUnitSphereProd
      (volume : Measure (EuclideanSpace ℝ (Fin J)))
  let e_sph := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin J))).toMeasurableEquiv
  have hsub_compl :
      (∫ y in ({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ, Ψ y ∂volume) =
        ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1,
          ∫ r in Ioi (0 : ℝ), r ^ (J - 1) * Ψ (r • e.1) ∂volume ∂volume.toSphere := by
    have hsub1 :
        (∫ y in ({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ, Ψ y ∂volume) =
          ∫ y : ↥(({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ), Ψ y.1 ∂(volume.comap Subtype.val) :=
      (integral_subtype_comap (measurableSet_singleton 0).compl Ψ).symm
    have hsub2 :
        (∫ y : ↥(({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ), Ψ y.1 ∂(volume.comap Subtype.val)) =
          ∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1 × Ioi (0 : ℝ),
            Ψ ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin J))).symm p).1
              ∂(volume.toSphere.prod (Measure.volumeIoiPow (J - 1))) := by
      have hsymm := (hmp_polar.symm e_sph).integral_comp'
        (g := fun y : ↥(({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ) ↦ Ψ y.1)
      rw [hdim] at hsymm
      exact hsymm.symm
    have hint_prod : Integrable
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1 × Ioi (0 : ℝ) ↦
          Ψ ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin J))).symm p).1)
        (volume.toSphere.prod (Measure.volumeIoiPow (J - 1))) := by
      have hmp' : MeasurePreserving e_sph.symm
          (volume.toSphere.prod (Measure.volumeIoiPow (J - 1)))
          (volume.comap Subtype.val) :=
        hdim ▸ (hmp_polar.symm e_sph)
      change Integrable ((fun y : ↥(({0} : Set (EuclideanSpace ℝ (Fin J)))ᶜ) ↦ Ψ y.1) ∘ e_sph.symm)
        (volume.toSphere.prod (Measure.volumeIoiPow (J - 1)))
      rw [hmp'.integrable_comp_emb e_sph.symm.measurableEmbedding]
      exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton 0).compl).mp
        hint_Ψ.integrableOn
    rw [hsub1, hsub2, integral_prod _ hint_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
    dsimp only
    have hdens_meas : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ (J - 1)) :=
      (measurable_subtype_coe.pow_const (J - 1)).ennreal_ofReal
    rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hfn_eq :
        (fun r : Ioi (0 : ℝ) ↦
          (ENNReal.ofReal (r.1 ^ (J - 1))).toReal •
            Ψ ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin J))).symm (e, r)).1) =
        fun r : Ioi (0 : ℝ) ↦ r.1 ^ (J - 1) * Ψ (r.1 • e.1) := by
      ext r
      simp only [smul_eq_mul, homeomorphUnitSphereProd_symm_apply_coe]
      rw [ENNReal.toReal_ofReal (pow_nonneg r.2.le _)]
    rw [hfn_eq, integral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ r ^ (J - 1) * Ψ (r • e.1))]
  rw [hcompl0, hsub_compl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  dsimp only [Ψ]
  have he_norm : ‖e.1‖ = 1 := by simp
  have hsq_diff : ‖r • e.1 - ζ‖ ^ 2 =
      (r - ⟪ζ, e.1⟫_ℝ) ^ 2 + (‖ζ‖ ^ 2 - ⟪ζ, e.1⟫_ℝ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he_norm, real_inner_self_eq_norm_sq, real_inner_comm ζ e.1]
    ring
  rw [hsq_diff]
  have hexp_prod : Real.exp (-((r - ⟪ζ, e.1⟫_ℝ) ^ 2 + (‖ζ‖ ^ 2 - ⟪ζ, e.1⟫_ℝ ^ 2)) / 2) =
      Real.exp (-(‖ζ‖ ^ 2 - ⟪ζ, e.1⟫_ℝ ^ 2) / 2) * Real.exp (-(r - ⟪ζ, e.1⟫_ℝ) ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_prod]; ring

end PolarGaussianIntegral

end Papers.arxiv_2504_05819
