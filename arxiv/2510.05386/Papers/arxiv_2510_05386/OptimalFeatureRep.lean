module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.SphereIntegrals
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Affine-Free Optimal Feature Representations

This module formalizes the optimal $L^\infty$ feature representations for constant and linear
functions and the elimination of affine terms in ReLU integral representations from Appendix A.2
of Foss and Lamperski (`arXiv:2510.05386v1`).

## Main declarations

- `optConstSign`, `abs_optConstSign_le`, `integral_optConstSign_mul_self`,
  `optConstSign_optimal`, `eLpNormEssSup_optConstSign_eq`: optimal $L^\infty([-R, R])$ density
  $s(b) = \frac{r}{R^2}\mathrm{sign}(b)$ satisfying $\int_{-R}^R s(b) b \, db = r$, exact
  $L^\infty([-R, R])$ norm, and weak-duality optimality (unlabelled Lemma at lines 255–301).
- `constFeatureDensity`, `abs_constFeatureDensity_le`, `eLpNormEssSup_constFeatureDensity_eq`,
  `integral_sphere_constFeatureDensity`: representation of a constant $r$ as a ReLU integral over
  $\mathbb{S}^{n-1} \times [-R, R]$ and exact $L^\infty$ norm (`\label{cor:constRep}`).
- `optLinearSign`, `abs_optLinearSign_le`, `integral_sphere_optLinearSign_smul`,
  `optLinearSign_optimal`, `eLpNormEssSup_optLinearSign_eq`: optimal $L^\infty(\mathbb{S}^{n-1})$
  density $q(w) = \frac{\|v\|_2}{H_{n-1}}\mathrm{sign}(v^\top w)$ satisfying
  $\int_{\mathbb{S}^{n-1}} q(w) w \, d\mu_{n-1}(w) = v$, exact $L^\infty$ norm, and weak-duality
  optimality (`\label{lem:optLinear}`).
- `linearFeatureDensity`, `abs_linearFeatureDensity_le`,
  `eLpNormEssSup_linearFeatureDensity_eq`, `integral_sphere_linearFeatureDensity`:
  representation of a linear functional $v^\top x$ as a ReLU integral over
  $\mathbb{S}^{n-1} \times [-R, R]$ and exact $L^\infty$ norm (`\label{cor:linRep}`).
- `sphereArea_div_sphereHalfArea_le`, `noAffineFeatureDensity`, `abs_noAffineFeatureDensity_le`,
  `integral_sphere_noAffineFeatureDensity_eq`: Gautschi-type ratio bound
  $A_{n-1} / H_{n-1} \le \sqrt{n\pi/2}$ and elimination of the affine term $v^\top x + r$ from
  smooth ReLU integral representations (`\label{lem:integralNoAffine}`).

## Source correspondence

- `approximation.tex` (unlabelled Lemma at lines 255–301, `\label{cor:constRep}`,
  `\label{lem:optLinear}`, `\label{cor:linRep}`, `\label{lem:integralNoAffine}`).
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal

public section

/-! ### Private Helpers for Measurability, Sphere Integration, and Interval Reflection -/

private lemma measurable_signReal : Measurable signReal := by
  have h_eq : signReal = fun t : ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t +
        (Iio (0 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) t := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hnot : ¬ (0 < t) := not_lt.mpr ht.le
      simp [hnot, ht]
    · simp
    · have hnot : ¬ (t < 0) := not_lt.mpr ht.le
      simp [hnot, ht]
  rw [h_eq]
  exact (measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator measurableSet_Iio)

private lemma signReal_mul_of_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    signReal (c * t) = signReal t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signReal_of_neg (mul_neg_of_pos_of_neg hc ht), signReal_of_neg ht]
  · simp
  · rw [signReal_of_pos (mul_pos hc ht), signReal_of_pos ht]

private lemma isFiniteMeasure_restrict_sphere (n : ℕ) :
    IsFiniteMeasure
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hdim : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  conv_lhs => arg 1; arg 1; rw [hdim]
  rw [TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal]
  exact ENNReal.ofReal_lt_top

private lemma sphere_measure_real_eq {n : ℕ} (hn : 1 ≤ n) :
    (μHE[n - 1]).real (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = sphereArea n := by
  rw [Measure.real]
  have hdim : n = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  conv_lhs => arg 1; arg 1; arg 1; rw [hdim]
  rw [TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal,
    ENNReal.toReal_ofReal (by positivity), ← hdim, sphereArea_eq hn]

private lemma integrableOn_sphere_of_continuousOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
  have : IsFiniteMeasure
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict_sphere n
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    hf with ⟨C, hC⟩
  refine Integrable.mono' (integrable_const C)
    (hf.aestronglyMeasurable Metric.isClosed_sphere.measurableSet) ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with w hw
  exact hC w hw

private lemma integrableOn_Icc_mul_relu {R : ℝ}
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-R) R) volume) (a : ℝ) :
    IntegrableOn (fun b ↦ f b * Real.relu (a + b)) (Icc (-R) R) volume := by
  have hcont : Continuous (fun b : ℝ ↦ Real.relu (a + b)) :=
    Real.lipschitzWith_relu.continuous.comp (continuous_const.add continuous_id)
  refine Integrable.mono' (hf.norm.mul_const (|a| + R))
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (f b))
  have hab : |a + b| ≤ |a| + R :=
    le_trans (abs_add_le a b) (add_le_add_right (abs_le.mpr hb) |a|)
  exact le_trans (Real.relu_le_abs (a + b)) hab

private lemma continuousOn_sphere_integral_Icc_relu {n : ℕ} {R : ℝ}
    {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-R) R) volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin n) ↦
        ∫ b in Icc (-R) R, f b * Real.relu (inner ℝ w x + b))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine continuousOn_of_dominated
    (fun w _ ↦ (integrableOn_Icc_mul_relu hf (inner ℝ w x)).aestronglyMeasurable)
    (fun w hw ↦ ?_)
    (hf.norm.mul_const (‖x‖ + R))
    (Filter.Eventually.of_forall fun b ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with b hb
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (Real.relu_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (f b))
    rw [mem_sphere_zero_iff_norm] at hw
    have hinner : |inner ℝ w x| ≤ ‖x‖ := by
      simpa [hw] using abs_real_inner_le_norm w x
    have hab : |inner ℝ w x + b| ≤ ‖x‖ + R :=
      le_trans (abs_add_le _ _) (add_le_add hinner (abs_le.mpr hb))
    exact le_trans (Real.relu_le_abs _) hab
  · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
        f b * Real.relu (inner ℝ w x + b)) :=
      continuous_const.mul (Real.lipschitzWith_relu.continuous.comp
        ((continuous_id.inner continuous_const).add continuous_const))
    exact hcont.continuousOn

private lemma integrableOn_sphere_mul_Icc_relu {n : ℕ} {R : ℝ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq_meas : Measurable q)
    {M : ℝ} (hM : 0 ≤ M)
    (hq_bound : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |q w| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, q w * Real.relu (inner ℝ w x + b))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-R) R) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hfun : (fun w ↦ ∫ b in Icc (-R) R, q w * Real.relu (inner ℝ w x + b)) =
      fun w ↦ q w * ∫ b in Icc (-R) R, (1 : ℝ) * Real.relu (inner ℝ w x + b) := by
    ext w
    simp_rw [one_mul]
    exact integral_const_mul _ _
  rw [hfun]
  have : IsFiniteMeasure
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict_sphere n
  have hcont := continuousOn_sphere_integral_Icc_relu h1_int x
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn
    hcont with ⟨C, hC⟩
  refine Integrable.mono' (integrable_const (M * C))
    (hq_meas.aestronglyMeasurable.mul
      (hcont.aestronglyMeasurable Metric.isClosed_sphere.measurableSet)) ?_
  filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with w hw
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hq_bound w hw) (hC w hw) (abs_nonneg _) hM

private lemma integral_Icc_neg_eq {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) :
    ∫ b in Icc (-R) R, g (-b) = ∫ b in Icc (-R) R, g b := by
  have hle : -R ≤ R := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_neg]
  simp

private lemma integral_Icc_abs_eq_sq {R : ℝ} (hR : 0 < R) :
    ∫ b in Icc (-R) R, |b| = R ^ 2 := by
  have hle : -R ≤ R := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle,
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := -R) (b := (0 : ℝ)) (c := R)
      (continuous_abs.intervalIntegrable _ _)
      (continuous_abs.intervalIntegrable _ _)]
  have hleft : ∫ b in (-R)..(0 : ℝ), |b| = R ^ 2 / 2 := by
    have hcongr : EqOn (fun b : ℝ ↦ |b|) (fun b ↦ -b) (uIcc (-R) 0) := by
      intro b hb
      rw [uIcc_of_le (by linarith)] at hb
      exact abs_of_nonpos hb.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_id]
    ring
  have hright : ∫ b in (0 : ℝ)..R, |b| = R ^ 2 / 2 := by
    have hcongr : EqOn (fun b : ℝ ↦ |b|) (fun b ↦ b) (uIcc 0 R) := by
      intro b hb
      rw [uIcc_of_le (le_of_lt hR)] at hb
      exact abs_of_nonneg hb.1
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    ring
  rw [hleft, hright]
  ring

private lemma exists_orthogonal_align_first {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b ⟨0, by omega⟩ = ‖v‖⁻¹ • v ∧
        ∀ z : EuclideanSpace ℝ (Fin n),
          inner ℝ v (b.repr.symm z) = ‖v‖ * z.ofLp ⟨0, by omega⟩ := by
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u₀ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ hv_norm]
  let z0 : Fin n := ⟨0, by omega⟩
  have horth_s : Orthonormal ℝ (({z0} : Set (Fin n)).domRestrict (fun _ ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi hj
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hu₀_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  rcases horth_s.exists_orthonormalBasis_extension_of_card_eq hcard with ⟨b, hb⟩
  have hb0 : b z0 = u₀ := hb z0 (mem_singleton z0)
  have hv_eq : v = ‖v‖ • u₀ := by
    simp only [u₀, smul_smul, mul_inv_cancel₀ hv_norm, one_smul]
  refine ⟨b, hb0, fun z ↦ ?_⟩
  conv_lhs => rw [hv_eq, ← hb0, inner_smul_left, conj_trivial]
  congr 1
  have hrepr : b.repr (b.repr.symm z) = z := b.repr.apply_symm_apply z
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp z0) hrepr
  rw [b.repr_apply_apply] at h0
  exact h0

/-! ### Optimal $L^\infty([-R, R])$ Constant Representation (`\label{cor:constRep}`) -/

/-- Optimal $L^\infty([-R, R])$ density $s(b) = \frac{r}{R^2}\mathrm{sign}(b)$
for representing a constant $r$. -/
noncomputable def optConstSign (R r b : ℝ) : ℝ :=
  (r / R ^ 2) * signReal b

lemma optConstSign_def (R r b : ℝ) :
    optConstSign R r b = (r / R ^ 2) * signReal b := by
  unfold optConstSign; rfl

private lemma optConstSign_neg (R r b : ℝ) :
    optConstSign R r (-b) = -optConstSign R r b := by
  rw [optConstSign_def, optConstSign_def, signReal_neg]
  ring

/-- Pointwise $L^\infty$ bound $|s(b)| \le |r| / R^2$. -/
lemma abs_optConstSign_le (R r b : ℝ) :
    |optConstSign R r b| ≤ |r| / R ^ 2 := by
  rw [optConstSign_def, abs_mul, abs_div, abs_sq]
  have hnonneg : 0 ≤ |r| / R ^ 2 := div_nonneg (abs_nonneg r) (sq_nonneg R)
  calc
    |r| / R ^ 2 * |signReal b| ≤ |r| / R ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (abs_signReal_le_one b) hnonneg
    _ = |r| / R ^ 2 := mul_one _

private lemma integrableOn_optConstSign (R r : ℝ) :
    IntegrableOn (optConstSign R r) (Icc (-R) R) volume := by
  have hmeas : Measurable (optConstSign R r) := measurable_const.mul measurable_signReal
  refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne)
    (C := |r| / R ^ 2)) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with b _
  rw [Real.norm_eq_abs]
  exact abs_optConstSign_le R r b

/-- Feasibility identity $\int_{-R}^R s(b) b \, db = r$ for $R > 0$. -/
lemma integral_optConstSign_mul_self {R : ℝ} (hR : 0 < R) (r : ℝ) :
    ∫ b in Icc (-R) R, optConstSign R r b * b = r := by
  have hfun : (fun b : ℝ ↦ optConstSign R r b * b) = fun b ↦ (r / R ^ 2) * |b| := by
    ext b
    rw [optConstSign_def, mul_assoc, mul_comm (signReal b) b, mul_signReal_self]
  rw [hfun, integral_const_mul, integral_Icc_abs_eq_sq hR]
  have hR2 : R ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR)
  field_simp

/-- Weak-duality $L^\infty([-R, R])$ optimality of $s(b) = \frac{r}{R^2}\mathrm{sign}(b)$:
any $f \in L^\infty([-R, R])$ with $|f(b)| \le M$ almost everywhere on $[-R, R]$ and
$\int_{-R}^R f(b) b \, db = r$ satisfies $|r| / R^2 \le M$. -/
theorem optConstSign_optimal {R M r : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_bound : ∀ᵐ b ∂volume.restrict (Icc (-R) R), |f b| ≤ M)
    (hf_eq : ∫ b in Icc (-R) R, f b * b = r) :
    |r| / R ^ 2 ≤ M := by
  have habs_int : IntegrableOn (fun b ↦ M * |b|) (Icc (-R) R) volume :=
    (continuous_const.mul continuous_abs).integrableOn_Icc
  have hle : |r| ≤ M * R ^ 2 := by
    rw [← hf_eq, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le habs_int ?_) ?_
    · filter_upwards [hf_bound] with b hb
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg b)
    · rw [integral_const_mul, integral_Icc_abs_eq_sq hR]
  rw [div_le_iff₀ (sq_pos_of_pos hR)]
  linarith

/-- Exact $L^\infty([-R, R])$ norm $\|s\|_{L^\infty([-R, R])} = |r| / R^2$ for
$s(b) = \frac{r}{R^2}\mathrm{sign}(b)$. -/
theorem eLpNormEssSup_optConstSign_eq {R : ℝ} (hR : 0 < R) (r : ℝ) :
    eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R)) =
      ENNReal.ofReal (|r| / R ^ 2) := by
  have hle : eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R)) ≤
      ENNReal.ofReal (|r| / R ^ 2) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun b ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_optConstSign_le R r b)
  refine le_antisymm hle ?_
  have hne_top : eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R)) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let M : ℝ := (eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R))).toReal
  have hM_eq : ENNReal.ofReal M =
      eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R)) :=
    ENNReal.ofReal_toReal hne_top
  have hbd : ∀ᵐ b ∂volume.restrict (Icc (-R) R), |optConstSign R r b| ≤ M := by
    filter_upwards [ae_le_essSup (f := fun b ↦ (‖optConstSign R r b‖ₑ))
      (μ := volume.restrict (Icc (-R) R))] with b hb
    change ‖optConstSign R r b‖ₑ ≤ eLpNormEssSup (optConstSign R r) (volume.restrict (Icc (-R) R))
      at hb
    rw [Real.eNorm_eq_ofReal_abs, ← hM_eq] at hb
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb
  rw [← hM_eq]
  exact ENNReal.ofReal_le_ofReal
    (optConstSign_optimal hR hbd (integral_optConstSign_mul_self hR r))

/-- ReLU feature density $\zeta(b) = \frac{2}{A_{n-1}} s(b)$ representing a constant $r$. -/
noncomputable def constFeatureDensity (n : ℕ) (R r b : ℝ) : ℝ :=
  (2 / sphereArea n) * optConstSign R r b

lemma constFeatureDensity_def (n : ℕ) (R r b : ℝ) :
    constFeatureDensity n R r b = (2 / sphereArea n) * optConstSign R r b := by
  unfold constFeatureDensity; rfl

/-- Pointwise $L^\infty$ bound $|\zeta(b)| \le \frac{2|r|}{A_{n-1} R^2}$. -/
lemma abs_constFeatureDensity_le (n : ℕ) (R r b : ℝ) :
    |constFeatureDensity n R r b| ≤ 2 * |r| / (sphereArea n * R ^ 2) := by
  rw [constFeatureDensity_def, abs_mul, abs_div, Nat.abs_ofNat,
    abs_of_pos (sphereArea_pos n)]
  calc
    2 / sphereArea n * |optConstSign R r b|
      ≤ 2 / sphereArea n * (|r| / R ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_optConstSign_le R r b)
          (div_nonneg zero_le_two (le_of_lt (sphereArea_pos n)))
    _ = 2 * |r| / (sphereArea n * R ^ 2) := div_mul_div_comm _ _ _ _

/-- Exact $L^\infty([-R, R])$ norm
$\|\zeta\|_{L^\infty([-R, R])} = \frac{2|r|}{A_{n-1} R^2}$ (`\label{cor:constRep}`). -/
theorem eLpNormEssSup_constFeatureDensity_eq (n : ℕ) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R)) =
      ENNReal.ofReal (2 * |r| / (sphereArea n * R ^ 2)) := by
  have hle : eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R)) ≤
      ENNReal.ofReal (2 * |r| / (sphereArea n * R ^ 2)) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun b ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_constFeatureDensity_le n R r b)
  refine le_antisymm hle ?_
  have hne_top :
      eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R)) ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let M : ℝ :=
    (eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R))).toReal
  have hM_eq : ENNReal.ofReal M =
      eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R)) :=
    ENNReal.ofReal_toReal hne_top
  have hbd : ∀ᵐ b ∂volume.restrict (Icc (-R) R), |constFeatureDensity n R r b| ≤ M := by
    filter_upwards [ae_le_essSup (f := fun b ↦ (‖constFeatureDensity n R r b‖ₑ))
      (μ := volume.restrict (Icc (-R) R))] with b hb
    change ‖constFeatureDensity n R r b‖ₑ ≤
      eLpNormEssSup (constFeatureDensity n R r) (volume.restrict (Icc (-R) R)) at hb
    rw [Real.eNorm_eq_ofReal_abs, ← hM_eq] at hb
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hb
  have hint_eq : ∫ b in Icc (-R) R, constFeatureDensity n R r b * b =
      (2 / sphereArea n) * r := by
    have hfun : (fun b ↦ constFeatureDensity n R r b * b) =
        fun b ↦ (2 / sphereArea n) * (optConstSign R r b * b) := by
      ext b; rw [constFeatureDensity_def]; ring
    rw [hfun, integral_const_mul, integral_optConstSign_mul_self hR r]
  have hopt := optConstSign_optimal hR hbd hint_eq
  rw [abs_mul, abs_div, Nat.abs_ofNat, abs_of_pos (sphereArea_pos n),
    show 2 / sphereArea n * |r| / R ^ 2 = 2 * |r| / (sphereArea n * R ^ 2) by ring] at hopt
  rw [← hM_eq]
  exact ENNReal.ofReal_le_ofReal hopt

/-- Constant representation via ReLU features (`\label{cor:constRep}`):
$\int_{\mathbb{S}^{n-1}} \int_{-R}^R \zeta(b) \sigma(w^\top x + b) \, db \, d\mu_{n-1}(w) = r$. -/
theorem integral_sphere_constFeatureDensity {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ b in Icc (-R) R,
        constFeatureDensity n R r b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1] = r := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let I₁ := ∫ w in S,
    (∫ b in Icc (-R) R, optConstSign R r b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]
  have hs_int : IntegrableOn (optConstSign R r) (Icc (-R) R) volume :=
    integrableOn_optConstSign R r
  have hint_pos : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, optConstSign R r b * Real.relu (inner ℝ w x + b))
      S μHE[n - 1] :=
    integrableOn_sphere_of_continuousOn (continuousOn_sphere_integral_Icc_relu hs_int x)
  have hint_neg : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, optConstSign R r b * Real.relu (-(inner ℝ w x + b)))
      S μHE[n - 1] := by
    have hfun : (fun w ↦ ∫ b in Icc (-R) R,
          optConstSign R r b * Real.relu (-(inner ℝ w x + b))) =
        fun w ↦ -(∫ b in Icc (-R) R,
          optConstSign R r b * Real.relu (inner ℝ w (-x) + b)) := by
      ext w
      rw [← integral_neg, ← integral_Icc_neg_eq hR]
      refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
      rw [optConstSign_neg, inner_neg_right]
      ring_nf
    rw [hfun]
    exact (integrableOn_sphere_of_continuousOn
      (continuousOn_sphere_integral_Icc_relu hs_int (-x))).neg
  have hI₁_neg : I₁ = -(∫ w in S,
      (∫ b in Icc (-R) R, optConstSign R r b * Real.relu (-(inner ℝ w x + b))) ∂μHE[n - 1]) := by
    dsimp only [I₁]
    rw [integral_sphere_neg, ← integral_neg]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
    rw [← integral_neg, ← integral_Icc_neg_eq hR]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    rw [optConstSign_neg, inner_neg_left]
    ring_nf
  have h_const_sph : sphereArea n * r = ∫ _w in S, r ∂μHE[n - 1] := by
    rw [setIntegral_const, smul_eq_mul, sphere_measure_real_eq hn]
  have htwo_I₁ : I₁ + I₁ = sphereArea n * r := by
    rw [h_const_sph, ← sub_neg_eq_add]
    conv_lhs => rhs; rw [hI₁_neg]
    rw [neg_neg, ← integral_sub hint_pos hint_neg]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
    have hb1 : IntegrableOn (fun b ↦ optConstSign R r b * Real.relu (inner ℝ w x + b))
        (Icc (-R) R) volume :=
      integrableOn_Icc_mul_relu hs_int (inner ℝ w x)
    have hb2 : IntegrableOn (fun b ↦ optConstSign R r b * Real.relu (-(inner ℝ w x + b)))
        (Icc (-R) R) volume := by
      have hfun : (fun b ↦ optConstSign R r b * Real.relu (-(inner ℝ w x + b))) =
          fun b ↦ -(optConstSign R r (-b) * Real.relu ((-inner ℝ w x) + (-b))) := by
        ext b
        rw [optConstSign_neg]
        ring_nf
      rw [hfun]
      exact (integrableOn_Icc_mul_relu hs_int (-inner ℝ w x)).comp_neg.neg
        |>.mono_set (by simp)
    rw [← integral_sub hb1 hb2]
    have hsub_fun :
        (fun b ↦ optConstSign R r b * Real.relu (inner ℝ w x + b) -
          optConstSign R r b * Real.relu (-(inner ℝ w x + b))) =
        fun b ↦ optConstSign R r b * inner ℝ w x + optConstSign R r b * b := by
      ext b
      rw [← mul_sub, Real.relu_sub_relu_neg, mul_add]
    have hs_mul_id : IntegrableOn (fun b ↦ optConstSign R r b * b) (Icc (-R) R) volume :=
      hs_int.mul_continuousOn continuous_id.continuousOn isCompact_Icc
    rw [hsub_fun, integral_add (hs_int.mul_const _) hs_mul_id,
      integral_mul_const, integral_optConstSign_mul_self hR r]
    have hs_zero : ∫ b in Icc (-R) R, optConstSign R r b = 0 := by
      have hneg : ∫ b in Icc (-R) R, optConstSign R r (-b) =
          -(∫ b in Icc (-R) R, optConstSign R r b) := by
        simp_rw [optConstSign_neg]
        exact integral_neg _
      rw [integral_Icc_neg_eq hR] at hneg
      linarith
    rw [hs_zero, zero_mul, zero_add]
  have h_outer :
      (∫ w in S,
        (∫ b in Icc (-R) R,
          constFeatureDensity n R r b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) =
      (2 / sphereArea n) * I₁ := by
    dsimp only [I₁]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    rw [constFeatureDensity_def, mul_assoc]
  rw [h_outer]
  have hA_ne : sphereArea n ≠ 0 := ne_of_gt (sphereArea_pos n)
  calc
    2 / sphereArea n * I₁ = (I₁ + I₁) / sphereArea n := by ring
    _ = (sphereArea n * r) / sphereArea n := by rw [htwo_I₁]
    _ = r := mul_div_cancel_left₀ r hA_ne

/-! ### Optimal $L^\infty(\mathbb{S}^{n-1})$ Linear Representation (`\label{lem:optLinear}`) -/

/-- Optimal $L^\infty(\mathbb{S}^{n-1})$ density
$q(w) = \frac{\|v\|_2}{H_{n-1}}\mathrm{sign}(v^\top w)$ for representing a linear vector $v$. -/
noncomputable def optLinearSign {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖v‖ / sphereHalfArea n) * signReal (inner ℝ v w)

lemma optLinearSign_def {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    optLinearSign v w = (‖v‖ / sphereHalfArea n) * signReal (inner ℝ v w) := by
  unfold optLinearSign; rfl

private lemma optLinearSign_neg {n : ℕ} (v w : EuclideanSpace ℝ (Fin n)) :
    optLinearSign v (-w) = -optLinearSign v w := by
  rw [optLinearSign_def, optLinearSign_def, inner_neg_right, signReal_neg]
  ring

private lemma measurable_optLinearSign {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Measurable (optLinearSign v) := by
  have hfun : optLinearSign v =
      fun w ↦ (‖v‖ / sphereHalfArea n) * signReal (inner ℝ v w) :=
    funext (optLinearSign_def v)
  rw [hfun]
  exact measurable_const.mul
    (measurable_signReal.comp (continuous_const.inner continuous_id).measurable)

/-- Pointwise $L^\infty(\mathbb{S}^{n-1})$ bound $|q(w)| \le \|v\|_2 / H_{n-1}$. -/
lemma abs_optLinearSign_le {n : ℕ} (hn : 1 ≤ n) (v w : EuclideanSpace ℝ (Fin n)) :
    |optLinearSign v w| ≤ ‖v‖ / sphereHalfArea n := by
  rw [optLinearSign_def, abs_mul, abs_div, abs_norm,
    abs_of_pos (sphereHalfArea_pos hn)]
  have hnonneg : 0 ≤ ‖v‖ / sphereHalfArea n :=
    div_nonneg (norm_nonneg v) (le_of_lt (sphereHalfArea_pos hn))
  calc
    ‖v‖ / sphereHalfArea n * |signReal (inner ℝ v w)| ≤ ‖v‖ / sphereHalfArea n * 1 :=
      mul_le_mul_of_nonneg_left (abs_signReal_le_one _) hnonneg
    _ = ‖v‖ / sphereHalfArea n := mul_one _

/-- Feasibility identity $\int_{\mathbb{S}^{n-1}} q(w) w \, d\mu_{n-1}(w) = v$
(`\label{lem:optLinear}`). -/
theorem integral_sphere_optLinearSign_smul {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      optLinearSign v w • w ∂μHE[n - 1] = v := by
  by_cases hv : v = 0
  · subst hv
    simp [optLinearSign_def]
  · have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let z0 : Fin n := ⟨0, by omega⟩
    rcases exists_orthogonal_align_first hn hv with ⟨b, hb0, hinner_z⟩
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr.symm
    have hv_eq : v = ‖v‖ • b z0 := by
      rw [hb0, smul_smul, mul_inv_cancel₀ hv_norm, one_smul]
    have hrot :
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          optLinearSign v w • w ∂μHE[n - 1]) =
        ∫ z in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          optLinearSign v (U z) • U z ∂μHE[n - 1] :=
      integral_sphere_comp_orthogonal U (fun w ↦ optLinearSign v w • w)
    have hint_z : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ optLinearSign v (U z) • U z)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
      have : IsFiniteMeasure
          (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
        isFiniteMeasure_restrict_sphere n
      refine Integrable.mono' (integrable_const (‖v‖ / sphereHalfArea n))
        (((measurable_optLinearSign v).comp U.continuous.measurable).aestronglyMeasurable.smul
          U.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with z hz
      rw [mem_sphere_zero_iff_norm] at hz
      rw [norm_smul, Real.norm_eq_abs, U.norm_map, hz, mul_one]
      exact abs_optLinearSign_le hn v (U z)
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, hrot]
    have hcomm := (innerSL ℝ (b i)).integral_comp_comm hint_z
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    have hfun_i :
        (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ (b i) (optLinearSign v (U z) • U z)) =
        fun z ↦ (‖v‖ / sphereHalfArea n) * (z.ofLp i * signReal (z.ofLp z0)) := by
      ext z
      rw [inner_smul_right, optLinearSign_def, hinner_z z, signReal_mul_of_pos hv_pos]
      have hbi : inner ℝ (b i) (U z) = z.ofLp i := by
        have hrepr : b.repr (U z) = z := b.repr.apply_symm_apply z
        have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp i) hrepr
        rw [b.repr_apply_apply] at hi
        exact hi
      rw [hbi]
      ring
    rw [hfun_i, integral_const_mul, b.repr_apply_apply]
    have hH_ne : sphereHalfArea n ≠ 0 := ne_of_gt (sphereHalfArea_pos hn)
    by_cases hi0 : i = z0
    · subst hi0
      have habs_fn : (fun z : EuclideanSpace ℝ (Fin n) ↦
          z.ofLp z0 * signReal (z.ofLp z0)) = fun z ↦ |z.ofLp z0| :=
        funext fun z ↦ mul_signReal_self (z.ofLp z0)
      rw [habs_fn, integral_sphere_abs_coord_zero hn, div_mul_cancel₀ _ hH_ne]
      have hb0_inner : inner ℝ (b z0) (b z0) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 z0, one_pow]
      conv_rhs => rw [hv_eq, inner_smul_right, hb0_inner, mul_one]
    · have hi_val : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hn2 : 2 ≤ n := by omega
      rw [integral_sphere_coord_mul_signReal_zero hn2 i hi_val, mul_zero]
      conv_rhs => rw [hv_eq, inner_smul_right, b.orthonormal.2 hi0, mul_zero]

private lemma integral_sphere_abs_inner_eq {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |inner ℝ v w| ∂μHE[n - 1] = ‖v‖ * sphereHalfArea n := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rcases exists_orthogonal_align_first hn hv with ⟨b, _, hinner_z⟩
    rw [integral_sphere_comp_orthogonal b.repr.symm (fun w ↦ |inner ℝ v w|)]
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ |inner ℝ v (b.repr.symm z)|) =
        fun z ↦ ‖v‖ * |z.ofLp ⟨0, by omega⟩| := by
      ext z
      rw [hinner_z z, abs_mul, abs_norm]
    rw [hfun, integral_const_mul, integral_sphere_abs_coord_zero hn]

/-- Weak-duality $L^\infty(\mathbb{S}^{n-1})$ optimality of
$q(w) = \frac{\|v\|_2}{H_{n-1}}\mathrm{sign}(v^\top w)$ (`\label{lem:optLinear}`):
any $f \in L^\infty(\mathbb{S}^{n-1})$ with $|f(w)| \le M$ almost everywhere on $\mathbb{S}^{n-1}$
and $\int_{\mathbb{S}^{n-1}} f(w) w \, d\mu_{n-1}(w) = v$ satisfies $\|v\|_2 / H_{n-1} \le M$. -/
theorem optLinearSign_optimal {n : ℕ} (hn : 1 ≤ n)
    {M : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hf_bound : ∀ᵐ w ∂μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      |f w| ≤ M)
    (hf_eq : ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f w • w ∂μHE[n - 1] = v) :
    ‖v‖ / sphereHalfArea n ≤ M := by
  have hM : 0 ≤ M := by
    by_contra! hlt
    have hzero : (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
        Set.univ = 0 := by
      have hsub : Set.univ ⊆ {w | ¬(|f w| ≤ M)} := fun w _ ↦
        not_le.mpr (hlt.trans_le (abs_nonneg _))
      exact measure_mono_null hsub (ae_iff.mp hf_bound)
    have hpos : 0 < (μHE[n - 1]).real (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (sphere_measure_real_eq hn).symm ▸ sphereArea_pos n
    rw [Measure.real, ← Measure.restrict_apply_univ, hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have : IsFiniteMeasure
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    isFiniteMeasure_restrict_sphere n
  have hf_int : IntegrableOn (fun w ↦ f w • w)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] := by
    refine Integrable.mono' (integrable_const M)
      (hf_meas.smul continuous_id.aestronglyMeasurable) ?_
    filter_upwards [hf_bound, ae_restrict_mem Metric.isClosed_sphere.measurableSet] with w hw hws
    rw [mem_sphere_zero_iff_norm] at hws
    rw [norm_smul, Real.norm_eq_abs, hws, mul_one]
    exact hw
  by_cases hv : v = 0
  · subst hv
    simpa using hM
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hH_pos : 0 < sphereHalfArea n := sphereHalfArea_pos hn
    let c : ℝ := (‖v‖ * sphereHalfArea n)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos hv_pos hH_pos)
    let lam : EuclideanSpace ℝ (Fin n) := c • v
    have hcomm := (innerSL ℝ lam).integral_comp_comm hf_int
    simp only [innerSL_apply_apply] at hcomm
    rw [hf_eq] at hcomm
    have hlam_v : inner ℝ lam v = ‖v‖ / sphereHalfArea n := by
      dsimp only [lam, c]
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      have hv_ne : ‖v‖ ≠ 0 := ne_of_gt hv_pos
      have hH_ne : sphereHalfArea n ≠ 0 := ne_of_gt hH_pos
      field_simp
    have hdom_int : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin n) ↦ M * |inner ℝ lam w|)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] :=
      integrableOn_sphere_of_continuousOn
        (continuous_const.mul
          (continuous_abs.comp (continuous_const.inner continuous_id))).continuousOn
    have hle : |inner ℝ lam v| ≤
        ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          M * |inner ℝ lam w| ∂μHE[n - 1] := by
      rw [← hcomm, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hdom_int ?_
      filter_upwards [hf_bound] with w hw
      rw [Real.norm_eq_abs, inner_smul_right, abs_mul]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have h_rhs :
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          M * |inner ℝ lam w| ∂μHE[n - 1]) = M := by
      have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ M * |inner ℝ lam w|) =
          fun w ↦ (M * c) * |inner ℝ v w| := by
        ext w
        dsimp only [lam]
        rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos hc_pos, mul_assoc]
      rw [hfun, integral_const_mul, integral_sphere_abs_inner_eq hn v]
      dsimp only [c]
      have hne : ‖v‖ * sphereHalfArea n ≠ 0 := ne_of_gt (mul_pos hv_pos hH_pos)
      calc
        M * (‖v‖ * sphereHalfArea n)⁻¹ * (‖v‖ * sphereHalfArea n) =
            M * ((‖v‖ * sphereHalfArea n)⁻¹ * (‖v‖ * sphereHalfArea n)) := by ring
        _ = M * 1 := by rw [inv_mul_cancel₀ hne]
        _ = M := mul_one M
    rw [hlam_v, abs_of_pos (div_pos hv_pos hH_pos), h_rhs] at hle
    exact hle

/-- Exact $L^\infty(\mathbb{S}^{n-1})$ norm
$\|q\|_{L^\infty(\mathbb{S}^{n-1})} = \|v\|_2 / H_{n-1}$ (`\label{lem:optLinear}`). -/
theorem eLpNormEssSup_optLinearSign_eq {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) :
    eLpNormEssSup (optLinearSign v)
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      ENNReal.ofReal (‖v‖ / sphereHalfArea n) := by
  let μS := μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hle : eLpNormEssSup (optLinearSign v) μS ≤ ENNReal.ofReal (‖v‖ / sphereHalfArea n) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_optLinearSign_le hn v w)
  refine le_antisymm hle ?_
  have hne_top : eLpNormEssSup (optLinearSign v) μS ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let M : ℝ := (eLpNormEssSup (optLinearSign v) μS).toReal
  have hM_eq : ENNReal.ofReal M = eLpNormEssSup (optLinearSign v) μS :=
    ENNReal.ofReal_toReal hne_top
  have hbd : ∀ᵐ w ∂μS, |optLinearSign v w| ≤ M := by
    filter_upwards [ae_le_essSup (f := fun w ↦ (‖optLinearSign v w‖ₑ)) (μ := μS)] with w hw
    change ‖optLinearSign v w‖ₑ ≤ eLpNormEssSup (optLinearSign v) μS at hw
    rw [Real.eNorm_eq_ofReal_abs, ← hM_eq] at hw
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hw
  rw [← hM_eq]
  exact ENNReal.ofReal_le_ofReal
    (optLinearSign_optimal hn (measurable_optLinearSign v).aestronglyMeasurable hbd
      (integral_sphere_optLinearSign_smul hn v))

/-- ReLU feature density $p(w) = \frac{1}{R} q(w)$ representing a linear functional $v^\top x$. -/
noncomputable def linearFeatureDensity {n : ℕ} (R : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  R⁻¹ * optLinearSign v w

lemma linearFeatureDensity_def {n : ℕ} (R : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    linearFeatureDensity R v w = R⁻¹ * optLinearSign v w := by
  unfold linearFeatureDensity; rfl

/-- Pointwise $L^\infty(\mathbb{S}^{n-1})$ bound $|p(w)| \le \frac{\|v\|_2}{H_{n-1} R}$. -/
lemma abs_linearFeatureDensity_le {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (v w : EuclideanSpace ℝ (Fin n)) :
    |linearFeatureDensity R v w| ≤ ‖v‖ / (sphereHalfArea n * R) := by
  rw [linearFeatureDensity_def, abs_mul, abs_inv, abs_of_pos hR]
  calc
    R⁻¹ * |optLinearSign v w| ≤ R⁻¹ * (‖v‖ / sphereHalfArea n) :=
      mul_le_mul_of_nonneg_left (abs_optLinearSign_le hn v w) (inv_nonneg.mpr (le_of_lt hR))
    _ = ‖v‖ / (sphereHalfArea n * R) := by ring

/-- Exact $L^\infty(\mathbb{S}^{n-1})$ norm
$\|p\|_{L^\infty(\mathbb{S}^{n-1})} = \frac{\|v\|_2}{H_{n-1} R}$ (`\label{cor:linRep}`). -/
theorem eLpNormEssSup_linearFeatureDensity_eq {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (v : EuclideanSpace ℝ (Fin n)) :
    eLpNormEssSup (linearFeatureDensity R v)
      (μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      ENNReal.ofReal (‖v‖ / (sphereHalfArea n * R)) := by
  let μS := μHE[n - 1].restrict (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hle : eLpNormEssSup (linearFeatureDensity R v) μS ≤
      ENNReal.ofReal (‖v‖ / (sphereHalfArea n * R)) := by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_linearFeatureDensity_le hn hR v w)
  refine le_antisymm hle ?_
  have hne_top : eLpNormEssSup (linearFeatureDensity R v) μS ≠ ⊤ :=
    (hle.trans_lt ENNReal.ofReal_lt_top).ne
  let M : ℝ := (eLpNormEssSup (linearFeatureDensity R v) μS).toReal
  have hM_eq : ENNReal.ofReal M = eLpNormEssSup (linearFeatureDensity R v) μS :=
    ENNReal.ofReal_toReal hne_top
  have hbd : ∀ᵐ w ∂μS, |linearFeatureDensity R v w| ≤ M := by
    filter_upwards [ae_le_essSup (f := fun w ↦ (‖linearFeatureDensity R v w‖ₑ))
      (μ := μS)] with w hw
    change ‖linearFeatureDensity R v w‖ₑ ≤ eLpNormEssSup (linearFeatureDensity R v) μS at hw
    rw [Real.eNorm_eq_ofReal_abs, ← hM_eq] at hw
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hw
  have hmeas_p : AEStronglyMeasurable (linearFeatureDensity R v) μS := by
    have hfun : linearFeatureDensity R v = fun w ↦ R⁻¹ * optLinearSign v w :=
      funext (linearFeatureDensity_def R v)
    rw [hfun]
    exact (measurable_const.mul (measurable_optLinearSign v)).aestronglyMeasurable
  have hint_eq : ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      linearFeatureDensity R v w • w ∂μHE[n - 1] = R⁻¹ • v := by
    have hfun : (fun w ↦ linearFeatureDensity R v w • w) =
        fun w ↦ R⁻¹ • (optLinearSign v w • w) := by
      ext w; rw [linearFeatureDensity_def, smul_smul]
    rw [hfun, integral_smul, integral_sphere_optLinearSign_smul hn v]
  have hopt := optLinearSign_optimal hn hmeas_p hbd hint_eq
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
    show R⁻¹ * ‖v‖ / sphereHalfArea n = ‖v‖ / (sphereHalfArea n * R) by ring] at hopt
  rw [← hM_eq]
  exact ENNReal.ofReal_le_ofReal hopt

/-- Linear functional representation via ReLU features (`\label{cor:linRep}`):
$\int_{\mathbb{S}^{n-1}} \int_{-R}^R p(w) \sigma(w^\top x + b) \, db \, d\mu_{n-1}(w)
= v^\top x$. -/
theorem integral_sphere_linearFeatureDensity {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) (v x : EuclideanSpace ℝ (Fin n)) :
    ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (∫ b in Icc (-R) R,
        linearFeatureDensity R v w * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1] = inner ℝ v x := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let I₂ := ∫ w in S,
    (∫ b in Icc (-R) R, optLinearSign v w * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-R) R) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hM_nonneg : 0 ≤ ‖v‖ / sphereHalfArea n :=
    div_nonneg (norm_nonneg v) (le_of_lt (sphereHalfArea_pos hn))
  have hint_pos : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, optLinearSign v w * Real.relu (inner ℝ w x + b))
      S μHE[n - 1] :=
    integrableOn_sphere_mul_Icc_relu (measurable_optLinearSign v) hM_nonneg
      (fun w _ ↦ abs_optLinearSign_le hn v w) x
  have hI₂_neg : I₂ = -(∫ w in S,
      (∫ b in Icc (-R) R, optLinearSign v w * Real.relu (-(inner ℝ w x + b))) ∂μHE[n - 1]) := by
    dsimp only [I₂]
    rw [integral_sphere_neg, ← integral_neg]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
    rw [← integral_neg, ← integral_Icc_neg_eq hR]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    rw [optLinearSign_neg, inner_neg_left]
    ring_nf
  have hint_neg : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, optLinearSign v w * Real.relu (-(inner ℝ w x + b)))
      S μHE[n - 1] := by
    have hfun : (fun w ↦ ∫ b in Icc (-R) R,
          optLinearSign v w * Real.relu (-(inner ℝ w x + b))) =
        fun w ↦ ∫ b in Icc (-R) R, optLinearSign v w * Real.relu (inner ℝ w (-x) + b) := by
      ext w
      rw [← integral_Icc_neg_eq hR]
      refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
      rw [inner_neg_right]
      ring_nf
    rw [hfun]
    exact integrableOn_sphere_mul_Icc_relu (measurable_optLinearSign v) hM_nonneg
      (fun w _ ↦ abs_optLinearSign_le hn v w) (-x)
  have htwo_I₂ : I₂ + I₂ = (2 * R) * inner ℝ v x := by
    rw [← sub_neg_eq_add]
    conv_lhs => rhs; rw [hI₂_neg]
    rw [neg_neg, ← integral_sub hint_pos hint_neg]
    have hinner_eq :
        (∫ w in S,
          ((∫ b in Icc (-R) R, optLinearSign v w * Real.relu (inner ℝ w x + b)) -
            ∫ b in Icc (-R) R,
              optLinearSign v w * Real.relu (-(inner ℝ w x + b))) ∂μHE[n - 1]) =
        ∫ w in S, (2 * R) * inner ℝ (optLinearSign v w • w) x ∂μHE[n - 1] := by
      refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
      have hb1 : IntegrableOn (fun b ↦ optLinearSign v w * Real.relu (inner ℝ w x + b))
          (Icc (-R) R) volume := by
        have h1 : IntegrableOn
            (fun b ↦ optLinearSign v w * ((1 : ℝ) * Real.relu (inner ℝ w x + b)))
            (Icc (-R) R) volume :=
          (integrableOn_Icc_mul_relu h1_int (inner ℝ w x)).const_mul (optLinearSign v w)
        exact h1.congr_fun (fun b _ ↦ by ring) measurableSet_Icc
      have hb2 : IntegrableOn (fun b ↦ optLinearSign v w * Real.relu (-(inner ℝ w x + b)))
          (Icc (-R) R) volume := by
        have hfun : (fun b ↦ optLinearSign v w * Real.relu (-(inner ℝ w x + b))) =
            fun b ↦ optLinearSign v w * ((1 : ℝ) * Real.relu ((-inner ℝ w x) + (-b))) := by
          ext b; ring_nf
        rw [hfun]
        exact ((integrableOn_Icc_mul_relu h1_int (-inner ℝ w x)).comp_neg.mono_set
          (by simp)).const_mul (optLinearSign v w)
      rw [← integral_sub hb1 hb2]
      have hsub_fun :
          (fun b ↦ optLinearSign v w * Real.relu (inner ℝ w x + b) -
            optLinearSign v w * Real.relu (-(inner ℝ w x + b))) =
          fun b ↦ (optLinearSign v w * inner ℝ w x) * (1 : ℝ) + optLinearSign v w * b := by
        ext b
        rw [← mul_sub, Real.relu_sub_relu_neg]
        ring
      have hid_int0 : IntegrableOn (fun b : ℝ ↦ optLinearSign v w * ((1 : ℝ) * b))
          (Icc (-R) R) volume :=
        (h1_int.mul_continuousOn continuous_id.continuousOn isCompact_Icc).const_mul _
      have hid_int : IntegrableOn (fun b : ℝ ↦ optLinearSign v w * b) (Icc (-R) R) volume :=
        hid_int0.congr_fun (fun b _ ↦ by ring) measurableSet_Icc
      rw [hsub_fun, integral_add (h1_int.const_mul _) hid_int,
        integral_const_mul, integral_const_mul]
      have hb_zero : ∫ b in Icc (-R) R, b = 0 := by
        have hneg : ∫ b in Icc (-R) R, (-b) = -(∫ b in Icc (-R) R, b) := integral_neg _
        rw [integral_Icc_neg_eq hR (fun b : ℝ ↦ b)] at hneg
        linarith
      rw [hb_zero, mul_zero, add_zero, setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R), smul_eq_mul, inner_smul_left,
        conj_trivial]
      ring
    rw [hinner_eq, integral_const_mul]
    have hint_smul : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin n) ↦ optLinearSign v w • w) S μHE[n - 1] := by
      have : IsFiniteMeasure (μHE[n - 1].restrict S) := isFiniteMeasure_restrict_sphere n
      refine Integrable.mono' (integrable_const (‖v‖ / sphereHalfArea n))
        ((measurable_optLinearSign v).aestronglyMeasurable.smul
          continuous_id.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with w hw
      rw [mem_sphere_zero_iff_norm] at hw
      rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
      exact abs_optLinearSign_le hn v w
    have hcomm := (innerSL ℝ x).integral_comp_comm hint_smul
    simp only [innerSL_apply_apply] at hcomm
    have hsymm :
        (∫ w in S, inner ℝ (optLinearSign v w • w) x ∂μHE[n - 1]) =
        ∫ w in S, inner ℝ x (optLinearSign v w • w) ∂μHE[n - 1] :=
      setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ real_inner_comm _ _
    rw [hsymm, hcomm, real_inner_comm, integral_sphere_optLinearSign_smul hn v]
  have h_outer :
      (∫ w in S,
        (∫ b in Icc (-R) R,
          linearFeatureDensity R v w * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) =
      R⁻¹ * I₂ := by
    dsimp only [I₂]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
    rw [linearFeatureDensity_def, mul_assoc]
  rw [h_outer]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  calc
    R⁻¹ * I₂ = R⁻¹ * (I₂ + I₂) / 2 := by ring
    _ = R⁻¹ * ((2 * R) * inner ℝ v x) / 2 := by rw [htwo_I₂]
    _ = inner ℝ v x := by field_simp

/-! ### Gautschi Ratio Bound and Affine-Free Representation (`\label{lem:integralNoAffine}`) -/

/-- Gautschi-type sphere area ratio bound
$\frac{A_{n-1}}{H_{n-1}} = \frac{\sqrt{\pi}\,\Gamma((n+1)/2)}{\Gamma(n/2)}
\le \sqrt{\frac{n\pi}{2}}$ for all $n \ge 1$. -/
lemma sphereArea_div_sphereHalfArea_le {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n / sphereHalfArea n ≤ Real.sqrt ((n : ℝ) * Real.pi / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let x : ℝ := (n : ℝ) / 2
  have hx_pos : 0 < x := by positivity
  have hx1_pos : 0 < x + 1 := by linarith
  have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx_pos
  have hGx1_pos : 0 < Real.Gamma (((n : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hconv := Real.convexOn_log_Gamma
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = ((n : ℝ) + 1) / 2 := by
    dsimp only [x]
    ring
  have hlog_le := hconv.2 hx_pos hx1_pos
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Function.comp_apply, smul_eq_mul, hmid] at hlog_le
  rw [Real.Gamma_add_one (ne_of_gt hx_pos),
    Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hGx_pos)] at hlog_le
  have hlog_ratio :
      Real.log (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x) ≤ Real.log (Real.sqrt x) := by
    rw [Real.log_div (ne_of_gt hGx1_pos) (ne_of_gt hGx_pos),
      Real.log_sqrt (le_of_lt hx_pos)]
    linarith
  have hgamma_ratio : Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x ≤ Real.sqrt x := by
    have hexp := Real.exp_le_exp.mpr hlog_ratio
    rwa [Real.exp_log (div_pos hGx1_pos hGx_pos),
      Real.exp_log (Real.sqrt_pos.mpr hx_pos)] at hexp
  have hratio_eq :
      sphereArea n / sphereHalfArea n =
        Real.sqrt Real.pi * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x) := by
    rw [sphereArea_eq hn, sphereHalfArea_def]
    have hpi_sub :
        Real.pi ^ ((n : ℝ) / 2) / Real.pi ^ (((n : ℝ) - 1) / 2) = Real.sqrt Real.pi := by
      rw [← Real.rpow_sub Real.pi_pos, Real.sqrt_eq_rpow]
      congr 1
      ring
    have hGx_ne : Real.Gamma x ≠ 0 := ne_of_gt hGx_pos
    have hGx1_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := ne_of_gt hGx1_pos
    have hpi_ne : Real.pi ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    calc
      (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma x) /
          (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) =
          (Real.pi ^ ((n : ℝ) / 2) / Real.pi ^ (((n : ℝ) - 1) / 2)) *
            (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x) := by
        field_simp
      _ = Real.sqrt Real.pi * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x) := by
        rw [hpi_sub]
  rw [hratio_eq]
  calc
    Real.sqrt Real.pi * (Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma x)
      ≤ Real.sqrt Real.pi * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hgamma_ratio (Real.sqrt_nonneg _)
    _ = Real.sqrt ((n : ℝ) * Real.pi / 2) := by
        rw [← Real.sqrt_mul Real.pi_pos.le]
        congr 1
        dsimp only [x]
        ring

/-- Affine-free ReLU feature density
$\ell(w, b) = \xi(w, b) + \zeta(b) + p(w)$ combining the smooth residual density $\xi$ with the
optimal constant and linear feature densities. -/
noncomputable def noAffineFeatureDensity {n : ℕ} (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  ξ w b + constFeatureDensity n R r b + linearFeatureDensity R v w

lemma noAffineFeatureDensity_def {n : ℕ} (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    noAffineFeatureDensity R ξ v r w b =
      ξ w b + constFeatureDensity n R r b + linearFeatureDensity R v w := by
  unfold noAffineFeatureDensity; rfl

/-- Pointwise $L^\infty$ bound on the affine-free feature density $\ell(w, b)$
(`\label{lem:integralNoAffine}`). -/
lemma abs_noAffineFeatureDensity_le {n : ℕ} (hn : 1 ≤ n)
    {R ρ : ℝ} (hR : 0 < R)
    {ξ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hξ : |ξ w b| ≤ (2 / (2 * Real.pi) ^ n) * ρ)
    (hv : ‖v‖ ≤ (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ)
    (hr : |r| ≤ (R + 1) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) :
    |noAffineFeatureDensity R ξ v r w b| ≤
      (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
        (2 / (2 * Real.pi) ^ n) * ρ := by
  have hpi_pow_pos : 0 < (2 * Real.pi) ^ n := pow_pos (by positivity) n
  have hbase_pos : 0 < 2 / (2 * Real.pi) ^ n := div_pos zero_lt_two hpi_pow_pos
  have hρ : 0 ≤ ρ := by
    have h0 : 0 ≤ (2 / (2 * Real.pi) ^ n) * ρ := le_trans (abs_nonneg _) hξ
    exact nonneg_of_mul_nonneg_right h0 hbase_pos
  have hA_pos : 0 < sphereArea n := sphereArea_pos n
  have hA_ne : sphereArea n ≠ 0 := ne_of_gt hA_pos
  have hH_pos : 0 < sphereHalfArea n := sphereHalfArea_pos hn
  have hconst_le :
      |constFeatureDensity n R r b| ≤ (2 * (1 + R) / R ^ 2) * (2 / (2 * Real.pi) ^ n) * ρ := by
    refine le_trans (abs_constFeatureDensity_le n R r b) ?_
    have hnum : 2 * |r| ≤ 2 * ((R + 1) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) :=
      mul_le_mul_of_nonneg_left hr zero_le_two
    calc
      2 * |r| / (sphereArea n * R ^ 2)
        ≤ 2 * ((R + 1) * (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) /
            (sphereArea n * R ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 * (1 + R) / R ^ 2) * (2 / (2 * Real.pi) ^ n) * ρ := by
          field_simp
          ring
  have hlin_le :
      |linearFeatureDensity R v w| ≤
        (R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) * (2 / (2 * Real.pi) ^ n) * ρ := by
    refine le_trans (abs_linearFeatureDensity_le hn hR v w) ?_
    have hstep1 :
        ‖v‖ / (sphereHalfArea n * R) ≤
          ((2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) / (sphereHalfArea n * R) :=
      div_le_div_of_nonneg_right hv (by positivity)
    have heq1 :
        ((2 * sphereArea n / (2 * Real.pi) ^ n) * ρ) / (sphereHalfArea n * R) =
          (sphereArea n / sphereHalfArea n) * (R⁻¹ * (2 / (2 * Real.pi) ^ n) * ρ) := by
      field_simp
    have hstep2 :
        (sphereArea n / sphereHalfArea n) * (R⁻¹ * (2 / (2 * Real.pi) ^ n) * ρ) ≤
          Real.sqrt ((n : ℝ) * Real.pi / 2) * (R⁻¹ * (2 / (2 * Real.pi) ^ n) * ρ) :=
      mul_le_mul_of_nonneg_right (sphereArea_div_sphereHalfArea_le hn) (by positivity)
    calc
      ‖v‖ / (sphereHalfArea n * R)
        ≤ (sphereArea n / sphereHalfArea n) * (R⁻¹ * (2 / (2 * Real.pi) ^ n) * ρ) :=
          hstep1.trans_eq heq1
      _ ≤ Real.sqrt ((n : ℝ) * Real.pi / 2) * (R⁻¹ * (2 / (2 * Real.pi) ^ n) * ρ) := hstep2
      _ = (R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) * (2 / (2 * Real.pi) ^ n) * ρ := by ring
  rw [noAffineFeatureDensity_def]
  calc
    |ξ w b + constFeatureDensity n R r b + linearFeatureDensity R v w|
      ≤ |ξ w b + constFeatureDensity n R r b| + |linearFeatureDensity R v w| := abs_add_le _ _
    _ ≤ (|ξ w b| + |constFeatureDensity n R r b|) + |linearFeatureDensity R v w| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ ((2 / (2 * Real.pi) ^ n) * ρ +
          (2 * (1 + R) / R ^ 2) * (2 / (2 * Real.pi) ^ n) * ρ) +
        (R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) * (2 / (2 * Real.pi) ^ n) * ρ :=
        add_le_add (add_le_add hξ hconst_le) hlin_le
    _ = (1 + 2 * (1 + R) / R ^ 2 + R⁻¹ * Real.sqrt ((n : ℝ) * Real.pi / 2)) *
          (2 / (2 * Real.pi) ^ n) * ρ := by ring

/-- Affine-free ReLU integral representation (`\label{lem:integralNoAffine}`):
replacing the affine term $v^\top x + r$ by $\zeta(b) + p(w)$ yields
$\int_{\mathbb{S}^{n-1}} \int_{-R}^R \ell(w, b) \sigma(w^\top x + b) \, db \, d\mu_{n-1}(w)
= g(x)$ almost everywhere on $B_R$. -/
theorem integral_sphere_noAffineFeatureDensity_eq {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ_int : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        IntegrableOn (fun b ↦ ξ w b * Real.relu (inner ℝ w x + b)) (Icc (-R) R) volume)
    (hξ_sph : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      IntegrableOn (fun w ↦ ∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1])
    (hrep : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) +
          inner ℝ v x + r = g x) :
    ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R,
          noAffineFeatureDensity R ξ v r w b *
            Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) = g x := by
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-R) R) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hζ_int : IntegrableOn (constFeatureDensity n R r) (Icc (-R) R) volume := by
    have hfun : constFeatureDensity n R r = fun b ↦ (2 / sphereArea n) * optConstSign R r b :=
      funext (constFeatureDensity_def n R r)
    rw [hfun]
    exact (integrableOn_optConstSign R r).const_mul _
  have hmeas_p : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ linearFeatureDensity R v w) := by
    have hfun : (fun w : EuclideanSpace ℝ (Fin n) ↦ linearFeatureDensity R v w) =
        fun w ↦ R⁻¹ * optLinearSign v w :=
      funext (linearFeatureDensity_def R v)
    rw [hfun]
    exact measurable_const.mul (measurable_optLinearSign v)
  have hp_nonneg : 0 ≤ ‖v‖ / (sphereHalfArea n * R) :=
    div_nonneg (norm_nonneg v) (mul_nonneg (le_of_lt (sphereHalfArea_pos hn)) (le_of_lt hR))
  filter_upwards [hrep, ae_restrict_mem measurableSet_closedBall] with x hx_rep hx_ball
  have hζ_sph : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, constFeatureDensity n R r b * Real.relu (inner ℝ w x + b))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] :=
    integrableOn_sphere_of_continuousOn (continuousOn_sphere_integral_Icc_relu hζ_int x)
  have hp_sph : IntegrableOn
      (fun w ↦ ∫ b in Icc (-R) R, linearFeatureDensity R v w * Real.relu (inner ℝ w x + b))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) μHE[n - 1] :=
    integrableOn_sphere_mul_Icc_relu hmeas_p hp_nonneg
      (fun w _ ↦ abs_linearFeatureDensity_le hn hR v w) x
  have h_split :
      (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R,
          noAffineFeatureDensity R ξ v r w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) =
      ((∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) +
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ b in Icc (-R) R,
            constFeatureDensity n R r b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1])) +
      (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ b in Icc (-R) R,
          linearFeatureDensity R v w * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) := by
    have h_inner :
        (∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (∫ b in Icc (-R) R,
            noAffineFeatureDensity R ξ v r w b * Real.relu (inner ℝ w x + b)) ∂μHE[n - 1]) =
        ∫ w in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (((∫ b in Icc (-R) R, ξ w b * Real.relu (inner ℝ w x + b)) +
              ∫ b in Icc (-R) R, constFeatureDensity n R r b * Real.relu (inner ℝ w x + b)) +
            ∫ b in Icc (-R) R, linearFeatureDensity R v w * Real.relu (inner ℝ w x + b))
            ∂μHE[n - 1] := by
      refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun w hw ↦ ?_
      have hb_ξ : IntegrableOn (fun b ↦ ξ w b * Real.relu (inner ℝ w x + b))
          (Icc (-R) R) volume :=
        hξ_int x hx_ball w hw
      have hb_ζ : IntegrableOn
          (fun b ↦ constFeatureDensity n R r b * Real.relu (inner ℝ w x + b))
          (Icc (-R) R) volume :=
        integrableOn_Icc_mul_relu hζ_int (inner ℝ w x)
      have hb_p : IntegrableOn
          (fun b ↦ linearFeatureDensity R v w * Real.relu (inner ℝ w x + b))
          (Icc (-R) R) volume := by
        have h1 : IntegrableOn
            (fun b ↦ linearFeatureDensity R v w * ((1 : ℝ) * Real.relu (inner ℝ w x + b)))
            (Icc (-R) R) volume :=
          (integrableOn_Icc_mul_relu h1_int (inner ℝ w x)).const_mul (linearFeatureDensity R v w)
        exact h1.congr_fun (fun b _ ↦ by ring) measurableSet_Icc
      have hb_eq :
          (∫ b in Icc (-R) R,
            noAffineFeatureDensity R ξ v r w b * Real.relu (inner ℝ w x + b)) =
          ∫ b in Icc (-R) R,
            ((ξ w b * Real.relu (inner ℝ w x + b) +
                constFeatureDensity n R r b * Real.relu (inner ℝ w x + b)) +
              linearFeatureDensity R v w * Real.relu (inner ℝ w x + b)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun b _ ↦ ?_
        rw [noAffineFeatureDensity_def]
        ring
      rw [hb_eq]
      exact (integral_add (hb_ξ.add hb_ζ) hb_p).trans
        (congrArg₂ (· + ·) (integral_add hb_ξ hb_ζ) rfl)
    rw [h_inner]
    exact (integral_add ((hξ_sph x hx_ball).add hζ_sph) hp_sph).trans
      (congrArg₂ (· + ·) (integral_add (hξ_sph x hx_ball) hζ_sph) rfl)
  rw [h_split, integral_sphere_constFeatureDensity hn hR r x,
    integral_sphere_linearFeatureDensity hn hR v x]
  linarith [hx_rep]

end

end Papers.arxiv_2510_05386
