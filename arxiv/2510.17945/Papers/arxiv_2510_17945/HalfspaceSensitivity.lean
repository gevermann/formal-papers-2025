module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17945.HalfspaceExtremality
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Concrete Non-Halfspace Witness and Infinitesimal Mean-Shift Sensitivity

This module formalizes the Section 6 (Table 1) symmetric interval witness and Appendix D
infinitesimal mean-shift sensitivity analysis of `arXiv:2510.17945v1`
under standard Lean axioms:
1. Concrete symmetric interval event $[-r, r]$ under $\mathcal{N}(0, 1)$
   (`measureReal_gaussianReal_zero_one_Icc`, `gaussianReal_zero_one_Icc_mem_Ioo`,
   `gaussianReal_zero_one_Icc_diff_halfspace_ne_zero`, `gaussianReal_shift_Icc_lt_stdNormalCdf`),
   exhibiting strict suboptimality relative to the probability-matched halfspace.
2. Exact differentiation under the integral sign for both 1D and multivariate Gaussian mean shifts:
   `hasDerivAt_gaussianReal_shift_prob` shows
   $\left.\frac{\partial}{\partial \mu}\right|_{\mu = m_0} \mathbb{P}_\mu(A)
   = \int_A \frac{x - m_0}{v} \, \mathrm{d}\mathcal{N}(m_0, v)(x)$, and
   `hasDerivAt_multivariateGaussian_shift_prob` shows
   $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t = 0} \mathbb{P}_{m_0 + t\mu}(A)
   = \int_A \langle x - m_0, V_T^{-1} \mu \rangle \, \mathrm{d}\mathcal{N}(m_0, V_T)(x)$.
3. 1D infinitesimal sensitivity maximization by halfspaces (`integrable_score_gaussianReal`,
   `setIntegral_score_Ici_eq_gaussianPDFReal`, `setIntegral_score_halfspace_eq_stdNormalPdf`,
   `setIntegral_score_le_Ici_of_measureReal_eq`, `setIntegral_score_le_halfspace`,
   `setIntegral_score_lt_Ici_of_measureReal_eq`, `setIntegral_score_lt_halfspace_of_diff_pos`).
4. Multivariate directional sensitivity maximization by aligned halfspaces
   (`setIntegral_multivariate_score_halfspace_eq`,
   `setIntegral_multivariate_score_le_halfspace`,
   `setIntegral_multivariate_score_eq_halfspace_iff`,
   `setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace`, and their derivative forms).

## Main declarations

* `Papers.arxiv_2510_17945.measureReal_gaussianReal_zero_one_Icc`
* `Papers.arxiv_2510_17945.gaussianReal_zero_one_Icc_mem_Ioo`
* `Papers.arxiv_2510_17945.gaussianReal_zero_one_Icc_diff_halfspace_ne_zero`
* `Papers.arxiv_2510_17945.gaussianReal_shift_Icc_lt_stdNormalCdf`
* `Papers.arxiv_2510_17945.hasDerivAt_gaussianReal_shift_prob`
* `Papers.arxiv_2510_17945.integrable_score_gaussianReal`
* `Papers.arxiv_2510_17945.setIntegral_score_Ici_eq_gaussianPDFReal`
* `Papers.arxiv_2510_17945.setIntegral_score_halfspace_eq_stdNormalPdf`
* `Papers.arxiv_2510_17945.setIntegral_score_le_Ici_of_measureReal_eq`
* `Papers.arxiv_2510_17945.setIntegral_score_le_halfspace`
* `Papers.arxiv_2510_17945.setIntegral_score_lt_Ici_of_measureReal_eq`
* `Papers.arxiv_2510_17945.setIntegral_score_lt_halfspace_of_diff_pos`
* `Papers.arxiv_2510_17945.hasDerivAt_multivariateGaussian_shift_prob`
* `Papers.arxiv_2510_17945.setIntegral_multivariate_score_le_halfspace`
* `Papers.arxiv_2510_17945.setIntegral_multivariate_score_eq_halfspace_iff`
* `Papers.arxiv_2510_17945.setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace`

## Source correspondence

* Section 6, Table 1 (symmetric interval non-halfspace witness):
  `measureReal_gaussianReal_zero_one_Icc`, `gaussianReal_zero_one_Icc_mem_Ioo`,
  `gaussianReal_zero_one_Icc_diff_halfspace_ne_zero`, `gaussianReal_shift_Icc_lt_stdNormalCdf`.
* Appendix D (`\label{app:poincare}`, infinitesimal sensitivity $\partial p / \partial \mu$
  maximized uniquely by halfspaces):
  `hasDerivAt_gaussianReal_shift_prob`, `setIntegral_score_le_halfspace`,
  `setIntegral_score_lt_halfspace_of_diff_pos`, `hasDerivAt_multivariateGaussian_shift_prob`,
  `setIntegral_multivariate_score_le_halfspace`,
  `setIntegral_multivariate_score_eq_halfspace_iff`,
  `setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

/-! ## Section 1: Concrete Symmetric Interval-Event Witness (Section 6, Table 1) -/

/-- Closed-form probability of a symmetric interval $[-r, r]$ ($r > 0$) under
  $\mathcal{N}(0, 1)$. -/
theorem measureReal_gaussianReal_zero_one_Icc {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 1).real (Icc (-r) r) = stdNormalCdf r - stdNormalCdf (-r) := by
  have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith : -r ≤ r) Ioo_subset_Icc_self Subset.rfl
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, ← stdNormalCdf_def] at h
  exact h

/-- For any $r > 0$, the symmetric interval $[-r, r]$ has standard normal probability strictly
  in $(0, 1)$. -/
theorem gaussianReal_zero_one_Icc_mem_Ioo {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 1).real (Icc (-r) r) ∈ Ioo 0 1 := by
  rw [measureReal_gaussianReal_zero_one_Icc hr]
  have hlt : stdNormalCdf (-r) < stdNormalCdf r := strictMono_stdNormalCdf (by linarith)
  refine ⟨by linarith, ?_⟩
  linarith [stdNormalCdf_lt_one r, stdNormalCdf_pos (-r)]

/-- For any $r > 0$, the symmetric interval $[-r, r]$ has strictly positive Gaussian mass outside
  its probability-matched right halfspace $\mathrm{Ici}\,a$. -/
theorem gaussianReal_zero_one_Icc_diff_halfspace_ne_zero {r : ℝ} (hr : 0 < r) :
    gaussianReal 0 1
      (Icc (-r) r \ Ici (halfspaceThreshold 0 1 ((gaussianReal 0 1).real (Icc (-r) r)))) ≠ 0 := by
  let p₀ := (gaussianReal 0 1).real (Icc (-r) r)
  let a := halfspaceThreshold 0 1 p₀
  have hp₀ : p₀ ∈ Ioo 0 1 := gaussianReal_zero_one_Icc_mem_Ioo hr
  have ha_prob : (gaussianReal 0 1).real (Ici a) = p₀ :=
    measureReal_gaussianReal_Ici_halfspaceThreshold 0 one_ne_zero hp₀
  have ha_cdf : stdNormalCdf (-a) = p₀ := by
    have h := measureReal_gaussianReal_Ici 0 one_ne_zero a
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h
    rw [← h, ha_prob]
  have hp₀_lt : p₀ < stdNormalCdf r := by
    change (gaussianReal 0 1).real (Icc (-r) r) < stdNormalCdf r
    rw [measureReal_gaussianReal_zero_one_Icc hr]
    linarith [stdNormalCdf_pos (-r)]
  have hneg_a_lt : -a < r := strictMono_stdNormalCdf.lt_iff_lt.mp (ha_cdf.symm ▸ hp₀_lt)
  have h_c_lt_b : -r < min a r := lt_min (by linarith) (by linarith)
  have hsub : Real.toEReal ⁻¹' Ioo ((-r : ℝ) : EReal) ((min a r : ℝ) : EReal) ⊆
      Icc (-r) r \ Ici a := by
    rw [EReal.preimage_coe_Ioo]
    intro x hx
    refine ⟨⟨hx.1.le, hx.2.le.trans (min_le_right a r)⟩, ?_⟩
    rw [mem_Ici, not_le]
    exact hx.2.trans_le (min_le_left a r)
  have hpos : 0 < gaussianReal 0 1
      (Real.toEReal ⁻¹' Ioo ((-r : ℝ) : EReal) ((min a r : ℝ) : EReal)) :=
    TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.mpr h_c_lt_b)
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- **Concrete interval-event strictness**:
  for any symmetric interval $[-r, r]$ ($r > 0$) under $\mathcal{N}(0, 1)$ and any mean shift
  $\delta > 0$, the shifted interval probability $(\mathrm{gaussianReal}\,\delta\,1).\mathrm{real}
  ([-r, r])$ is strictly less than the halfspace quantile-shift formula
  $\Phi(\Phi^{-1}(p_0) + \delta)$. -/
theorem gaussianReal_shift_Icc_lt_stdNormalCdf {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    (gaussianReal δ 1).real (Icc (-r) r) <
      stdNormalCdf (stdNormalQuantile ((gaussianReal 0 1).real (Icc (-r) r)) + δ) := by
  have h := gaussianReal_shift_prob_lt_stdNormalCdf_of_diff_pos 0 one_ne_zero hδ
    measurableSet_Icc (gaussianReal_zero_one_Icc_mem_Ioo hr)
    (gaussianReal_zero_one_Icc_diff_halfspace_ne_zero hr)
  simpa only [zero_add, NNReal.coe_one, Real.sqrt_one, div_one] using h

/-! ## Section 2: General Exponential-Tilting Derivative and Score Splitting Helpers -/

private theorem measureReal_sdiff_eq_of_measureReal_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : μ.real A = μ.real B) :
    μ.real (A \ B) = μ.real (B \ A) := by
  have h1 := measureReal_inter_add_sdiff (μ := μ) (s := A) (t := B) hB
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := B) (t := A) hA
  rw [Set.inter_comm B A] at h2
  linarith

private theorem setIntegral_lt_setIntegral_of_lt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {f g : α → ℝ}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hfg : ∀ x ∈ s, f x < g x) (hμ : μ s ≠ 0) :
    ∫ x in s, f x ∂μ < ∫ x in s, g x ∂μ := by
  rw [← sub_pos, ← integral_sub hg hf, setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [Set.inter_eq_self_of_subset_right (fun x hx ↦ (sub_pos.mpr (hfg x hx)).ne')]
    exact pos_iff_ne_zero.mpr hμ
  · exact (ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun x hx ↦
      sub_nonneg.mpr (hfg x hx).le)
  · exact hg.sub hf

private theorem setIntegral_sub_eq_sdiff_sub_sdiff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A H : Set α} (hA : MeasurableSet A) (hH : MeasurableSet H)
    {f : α → ℝ} (hf : Integrable f μ) :
    (∫ x in A, f x ∂μ) - (∫ x in H, f x ∂μ) =
      (∫ x in A \ H, f x ∂μ) - (∫ x in H \ A, f x ∂μ) := by
  have hsplitA : (∫ x in A, f x ∂μ) = (∫ x in A ∩ H, f x ∂μ) + (∫ x in A \ H, f x ∂μ) := by
    rw [← setIntegral_union disjoint_inf_sdiff (hA.diff hH) hf.integrableOn hf.integrableOn,
      inter_union_sdiff]
  have hsplitH : (∫ x in H, f x ∂μ) = (∫ x in A ∩ H, f x ∂μ) + (∫ x in H \ A, f x ∂μ) := by
    have hu : (A ∩ H) ∪ (H \ A) = H := by rw [Set.inter_comm A H, inter_union_sdiff]
    have hdisj : Disjoint (A ∩ H) (H \ A) := by rw [Set.inter_comm A H]; exact disjoint_inf_sdiff
    rw [← setIntegral_union hdisj (hH.diff hA) hf.integrableOn hf.integrableOn, hu]
  linarith

private theorem setIntegral_le_of_measureReal_eq_of_threshold {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A H : Set α} (hA : MeasurableSet A) (hH : MeasurableSet H)
    {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) (hbase : μ.real A = μ.real H)
    (hlow : ∀ x ∈ A \ H, f x ≤ c) (hhigh : ∀ x ∈ H \ A, c ≤ f x) :
    ∫ x in A, f x ∂μ ≤ ∫ x in H, f x ∂μ := by
  have hsdiff := measureReal_sdiff_eq_of_measureReal_eq hA hH hbase
  have h1 : (∫ x in A \ H, f x ∂μ) ≤ μ.real (H \ A) * c := by
    rw [← hsdiff, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hf.integrableOn integrableOn_const (hA.diff hH) hlow
  have h2 : μ.real (H \ A) * c ≤ (∫ x in H \ A, f x ∂μ) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hf.integrableOn (hH.diff hA) hhigh
  linarith [setIntegral_sub_eq_sdiff_sub_sdiff hA hH hf]

private theorem setIntegral_lt_of_measureReal_eq_of_threshold {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A H : Set α} (hA : MeasurableSet A) (hH : MeasurableSet H)
    {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) (hbase : μ.real A = μ.real H)
    (hlow : ∀ x ∈ A \ H, f x < c) (hhigh : ∀ x ∈ H \ A, c ≤ f x) (hdiff : μ (A \ H) ≠ 0) :
    ∫ x in A, f x ∂μ < ∫ x in H, f x ∂μ := by
  have hsdiff := measureReal_sdiff_eq_of_measureReal_eq hA hH hbase
  have h1 : (∫ x in A \ H, f x ∂μ) < μ.real (H \ A) * c := by
    rw [← hsdiff, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_lt_setIntegral_of_lt (hA.diff hH) hf.integrableOn integrableOn_const
      hlow hdiff
  have h2 : μ.real (H \ A) * c ≤ (∫ x in H \ A, f x ∂μ) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hf.integrableOn (hH.diff hA) hhigh
  linarith [setIntegral_sub_eq_sdiff_sub_sdiff hA hH hf]

/-- Differentiation under the integral sign at $t = 0$ for an exponential tilting family
  $t \mapsto \int_A \exp(t g(x) - t^2 d / 2)\,\mathrm{d}\mu(x)$ under a finite measure $\mu$
  where $\exp(\pm 2 g)$ are integrable. -/
private theorem hasDerivAt_setIntegral_exp_tilt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A : Set α} {g : α → ℝ} (hg : Measurable g)
    {d : ℝ} (hd : 0 ≤ d)
    (hexp_pos : Integrable (fun x ↦ rexp (2 * g x)) μ)
    (hexp_neg : Integrable (fun x ↦ rexp ((-2) * g x)) μ) :
    IntegrableOn g A μ ∧
      HasDerivAt (fun t : ℝ ↦ ∫ x in A, rexp (t * g x - t ^ 2 * d / 2) ∂μ)
        (∫ x in A, g x ∂μ) 0 := by
  let F : ℝ → α → ℝ := fun t x ↦ rexp (t * g x - t ^ 2 * d / 2)
  let F' : ℝ → α → ℝ := fun t x ↦ (g x - t * d) * rexp (t * g x - t ^ 2 * d / 2)
  let bound : α → ℝ := fun x ↦ (1 + d) * (rexp (2 * g x) + rexp ((-2) * g x))
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (μ.restrict A) :=
    Filter.Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (μ.restrict A) := by
    have h0 : F 0 = fun _ ↦ (1 : ℝ) := by ext x; simp [F]
    rw [h0]; exact integrable_const 1
  have hF'_zero : F' 0 = g := by ext x; simp [F']
  have hF'_meas : AEStronglyMeasurable (F' 0) (μ.restrict A) := by
    rw [hF'_zero]; exact hg.aestronglyMeasurable
  have hbound_int : Integrable bound (μ.restrict A) :=
    ((hexp_pos.add hexp_neg).const_mul (1 + d)).integrableOn
  have hbound : ∀ᵐ x ∂(μ.restrict A), ∀ t ∈ Ioo (-1 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x t ht ↦ ?_
    have ht_abs : |t| ≤ 1 := by
      rw [abs_le]; exact ⟨ht.1.le, ht.2.le⟩
    have hlin : |g x - t * d| ≤ (1 + d) * (|g x| + 1) := by
      have h1 : |g x - t * d| ≤ |g x| + |t * d| := abs_sub _ _
      have h2 : |t * d| ≤ d := by
        rw [abs_mul, abs_of_nonneg hd]
        nlinarith [abs_nonneg t]
      nlinarith [abs_nonneg (g x)]
    have hexp_le : rexp (t * g x - t ^ 2 * d / 2) ≤ rexp |g x| := by
      apply Real.exp_le_exp.mpr
      have htg : t * g x ≤ |g x| := by
        calc t * g x ≤ |t * g x| := le_abs_self _
          _ = |t| * |g x| := abs_mul t (g x)
          _ ≤ 1 * |g x| := mul_le_mul_of_nonneg_right ht_abs (abs_nonneg _)
          _ = |g x| := one_mul _
      have hquad : 0 ≤ t ^ 2 * d / 2 := by positivity
      linarith
    have hadd_exp : |g x| + 1 ≤ rexp |g x| := by linarith [Real.add_one_le_exp |g x|]
    have h2exp : rexp (2 * |g x|) ≤ rexp (2 * g x) + rexp ((-2) * g x) := by
      rcases le_or_gt 0 (g x) with hgx | hgx
      · rw [abs_of_nonneg hgx]
        linarith [Real.exp_pos ((-2) * g x)]
      · rw [abs_of_neg hgx, show 2 * -g x = (-2) * g x by ring]
        linarith [Real.exp_pos (2 * g x)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |g x - t * d| * rexp (t * g x - t ^ 2 * d / 2)
        ≤ ((1 + d) * (|g x| + 1)) * rexp |g x| :=
          mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ ((1 + d) * rexp |g x|) * rexp |g x| := by
          have h1d : 0 ≤ 1 + d := by linarith
          gcongr
      _ = (1 + d) * rexp (2 * |g x|) := by
          rw [mul_assoc, ← Real.exp_add, two_mul]
      _ ≤ (1 + d) * (rexp (2 * g x) + rexp ((-2) * g x)) := by
          have h1d : 0 ≤ 1 + d := by linarith
          gcongr
  have hdiff : ∀ᵐ x ∂(μ.restrict A), ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ s * g x) (1 * g x) t := (hasDerivAt_id t).mul_const (g x)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * d / 2) (2 * t ^ (2 - 1) * d / 2) t :=
      (((hasDerivAt_pow 2 t).mul_const d).div_const 2)
    have h3 : HasDerivAt (fun s : ℝ ↦ s * g x - s ^ 2 * d / 2) (g x - t * d) t := by
      convert h1.sub h2 using 1; ring
    have h4 := h3.exp
    simpa [F, F', mul_comm] using h4
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict A)
    hs hF_meas hF_int hF'_meas hbound hbound_int hdiff
  rw [hF'_zero] at hres
  exact hres

/-! ## Section 3: 1D Mean-Shift Sensitivity Identity and Extremality (Appendix D) -/

/-- The Gaussian score function $x \mapsto (x - m_0) / v$ is integrable under
  `gaussianReal m₀ v`. -/
theorem integrable_score_gaussianReal (m₀ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ (x - m₀) / (v : ℝ)) (gaussianReal m₀ v) :=
  (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const m₀)).div_const (v : ℝ)

/-- **Exact 1D mean-shift sensitivity derivative identity**:
  for $v \ne 0$ and any measurable set $A \subseteq \mathbb{R}$, the shifted Gaussian probability
  $\mu \mapsto (\mathrm{gaussianReal}\,\mu\,v).\mathrm{real}\,A$ is differentiable at $m_0$ with
  derivative equal to the Gaussian score integral
  $\int_{x \in A} \frac{x - m_0}{v} \, \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x)$. -/
theorem hasDerivAt_gaussianReal_shift_prob (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    HasDerivAt (fun μ : ℝ ↦ (gaussianReal μ v).real A)
      (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) m₀ := by
  let g : ℝ → ℝ := fun x ↦ (x - m₀) / (v : ℝ)
  let d : ℝ := 1 / (v : ℝ)
  have hd : 0 ≤ d := by positivity
  have hexp : ∀ c : ℝ, Integrable (fun x : ℝ ↦ rexp (c * g x)) (gaussianReal m₀ v) := by
    intro c
    have h1 : Integrable (fun x : ℝ ↦ rexp (c / (v : ℝ) * x)) (gaussianReal m₀ v) :=
      integrable_exp_mul_gaussianReal (c / (v : ℝ))
    have h2 : (fun x : ℝ ↦ rexp (c * g x)) =
        fun x : ℝ ↦ rexp (-(c / (v : ℝ) * m₀)) * rexp (c / (v : ℝ) * x) := by
      ext x
      rw [← Real.exp_add]
      congr 1; simp only [g]; ring
    rw [h2]
    exact h1.const_mul _
  have htilt := (hasDerivAt_setIntegral_exp_tilt (μ := gaussianReal m₀ v) (A := A)
    (by fun_prop : Measurable g) hd (hexp 2) (hexp (-2))).2
  have hrepr : ∀ t : ℝ, (gaussianReal (m₀ + t) v).real A =
      ∫ x in A, rexp (t * g x - t ^ 2 * d / 2) ∂gaussianReal m₀ v := by
    intro t
    rw [measureReal_gaussianReal_eq_setIntegral (m₀ + t) hv A,
      gaussianReal_of_var_ne_zero m₀ hv,
      setIntegral_withDensity_eq_setIntegral_toReal_smul' A (measurable_gaussianPDF m₀ v)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine setIntegral_congr_fun hA fun x _ ↦ ?_
    rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_add_mean_eq_exp_mul m₀ t hv x, mul_comm]
    congr 2; simp only [g, d]; ring
  have ht : HasDerivAt (fun t : ℝ ↦ (gaussianReal (m₀ + t) v).real A)
      (∫ x in A, g x ∂gaussianReal m₀ v) (m₀ - m₀) := by
    have hfun : (fun t : ℝ ↦ (gaussianReal (m₀ + t) v).real A) =
        fun t : ℝ ↦ ∫ x in A, rexp (t * g x - t ^ 2 * d / 2) ∂gaussianReal m₀ v :=
      funext hrepr
    rw [sub_self, hfun]
    exact htilt
  have hsub : HasDerivAt (fun μ : ℝ ↦ μ - m₀) 1 m₀ := (hasDerivAt_id' m₀).sub_const m₀
  have hcomp : HasDerivAt ((fun t : ℝ ↦ (gaussianReal (m₀ + t) v).real A) ∘ fun μ : ℝ ↦ μ - m₀)
      ((∫ x in A, g x ∂gaussianReal m₀ v) * 1) m₀ :=
    HasDerivAt.comp m₀ ht hsub
  simpa only [Function.comp_def, add_sub_cancel, mul_one] using hcomp

/-- **Exact Gaussian score integral over a right halfspace $\mathrm{Ici}\,a$**:
  for $v \ne 0$,
  $\int_{x \in \mathrm{Ici}\,a} \frac{x - m_0}{v} \, \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x)
  = \mathrm{gaussianPDFReal}\,m_0\,v\,a$. -/
theorem setIntegral_score_Ici_eq_gaussianPDFReal (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) = gaussianPDFReal m₀ v a := by
  have : NullSingletonClass (gaussianReal m₀ v) := nullSingletonClass_gaussianReal (μ := m₀) hv
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici, gaussianReal_of_var_ne_zero m₀ hv,
    setIntegral_withDensity_eq_setIntegral_toReal_smul' (Ioi a)
      (measurable_gaussianPDF m₀ v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ -gaussianPDFReal m₀ v y)
      (gaussianPDFReal m₀ v x * ((x - m₀) / (v : ℝ))) x := fun x ↦ by
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal m₀ v x).neg using 1
    ring
  have hf_int : Integrable (fun x : ℝ ↦ -gaussianPDFReal m₀ v x) :=
    (integrable_gaussianPDFReal m₀ v).neg
  have hf'_int : Integrable (fun x : ℝ ↦ gaussianPDFReal m₀ v x * ((x - m₀) / (v : ℝ))) := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv).mp (integrable_score_gaussianReal m₀ v)
    simpa only [smul_eq_mul] using h
  have htend : Tendsto (fun x : ℝ ↦ -gaussianPDFReal m₀ v x) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a)
      (fun x _ ↦ hderiv x) hf'_int.integrableOn hf_int.integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hf'_int.integrableOn htend,
    zero_sub, neg_neg]

/-- **Exact Gaussian score integral for a right halfspace in terms of `stdNormalPdf`**:
  if $p_0 = (\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,(\mathrm{Ici}\,a)$ with $v \ne 0$, then
  $\int_{x \in \mathrm{Ici}\,a} \frac{x - m_0}{v} \, \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x)
  = \phi(\Phi^{-1}(p_0)) / \sqrt{v}$. -/
theorem setIntegral_score_halfspace_eq_stdNormalPdf (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) =
      stdNormalPdf (stdNormalQuantile ((gaussianReal m₀ v).real (Ici a))) / √(v : ℝ) := by
  rw [setIntegral_score_Ici_eq_gaussianPDFReal m₀ hv a,
    gaussianPDFReal_eq_stdNormalPdf m₀ v a,
    measureReal_gaussianReal_Ici m₀ hv a, stdNormalQuantile_stdNormalCdf]
  have hneg : (a - m₀) / √(v : ℝ) = -((m₀ - a) / √(v : ℝ)) := by ring
  rw [hneg, stdNormalPdf_neg]

/-- **Infinitesimal mean-shift sensitivity bound (threshold form)**:
  among all measurable events $A \subseteq \mathbb{R}$ with
  $(\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,A =
  (\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,(\mathrm{Ici}\,a)$,
  $\int_{x \in A} \frac{x - m_0}{v} \, \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x) \le
  \int_{x \in \mathrm{Ici}\,a} \frac{x - m_0}{v} \,
  \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x)$. -/
theorem setIntegral_score_le_Ici_of_measureReal_eq (m₀ : ℝ) (v : ℝ≥0) (a : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hbase : (gaussianReal m₀ v).real A = (gaussianReal m₀ v).real (Ici a)) :
    (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) ≤
      (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) :=
  setIntegral_le_of_measureReal_eq_of_threshold hA measurableSet_Ici
    (integrable_score_gaussianReal m₀ v) ((a - m₀) / (v : ℝ)) hbase
    (fun _ hx ↦ div_le_div_of_nonneg_right (sub_le_sub_right (le_of_lt (not_le.mp hx.2)) m₀)
      (NNReal.coe_nonneg v))
    (fun _ hx ↦ div_le_div_of_nonneg_right (sub_le_sub_right hx.1 m₀) (NNReal.coe_nonneg v))

/-- **Infinitesimal mean-shift sensitivity bound**:
  among all measurable events $A \subseteq \mathbb{R}$ with baseline probability
  $p_0 = (\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,A \in (0, 1)$ ($v \ne 0$), the
  infinitesimal mean-shift sensitivity is bounded above by the halfspace value
  $\phi(\Phi^{-1}(p_0)) / \sqrt{v}$. -/
theorem setIntegral_score_le_halfspace (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A) (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1) :
    (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) ≤
      stdNormalPdf (stdNormalQuantile ((gaussianReal m₀ v).real A)) / √(v : ℝ) := by
  let p₀ := (gaussianReal m₀ v).real A
  let a := halfspaceThreshold m₀ v p₀
  have ha : (gaussianReal m₀ v).real (Ici a) = p₀ :=
    measureReal_gaussianReal_Ici_halfspaceThreshold m₀ hv hp₀
  calc (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v)
      ≤ (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) :=
        setIntegral_score_le_Ici_of_measureReal_eq m₀ v a hA ha.symm
    _ = stdNormalPdf (stdNormalQuantile p₀) / √(v : ℝ) := by
        rw [setIntegral_score_halfspace_eq_stdNormalPdf m₀ hv a, ha]

/-- **Strict infinitesimal mean-shift sensitivity bound (threshold form)**:
  if $(\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,A =
  (\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,(\mathrm{Ici}\,a)$ ($v \ne 0$) and
  $(\mathrm{gaussianReal}\,m_0\,v)\,(A \setminus \mathrm{Ici}\,a) \ne 0$, then
  $\int_{x \in A} \frac{x - m_0}{v} \, \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x) <
  \int_{x \in \mathrm{Ici}\,a} \frac{x - m_0}{v} \,
  \mathrm{d}(\mathrm{gaussianReal}\,m_0\,v)(x)$. -/
theorem setIntegral_score_lt_Ici_of_measureReal_eq (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hbase : (gaussianReal m₀ v).real A = (gaussianReal m₀ v).real (Ici a))
    (hdiff : gaussianReal m₀ v (A \ Ici a) ≠ 0) :
    (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) <
      (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  exact setIntegral_lt_of_measureReal_eq_of_threshold hA measurableSet_Ici
    (integrable_score_gaussianReal m₀ v) ((a - m₀) / (v : ℝ)) hbase
    (fun _ hx ↦ div_lt_div_of_pos_right (sub_lt_sub_right (not_le.mp hx.2) m₀) hv_pos)
    (fun _ hx ↦ div_le_div_of_nonneg_right (sub_le_sub_right hx.1 m₀) hv_pos.le)
    hdiff

/-- **Strict infinitesimal mean-shift sensitivity bound**:
  for any measurable event $A \subseteq \mathbb{R}$ with baseline probability
  $p_0 = (\mathrm{gaussianReal}\,m_0\,v).\mathrm{real}\,A \in (0, 1)$ ($v \ne 0$) and
  $(\mathrm{gaussianReal}\,m_0\,v)\,(A \setminus \mathrm{Ici}\,a) \ne 0$ for
  $a = \mathrm{halfspaceThreshold}\,m_0\,v\,p_0$, the infinitesimal mean-shift sensitivity is
  strictly less than the halfspace value $\phi(\Phi^{-1}(p_0)) / \sqrt{v}$. -/
theorem setIntegral_score_lt_halfspace_of_diff_pos (m₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set ℝ} (hA : MeasurableSet A) (hp₀ : (gaussianReal m₀ v).real A ∈ Ioo 0 1)
    (hdiff : gaussianReal m₀ v
      (A \ Ici (halfspaceThreshold m₀ v ((gaussianReal m₀ v).real A))) ≠ 0) :
    (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) <
      stdNormalPdf (stdNormalQuantile ((gaussianReal m₀ v).real A)) / √(v : ℝ) := by
  let p₀ := (gaussianReal m₀ v).real A
  let a := halfspaceThreshold m₀ v p₀
  have ha : (gaussianReal m₀ v).real (Ici a) = p₀ :=
    measureReal_gaussianReal_Ici_halfspaceThreshold m₀ hv hp₀
  calc (∫ x in A, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v)
      < (∫ x in Ici a, (x - m₀) / (v : ℝ) ∂gaussianReal m₀ v) :=
        setIntegral_score_lt_Ici_of_measureReal_eq m₀ hv a hA ha.symm hdiff
    _ = stdNormalPdf (stdNormalQuantile p₀) / √(v : ℝ) := by
        rw [setIntegral_score_halfspace_eq_stdNormalPdf m₀ hv a, ha]

/-! ## Section 4: Multivariate Directional Mean-Shift Sensitivity (Appendix D) -/

section MultivariateSensitivity
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem inner_inv_nonneg_of_posDef {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (μ : EuclideanSpace ℝ n) : 0 ≤ ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  exact hVT.inv.posSemidef.dotProduct_mulVec_nonneg μ.ofLp

private theorem inner_inv_pos_of_posDef' {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0) : 0 < ⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  have hμ' : μ.ofLp ≠ 0 := fun h ↦ hμ (by ext i; exact congrFun h i)
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  exact hVT.inv.dotProduct_mulVec_pos hμ'

private theorem multivariateGaussianPDFReal_shift_eq_exp_mul {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ x : EuclideanSpace ℝ n) (t : ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (m₀ + t • μ) VT x =
      rexp (t * ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ - t ^ 2 * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal m₀ VT x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hsymm : ⟪μ, VT⁻¹.toEuclideanLin (x - m₀)⟫ = ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ := by
    have hadj : VT⁻¹.toEuclideanLin.adjoint = VT⁻¹.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hVT.inv.isHermitian.eq]
    calc ⟪μ, VT⁻¹.toEuclideanLin (x - m₀)⟫
        = ⟪VT⁻¹.toEuclideanLin.adjoint μ, x - m₀⟫ := (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪VT⁻¹.toEuclideanLin μ, x - m₀⟫ := by rw [hadj]
      _ = ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ := real_inner_comm _ _
  have hsub : x - (m₀ + t • μ) = (x - m₀) - t • μ := by abel
  have hexp : rexp (-⟪x - (m₀ + t • μ), VT⁻¹.toEuclideanLin (x - (m₀ + t • μ))⟫ / 2) =
      rexp (t * ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ - t ^ 2 * ⟪μ, VT⁻¹.toEuclideanLin μ⟫ / 2) *
        rexp (-⟪x - m₀, VT⁻¹.toEuclideanLin (x - m₀)⟫ / 2) := by
    rw [← Real.exp_add]
    congr 1
    rw [hsub, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hsymm]
    ring
  rw [hexp]; ring

private theorem integrable_exp_mul_multivariate_score {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ : EuclideanSpace ℝ n) (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ n ↦ rexp (c * ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫))
      (multivariateGaussian m₀ VT) := by
  let w : EuclideanSpace ℝ n := VT⁻¹.toEuclideanLin μ
  let φ : EuclideanSpace ℝ n → ℝ := fun x ↦ ⟪w, x⟫
  have hφ_meas : AEMeasurable φ (multivariateGaussian m₀ VT) :=
    (by fun_prop : Measurable φ).aemeasurable
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian m₀ w hVT.posSemidef
  have h1d : Integrable (fun y : ℝ ↦ rexp (c * (y - ⟪w, m₀⟫)))
      ((multivariateGaussian m₀ VT).map φ) := by
    rw [hmap]
    have hsplit : (fun y : ℝ ↦ rexp (c * (y - ⟪w, m₀⟫))) =
        fun y : ℝ ↦ rexp (-(c * ⟪w, m₀⟫)) * rexp (c * y) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact (integrable_exp_mul_gaussianReal c).const_mul _
  have hcomp := (integrable_map_measure (by fun_prop) hφ_meas).mp h1d
  refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, φ, w, inner_sub_left, real_inner_comm x _, real_inner_comm m₀ _]

/-- The multivariate Gaussian score function $x \mapsto \langle x - m_0, V_T^{-1} \mu \rangle$ is
  integrable under `multivariateGaussian m₀ VT` ($V_T \succ 0$). -/
theorem integrable_multivariate_score {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ : EuclideanSpace ℝ n) :
    Integrable (fun x : EuclideanSpace ℝ n ↦ ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫)
      (multivariateGaussian m₀ VT) := by
  have h := (hasDerivAt_setIntegral_exp_tilt (μ := multivariateGaussian m₀ VT) (A := univ)
    (g := fun x ↦ ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫) (by fun_prop)
    (inner_inv_nonneg_of_posDef hVT μ)
    (integrable_exp_mul_multivariate_score hVT m₀ μ 2)
    (integrable_exp_mul_multivariate_score hVT m₀ μ (-2))).1
  rwa [integrableOn_univ] at h

/-- **Exact multivariate directional mean-shift sensitivity derivative identity**:
  for $V_T \succ 0$, $\mu \in \mathbb{R}^n$, and any measurable set $A \subseteq \mathbb{R}^n$,
  the directional probability function $t \mapsto \mathbb{P}_{m_0 + t \mu}(A)$ is differentiable
  at $t = 0$ with derivative equal to the multivariate score integral
  $\int_{x \in A} \langle x - m_0, V_T^{-1} \mu \rangle \, \mathrm{d}\mathcal{N}(m_0, V_T)(x)$. -/
theorem hasDerivAt_multivariateGaussian_shift_prob {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A) :
    HasDerivAt (fun t : ℝ ↦ (multivariateGaussian (m₀ + t • μ) VT).real A)
      (∫ x in A, ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ ∂multivariateGaussian m₀ VT) 0 := by
  let g : EuclideanSpace ℝ n → ℝ := fun x ↦ ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫
  let d : ℝ := ⟪μ, VT⁻¹.toEuclideanLin μ⟫
  have htilt := (hasDerivAt_setIntegral_exp_tilt (μ := multivariateGaussian m₀ VT) (A := A)
    (by fun_prop : Measurable g) (inner_inv_nonneg_of_posDef hVT μ)
    (integrable_exp_mul_multivariate_score hVT m₀ μ 2)
    (integrable_exp_mul_multivariate_score hVT m₀ μ (-2))).2
  have hrepr : (fun t : ℝ ↦ (multivariateGaussian (m₀ + t • μ) VT).real A) =
      fun t : ℝ ↦ ∫ x in A, rexp (t * g x - t ^ 2 * d / 2) ∂multivariateGaussian m₀ VT := by
    ext t
    have hmeas_t : (multivariateGaussian (m₀ + t • μ) VT).real A =
        ∫ x in A, TauCeti.Probability.multivariateGaussianPDFReal (m₀ + t • μ) VT x := by
      rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hVT (m₀ + t • μ),
        measureReal_def, withDensity_apply _ hA]
      simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      have hlint : ∫⁻ x in A, ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal (m₀ + t • μ) VT x) =
          ENNReal.ofReal (∫ x in A,
            TauCeti.Probability.multivariateGaussianPDFReal (m₀ + t • μ) VT x) := by
        have hint : IntegrableOn
            (TauCeti.Probability.multivariateGaussianPDFReal (m₀ + t • μ) VT) A volume := by
          refine Integrable.integrableOn ?_
          have hfin : (∫⁻ x,
              TauCeti.Probability.multivariateGaussianPDF (m₀ + t • μ) VT x) < ⊤ := by
            have := measure_lt_top (multivariateGaussian (m₀ + t • μ) VT) univ
            rwa [TauCeti.Probability.multivariateGaussian_eq_withDensity hVT,
              withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
          refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal
            _ _).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have hcongr : (∫⁻ x, ‖TauCeti.Probability.multivariateGaussianPDFReal
                (m₀ + t • μ) VT x‖ₑ) =
              ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF (m₀ + t • μ) VT x := by
            refine lintegral_congr fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal
                (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
              TauCeti.Probability.multivariateGaussianPDF_def]
          rwa [hcongr]
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x)).symm
      rw [hlint, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ x)]
    rw [hmeas_t, TauCeti.Probability.multivariateGaussian_eq_withDensity hVT m₀,
      setIntegral_withDensity_eq_setIntegral_toReal_smul' A
        (TauCeti.Probability.measurable_multivariateGaussianPDF m₀ VT)
        (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
    refine setIntegral_congr_fun hA fun x _ ↦ ?_
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
      multivariateGaussianPDFReal_shift_eq_exp_mul hVT m₀ μ x t, mul_comm]
  rw [hrepr]
  exact htilt

/-- For $V_T \succ 0$, $\mu \ne 0$, and $w = V_T^{-1} \mu$, the aligned halfspace
  $H = \mathrm{terminalHalfspace}\,w\,a$ with $a = \langle w, m_0 \rangle -
  \Phi^{-1}(p_0) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$ has exact baseline probability $p_0$
  and exact directional score integral
  $\phi(\Phi^{-1}(p_0)) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$. -/
theorem setIntegral_multivariate_score_halfspace_eq {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ : EuclideanSpace ℝ n) {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo 0 1) :
    let w := VT⁻¹.toEuclideanLin μ
    let a := ⟪w, m₀⟫ - stdNormalQuantile p₀ * √⟪μ, w⟫
    (multivariateGaussian m₀ VT).real (terminalHalfspace w a) = p₀ ∧
      (∫ x in terminalHalfspace w a, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT) =
        stdNormalPdf (stdNormalQuantile p₀) * √⟪μ, w⟫ := by
  intro w a
  have hd_pos : 0 < ⟪μ, w⟫ := inner_inv_pos_of_posDef' hVT hμ
  have hwV : ⟪w, VT.toEuclideanLin w⟫ = ⟪μ, w⟫ := by
    have hunit : IsUnit VT.det := (Matrix.isUnit_iff_isUnit_det VT).mp hVT.isUnit
    have hcancel : VT.toEuclideanLin w = μ := by
      change VT.toEuclideanLin (VT⁻¹.toEuclideanLin μ) = μ
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, Matrix.mul_nonsing_inv VT hunit,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
      rfl
    rw [hcancel, real_inner_comm]
  let v : ℝ≥0 := (⟪w, VT.toEuclideanLin w⟫).toNNReal
  have hv_coe : (v : ℝ) = ⟪μ, w⟫ := by simp only [v, hwV, Real.coe_toNNReal _ hd_pos.le]
  have hv : v ≠ 0 := by simp only [v, hwV, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hd_pos
  have ha_eq : a = halfspaceThreshold ⟪w, m₀⟫ v p₀ := by
    rw [halfspaceThreshold_def, hv_coe, mul_comm]
  have hpre : terminalHalfspace w a = (fun x : EuclideanSpace ℝ n ↦ ⟪w, x⟫) ⁻¹' Ici a := rfl
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian m₀ w hVT.posSemidef
  have hprob : (multivariateGaussian m₀ VT).real (terminalHalfspace w a) = p₀ := by
    rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, hmap, ha_eq]
    exact measureReal_gaussianReal_Ici_halfspaceThreshold ⟪w, m₀⟫ hv hp₀
  refine ⟨hprob, ?_⟩
  have hchange : (∫ x in terminalHalfspace w a, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT) =
      ∫ y in Ici a, (y - ⟪w, m₀⟫) ∂gaussianReal ⟪w, m₀⟫ v := by
    have hfun : ∀ x : EuclideanSpace ℝ n, ⟪x - m₀, w⟫ = (fun y : ℝ ↦ y - ⟪w, m₀⟫) ⟪w, x⟫ := by
      intro x; simp only [inner_sub_left, real_inner_comm x w, real_inner_comm m₀ w]
    simp_rw [hfun]
    have hsm := setIntegral_map (μ := multivariateGaussian m₀ VT)
      (g := fun x : EuclideanSpace ℝ n ↦ ⟪w, x⟫) (f := fun y : ℝ ↦ y - ⟪w, m₀⟫)
      (s := Ici a) measurableSet_Ici (by fun_prop) (by fun_prop)
    rw [hmap] at hsm
    rw [hpre, ← hsm]
  have hscale : (∫ y in Ici a, (y - ⟪w, m₀⟫) ∂gaussianReal ⟪w, m₀⟫ v) =
      (v : ℝ) * (∫ y in Ici a, (y - ⟪w, m₀⟫) / (v : ℝ) ∂gaussianReal ⟪w, m₀⟫ v) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ ↦ ?_
    exact (mul_div_cancel₀ _ (hv_coe ▸ hd_pos.ne')).symm
  rw [hchange, hscale, setIntegral_score_halfspace_eq_stdNormalPdf ⟪w, m₀⟫ hv a, ha_eq,
    measureReal_gaussianReal_Ici_halfspaceThreshold ⟪w, m₀⟫ hv hp₀, hv_coe]
  calc ⟪μ, w⟫ * (stdNormalPdf (stdNormalQuantile p₀) / √⟪μ, w⟫)
      = stdNormalPdf (stdNormalQuantile p₀) * (⟪μ, w⟫ / √⟪μ, w⟫) := by ring
    _ = stdNormalPdf (stdNormalQuantile p₀) * √⟪μ, w⟫ := by
        rw [Real.div_sqrt]

/-- **Multivariate infinitesimal directional sensitivity upper bound (Appendix D)**:
  for $V_T \succ 0$, $\mu \in \mathbb{R}^n$, and any measurable set $A \subseteq \mathbb{R}^n$
  with baseline probability $p_0 = \mathbb{P}_{m_0}(A) \in (0, 1)$,
  $\int_{x \in A} \langle x - m_0, V_T^{-1} \mu \rangle \, \mathrm{d}\mathcal{N}(m_0, V_T)(x)
  \le \phi(\Phi^{-1}(p_0)) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$. -/
theorem setIntegral_multivariate_score_le_halfspace {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    (∫ x in A, ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ ∂multivariateGaussian m₀ VT) ≤
      stdNormalPdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) *
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [map_zero, inner_zero_right, integral_zero, Real.sqrt_zero, mul_zero, le_refl]
  · let w := VT⁻¹.toEuclideanLin μ
    let p₀ := (multivariateGaussian m₀ VT).real A
    let a := ⟪w, m₀⟫ - stdNormalQuantile p₀ * √⟪μ, w⟫
    let H := terminalHalfspace w a
    have hH : MeasurableSet H := measurableSet_le measurable_const (by fun_prop)
    obtain ⟨hHprob, hHscore⟩ := setIntegral_multivariate_score_halfspace_eq hVT m₀ hμ hp₀
    have hle : (∫ x in A, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT) ≤
        ∫ x in H, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT := by
      refine setIntegral_le_of_measureReal_eq_of_threshold hA hH
        (integrable_multivariate_score hVT m₀ μ) (a - ⟪w, m₀⟫) hHprob.symm ?_ ?_
      · intro x hx
        rw [inner_sub_left, real_inner_comm w x, real_inner_comm w m₀]
        exact sub_le_sub_right (not_le.mp hx.2).le _
      · intro x hx
        rw [inner_sub_left, real_inner_comm w x, real_inner_comm w m₀]
        exact sub_le_sub_right hx.1 _
    exact hle.trans_eq hHscore

/-- **Exact equality characterization for multivariate infinitesimal directional sensitivity**:
  for $V_T \succ 0$, $\mu \ne 0$, and measurable $A$ with baseline probability $p_0 \in (0, 1)$,
  the directional sensitivity equals $\phi(\Phi^{-1}(p_0)) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$
  if and only if $A$ agrees a.e. under $\mathcal{N}(m_0, V_T)$ with the aligned halfspace
  $\mathrm{terminalHalfspace}\,(V_T^{-1}\mu)\,(\langle V_T^{-1}\mu, m_0 \rangle -
  \Phi^{-1}(p_0)\sqrt{\langle \mu, V_T^{-1}\mu \rangle})$. -/
theorem setIntegral_multivariate_score_eq_halfspace_iff {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ : EuclideanSpace ℝ n) {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    (∫ x in A, ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ ∂multivariateGaussian m₀ VT) =
        stdNormalPdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) *
          √⟪μ, VT⁻¹.toEuclideanLin μ⟫ ↔
      A =ᵐ[multivariateGaussian m₀ VT]
        terminalHalfspace (VT⁻¹.toEuclideanLin μ)
          (⟪VT⁻¹.toEuclideanLin μ, m₀⟫ -
            stdNormalQuantile ((multivariateGaussian m₀ VT).real A) *
              √⟪μ, VT⁻¹.toEuclideanLin μ⟫) := by
  let w := VT⁻¹.toEuclideanLin μ
  let p₀ := (multivariateGaussian m₀ VT).real A
  let a := ⟪w, m₀⟫ - stdNormalQuantile p₀ * √⟪μ, w⟫
  let H := terminalHalfspace w a
  have hH : MeasurableSet H := measurableSet_le measurable_const (by fun_prop)
  obtain ⟨hHprob, hHscore⟩ := setIntegral_multivariate_score_halfspace_eq hVT m₀ hμ hp₀
  constructor
  · intro heq
    have hdiff0 : multivariateGaussian m₀ VT (A \ H) = 0 := by
      by_contra hne
      have hlt : (∫ x in A, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT) <
          ∫ x in H, ⟪x - m₀, w⟫ ∂multivariateGaussian m₀ VT := by
        refine setIntegral_lt_of_measureReal_eq_of_threshold hA hH
          (integrable_multivariate_score hVT m₀ μ) (a - ⟪w, m₀⟫) hHprob.symm ?_ ?_ hne
        · intro x hx
          rw [inner_sub_left, real_inner_comm w x, real_inner_comm w m₀]
          exact sub_lt_sub_right (not_le.mp hx.2) _
        · intro x hx
          rw [inner_sub_left, real_inner_comm w x, real_inner_comm w m₀]
          exact sub_le_sub_right hx.1 _
      linarith
    have hsdiff := measureReal_sdiff_eq_of_measureReal_eq hA hH hHprob.symm
    have hdiff0' : multivariateGaussian m₀ VT (H \ A) = 0 := by
      have hr : (multivariateGaussian m₀ VT).real (H \ A) = 0 := by
        rw [← hsdiff, measureReal_def, hdiff0, ENNReal.toReal_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr
    exact ae_eq_set.mpr ⟨hdiff0, hdiff0'⟩
  · intro hae
    rw [setIntegral_congr_set hae, hHscore]

/-- **Strict multivariate infinitesimal directional sensitivity bound for non-halfspaces
  (Appendix D)**:
  for $V_T \succ 0$, $\mu \ne 0$, and measurable $A$ with baseline probability $p_0 \in (0, 1)$
  that is not a.e. equal to any halfspace aligned with $V_T^{-1} \mu$, the directional derivative
  of $t \mapsto \mathbb{P}_{m_0 + t\mu}(A)$ at $t = 0$ is strictly less than
  $\phi(\Phi^{-1}(p_0)) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$. -/
theorem setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ : EuclideanSpace ℝ n)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[multivariateGaussian m₀ VT]
      terminalHalfspace (VT⁻¹.toEuclideanLin μ) a) :
    (∫ x in A, ⟪x - m₀, VT⁻¹.toEuclideanLin μ⟫ ∂multivariateGaussian m₀ VT) <
      stdNormalPdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) *
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  refine lt_of_le_of_ne (setIntegral_multivariate_score_le_halfspace hVT m₀ μ hA hp₀) ?_
  intro heq
  exact hnot _ ((setIntegral_multivariate_score_eq_halfspace_iff hVT m₀ hμ hA hp₀).mp heq)

/-- **Derivative form of multivariate directional sensitivity maximization**:
  for $V_T \succ 0$, $\mu \ne 0$, and measurable $A$ with baseline probability $p_0 \in (0, 1)$,
  $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \mathbb{P}_{m_0 + t\mu}(A) \le
  \phi(\Phi^{-1}(p_0)) \sqrt{\langle \mu, V_T^{-1} \mu \rangle}$, with strict inequality
  whenever $A$ is not a.e. equal to an aligned halfspace. -/
theorem deriv_multivariateGaussian_shift_prob_le_halfspace {VT : Matrix n n ℝ} (hVT : VT.PosDef)
    (m₀ μ : EuclideanSpace ℝ n) {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1) :
    deriv (fun t : ℝ ↦ (multivariateGaussian (m₀ + t • μ) VT).real A) 0 ≤
      stdNormalPdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) *
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  rw [(hasDerivAt_multivariateGaussian_shift_prob hVT m₀ μ hA).deriv]
  exact setIntegral_multivariate_score_le_halfspace hVT m₀ μ hA hp₀

/-- **Strict derivative form of multivariate directional sensitivity for non-halfspaces**. -/
theorem deriv_multivariateGaussian_shift_prob_lt_halfspace_of_not_ae_halfspace
    {VT : Matrix n n ℝ} (hVT : VT.PosDef) (m₀ : EuclideanSpace ℝ n)
    {μ : EuclideanSpace ℝ n} (hμ : μ ≠ 0)
    {A : Set (EuclideanSpace ℝ n)} (hA : MeasurableSet A)
    (hp₀ : (multivariateGaussian m₀ VT).real A ∈ Ioo 0 1)
    (hnot : ∀ a : ℝ, ¬ A =ᵐ[multivariateGaussian m₀ VT]
      terminalHalfspace (VT⁻¹.toEuclideanLin μ) a) :
    deriv (fun t : ℝ ↦ (multivariateGaussian (m₀ + t • μ) VT).real A) 0 <
      stdNormalPdf (stdNormalQuantile ((multivariateGaussian m₀ VT).real A)) *
        √⟪μ, VT⁻¹.toEuclideanLin μ⟫ := by
  rw [(hasDerivAt_multivariateGaussian_shift_prob hVT m₀ μ hA).deriv]
  exact setIntegral_multivariate_score_lt_halfspace_of_not_ae_halfspace hVT m₀ hμ hA hp₀ hnot

end MultivariateSensitivity

end Papers.arxiv_2510_17945
