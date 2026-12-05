module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02240.FourierLaplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Laplace Kinetic PDE Transformation and Interface Flux Jump

Establishes the small-interval initial-data lemma via `tentCutoff`, the tumbling-source
Fourier-integral swap, pointwise decay in `m`, the spatial-Fourier transformation of the
kinetic PDE away from `m = 0`, and the interface flux-jump limit `\eqref{derivate2}` for
`dualTransformF`.

## Main declarations

- `Papers.«arxiv-2501.02240».tendsto_setIntegral_Ioo_initial`: extraction of `\rho_{\mathrm{in}}`
  from `\delta(m) \rho_{\mathrm{in}}(x)` over `(-δ, δ)` via `tentCutoff`.
- `Papers.«arxiv-2501.02240».tumbling_fourier_swap`: interchange of spatial Fourier transform and
  velocity/internal-state integration on the tumbling source.
- `Papers.«arxiv-2501.02240».dualTransformF_hpde_fourier`: spatial Fourier identity for the
  kinetic PDE away from `m = 0`.
- `Papers.«arxiv-2501.02240».dualTransformF_flux_jump`: interface derivative jump
  `\eqref{derivate2}` for `dualTransformF`.

## Source correspondence

In `main.tex` (`\S4.1`):
`\eqref{fourierlaplace2}`--`\eqref{derivate2}`.
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

noncomputable section

private lemma norm_cexp_neg_mul (s t : ℝ) :
    ‖Complex.exp (-(s : ℂ) * (t : ℂ))‖ = Real.exp (-s * t) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]

private lemma integrableOn_laplace_const_mul {h : ℝ → ℂ} {s : ℝ} (c : ℂ)
    (hh : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (c * h t)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (hh.const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi

private lemma integrableOn_laplace_mul_const {B : ℝ → ℝ} {s c : ℝ}
    (hB : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * B t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (B t * c)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (hB.mul_const c) (fun _ _ ↦ by ring) measurableSet_Ioi

private lemma integral_ofReal_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) (g : α → ℝ) : c • ((∫ a, g a ∂μ : ℝ) : ℂ) = ∫ a, c • (g a : ℂ) ∂μ := by
  rw [integral_smul]; congr 1; exact (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := g)).symm

private def tentCutoff (δ m : ℝ) : ℝ := max 0 (1 - |m| / δ)

private lemma continuous_tentCutoff (δ : ℝ) : Continuous (tentCutoff δ) := by
  unfold tentCutoff; fun_prop

private lemma abs_tentCutoff_le_one {δ : ℝ} (hδ : 0 < δ) (m : ℝ) : |tentCutoff δ m| ≤ 1 := by
  rw [tentCutoff, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (by have := div_nonneg (abs_nonneg m) hδ.le; linarith)

private lemma tentCutoff_eq_zero_of_notMem {δ m : ℝ} (hδ : 0 < δ)
    (hm : m ∉ Set.Ioo (-δ) δ) : tentCutoff δ m = 0 := by
  have hge : δ ≤ |m| := by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
    rcases hm with h1 | h2
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2)
  exact max_eq_left (by have := (one_le_div hδ).mpr hge; linarith)

lemma tendsto_setIntegral_Ioo_initial {d : ℕ} {eps gamma mu : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f)
    (hf_int_m : ∀ t > 0, ∀ x v,
      Integrable (fun m : ℝ ↦ f t x v m) ∧ Integrable (fun m : ℝ ↦ |m| * |f t x v m|))
    (hinit_mom : ∀ x v, Tendsto (fun t : ℝ ↦ ∫ m, |m| * |f t x v m|) (𝓝[>] 0) (𝓝 0))
    (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ ∫ m in Set.Ioo (-δ) δ, f t x v m) (𝓝[>] 0) (𝓝 (rhoIn x)) := by
  have hphi := hf.initial_data x v (tentCutoff δ) (continuous_tentCutoff δ)
    ⟨1, abs_tentCutoff_le_one hδ⟩
  have h0 : tentCutoff δ 0 = 1 := by simp [tentCutoff]
  rw [h0, one_mul] at hphi
  have hrem : Tendsto (fun t : ℝ ↦ (∫ m in Set.Ioo (-δ) δ, f t x v m) -
      ∫ m, tentCutoff δ m * f t x v m) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa using (hinit_mom x v).const_mul δ⁻¹)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hint_phi : ∫ m, tentCutoff δ m * f t x v m =
        ∫ m in Set.Ioo (-δ) δ, tentCutoff δ m * f t x v m := by
      rw [← integral_indicator measurableSet_Ioo]; congr 1 with m
      by_cases hm : m ∈ Set.Ioo (-δ) δ <;> simp [hm, tentCutoff_eq_zero_of_notMem hδ]
    have hint_mul : Integrable (fun m ↦ tentCutoff δ m * f t x v m) :=
      (hf_int_m t ht x v).1.bdd_mul (continuous_tentCutoff δ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun m ↦ by
          simpa [Real.norm_eq_abs] using abs_tentCutoff_le_one hδ m)
    rw [hint_phi, ← integral_sub (hf_int_m t ht x v).1.integrableOn hint_mul.integrableOn,
      norm_norm]
    calc ‖∫ m in Set.Ioo (-δ) δ, (f t x v m - tentCutoff δ m * f t x v m)‖
        ≤ ∫ m in Set.Ioo (-δ) δ, ‖f t x v m - tentCutoff δ m * f t x v m‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ m in Set.Ioo (-δ) δ, δ⁻¹ * (|m| * |f t x v m|) := by
          refine setIntegral_mono_on ((hf_int_m t ht x v).1.sub hint_mul).integrableOn.norm
            ((hf_int_m t ht x v).2.const_mul δ⁻¹).integrableOn measurableSet_Ioo fun m hm ↦ ?_
          have hsub : 1 - tentCutoff δ m ≤ |m| / δ := by
            dsimp [tentCutoff]; linarith [le_max_right (0 : ℝ) (1 - |m| / δ)]
          have hnonneg : 0 ≤ 1 - tentCutoff δ m := by
            have hle := abs_tentCutoff_le_one hδ m
            dsimp [tentCutoff] at hle ⊢
            rw [abs_of_nonneg (le_max_left (0 : ℝ) _)] at hle; linarith
          rw [Real.norm_eq_abs, show f t x v m - tentCutoff δ m * f t x v m =
            (1 - tentCutoff δ m) * f t x v m by ring, abs_mul, abs_of_nonneg hnonneg]
          calc (1 - tentCutoff δ m) * |f t x v m|
              ≤ (|m| / δ) * |f t x v m| := mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
            _ = δ⁻¹ * (|m| * |f t x v m|) := by ring
      _ = δ⁻¹ * ∫ m in Set.Ioo (-δ) δ, |m| * |f t x v m| := integral_const_mul _ _
      _ ≤ δ⁻¹ * ∫ m, |m| * |f t x v m| :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral (hf_int_m t ht x v).2
            (Filter.Eventually.of_forall fun m ↦ by positivity)) (inv_nonneg.mpr hδ.le)
  simpa using hphi.add hrem

lemma integral_tumbling_physFourier {d : ℕ} [NeZero d] {xi : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (htumb_fubini_x : ∀ t > 0, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (VelocitySpace d × ℝ) ↦
        Complex.exp (-((⟪p.1, xi⟫ : ℂ) * Complex.I)) •
          ((tumblingRate p.2.2 * f t p.1 p.2.1 p.2.2 : ℝ) : ℂ))
      (volume.prod ((velocityMeasure d).prod volume)))
    (hf_hat_int_m : ∀ t > 0, ∀ w,
      Integrable (fun m : ℝ ↦ physFourier (fun x ↦ f t x w m) xi) volume)
    {t : ℝ} (ht : 0 < t) :
    (∫ z : VelocitySpace d × ℝ,
      ((tumblingRate z.2 : ℂ) * physFourier (fun x ↦ f t x z.1 z.2) xi)
      ∂((velocityMeasure d).prod volume)) =
    ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), physFourier (fun x ↦ f t x w m) xi)
      ∂velocityMeasure d := by
  have hint_t : Integrable (fun z : VelocitySpace d × ℝ ↦
      (tumblingRate z.2 : ℂ) * physFourier (fun x ↦ f t x z.1 z.2) xi)
      ((velocityMeasure d).prod volume) :=
    (htumb_fubini_x t ht).integral_prod_right.congr (Filter.Eventually.of_forall fun z ↦
      physFourier_const_mul (tumblingRate z.2) (fun x ↦ f t x z.1 z.2) xi)
  rw [MeasureTheory.integral_prod _ hint_t]; congr 1 with w
  have hint_mw : Integrable
      (fun m : ℝ ↦ (tumblingRate m : ℂ) * physFourier (fun x ↦ f t x w m) xi) volume := by
    refine (hf_hat_int_m t ht w).norm.mono'
      ((Complex.measurable_ofReal.comp measurable_tumblingRate).aestronglyMeasurable.mul
        (hf_hat_int_m t ht w).aestronglyMeasurable) (Filter.Eventually.of_forall fun m ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tumblingRate_nonneg m)]
    exact mul_le_of_le_one_left (norm_nonneg _) (tumblingRate_le_one m)
  rw [← integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hint_mw]
  have hIoi : ∫ m in Set.Ioi (0 : ℝ), (tumblingRate m : ℂ) * physFourier (fun x ↦ f t x w m) xi =
      ∫ m in Set.Ioi (0 : ℝ), physFourier (fun x ↦ f t x w m) xi :=
    setIntegral_congr_fun measurableSet_Ioi fun m hm ↦ by
      simp [tumblingRate_of_nonneg (le_of_lt hm)]
  have hcompl : ∫ m in (Set.Ioi (0 : ℝ))ᶜ,
      (tumblingRate m : ℂ) * physFourier (fun x ↦ f t x w m) xi = 0 := by
    rw [Set.compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
      setIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0) fun m hm ↦ by
        simp [tumblingRate_of_neg hm], integral_zero]
  rw [hIoi, hcompl, add_zero]

lemma tumbling_fourier_swap {d : ℕ} [NeZero d] {xi : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (htumb_fubini_x : ∀ t > 0, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × (VelocitySpace d × ℝ) ↦
        Complex.exp (-((⟪p.1, xi⟫ : ℂ) * Complex.I)) •
          ((tumblingRate p.2.2 * f t p.1 p.2.1 p.2.2 : ℝ) : ℂ))
      (volume.prod ((velocityMeasure d).prod volume)))
    (hf_hat_int_m : ∀ t > 0, ∀ w,
      Integrable (fun m : ℝ ↦ physFourier (fun x ↦ f t x w m) xi) volume)
    {t : ℝ} (ht : 0 < t) :
    physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
      tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi =
    ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), physFourier (fun x ↦ f t x w m) xi)
      ∂velocityMeasure d := by
  rw [physFourier_def]
  have hsmul :
      (∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) •
          ((∫ z : VelocitySpace d × ℝ, tumblingRate z.2 * f t x z.1 z.2
            ∂((velocityMeasure d).prod volume) : ℝ) : ℂ)) =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ z : VelocitySpace d × ℝ,
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • ((tumblingRate z.2 * f t x z.1 z.2 : ℝ) : ℂ)
        ∂((velocityMeasure d).prod volume) := by
    congr 1 with x; exact integral_ofReal_smul _ _
  rw [hsmul, MeasureTheory.integral_integral_swap (htumb_fubini_x t ht)]
  have hcongr :
      (∫ z : VelocitySpace d × ℝ, (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) •
          ((tumblingRate z.2 * f t x z.1 z.2 : ℝ) : ℂ)) ∂((velocityMeasure d).prod volume)) =
      ∫ z : VelocitySpace d × ℝ, ((tumblingRate z.2 : ℂ) * physFourier (fun x ↦ f t x z.1 z.2) xi)
        ∂((velocityMeasure d).prod volume) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact physFourier_const_mul (tumblingRate z.2) (fun x ↦ f t x z.1 z.2) xi
  rw [hcongr, integral_tumbling_physFourier htumb_fubini_x hf_hat_int_m ht]

lemma tendsto_dualTransformF_zero_of_pointwise {d : ℕ} {s : ℝ}
    {xi : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hreg : KineticTransformRegularity s xi f)
    {v : VelocitySpace d} {L : Filter ℝ} [L.IsCountablyGenerated]
    (hpt : ∀ t > 0, ∀ x, Tendsto (fun m ↦ f t x v m) L (𝓝 0)) :
    Tendsto (fun m ↦ dualTransformF f s xi v m) L (𝓝 0) := by
  obtain ⟨B0, hB0_int, hB0_lap, _, hf_bound⟩ := hreg.hB0_dom
  have hdom : Tendsto (fun m ↦ ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (fun x ↦ f t x v m) xi) L
      (𝓝 (∫ _t in Set.Ioi (0 : ℝ), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.exp (-s * t) * ∫ x, B0 t x)
      (Filter.Eventually.of_forall fun m ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(s : ℂ) * (t : ℂ))).aestronglyMeasurable.mul (hreg.hf_hat_meas v m))
      (Filter.Eventually.of_forall fun m ↦
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_) hB0_lap ?_
    · rw [norm_mul, norm_cexp_neg_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_physFourier_le_bound (hB0_int t ht) (hreg.hf_meas t ht v m)
          (fun x ↦ hf_bound t ht x v m) xi) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : Complex.exp (-(s : ℂ) * (t : ℂ)) * (0 : ℂ) = 0 := by simp
      rw [← h0]; refine Tendsto.const_mul _ ?_
      exact tendsto_physFourier_zero_of_dom xi
        (Filter.Eventually.of_forall fun m ↦ hreg.hf_meas t ht v m)
        (Filter.Eventually.of_forall fun m x ↦ hf_bound t ht x v m)
        (hB0_int t ht) (hpt t ht)
  simpa [dualTransformF_def, timeLaplace_def] using hdom

/-- Continuity of `m ↦ physFourier (fun x ↦ f t x v m) xi` at `m = 0` for fixed `t > 0`. -/
lemma continuousAt_physFourier_m_zero {d : ℕ} {eps gamma mu s : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) {t : ℝ} (ht : 0 < t) (v : VelocitySpace d) :
    ContinuousAt (fun m ↦ physFourier (fun x ↦ f t x v m) xi) 0 := by
  let e : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))
  have he_cont : Continuous e := by fun_prop
  obtain ⟨B0, hB0_int, _, _, hf_bound⟩ := hreg.hB0_dom
  refine tendsto_integral_filter_of_dominated_convergence (B0 t)
    (Filter.Eventually.of_forall fun m ↦ he_cont.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hreg.hf_meas t ht v m)))
    (Filter.Eventually.of_forall fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (hB0_int t ht) ?_
  · simp only [norm_smul, norm_cexp_neg_inner, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hf_bound t ht x v m
  · filter_upwards with x
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (continuousAt_iff_punctured_nhds.mpr ?_)).const_smul _
    rw [← Set.Iio_union_Ioi, nhdsWithin_union]
    exact (hf.continuous_m_zero t ht x v).2.sup (hf.continuous_m_zero t ht x v).1

/-- Continuity of `m ↦ dualTransformF f s xi v m` at `m = 0`. -/
lemma continuousAt_dualTransformF_zero {d : ℕ} {eps gamma mu s : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) (v : VelocitySpace d) :
    ContinuousAt (fun m ↦ dualTransformF f s xi v m) 0 := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ))
  have hw_cont : Continuous w := by fun_prop
  obtain ⟨B0, hB0_int, hB0_lap, _, hf_bound⟩ := hreg.hB0_dom
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ Real.exp (-s * t) * ∫ x, B0 t x)
    (Filter.Eventually.of_forall fun m ↦ hw_cont.aestronglyMeasurable.mul (hreg.hf_hat_meas v m))
    (Filter.Eventually.of_forall fun m ↦
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_) hB0_lap ?_
  · rw [norm_mul, norm_cexp_neg_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_physFourier_le_bound (hB0_int t ht) (hreg.hf_meas t ht v m)
        (fun x ↦ hf_bound t ht x v m) xi) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Tendsto.const_mul _ (continuousAt_physFourier_m_zero hf xi hreg ht v)

lemma dualTransformF_hpde_fourier {d : ℕ} {eps gamma mu s : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f)
    {t : ℝ} (ht : 0 < t) (v : VelocitySpace d) {m : ℝ} (hm : m ≠ 0) :
    physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi +
      ((eps ^ gamma * driftFn m : ℝ) : ℂ) *
        physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi -
      ((eps ^ (1 + mu) : ℝ) : ℂ) *
        physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi -
      ((eps : ℝ) : ℂ) * Complex.I * (⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℂ) *
        physFourier (fun x ↦ f t x v m) xi -
      ((tumblingRate m : ℝ) : ℂ) * physFourier (fun x ↦ f t x v m) xi = 0 := by
  obtain ⟨B0, hB0_int, _, _, hf_bound⟩ := hreg.hB0_dom
  obtain ⟨Bt, hBt_int, hdt_bound⟩ := hreg.hBt_loc t ht
  obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
  obtain ⟨Bm2, hBm2_int, hdm2_bound⟩ := hreg.hBm2_loc t ht
  have hf_int := integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v m)
    (fun x ↦ hf_bound t ht x v m)
  have hgrad_v_int : Integrable
      (fun x ↦ (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d))) :=
    (ContinuousLinearMap.apply ℝ ℝ (v : EuclideanSpace ℝ (Fin d))).integrable_comp
      (hreg.hgrad_int t ht v m hm)
  have hpde0 : ∀ x,
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
        (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m -
        eps ^ (1 + mu) * deriv (fun u ↦ f u x v m) t -
        eps * (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d)) -
        tumblingRate m * f t x v m = 0 := fun x ↦ by linear_combination -(hf.pde t ht x v m hm)
  have hfourier0 : physFourier (fun x ↦
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
        (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m -
        eps ^ (1 + mu) * deriv (fun u ↦ f u x v m) t -
        eps * (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d)) -
        tumblingRate m * f t x v m) xi = 0 := by simp_rw [hpde0]; exact physFourier_zero xi
  have h1 : Integrable (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) :=
    integrable_of_abs_le hBm2_int (hreg.hdm2_meas t ht v m hm)
      (fun x ↦ hdm2_bound x v m hm)
  have h2 : Integrable (fun x ↦ (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m) :=
    (integrable_of_abs_le hBm1_int (hreg.hdm1_meas t ht v m hm)
      (fun x ↦ hdm1_bound x v m hm)).const_mul (eps ^ gamma * driftFn m)
  have h3 : Integrable (fun x ↦ eps ^ (1 + mu) * deriv (fun u ↦ f u x v m) t) :=
    (integrable_of_abs_le hBt_int (hreg.hdt_meas t ht v m hm)
      (fun x ↦ hdt_bound t ⟨by linarith, by linarith⟩ x v m hm)).const_mul
      (eps ^ (1 + mu))
  have h12 : Integrable (fun x ↦
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
        (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m) := h1.add h2
  have h123 : Integrable (fun x ↦
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
        (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m -
        eps ^ (1 + mu) * deriv (fun u ↦ f u x v m) t) := h12.sub h3
  have h1234 : Integrable (fun x ↦
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
        (eps ^ gamma * driftFn m) * deriv (fun m' ↦ f t x v m') m -
        eps ^ (1 + mu) * deriv (fun u ↦ f u x v m) t -
        eps * (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d))) :=
    h123.sub (hgrad_v_int.const_mul eps)
  rw [physFourier_sub h1234 (hf_int.const_mul (tumblingRate m)),
    physFourier_sub h123 (hgrad_v_int.const_mul eps),
    physFourier_sub h12 h3, physFourier_add h1 h2,
    physFourier_const_mul, physFourier_const_mul, physFourier_const_mul, physFourier_const_mul,
    physFourier_fderiv_apply hf_int
      (fun x ↦ hf.hasGrad_x t ht x v m hm) (hreg.hgrad_int t ht v m hm)] at hfourier0
  linear_combination hfourier0

private lemma dualTransformF_flux_jump_at_time {d : ℕ} {eps gamma mu s : ℝ} (heps : 0 < eps)
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) (v : VelocitySpace d)
    (hhatFm1_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ physFourier (fun x ↦ deriv (fun m'' ↦ f t x v m'') m') xi)
        (physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi) m)
    (hdrift_meas : Measurable driftFn) (hdrift_abs : ∀ m, |driftFn m| = 1) :
    let hatF := fun t v m ↦ physFourier (fun x ↦ f t x v m) xi
    let hatFt := fun t v m ↦ physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi
    let hatFm1 := fun t v m ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi
    let cxv : ℂ := ((eps : ℝ) : ℂ) * Complex.I * (⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℂ)
    ∀ t > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * ((eps ^ gamma : ℝ) : ℂ) * hatF t v 0 +
        physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
          tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi =
        ((eps ^ (1 + mu) : ℝ) : ℂ) * (∫ m in Set.Ioo (-δ) δ, hatFt t v m) +
          ∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m -
            ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m +
            ((tumblingRate m : ℝ) : ℂ) * hatF t v m) := by
  intro hatF hatFt hatFm1 cxv t ht δ hδ
  obtain ⟨B0, hB0_int, _, _, hf_bound⟩ := hreg.hB0_dom
  obtain ⟨Bt, hBt_int, hdt_bound⟩ := hreg.hBt_loc t ht
  obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
  obtain ⟨Bm2, hBm2_int, hdm2_bound⟩ := hreg.hBm2_loc t ht
  have hhatF_norm : ∀ m, ‖hatF t v m‖ ≤ ∫ x, B0 t x := fun m ↦
    norm_physFourier_le_bound (hB0_int t ht) (hreg.hf_meas t ht v m)
      (fun x ↦ hf_bound t ht x v m) xi
  have hhatFt_norm : ∀ m, m ≠ 0 → ‖hatFt t v m‖ ≤ ∫ x, Bt x := fun m hm ↦
    norm_physFourier_le_bound hBt_int (hreg.hdt_meas t ht v m hm)
      (fun x ↦ hdt_bound t ⟨by linarith, by linarith⟩ x v m hm) xi
  have hhatFm1_norm : ∀ m, m ≠ 0 → ‖hatFm1 t v m‖ ≤ ∫ x, Bm1 x := fun m hm ↦
    norm_physFourier_le_bound hBm1_int (hreg.hdm1_meas t ht v m hm)
      (fun x ↦ hdm1_bound x v m hm) xi
  let e : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))
  let hatFm2 := fun t v m ↦
    physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi
  have hhatFm2_norm : ∀ m, m ≠ 0 → ‖hatFm2 t v m‖ ≤ ∫ x, Bm2 x := fun m hm ↦
    norm_physFourier_le_bound hBm2_int (hreg.hdm2_meas t ht v m hm)
      (fun x ↦ hdm2_bound x v m hm) xi
  have he_cont : Continuous e := by fun_prop
  have hflux_hat : Tendsto (fun η : ℝ ↦ (hatFm1 t v η - hatFm1 t v (-η)) +
      2 * ((eps ^ gamma : ℝ) : ℂ) * hatF t v 0) (𝓝[>] 0)
      (𝓝 (-physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
        tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi)) := by
    have hdom : Tendsto (fun η : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), e x •
          (((deriv (fun m' ↦ f t x v m') η - deriv (fun m' ↦ f t x v m') (-η)) +
            2 * eps ^ gamma * f t x v 0 : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ x : EuclideanSpace ℝ (Fin d), e x •
            ((-(∫ z : VelocitySpace d × ℝ, tumblingRate z.2 * f t x z.1 z.2
              ∂((velocityMeasure d).prod volume)) : ℝ) : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ 2 * Bm1 x + 2 * eps ^ gamma * B0 t x)
        ?_ ?_ ((hBm1_int.const_mul 2).add ((hB0_int t ht).const_mul (2 * eps ^ gamma))) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
        exact he_cont.aestronglyMeasurable.smul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (((hreg.hdm1_meas t ht v η (ne_of_gt hη.1)).sub
            (hreg.hdm1_meas t ht v (-η) (neg_ne_zero.mpr (ne_of_gt hη.1)))).add
            ((hreg.hf_meas t ht v 0).const_mul (2 * eps ^ gamma))))
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
        refine Filter.Eventually.of_forall fun x ↦ ?_
        simp only [e, norm_smul, norm_cexp_neg_inner, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hb1 := hdm1_bound x v η (ne_of_gt hη.1)
        have hb2 := hdm1_bound x v (-η) (neg_ne_zero.mpr (ne_of_gt hη.1))
        have hb3 := hf_bound t ht x v 0
        have htri1 := abs_add_le
          (deriv (fun m' ↦ f t x v m') η - deriv (fun m' ↦ f t x v m') (-η))
          (2 * eps ^ gamma * f t x v 0)
        have htri2 := abs_sub (deriv (fun m' ↦ f t x v m') η)
          (deriv (fun m' ↦ f t x v m') (-η))
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * eps ^ gamma)] at htri1
        calc |(deriv (fun m' ↦ f t x v m') η - deriv (fun m' ↦ f t x v m') (-η)) +
                2 * eps ^ gamma * f t x v 0|
            ≤ |deriv (fun m' ↦ f t x v m') η| + |deriv (fun m' ↦ f t x v m') (-η)| +
                2 * eps ^ gamma * |f t x v 0| := by linarith
          _ ≤ 2 * Bm1 x + 2 * eps ^ gamma * B0 t x := by
              have hbm : 2 * eps ^ gamma * |f t x v 0| ≤ 2 * eps ^ gamma * B0 t x := by gcongr
              linarith
      · filter_upwards with x
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hf.flux_jump t ht x v)).const_smul _
    have hneg_eq : (∫ x : EuclideanSpace ℝ (Fin d), e x •
          ((-(∫ z : VelocitySpace d × ℝ, tumblingRate z.2 * f t x z.1 z.2
            ∂((velocityMeasure d).prod volume)) : ℝ) : ℂ)) =
        -physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
          tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi := by
      rw [physFourier_def, ← integral_neg]; congr 1 with x; simp [e]
    rw [hneg_eq] at hdom
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    have h1 : Integrable (fun x ↦ deriv (fun m' ↦ f t x v m') η) :=
      integrable_of_abs_le hBm1_int (hreg.hdm1_meas t ht v η (ne_of_gt hη.1))
        (fun x ↦ hdm1_bound x v η (ne_of_gt hη.1))
    have h2 : Integrable (fun x ↦ deriv (fun m' ↦ f t x v m') (-η)) :=
      integrable_of_abs_le hBm1_int
        (hreg.hdm1_meas t ht v (-η) (neg_ne_zero.mpr (ne_of_gt hη.1)))
        (fun x ↦ hdm1_bound x v (-η) (neg_ne_zero.mpr (ne_of_gt hη.1)))
    have h3 : Integrable (fun x ↦ 2 * eps ^ gamma * f t x v 0) :=
      (integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v 0)
        (fun x ↦ hf_bound t ht x v 0)).const_mul (2 * eps ^ gamma)
    have h12 : Integrable (fun x ↦
        deriv (fun m' ↦ f t x v m') η - deriv (fun m' ↦ f t x v m') (-η)) :=
      h1.sub h2
    change physFourier (fun x ↦ (deriv (fun m' ↦ f t x v m') η -
      deriv (fun m' ↦ f t x v m') (-η)) + 2 * eps ^ gamma * f t x v 0) xi = _
    rw [physFourier_add h12 h3, physFourier_sub h1 h2, physFourier_const_mul]
    simp [hatFm1, hatF]
  have hint_m2_Ioo : IntegrableOn (fun m ↦ hatFm2 t v m) (Set.Ioo (-δ) δ) :=
    integrableOn_Ioo_of_norm_le_ne_zero (hreg.hloc_meas_m t ht v).2.2.2 hhatFm2_norm
  have hftc_eq : ∀ η ∈ Set.Ioo (0 : ℝ) δ,
      (∫ m in η..δ, hatFm2 t v m) + (∫ m in (-δ)..(-η), hatFm2 t v m) =
        (hatFm1 t v δ - hatFm1 t v (-δ)) - (hatFm1 t v η - hatFm1 t v (-η)) := by
    intro η hη
    have hle1 : η ≤ δ := hη.2.le; have hle2 : -δ ≤ -η := neg_le_neg hη.2.le
    have hpos_int : ∫ m in η..δ, hatFm2 t v m = hatFm1 t v δ - hatFm1 t v η := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun m hm ↦ hhatFm1_deriv_m t ht v m
          (ne_of_gt (lt_of_lt_of_le hη.1 (Set.uIcc_of_le hle1 ▸ hm).1))) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle1,
        IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hint_m2_Ioo.mono_set fun m hm ↦ ⟨by linarith [hη.1, hm.1], hm.2⟩
    have hneg_int : ∫ m in (-δ)..(-η), hatFm2 t v m = hatFm1 t v (-η) - hatFm1 t v (-δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun m hm ↦ hhatFm1_deriv_m t ht v m
          (ne_of_lt (lt_of_le_of_lt (Set.uIcc_of_le hle2 ▸ hm).2 (neg_lt_zero.mpr hη.1)))) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle2]
      exact hint_m2_Ioo.mono_set fun m hm ↦ ⟨hm.1, by linarith [hm.2, hη.1]⟩
    rw [hpos_int, hneg_int]; ring
  have hdiff_lim : Tendsto
      (fun η : ℝ ↦ (hatFm1 t v δ - hatFm1 t v (-δ)) - (hatFm1 t v η - hatFm1 t v (-η)))
      (𝓝[>] 0) (𝓝 ((hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * ((eps ^ gamma : ℝ) : ℂ) * hatF t v 0 +
        physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
          tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi)) := by
    have hsub := (tendsto_const_nhds (x := (hatFm1 t v δ - hatFm1 t v (-δ)) +
      2 * ((eps ^ gamma : ℝ) : ℂ) * hatF t v 0)).sub hflux_hat
    rw [sub_neg_eq_add] at hsub
    exact hsub.congr' (Filter.Eventually.of_forall fun η ↦ by ring)
  have hm2_eq_diff : ∫ m in Set.Ioo (-δ) δ, hatFm2 t v m =
      (hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * ((eps ^ gamma : ℝ) : ℂ) * hatF t v 0 +
        physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
          tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi :=
    tendsto_nhds_unique ((tendsto_interval_split_Ioo hδ.1 hint_m2_Ioo).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ.1) fun η hη ↦ hftc_eq η hη)) hdiff_lim
  have hint_f_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
    (hreg.hloc_meas_m t ht v).1 (fun m _ ↦ hhatF_norm m)
  have hint_ft_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
    (hreg.hloc_meas_m t ht v).2.1 hhatFt_norm
  have hint_fm1_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
    (hreg.hloc_meas_m t ht v).2.2.1 hhatFm1_norm
  have hm2_ae : (fun m ↦ hatFm2 t v m) =ᶠ[ae (volume.restrict (Set.Ioo (-δ) δ))]
      fun m ↦ ((eps ^ (1 + mu) : ℝ) : ℂ) * hatFt t v m + (cxv * hatF t v m -
        ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m +
        ((tumblingRate m : ℝ) : ℂ) * hatF t v m) := by
    filter_upwards [ae_ne_zero_Ioo δ] with m hm
    dsimp [cxv, hatFm2, hatFt, hatF, hatFm1]
    linear_combination dualTransformF_hpde_fourier hf xi hreg ht v hm
  have hint_drift : IntegrableOn
      (fun m ↦ ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m) (Set.Ioo (-δ) δ) := by
    refine (hint_fm1_Ioo.norm.const_mul (eps ^ gamma)).mono'
      ((Complex.measurable_ofReal.comp (measurable_const.mul hdrift_meas)).aestronglyMeasurable.mul
        (hreg.hloc_meas_m t ht v).2.2.1.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (rpow_pos_of_pos heps gamma), hdrift_abs, mul_one]
  have hint_tumb : IntegrableOn
      (fun m ↦ ((tumblingRate m : ℝ) : ℂ) * hatF t v m) (Set.Ioo (-δ) δ) := by
    refine hint_f_Ioo.norm.mono'
      ((Complex.measurable_ofReal.comp measurable_tumblingRate).aestronglyMeasurable.mul
        (hreg.hloc_meas_m t ht v).1.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tumblingRate_nonneg m)]
    exact mul_le_of_le_one_left (norm_nonneg _) (tumblingRate_le_one m)
  have hint_rem : IntegrableOn (fun m ↦ cxv * hatF t v m -
      ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m +
      ((tumblingRate m : ℝ) : ℂ) * hatF t v m) (Set.Ioo (-δ) δ) :=
    ((hint_f_Ioo.const_mul _).sub hint_drift).add hint_tumb
  rw [← hm2_eq_diff, integral_congr_ae hm2_ae,
    integral_add (hint_ft_Ioo.const_mul ((eps ^ (1 + mu) : ℝ) : ℂ)) hint_rem, integral_const_mul]

private lemma integral_Ioo_driftFn_mul_hatFm1 {d : ℕ} {eps gamma mu s : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) (v : VelocitySpace d)
    (hhatF_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ physFourier (fun x ↦ f t x v m') xi)
        (physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi) m)
    (hdrift_meas : Measurable driftFn) (hdrift_abs : ∀ m, |driftFn m| = 1)
    {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∫ m in Set.Ioo (-δ) δ, ((driftFn m : ℝ) : ℂ) *
      physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi =
      physFourier (fun x ↦ f t x v δ) xi + physFourier (fun x ↦ f t x v (-δ)) xi -
        2 * physFourier (fun x ↦ f t x v 0) xi := by
  let hatF := fun m ↦ physFourier (fun x ↦ f t x v m) xi
  let hatFm1 := fun m ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi
  let g : ℝ → ℂ := fun m ↦ ((driftFn m : ℝ) : ℂ) * hatFm1 m
  obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
  have hhatFm1_norm : ∀ m, m ≠ 0 → ‖hatFm1 m‖ ≤ ∫ x, Bm1 x := fun m hm ↦
    norm_physFourier_le_bound hBm1_int (hreg.hdm1_meas t ht v m hm)
      (fun x ↦ hdm1_bound x v m hm) xi
  have hint_fm1_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
    (hreg.hloc_meas_m t ht v).2.2.1 hhatFm1_norm
  have hint_g : IntegrableOn g (Set.Ioo (-δ) δ) := by
    refine hint_fm1_Ioo.norm.mono'
      ((Complex.measurable_ofReal.comp hdrift_meas).aestronglyMeasurable.mul
        (hreg.hloc_meas_m t ht v).2.2.1.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hdrift_abs, one_mul]
  have hftc : ∀ η ∈ Set.Ioo (0 : ℝ) δ,
      (∫ m in η..δ, g m) + (∫ m in (-δ)..(-η), g m) =
        hatF δ + hatF (-δ) - (hatF η + hatF (-η)) := by
    intro η hη
    have hle1 : η ≤ δ := hη.2.le
    have hle2 : -δ ≤ -η := neg_le_neg hη.2.le
    have hcongr_pos : ∫ m in η..δ, g m = ∫ m in η..δ, hatFm1 m :=
      intervalIntegral.integral_congr fun m hm ↦ by
        have hm0 : 0 ≤ m := le_trans hη.1.le (Set.uIcc_of_le hle1 ▸ hm).1
        simp [g, driftFn_of_nonneg hm0]
    have hcongr_neg : ∫ m in (-δ)..(-η), g m = ∫ m in (-δ)..(-η), (-hatFm1 m) :=
      intervalIntegral.integral_congr fun m hm ↦ by
        have hm0 : m < 0 := lt_of_le_of_lt (Set.uIcc_of_le hle2 ▸ hm).2 (neg_lt_zero.mpr hη.1)
        simp [g, driftFn_of_neg hm0]
    have hpos_int : ∫ m in η..δ, hatFm1 m = hatF δ - hatF η := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun m hm ↦ hhatF_deriv_m t ht v m
          (ne_of_gt (lt_of_lt_of_le hη.1 (Set.uIcc_of_le hle1 ▸ hm).1))) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle1,
        IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hint_fm1_Ioo.mono_set fun m hm ↦ ⟨by linarith [hη.1, hm.1], hm.2⟩
    have hneg_int : ∫ m in (-δ)..(-η), (-hatFm1 m) = (-hatF (-η)) - (-hatF (-δ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun m hm ↦ (hhatF_deriv_m t ht v m
          (ne_of_lt (lt_of_le_of_lt (Set.uIcc_of_le hle2 ▸ hm).2 (neg_lt_zero.mpr hη.1)))).neg) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle2]
      exact (hint_fm1_Ioo.neg).mono_set fun m hm ↦ ⟨hm.1, by linarith [hm.2, hη.1]⟩
    rw [hcongr_pos, hcongr_neg, hpos_int, hneg_int]; ring
  have hcont0 : ContinuousAt hatF 0 := continuousAt_physFourier_m_zero hf xi hreg ht v
  have hneg0 : Tendsto (fun η : ℝ ↦ hatF (-η)) (𝓝[>] 0) (𝓝 (hatF 0)) := by
    have hneg_lim : Tendsto (fun η : ℝ ↦ -η) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    exact hcont0.tendsto.comp hneg_lim
  have hlim_rhs : Tendsto (fun η : ℝ ↦ hatF δ + hatF (-δ) - (hatF η + hatF (-η))) (𝓝[>] 0)
      (𝓝 (hatF δ + hatF (-δ) - 2 * hatF 0)) := by
    have hadd := (hcont0.tendsto.mono_left nhdsWithin_le_nhds).add hneg0
    simpa [two_mul] using (tendsto_const_nhds (x := hatF δ + hatF (-δ))).sub hadd
  exact tendsto_nhds_unique ((tendsto_interval_split_Ioo hδ hint_g).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun η hη ↦ hftc η hη)) hlim_rhs

private lemma aestronglyMeasurable_prod_of_continuous_snd_real {μ : Measure ℝ}
    {S : Set ℝ} {H : ℝ → ℝ → ℂ} (hmeas : ∀ y : ℝ, AEStronglyMeasurable (fun t ↦ H t y) μ)
    (hcont : ∀ᵐ t ∂μ, Continuous (H t)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.1 p.2) (μ.prod (volume.restrict S)) := by
  let gridPt : ℕ → ℤ → ℝ := fun n k ↦ (k : ℝ) / (2 : ℝ) ^ n
  let Hnk : ℕ → ℤ → ℝ → ℂ := fun n k ↦ (hmeas (gridPt n k)).mk (fun t ↦ H t (gridPt n k))
  let F : ℕ → ℝ × ℝ → ℂ := fun n ↦
    ∑ k ∈ Finset.Icc (-(n : ℤ) * (2 : ℤ) ^ n) ((n : ℤ) * (2 : ℤ) ^ n),
      (Prod.snd ⁻¹' Set.Ico (gridPt n k) (gridPt n (k + 1))).indicator (fun q ↦ Hnk n k q.1)
  have hF_sm : ∀ n, StronglyMeasurable (F n) := fun n ↦
    Finset.stronglyMeasurable_sum _ fun k _ ↦
      (((hmeas _).stronglyMeasurable_mk).comp_measurable measurable_fst).indicator
        (measurableSet_Ico.preimage measurable_snd)
  have hF_ae : ∀ᵐ p ∂(μ.prod (volume.restrict S)),
      Tendsto (fun n ↦ F n p) atTop (𝓝 (H p.1 p.2)) := by
    have hae_t : ∀ᵐ t ∂μ, Continuous (H t) ∧ ∀ n k, Hnk n k t = H t (gridPt n k) :=
      hcont.and (ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ (hmeas _).ae_eq_mk.symm)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_t] with p hp
    rcases hp with ⟨hp_cont, hp_eq⟩
    let N : ℕ := Nat.ceil |p.2| + 1
    have hp_lim : Tendsto (fun n : ℕ ↦ gridPt n (Int.floor ((2 : ℝ) ^ n * p.2)))
        atTop (𝓝 p.2) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlo : (Int.floor ((2 : ℝ) ^ n * p.2) : ℝ) ≤ (2 : ℝ) ^ n * p.2 := Int.floor_le _
      have hhi : (2 : ℝ) ^ n * p.2 < (Int.floor ((2 : ℝ) ^ n * p.2) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have h1 : gridPt n (Int.floor ((2 : ℝ) ^ n * p.2)) ≤ p.2 :=
        (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hlo)
      have h2 : p.2 - gridPt n (Int.floor ((2 : ℝ) ^ n * p.2)) < (1 / 2 : ℝ) ^ n := by
        refine lt_of_mul_lt_mul_right ?_ hpos.le
        have hmul : (p.2 - gridPt n (Int.floor ((2 : ℝ) ^ n * p.2))) * (2 : ℝ) ^ n =
            (2 : ℝ) ^ n * p.2 - (Int.floor ((2 : ℝ) ^ n * p.2) : ℝ) := by
          dsimp only [gridPt]; rw [sub_mul, div_mul_cancel₀ _ hpos.ne', mul_comm p.2]
        have hrhs : ((1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by
          rw [← mul_pow]; norm_num
        rw [hmul, hrhs]; linarith
      have hdist : |gridPt n (Int.floor ((2 : ℝ) ^ n * p.2)) - p.2| < (1 / 2 : ℝ) ^ n :=
        abs_sub_lt_iff.mpr ⟨by linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n], by linarith⟩
      rw [Real.dist_eq]
      exact hdist.trans (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hN₀)
    have hF_ev : ∀ᶠ n in atTop,
        F n p = H p.1 (gridPt n (Int.floor ((2 : ℝ) ^ n * p.2))) := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hn_le : |p.2| ≤ (n : ℝ) :=
        (Nat.le_ceil |p.2|).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn))
      have hlo_r : (((-(n : ℤ) * (2 : ℤ) ^ n : ℤ) : ℝ)) ≤ (2 : ℝ) ^ n * p.2 := by
        push_cast
        have := neg_le_of_abs_le hn_le
        nlinarith [pow_pos (zero_lt_two' ℝ) n]
      have hhi_lt : (2 : ℝ) ^ n * p.2 < (((n : ℤ) * (2 : ℤ) ^ n + 1 : ℤ) : ℝ) := by
        push_cast
        have := le_of_abs_le hn_le
        nlinarith [pow_pos (zero_lt_two' ℝ) n]
      have hmem : Int.floor ((2 : ℝ) ^ n * p.2) ∈
          Finset.Icc (-(n : ℤ) * (2 : ℤ) ^ n) ((n : ℤ) * (2 : ℤ) ^ n) :=
        Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo_r, Int.lt_add_one_iff.mp (Int.floor_lt.mpr hhi_lt)⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hin : p ∈ Prod.snd ⁻¹'
          Set.Ico (gridPt n (Int.floor ((2 : ℝ) ^ n * p.2)))
            (gridPt n (Int.floor ((2 : ℝ) ^ n * p.2) + 1)) := by
        refine ⟨(div_le_iff₀ hpos).mpr
          (by simpa [mul_comm] using Int.floor_le ((2 : ℝ) ^ n * p.2)), ?_⟩
        dsimp only [gridPt]
        rw [lt_div_iff₀ hpos]
        push_cast
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * p.2)]
      dsimp only [F]
      rw [Finset.sum_apply, Finset.sum_eq_single (Int.floor ((2 : ℝ) ^ n * p.2))]
      · simp [Set.indicator_of_mem hin, hp_eq]
      · intro k _ hk
        have hnot : p ∉ Prod.snd ⁻¹' Set.Ico (gridPt n k) (gridPt n (k + 1)) := by
          intro hpk
          have hfl : Int.floor ((2 : ℝ) ^ n * p.2) = k := by
            rw [Int.floor_eq_iff]
            have h1 := (div_le_iff₀ hpos).mp hpk.1
            have h2 := (lt_div_iff₀ hpos).mp hpk.2
            push_cast at h2
            exact ⟨by linarith, by linarith⟩
          exact hk hfl.symm
        simp [Set.indicator_of_notMem hnot]
      · intro habs; exact (habs hmem).elim
    exact ((hp_cont.tendsto p.2).comp hp_lim).congr' (hF_ev.mono fun _ h ↦ h.symm)
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF_sm n).aestronglyMeasurable) hF_ae

/-- Interface derivative jump `\eqref{derivate2}` for `dualTransformF` across `m = 0`. -/
lemma dualTransformF_flux_jump {d : ℕ} [NeZero d] {eps gamma mu s : ℝ} (heps : 0 < eps)
    (hs : 0 < s) {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) :
    let F : VelocitySpace d → ℝ → ℂ := fun v m ↦ dualTransformF f s xi v m
    ∀ v : VelocitySpace d,
      Tendsto (fun δ ↦ (deriv (F v) δ - deriv (F v) (-δ)) +
          2 * ((eps ^ gamma : ℝ) : ℂ) * F v 0) (𝓝[>] 0)
        (𝓝 (-(((eps ^ (1 + mu) : ℝ) : ℂ) * physFourier rhoIn xi +
          ∫ w : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), F w m) ∂velocityMeasure d))) := by
  intro F v
  let hatF := fun t v m ↦ physFourier (fun x ↦ f t x v m) xi
  let hatFt := fun t v m ↦ physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi
  let hatFm1 := fun t v m ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi
  let hatFm2 := fun t v m ↦
    physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi
  let e : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ))
  let c_g : ℂ := ((eps ^ gamma : ℝ) : ℂ)
  let cxv : ℂ := ((eps : ℝ) : ℂ) * Complex.I * (⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℂ)
  have he_cont : Continuous e := by fun_prop
  obtain ⟨B0, hB0_int, hB0_lap, hB0_inf, hf_bound⟩ := hreg.hB0_dom
  have hdrift_eq : driftFn = fun m : ℝ ↦ if m ∈ Set.Ici (0 : ℝ) then (1 : ℝ) else -1 := by
    ext m; exact driftFn_def m
  have hdrift_meas : Measurable driftFn :=
    hdrift_eq ▸ measurable_const.ite measurableSet_Ici measurable_const
  have hdrift_abs : ∀ m, |driftFn m| = 1 :=
    fun m ↦ by by_cases hm : 0 ≤ m <;> simp [driftFn_def, hm]
  have hhatF_norm : ∀ t > 0, ∀ v m, ‖hatF t v m‖ ≤ ∫ x, B0 t x := fun t ht v m ↦
    norm_physFourier_le_bound (hB0_int t ht) (hreg.hf_meas t ht v m)
      (fun x ↦ hf_bound t ht x v m) xi
  have hF_lap_int := fun v m ↦ integrableOn_laplace_of_bound (hreg.hf_hat_meas v m)
    hB0_lap (fun t ht ↦ hhatF_norm t ht v m)
  have hFm1_lap_int : ∀ v m, m ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * hatFm1 t v m)
        (Set.Ioi 0) := by
    intro v m hm
    obtain ⟨Bm1, hBm1_int, hBm1_lap, hdm1_bound⟩ := hreg.hBm1_dom |m| (abs_pos.mpr hm)
    refine integrableOn_laplace_of_bound (hreg.hdm1_hat_meas v m hm) hBm1_lap fun t ht ↦ ?_
    exact norm_physFourier_le_bound (hBm1_int t ht) (hreg.hdm1_meas t ht v m hm)
      (fun x ↦ hdm1_bound t ht x v m le_rfl) xi
  have hhatF_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ hatF t v m') (hatFm1 t v m) m := fun t ht v m hm ↦ by
    obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
    exact hasDerivAt_physFourier_param xi (isOpen_ne.mem_nhds hm)
      (Filter.Eventually.of_forall fun m' ↦ hreg.hf_meas t ht v m')
      (integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v m)
        (fun x ↦ hf_bound t ht x v m)) (hreg.hdm1_meas t ht v m hm)
      (fun x m' hm' ↦ (hf.hasDeriv2_m t ht x v m' hm').1)
      (fun x m' hm' ↦ hdm1_bound x v m' hm') hBm1_int
  have hhatFm1_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ hatFm1 t v m') (hatFm2 t v m) m := fun t ht v m hm ↦ by
    obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
    obtain ⟨Bm2, hBm2_int, hdm2_bound⟩ := hreg.hBm2_loc t ht
    exact hasDerivAt_physFourier_param xi (isOpen_ne.mem_nhds hm)
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hm) fun m' hm' ↦ hreg.hdm1_meas t ht v m' hm')
      (integrable_of_abs_le hBm1_int (hreg.hdm1_meas t ht v m hm)
        (fun x ↦ hdm1_bound x v m hm)) (hreg.hdm2_meas t ht v m hm)
      (fun x m' hm' ↦ (hf.hasDeriv2_m t ht x v m' hm').2)
      (fun x m' hm' ↦ hdm2_bound x v m' hm') hBm2_int
  have hF_deriv1 : ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ F v m') (timeLaplace (fun t ↦ hatFm1 t v m) s) m := fun v m hm ↦ by
    let η : ℝ := |m| / 2
    have hη : 0 < η := half_pos (abs_pos.mpr hm)
    obtain ⟨Bm1, hBm1_int, hBm1_lap, hdm1_bound⟩ := hreg.hBm1_dom η hη
    have hU : Metric.ball m η ∈ 𝓝 m := Metric.ball_mem_nhds m hη
    have hball : ∀ m' ∈ Metric.ball m η, η ≤ |m'| ∧ m' ≠ 0 := fun m' hm' ↦ by
      have hd : |m' - m| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hm'
      have habs : η ≤ |m'| := by
        have htri := abs_sub_abs_le_abs_sub m m'
        rw [abs_sub_comm] at htri
        change η ≤ |m'|
        linarith [show η = |m| / 2 from rfl]
      exact ⟨habs, abs_pos.mp (lt_of_lt_of_le hη habs)⟩
    have hd := hasDerivAt_timeLaplace_param hU
      (Filter.Eventually.of_forall fun m' ↦ hreg.hf_hat_meas v m') (hF_lap_int v m)
      ((hreg.hdm1_hat_meas v m hm).congr (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ (hhatF_deriv_m t ht v m hm).deriv.symm))
      (fun t ht m' hm' ↦ (hhatF_deriv_m t ht v m' (hball m' hm').2).differentiableAt)
      (fun t ht m' hm' ↦ by
        rw [(hhatF_deriv_m t ht v m' (hball m' hm').2).deriv]
        exact norm_physFourier_le_bound (hBm1_int t ht)
          (hreg.hdm1_meas t ht v m' (hball m' hm').2)
          (fun x ↦ hdm1_bound t ht x v m' (hball m' hm').1) xi) hBm1_lap
    have hcongr : timeLaplace (fun t ↦ deriv (fun m' ↦ hatF t v m') m) s =
        timeLaplace (fun t ↦ hatFm1 t v m) s := setIntegral_congr_fun measurableSet_Ioi
      fun t ht ↦ by dsimp only; rw [(hhatF_deriv_m t ht v m hm).deriv]
    rwa [hcongr] at hd
  have hF_deriv1_eq := fun v m hm ↦ (hF_deriv1 v m hm).deriv
  have hhatF_deriv_t : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun u ↦ hatF u v m) (hatFt t v m) t := fun t ht v m hm ↦ by
    obtain ⟨Bt, hBt_int, hdt_bound⟩ := hreg.hBt_loc t ht
    have hU : Set.Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    exact hasDerivAt_physFourier_param xi hU
      (Filter.eventually_of_mem hU fun u hu ↦ hreg.hf_meas u (by linarith [hu.1]) v m)
      (integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v m)
        (fun x ↦ hf_bound t ht x v m)) (hreg.hdt_meas t ht v m hm)
      (fun x u hu ↦ hf.hasDeriv_t u (by linarith [hu.1]) x v m hm)
      (fun x u hu ↦ hdt_bound u hu x v m hm) hBt_int
  have ht_congr_fn : ∀ t : ℝ, 0 < t →
      w t * physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
        tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi =
      ∫ z : VelocitySpace d × ℝ, w t * ((tumblingRate z.2 : ℂ) * hatF t z.1 z.2)
        ∂((velocityMeasure d).prod volume) := fun t ht ↦ by
    rw [tumbling_fourier_swap hreg.htumb_fubini_x hreg.hf_hat_int_m ht,
      ← integral_tumbling_physFourier hreg.htumb_fubini_x hreg.hf_hat_int_m ht,
      ← integral_const_mul]
  have htumb_dual_eq :
      timeLaplace (fun t ↦ physFourier (fun x ↦
        ∫ z : VelocitySpace d × ℝ, tumblingRate z.2 * f t x z.1 z.2
          ∂((velocityMeasure d).prod volume)) xi) s =
        ∫ wv : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), F wv m) ∂velocityMeasure d := by
    rw [timeLaplace_def, setIntegral_congr_fun measurableSet_Ioi ht_congr_fn,
      MeasureTheory.integral_integral_swap hreg.htumb_fubini_t,
      MeasureTheory.integral_prod _ hreg.htumb_fubini_t.integral_prod_right]
    refine integral_congr_ae ?_
    filter_upwards [hreg.htumb_fubini_t.integral_prod_right.prod_right_ae] with wv hwv
    rw [← integral_add_compl (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hwv]
    have hIoi : ∫ m in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ),
        w t * ((tumblingRate m : ℂ) * hatF t wv m) = ∫ m in Set.Ioi (0 : ℝ), F wv m :=
      setIntegral_congr_fun measurableSet_Ioi fun m hm ↦ by
        simp [w, tumblingRate_of_nonneg (le_of_lt hm), F, dualTransformF_def, timeLaplace_def, hatF]
    have hcompl : ∫ m in (Set.Ioi (0 : ℝ))ᶜ, ∫ t in Set.Ioi (0 : ℝ),
        w t * ((tumblingRate m : ℂ) * hatF t wv m) = 0 := by
      rw [Set.compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
        setIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0) fun m hm ↦ by
          simp [tumblingRate_of_neg hm], integral_zero]
    rw [hIoi, hcompl, add_zero]
  have hhatF_cont : ∀ t > 0, Continuous (hatF t v) := fun t ht ↦
    continuous_iff_continuousAt.mpr fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · exact continuousAt_physFourier_m_zero hf xi hreg ht v
      · exact (hhatF_deriv_m t ht v m hm).continuousAt
  have hjump_t : ∀ t > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * c_g * hatF t v 0 +
        physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
          tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi =
        ((eps ^ (1 + mu) : ℝ) : ℂ) * (∫ m in Set.Ioo (-δ) δ, hatFt t v m) +
          ((∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
            c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)) := by
    intro t ht δ hδ
    have hj0 := dualTransformF_flux_jump_at_time heps hf xi hreg v hhatFm1_deriv_m
      hdrift_meas hdrift_abs t ht δ hδ
    obtain ⟨Bm1, hBm1_int, hdm1_bound⟩ := hreg.hBm1_loc t ht
    have hhatFm1_norm : ∀ m, m ≠ 0 → ‖hatFm1 t v m‖ ≤ ∫ x, Bm1 x := fun m hm ↦
      norm_physFourier_le_bound hBm1_int (hreg.hdm1_meas t ht v m hm)
        (fun x ↦ hdm1_bound x v m hm) xi
    have hint_f_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
      (hreg.hloc_meas_m t ht v).1 (fun m _ ↦ hhatF_norm t ht v m)
    have hint_fm1_Ioo := integrableOn_Ioo_of_norm_le_ne_zero (δ := δ)
      (hreg.hloc_meas_m t ht v).2.2.1 hhatFm1_norm
    have hint_drift : IntegrableOn
        (fun m ↦ ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m) (Set.Ioo (-δ) δ) := by
      refine (hint_fm1_Ioo.norm.const_mul (eps ^ gamma)).mono'
        ((Complex.measurable_ofReal.comp
          (measurable_const.mul hdrift_meas)).aestronglyMeasurable.mul
          (hreg.hloc_meas_m t ht v).2.2.1.restrict)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (rpow_pos_of_pos heps gamma), hdrift_abs, mul_one]
    have hint_tumb : IntegrableOn
        (fun m ↦ ((tumblingRate m : ℝ) : ℂ) * hatF t v m) (Set.Ioo (-δ) δ) := by
      refine hint_f_Ioo.norm.mono'
        ((Complex.measurable_ofReal.comp measurable_tumblingRate).aestronglyMeasurable.mul
          (hreg.hloc_meas_m t ht v).1.restrict)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tumblingRate_nonneg m)]
      exact mul_le_of_le_one_left (norm_nonneg _) (tumblingRate_le_one m)
    have hint_cxv_tumb : IntegrableOn
        (fun m ↦ cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)
        (Set.Ioo (-δ) δ) :=
      (hint_f_Ioo.const_mul cxv).add hint_tumb
    have hsplit : ∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m -
          ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m +
          ((tumblingRate m : ℝ) : ℂ) * hatF t v m) =
        (∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m +
          ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
          ∫ m in Set.Ioo (-δ) δ, ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m := by
      have heq : (fun m ↦ cxv * hatF t v m - ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m +
          ((tumblingRate m : ℝ) : ℂ) * hatF t v m) = fun m ↦ (cxv * hatF t v m +
            ((tumblingRate m : ℝ) : ℂ) * hatF t v m) -
            ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m := funext fun _ ↦ by ring
      rw [heq]
      exact integral_sub hint_cxv_tumb hint_drift
    have hftc_drift : ∫ m in Set.Ioo (-δ) δ,
          ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m =
        c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0) := by
      have hcast_eq : (fun m : ℝ ↦ ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m) =
          fun m ↦ c_g * (((driftFn m : ℝ) : ℂ) * hatFm1 t v m) := funext fun m ↦ by
        dsimp [c_g]; push_cast; ring
      rw [hcast_eq, integral_const_mul,
        integral_Ioo_driftFn_mul_hatFm1 hf xi hreg v hhatF_deriv_m hdrift_meas hdrift_abs ht hδ.1]
    dsimp only [hatF, hatFt, hatFm1] at hj0 hsplit hftc_drift ⊢
    rw [hj0, hsplit, hftc_drift]
  let R_int : ℝ → ℝ → ℂ := fun δ t ↦
    ((eps ^ (1 + mu) * s : ℝ) : ℂ) * (∫ m in Set.Ioo (-δ) δ, hatF t v m) +
    ∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)
  let R : ℝ → ℝ → ℂ := fun δ t ↦ R_int δ t - c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)
  have hIoo_norm : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ‖∫ m in Set.Ioo (-δ) δ, hatF t v m‖ ≤ (∫ x, B0 t x) * (2 * δ) := fun δ hδ t ht ↦
    integral_Ioo_norm_le_of_ne_zero hδ.1 (hreg.hloc_meas_m t ht v).1 (fun m _ ↦ hhatF_norm t ht v m)
  have hIoo_rem_norm : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t > 0,
      ‖∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)‖ ≤
        ((eps * ‖xi‖ + 1) * ∫ x, B0 t x) * (2 * δ) := fun δ hδ t ht ↦ by
    refine integral_Ioo_norm_le_of_ne_zero hδ.1
      (((hreg.hloc_meas_m t ht v).1.const_mul _).add
        ((Complex.measurable_ofReal.comp measurable_tumblingRate).aestronglyMeasurable.mul
          (hreg.hloc_meas_m t ht v).1)) fun m _ ↦ ?_
    have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have hin : |⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| ≤ ‖xi‖ := by
      simpa [hv1] using abs_real_inner_le_norm xi (v : EuclideanSpace ℝ (Fin d))
    have ht1 := norm_add_le (cxv * hatF t v m) (((tumblingRate m : ℝ) : ℂ) * hatF t v m)
    simp only [cxv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_pos heps, abs_of_nonneg (tumblingRate_nonneg m)] at ht1
    have hb_in : eps * |⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| * ‖hatF t v m‖ ≤
        eps * ‖xi‖ * ∫ x, B0 t x :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin heps.le)
        (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hhatF_norm t ht v m) (by positivity))
    have hb_tu : tumblingRate m * ‖hatF t v m‖ ≤ 1 * ∫ x, B0 t x :=
      (mul_le_mul_of_nonneg_right (tumblingRate_le_one m) (norm_nonneg _)).trans
        (by gcongr; exact hhatF_norm t ht v m)
    linarith
  have hIoo_rem_meas : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      AEStronglyMeasurable (fun t : ℝ ↦
        ∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m))
        (volume.restrict (Set.Ioi 0)) := fun δ hδ ↦ by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ hatF p.1 v p.2)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-δ) δ))) :=
      aestronglyMeasurable_prod_of_continuous_snd_real (hreg.hf_hat_meas v)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hhatF_cont t ht)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        w p.1 * (cxv * hatF p.1 v p.2 + ((tumblingRate p.2 : ℝ) : ℂ) * hatF p.1 v p.2))
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-δ) δ))) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          (eps * ‖xi‖ + 1) * (Real.exp (-s * p.1) * ∫ x, B0 p.1 x))
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-δ) δ))) :=
        ((hB0_lap.const_mul (eps * ‖xi‖ + 1)).mul_prod
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))).congr
          (Filter.Eventually.of_forall fun p ↦ by simp)
      have htumb_m : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ((tumblingRate p.2 : ℝ) : ℂ))
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-δ) δ))) :=
        ((Complex.measurable_ofReal.comp
          measurable_tumblingRate).aestronglyMeasurable).comp_measurable measurable_snd
      refine hdom.mono'
        (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ w p.1).aestronglyMeasurable).mul
          ((hprod_meas.const_mul _).add (htumb_m.mul hprod_meas))) ?_
      have hp1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioi 0)).prod
          (volume.restrict (Set.Ioo (-δ) δ))), p.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hp1] with p hp
      rw [norm_mul, norm_cexp_neg_mul]
      have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have hin : |⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| ≤ ‖xi‖ := by
        simpa [hv1] using abs_real_inner_le_norm xi (v : EuclideanSpace ℝ (Fin d))
      have ht1 := norm_add_le (cxv * hatF p.1 v p.2) (((tumblingRate p.2 : ℝ) : ℂ) * hatF p.1 v p.2)
      simp only [cxv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos heps, abs_of_nonneg (tumblingRate_nonneg p.2)] at ht1
      have hbd : ‖cxv * hatF p.1 v p.2 + ((tumblingRate p.2 : ℝ) : ℂ) * hatF p.1 v p.2‖ ≤
          (eps * ‖xi‖ + 1) * ∫ x, B0 p.1 x := by
        have h1 : eps * |⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫| * ‖hatF p.1 v p.2‖ ≤
            eps * ‖xi‖ * ∫ x, B0 p.1 x :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hin heps.le)
            (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (hhatF_norm p.1 hp v p.2) (by positivity))
        have h2 : tumblingRate p.2 * ‖hatF p.1 v p.2‖ ≤ 1 * ∫ x, B0 p.1 x :=
          (mul_le_mul_of_nonneg_right (tumblingRate_le_one p.2) (norm_nonneg _)).trans
            (by gcongr; exact hhatF_norm p.1 hp v p.2)
        linarith
      calc Real.exp (-s * p.1) *
            ‖cxv * hatF p.1 v p.2 + ((tumblingRate p.2 : ℝ) : ℂ) * hatF p.1 v p.2‖
          ≤ Real.exp (-s * p.1) * ((eps * ‖xi‖ + 1) * ∫ x, B0 p.1 x) :=
            mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
        _ = (eps * ‖xi‖ + 1) * (Real.exp (-s * p.1) * ∫ x, B0 p.1 x) := by ring
    have hint_outer := hprod_int.integral_prod_left
    have heq_t : (fun t : ℝ ↦ ∫ m in Set.Ioo (-δ) δ,
          w t * (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) =
        fun t : ℝ ↦ w t * ∫ m in Set.Ioo (-δ) δ,
          (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m) :=
      funext fun t ↦ integral_const_mul _ _
    rw [heq_t] at hint_outer
    exact (TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff (s : ℂ)).mp
      (by simpa [w, mul_comm] using hint_outer.aestronglyMeasurable)
  have hIoo_rem_lap : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m))
        (Set.Ioi 0) := fun δ hδ ↦ by
    have hbd_lap : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-s * t) * (((eps * ‖xi‖ + 1) * ∫ x, B0 t x) * (2 * δ)))
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun (hB0_lap.const_mul ((eps * ‖xi‖ + 1) * (2 * δ)))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    exact integrableOn_laplace_of_bound (hIoo_rem_meas δ hδ) hbd_lap (hIoo_rem_norm δ hδ)
  have hl3 := integrableOn_laplace_const_mul (2 * c_g) (hF_lap_int v 0)
  have hl4 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
      physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
        tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi) (Set.Ioi 0) :=
    hreg.htumb_fubini_t.integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (ht_congr_fn t ht).symm)
  have hc_tail_lap : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        (c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0))) (Set.Ioi 0) := fun δ hδ ↦
    integrableOn_laplace_const_mul c_g (((hF_lap_int v δ).add (hF_lap_int v (-δ))).sub
      (integrableOn_laplace_const_mul 2 (hF_lap_int v 0)) |>.congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply, hatF]; ring) measurableSet_Ioi)
  have hR_int_lap : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * R_int δ t) (Set.Ioi 0) := by
    intro δ hδ
    have hr0 := integrableOn_laplace_const_mul ((eps ^ (1 + mu) * s : ℝ) : ℂ)
      (integrableOn_laplace_of_bound (hreg.hloc_meas_t v δ hδ.1).1
        (integrableOn_laplace_mul_const hB0_lap) (hIoo_norm δ hδ))
    exact (hr0.add (hIoo_rem_lap δ hδ)).congr_fun
      (fun _ _ ↦ by simp only [Pi.add_apply, R_int, hatF]; ring) measurableSet_Ioi
  have hR_int : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * R δ t) (Set.Ioi 0) :=
    fun δ hδ ↦ ((hR_int_lap δ hδ).sub (hc_tail_lap δ hδ)).congr_fun
      (fun _ _ ↦ by simp only [Pi.sub_apply, R]; ring) measurableSet_Ioi
  have hdelta_eq : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (deriv (F v) δ - deriv (F v) (-δ)) + 2 * c_g * F v 0 +
        ∫ wv : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), F wv m) ∂velocityMeasure d =
      -(((eps ^ (1 + mu) : ℝ) : ℂ) * physFourier rhoIn xi) + timeLaplace (R δ) s := by
    intro δ hδ
    have hderiv_Ioo : ∀ t > 0, HasDerivAt (fun u ↦ ∫ m in Set.Ioo (-δ) δ, hatF u v m)
          (∫ m in Set.Ioo (-δ) δ, hatFt t v m) t := fun t ht ↦ by
      obtain ⟨Bt, hBt_int, hdt_bound⟩ := hreg.hBt_loc t ht
      have hU : Set.Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Set.Ioo (-δ) δ)) (F := fun u m ↦ hatF u v m)
        (F' := fun u m ↦ hatFt u v m) hU
        (Filter.eventually_of_mem hU fun u hu ↦
          (hreg.hloc_meas_m u (by linarith [hu.1]) v).1.restrict)
        (integrableOn_Ioo_of_norm_le_ne_zero (hreg.hloc_meas_m t ht v).1
          (fun m _ ↦ hhatF_norm t ht v m)) (hreg.hloc_meas_m t ht v).2.1.restrict ?_
        (integrableOn_const (C := ∫ x, Bt x) (hs := measure_Ioo_lt_top.ne)) ?_).2
      · filter_upwards [ae_ne_zero_Ioo δ] with m hm u hu
        exact norm_physFourier_le_bound hBt_int
          (hreg.hdt_meas u (by linarith [hu.1]) v m hm)
          (fun x ↦ hdt_bound u hu x v m hm) xi
      · filter_upwards [ae_ne_zero_Ioo δ] with m hm u hu
        exact hhatF_deriv_t u (by linarith [hu.1]) v m hm
    have hinit_Ioo : Tendsto (fun t : ℝ ↦ ∫ m in Set.Ioo (-δ) δ, hatF t v m)
        (𝓝[>] 0) (𝓝 (physFourier rhoIn xi)) := by
      obtain ⟨G0, hG0_int, _, hG0_Ioo⟩ := hreg.hinit_dom
      have hswap_t : ∀ t > 0, ∫ m in Set.Ioo (-δ) δ, hatF t v m =
          ∫ x : EuclideanSpace ℝ (Fin d), e x • ((∫ m in Set.Ioo (-δ) δ, f t x v m : ℝ) : ℂ) := by
        intro t ht
        have hprod_c := integrable_cexp_inner_smul_prod (hreg.hloc_fubini_x t ht v δ hδ.1) xi
        have hswap := MeasureTheory.integral_integral_swap
          (f := fun x m ↦ e x • ((f t x v m : ℝ) : ℂ)) hprod_c
        simp only [hatF, physFourier_def]; rw [← hswap]
        congr 1 with x; exact (integral_ofReal_smul _ _).symm
      have hdom : Tendsto (fun t : ℝ ↦
          ∫ x : EuclideanSpace ℝ (Fin d), e x • ((∫ m in Set.Ioo (-δ) δ, f t x v m : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (physFourier rhoIn xi)) := by
        rw [physFourier_def]
        refine tendsto_integral_filter_of_dominated_convergence G0 ?_ ?_ hG0_int ?_
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact he_cont.aestronglyMeasurable.smul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              (hreg.hloc_fubini_x t ht.1 v δ hδ.1).integral_prod_left.aestronglyMeasurable)
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          refine Filter.Eventually.of_forall fun x ↦ ?_
          simp only [e, norm_smul, norm_cexp_neg_inner, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          exact hG0_Ioo t ht x v δ hδ.1 hδ.2
        · filter_upwards with x
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_setIntegral_Ioo_initial hf hreg.hf_int_m hreg.hinit_mom x v
              hδ.1)).const_smul _
      exact hdom.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hswap_t t ht).symm)
    have hIoo_lap_int := integrableOn_laplace_of_bound (hreg.hloc_meas_t v δ hδ.1).1
      (integrableOn_laplace_mul_const hB0_lap) (hIoo_norm δ hδ)
    have hIoo_inf :
        Tendsto (fun t : ℝ ↦ w t * ∫ m in Set.Ioo (-δ) δ, hatF t v m) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_B0 : Tendsto
          (fun t : ℝ ↦ (Real.exp (-s * t) * ∫ x, B0 t x) * (2 * δ)) atTop (𝓝 0) := by
        simpa using hB0_inf.mul_const (2 * δ)
      refine squeeze_zero_norm' ?_ hlim_B0
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [norm_norm, norm_mul, norm_cexp_neg_mul]
      calc Real.exp (-s * t) * ‖∫ m in Set.Ioo (-δ) δ, hatF t v m‖
          ≤ Real.exp (-s * t) * ((∫ x, B0 t x) * (2 * δ)) :=
            mul_le_mul_of_nonneg_left (hIoo_norm δ hδ t ht) (Real.exp_pos _).le
        _ = (Real.exp (-s * t) * ∫ x, B0 t x) * (2 * δ) := by ring
    have hl1 := hFm1_lap_int v δ (ne_of_gt hδ.1)
    have hl2 := hFm1_lap_int v (-δ) (neg_ne_zero.mpr (ne_of_gt hδ.1))
    have hl12 : IntegrableOn (fun t : ℝ ↦
        Complex.exp (-(s : ℂ) * (t : ℂ)) * (hatFm1 t v δ - hatFm1 t v (-δ))) (Set.Ioi 0) :=
      (hl1.sub hl2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply, hatFm1]; ring)
        measurableSet_Ioi
    have hl123 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * c_g * hatF t v 0)) (Set.Ioi 0) :=
      (hl12.add hl3).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply, hatF]; ring)
        measurableSet_Ioi
    have hr2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ((∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
          c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0))) (Set.Ioi 0) :=
      ((hIoo_rem_lap δ hδ).sub (hc_tail_lap δ hδ)).congr_fun
        (fun _ _ ↦ by simp only [Pi.sub_apply, hatF]; ring) measurableSet_Ioi
    have hIoo_t_lap_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        ∫ m in Set.Ioo (-δ) δ, hatFt t v m) (Set.Ioi 0) := by
      have heps_c : ((eps ^ (1 + mu) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos heps _).ne'
      have hcomb_lap : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
          ((hatFm1 t v δ - hatFm1 t v (-δ) + 2 * c_g * hatF t v 0 +
            physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
              tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi) -
            ((∫ m in Set.Ioo (-δ) δ,
              (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
              c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)))) (Set.Ioi 0) :=
        ((hl123.add hl4).sub hr2).congr_fun
          (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply, hatF, hatFm1]; ring)
          measurableSet_Ioi
      refine (integrableOn_laplace_const_mul ((eps ^ (1 + mu) : ℝ) : ℂ)⁻¹ hcomb_lap).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioi
      have hj := hjump_t t ht δ hδ
      dsimp only [hatF, hatFt, hatFm1] at hj ⊢
      have hm_eq : (((eps ^ (1 + mu) : ℝ) : ℂ)⁻¹ *
          ((hatFm1 t v δ - hatFm1 t v (-δ) + 2 * c_g * hatF t v 0 +
            physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
              tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi) -
            ((∫ m in Set.Ioo (-δ) δ,
              (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
              c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)))) =
          ∫ m in Set.Ioo (-δ) δ, hatFt t v m := by
        dsimp only [hatF, hatFt, hatFm1] at hj ⊢
        rw [hj]
        have hsum_sub : ∀ a b : ℂ, a + b - b = a := fun a b ↦ add_sub_cancel_right a b
        rw [hsum_sub, inv_mul_cancel_left₀ heps_c]
      rw [hm_eq]
    have hIoo_ibp : timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatFt t v m) s =
          (s : ℂ) * timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatF t v m) s -
            physFourier rhoIn xi := by
      have hcongr : timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatFt t v m) s =
          timeLaplace (deriv (fun u ↦ ∫ m in Set.Ioo (-δ) δ, hatF u v m)) s :=
        setIntegral_congr_fun measurableSet_Ioi
          fun t ht ↦ by dsimp only; rw [(hderiv_Ioo t ht).deriv]
      rw [hcongr, timeLaplace_deriv_eq (fun t ht ↦ (hderiv_Ioo t ht).differentiableAt)
          hIoo_lap_int ?_ hinit_Ioo hIoo_inf]
      exact hIoo_t_lap_int.congr_fun
        (fun t ht ↦ by dsimp only; rw [(hderiv_Ioo t ht).deriv]) measurableSet_Ioi
    have hlap_jump :
        timeLaplace (fun t ↦ (hatFm1 t v δ - hatFm1 t v (-δ)) + 2 * c_g * hatF t v 0 +
            physFourier (fun x ↦ ∫ z : VelocitySpace d × ℝ,
              tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume)) xi) s =
        timeLaplace (fun t ↦
          ((eps ^ (1 + mu) : ℝ) : ℂ) * (∫ m in Set.Ioo (-δ) δ, hatFt t v m) +
            ((∫ m in Set.Ioo (-δ) δ,
              (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
              c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0))) s :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by dsimp only; rw [hjump_t t ht δ hδ]
    have hr1 := integrableOn_laplace_const_mul ((eps ^ (1 + mu) : ℝ) : ℂ) hIoo_t_lap_int
    have hr0 := integrableOn_laplace_const_mul ((eps ^ (1 + mu) * s : ℝ) : ℂ) hIoo_lap_int
    rw [timeLaplace_add hl123 hl4, timeLaplace_add hl12 hl3, timeLaplace_sub hl1 hl2,
      timeLaplace_const_mul, ← hF_deriv1_eq v δ (ne_of_gt hδ.1),
      ← hF_deriv1_eq v (-δ) (neg_ne_zero.mpr (ne_of_gt hδ.1)),
      htumb_dual_eq, timeLaplace_add hr1 hr2, timeLaplace_const_mul, hIoo_ibp] at hlap_jump
    have hcast : ((eps ^ (1 + mu) : ℝ) : ℂ) *
          ((s : ℂ) * timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatF t v m) s) =
        ((eps ^ (1 + mu) * s : ℝ) : ℂ) *
          timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatF t v m) s := by push_cast; ring
    have hR_lap : timeLaplace (R δ) s = ((eps ^ (1 + mu) * s : ℝ) : ℂ) *
          timeLaplace (fun t ↦ ∫ m in Set.Ioo (-δ) δ, hatF t v m) s +
        timeLaplace (fun t ↦
          (∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
            c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)) s := by
      have heq_r : R δ = fun t ↦ ((eps ^ (1 + mu) * s : ℝ) : ℂ) *
            (∫ m in Set.Ioo (-δ) δ, hatF t v m) +
          ((∫ m in Set.Ioo (-δ) δ, (cxv * hatF t v m + ((tumblingRate m : ℝ) : ℂ) * hatF t v m)) -
            c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)) := funext fun t ↦ by
        dsimp [R, R_int]; ring
      rw [heq_r, timeLaplace_add hr0 hr2, timeLaplace_const_mul]
    rw [hR_lap]; dsimp [F, dualTransformF_def, hatF] at hlap_jump ⊢
    linear_combination hlap_jump + hcast
  let C : ℝ → ℝ := fun t ↦ (eps ^ (1 + mu) * s + eps * ‖xi‖ + 1) * (∫ x, B0 t x)
  have hC_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * C t) (Set.Ioi 0) := by
    have heq : (fun t : ℝ ↦ Real.exp (-s * t) * C t) =
        fun t : ℝ ↦ (eps ^ (1 + mu) * s + eps * ‖xi‖ + 1) *
          (Real.exp (-s * t) * ∫ x, B0 t x) := by ext t; dsimp [C]; ring
    rw [heq]; exact hB0_lap.const_mul _
  have hrem_int_tendsto : Tendsto (fun δ : ℝ ↦ timeLaplace (R_int δ) s) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_rhs : Tendsto (fun δ : ℝ ↦
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * C t) * (2 * δ)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun δ : ℝ ↦
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * C t) * (2 * δ) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    rw [timeLaplace_def, norm_norm]
    calc ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * R_int δ t‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(s : ℂ) * (t : ℂ)) * R_int δ t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * C t * (2 * δ) := by
          refine setIntegral_mono_on (hR_int_lap δ hδ).norm (hC_lap.mul_const (2 * δ))
            measurableSet_Ioi fun t ht ↦ ?_
          rw [norm_mul, norm_cexp_neg_mul]
          have h1 : ‖((eps ^ (1 + mu) * s : ℝ) : ℂ) * ∫ m in Set.Ioo (-δ) δ, hatF t v m‖ ≤
              (eps ^ (1 + mu) * s) * ((∫ x, B0 t x) * (2 * δ)) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (mul_pos (rpow_pos_of_pos heps _) hs)]
            exact mul_le_mul_of_nonneg_left (hIoo_norm δ hδ t ht) (by positivity)
          have hR_le : ‖R_int δ t‖ ≤ C t * (2 * δ) :=
            (norm_add_le _ _).trans ((add_le_add h1 (hIoo_rem_norm δ hδ t ht)).trans_eq
              (by dsimp [C]; ring))
          calc Real.exp (-s * t) * ‖R_int δ t‖
              ≤ Real.exp (-s * t) * (C t * (2 * δ)) :=
                mul_le_mul_of_nonneg_left hR_le (Real.exp_pos _).le
            _ = Real.exp (-s * t) * C t * (2 * δ) := by ring
      _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * C t) * (2 * δ) := integral_mul_const _ _
  have hcontF0 := continuousAt_dualTransformF_zero hf xi hreg v
  have htail_tendsto :
      Tendsto (fun δ : ℝ ↦ c_g * (F v δ + F v (-δ) - 2 * F v 0)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun δ : ℝ ↦ F v δ) (𝓝[>] 0) (𝓝 (F v 0)) :=
      hcontF0.tendsto.mono_left nhdsWithin_le_nhds
    have hn_neg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
    have hn : Tendsto (fun δ : ℝ ↦ F v (-δ)) (𝓝[>] 0) (𝓝 (F v 0)) :=
      hcontF0.tendsto.comp hn_neg
    have hsub : Tendsto (fun δ : ℝ ↦ F v δ + F v (-δ) - 2 * F v 0) (𝓝[>] 0) (𝓝 0) :=
      ((hp.add hn).sub (tendsto_const_nhds (x := 2 * F v 0))).trans_eq (by rw [two_mul, sub_self])
    simpa using hsub.const_mul c_g
  have hrem_tendsto : Tendsto (fun δ : ℝ ↦ timeLaplace (R δ) s) (𝓝[>] 0) (𝓝 0) := by
    have hev_R : (fun δ : ℝ ↦ timeLaplace (R δ) s) =ᶠ[𝓝[>] 0]
        fun δ : ℝ ↦ timeLaplace (R_int δ) s - c_g * (F v δ + F v (-δ) - 2 * F v 0) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hc := (hc_tail_lap δ hδ).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi
      have heq_tail : timeLaplace (fun t ↦ c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)) s =
          c_g * (F v δ + F v (-δ) - 2 * F v 0) := by
        have h12 : IntegrableOn (fun t : ℝ ↦
            Complex.exp (-(s : ℂ) * (t : ℂ)) * (hatF t v δ + hatF t v (-δ))) (Set.Ioi 0) :=
          ((hF_lap_int v δ).add (hF_lap_int v (-δ))).congr_fun
            (fun _ _ ↦ by simp only [Pi.add_apply, hatF]; ring) measurableSet_Ioi
        have h3 : IntegrableOn (fun t : ℝ ↦
            Complex.exp (-(s : ℂ) * (t : ℂ)) * (2 * hatF t v 0)) (Set.Ioi 0) :=
          integrableOn_laplace_const_mul 2 (hF_lap_int v 0)
        dsimp only [F, dualTransformF_def, hatF] at h12 h3 ⊢
        rw [timeLaplace_const_mul, timeLaplace_sub h12 h3,
          timeLaplace_add (hF_lap_int v δ) (hF_lap_int v (-δ)), timeLaplace_const_mul]
      rw [show R δ = fun t ↦ R_int δ t - c_g * (hatF t v δ + hatF t v (-δ) - 2 * hatF t v 0)
          from rfl, timeLaplace_sub (hR_int_lap δ hδ) hc, heq_tail]
    have hdiff : Tendsto (fun δ : ℝ ↦ timeLaplace (R_int δ) s -
        c_g * (F v δ + F v (-δ) - 2 * F v 0)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrem_int_tendsto.sub htail_tendsto
    exact hdiff.congr' (hev_R.mono fun _ h ↦ h.symm)
  have hlim_tot :
      Tendsto (fun δ : ℝ ↦ -(((eps ^ (1 + mu) : ℝ) : ℂ) * physFourier rhoIn xi) +
        timeLaplace (R δ) s) (𝓝[>] 0)
        (𝓝 (-(((eps ^ (1 + mu) : ℝ) : ℂ) * physFourier rhoIn xi))) := by
    simpa using (tendsto_const_nhds.add hrem_tendsto)
  have hev_eq :
      (fun δ : ℝ ↦ (deriv (F v) δ - deriv (F v) (-δ)) + 2 * c_g * F v 0) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ (-(((eps ^ (1 + mu) : ℝ) : ℂ) * physFourier rhoIn xi) + timeLaplace (R δ) s) -
        ∫ wv : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), F wv m) ∂velocityMeasure d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ; linear_combination hdelta_eq δ hδ
  convert (hlim_tot.sub_const
    (∫ wv : VelocitySpace d, (∫ m in Set.Ioi (0 : ℝ), F wv m) ∂velocityMeasure d)).congr'
    (hev_eq.mono fun _ h ↦ h.symm) using 2; ring

end

end Papers.arxiv_2501_02240
