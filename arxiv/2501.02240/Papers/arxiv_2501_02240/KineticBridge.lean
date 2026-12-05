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

public import Papers.arxiv_2501_02240.KineticFluxJump
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.StoneWeierstrass.ZeroLocus
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Rigorous Bridge from Kinetic PDE Solutions to Split Laplace–Fourier Formulas

Bridges `KineticSolution` under `KineticTransformRegularity` to `tildeHatFPlus`, `tildeHatFMinus`,
and `tildeHatRhoEps`, checks non-vacuity at `f = 0`, derives weighted `L^1` mass conservation for
`macroDensity`, and establishes weak space-time convergence from pointwise Laplace–Fourier limits.

## Main declarations

- `Papers.«arxiv-2501.02240».dualTransformF_eq_tildeHatF`: exact split-ODE reduction for `f`.
- `Papers.«arxiv-2501.02240».dualTransformRho_eq_tildeHatRhoEps`: `tildeHatRhoEps` bridge.
- `Papers.«arxiv-2501.02240».macroDensity_integrable_of_reg`,
  `Papers.«arxiv-2501.02240».macroDensity_fourier_aestronglyMeasurable`,
  `Papers.«arxiv-2501.02240».macroDensity_laplace_l1_eq`: `macroDensity` regularity and `L^1` law.
- `Papers.«arxiv-2501.02240».tendsto_spaceTime_integral_of_dualTransformRho_tendsto`: weak
  space-time convergence from pointwise Laplace–Fourier convergence and weighted `L^1` bounds.
- `Papers.«arxiv-2501.02240».kineticSolution_zero`,
  `Papers.«arxiv-2501.02240».kineticTransformRegularity_zero`,
  `Papers.«arxiv-2501.02240».dualTransformRho_zero_eq`: non-vacuity checks at `f = 0`.

## Source correspondence

In `main.tex` (`\S4.1`, Theorem 3.1): `\eqref{f+rhoin}`,
`\eqref{f-rhoin}`, `\eqref{transportrho}`, `\eqref{rhogamma<=0}`, and Laplace–Fourier inversion.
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

private lemma integrableOn_laplace_add {h₁ h₂ : ℝ → ℂ} {s : ℝ}
    (h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₁ t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₂ t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (h₁ t + h₂ t)) (Set.Ioi 0) :=
  (h1.add h2).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integrableOn_laplace_sub {h₁ h₂ : ℝ → ℂ} {s : ℝ}
    (h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₁ t) (Set.Ioi 0))
    (h2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₂ t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (h₁ t - h₂ t)) (Set.Ioi 0) :=
  (h1.sub h2).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma mem_ball_half_abs {m m' : ℝ} (hm : m ≠ 0) (hm' : m' ∈ Metric.ball m (|m| / 2)) :
    |m| / 2 ≤ |m'| ∧ m' ≠ 0 := by
  have hd : |m' - m| < |m| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hm'
  have htri := abs_sub_abs_le_abs_sub m m'; rw [abs_sub_comm] at htri
  exact ⟨by linarith, abs_pos.mp (lt_of_lt_of_le (half_pos (abs_pos.mpr hm)) (by linarith))⟩

private lemma isFiniteMeasure_velocityMeasure (d : ℕ) : IsFiniteMeasure (velocityMeasure d) := by
  by_cases hd : d = 0
  · subst hd; refine ⟨by rw [Set.univ_eq_empty_iff.mpr ⟨fun ⟨v, hv⟩ ↦ ?_⟩, measure_empty]; simp⟩
    simp [Subsingleton.elim v 0] at hv
  · have : NeZero d := ⟨hd⟩; infer_instance

private lemma physFourier_macroDensity_eq_prod {d : ℕ} {s : ℝ} {xi : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hreg : KineticTransformRegularity s xi f) {t : ℝ} (ht : 0 < t) :
    physFourier (macroDensity f t) xi =
      ∫ z : VelocitySpace d × ℝ, physFourier (fun x ↦ f t x z.1 z.2) xi
        ∂((velocityMeasure d).prod volume) := by
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  rw [physFourier_def]; simp_rw [macroDensity_def]
  have hsmul : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) •
          ((∫ wv : VelocitySpace d, (∫ m : ℝ, f t x wv m) ∂velocityMeasure d : ℝ) : ℂ)) =
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ z : VelocitySpace d × ℝ,
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • ((f t x z.1 z.2 : ℝ) : ℂ)
        ∂((velocityMeasure d).prod volume) := by
    congr 1 with x
    rw [← MeasureTheory.integral_prod (fun z : VelocitySpace d × ℝ ↦ f t x z.1 z.2)
      (hreg.hf_int_vm t ht x), ← integral_complex_ofReal, ← integral_smul]
  rw [hsmul, MeasureTheory.integral_integral_swap
    (integrable_cexp_inner_smul_prod (hreg.hfull_fubini_x t ht) xi)]; rfl

/-- Reduction of the spatial-Fourier and temporal-Laplace transform `dualTransformF` of a
`KineticSolution` to the explicit split ODE solutions `tildeHatFPlus` and `tildeHatFMinus`. -/
theorem dualTransformF_eq_tildeHatF {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) :
    ∀ v : VelocitySpace d,
      (∀ m ≥ 0,
        dualTransformF f s xi v m = tildeHatFPlus eps gamma mu s (physFourier rhoIn) xi v m) ∧
      (∀ m ≤ 0, dualTransformF f s xi v m =
        tildeHatFMinus eps gamma mu s (physFourier rhoIn) xi v m) := by
  let F : VelocitySpace d → ℝ → ℂ := fun v m ↦ dualTransformF f s xi v m
  let hatF : ℝ → VelocitySpace d → ℝ → ℂ := fun t v m ↦ physFourier (fun x ↦ f t x v m) xi
  let hatFt : ℝ → VelocitySpace d → ℝ → ℂ :=
    fun t v m ↦ physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi
  let hatFm1 : ℝ → VelocitySpace d → ℝ → ℂ :=
    fun t v m ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi
  let hatFm2 : ℝ → VelocitySpace d → ℝ → ℂ :=
    fun t v m ↦ physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ))
  obtain ⟨B0, hB0_int, hB0_lap, hB0_inf, hf_bound⟩ := hreg.hB0_dom
  have hhatF_norm : ∀ t > 0, ∀ v m, ‖hatF t v m‖ ≤ ∫ x, B0 t x := fun t ht v m ↦
    norm_physFourier_le_bound (hB0_int t ht) (hreg.hf_meas t ht v m)
      (fun x ↦ hf_bound t ht x v m) xi
  have hF_lap_int := fun v m ↦ integrableOn_laplace_of_bound (hreg.hf_hat_meas v m)
    hB0_lap (fun t ht ↦ hhatF_norm t ht v m)
  have hFt_lap_int : ∀ v m, m ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ w t * hatFt t v m) (Set.Ioi 0) := fun v m hm ↦ by
    obtain ⟨Bt, hBi, hBl, hbd⟩ := hreg.hBt_dom |m| (abs_pos.mpr hm)
    exact integrableOn_laplace_of_bound (hreg.hdt_hat_meas v m hm) hBl fun t ht ↦
      norm_physFourier_le_bound (hBi t ht) (hreg.hdt_meas t ht v m hm)
        (fun x ↦ hbd t ht t ⟨by linarith [Set.mem_Ioi.mp ht], by linarith⟩ x v m le_rfl) xi
  have hFm1_lap_int : ∀ v m, m ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ w t * hatFm1 t v m) (Set.Ioi 0) := fun v m hm ↦ by
    obtain ⟨Bm1, hBi, hBl, hbd⟩ := hreg.hBm1_dom |m| (abs_pos.mpr hm)
    exact integrableOn_laplace_of_bound (hreg.hdm1_hat_meas v m hm) hBl fun t ht ↦
      norm_physFourier_le_bound (hBi t ht) (hreg.hdm1_meas t ht v m hm)
        (fun x ↦ hbd t ht x v m le_rfl) xi
  have hFm2_lap_int : ∀ v m, m ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ w t * hatFm2 t v m) (Set.Ioi 0) := fun v m hm ↦ by
    obtain ⟨Bm2, hBi, hBl, hbd⟩ := hreg.hBm2_dom |m| (abs_pos.mpr hm)
    exact integrableOn_laplace_of_bound (hreg.hdm2_hat_meas v m hm) hBl fun t ht ↦
      norm_physFourier_le_bound (hBi t ht) (hreg.hdm2_meas t ht v m hm)
        (fun x ↦ hbd t ht x v m le_rfl) xi
  have hhatF_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ hatF t v m') (hatFm1 t v m) m := fun t ht v m hm ↦ by
    obtain ⟨_, hBi, hbd⟩ := hreg.hBm1_loc t ht
    exact hasDerivAt_physFourier_param xi (isOpen_ne.mem_nhds hm)
      (Filter.Eventually.of_forall fun m' ↦ hreg.hf_meas t ht v m')
      (integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v m)
        (fun x ↦ hf_bound t ht x v m)) (hreg.hdm1_meas t ht v m hm)
      (fun x m' hm' ↦ (hf.hasDeriv2_m t ht x v m' hm').1) (fun x m' hm' ↦ hbd x v m' hm') hBi
  have hhatFm1_deriv_m : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ hatFm1 t v m') (hatFm2 t v m) m := fun t ht v m hm ↦ by
    obtain ⟨_, hB1i, hbd1⟩ := hreg.hBm1_loc t ht
    obtain ⟨_, hB2i, hbd2⟩ := hreg.hBm2_loc t ht
    exact hasDerivAt_physFourier_param xi (isOpen_ne.mem_nhds hm)
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hm) fun m' hm' ↦ hreg.hdm1_meas t ht v m' hm')
      (integrable_of_abs_le hB1i (hreg.hdm1_meas t ht v m hm) (fun x ↦ hbd1 x v m hm))
      (hreg.hdm2_meas t ht v m hm) (fun x m' hm' ↦ (hf.hasDeriv2_m t ht x v m' hm').2)
      (fun x m' hm' ↦ hbd2 x v m' hm') hB2i
  have hF_deriv1 : ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ F v m') (timeLaplace (fun t ↦ hatFm1 t v m) s) m := fun v m hm ↦ by
    have hη : 0 < |m| / 2 := half_pos (abs_pos.mpr hm)
    obtain ⟨Bm1, hBi, hBl, hbd⟩ := hreg.hBm1_dom (|m| / 2) hη
    refine (hasDerivAt_timeLaplace_param (Metric.ball_mem_nhds m hη)
      (Filter.Eventually.of_forall fun m' ↦ hreg.hf_hat_meas v m') (hF_lap_int v m)
      ((hreg.hdm1_hat_meas v m hm).congr (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ (hhatF_deriv_m t ht v m hm).deriv.symm))
      (fun t ht m' hm' ↦
        (hhatF_deriv_m t ht v m' (mem_ball_half_abs hm hm').2).differentiableAt)
      (fun t ht m' hm' ↦ by
        have hmb := mem_ball_half_abs hm hm'; rw [(hhatF_deriv_m t ht v m' hmb.2).deriv]
        exact norm_physFourier_le_bound (hBi t ht) (hreg.hdm1_meas t ht v m' hmb.2)
          (fun x ↦ hbd t ht x v m' hmb.1) xi) hBl).congr_deriv
      (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        dsimp only; rw [(hhatF_deriv_m t ht v m hm).deriv])
  have hF_deriv2 : ∀ v m, m ≠ 0 →
      HasDerivAt (fun m' ↦ deriv (F v) m') (timeLaplace (fun t ↦ hatFm2 t v m) s) m :=
    fun v m hm ↦ by
      have hη : 0 < |m| / 2 := half_pos (abs_pos.mpr hm)
      obtain ⟨Bm2, hBi, hBl, hbd⟩ := hreg.hBm2_dom (|m| / 2) hη
      have hU : Metric.ball m (|m| / 2) ∈ 𝓝 m := Metric.ball_mem_nhds m hη
      refine ((hasDerivAt_timeLaplace_param hU
        (Filter.eventually_of_mem hU fun m' hm' ↦
          hreg.hdm1_hat_meas v m' (mem_ball_half_abs hm hm').2)
        (hFm1_lap_int v m hm) ((hreg.hdm2_hat_meas v m hm).congr (ae_restrict_of_forall_mem
          measurableSet_Ioi fun t ht ↦ (hhatFm1_deriv_m t ht v m hm).deriv.symm))
        (fun t ht m' hm' ↦
          (hhatFm1_deriv_m t ht v m' (mem_ball_half_abs hm hm').2).differentiableAt)
        (fun t ht m' hm' ↦ by
          have hmb := mem_ball_half_abs hm hm'; rw [(hhatFm1_deriv_m t ht v m' hmb.2).deriv]
          exact norm_physFourier_le_bound (hBi t ht) (hreg.hdm2_meas t ht v m' hmb.2)
            (fun x ↦ hbd t ht x v m' hmb.1) xi) hBl).congr_deriv
        (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          dsimp only; rw [(hhatFm1_deriv_m t ht v m hm).deriv])).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ne.mem_nhds hm) fun m' hm' ↦ (hF_deriv1 v m' hm').deriv)
  have hhatF_deriv_t : ∀ t > 0, ∀ v m, m ≠ 0 →
      HasDerivAt (fun u ↦ hatF u v m) (hatFt t v m) t := fun t ht v m hm ↦ by
    obtain ⟨Bt, hBi, hbd⟩ := hreg.hBt_loc t ht
    have hU : Set.Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    exact hasDerivAt_physFourier_param xi hU
      (Filter.eventually_of_mem hU fun u hu ↦ hreg.hf_meas u (by linarith [hu.1]) v m)
      (integrable_of_abs_le (hB0_int t ht) (hreg.hf_meas t ht v m) (fun x ↦ hf_bound t ht x v m))
      (hreg.hdt_meas t ht v m hm) (fun x u hu ↦ hf.hasDeriv_t u (by linarith [hu.1]) x v m hm)
      (fun x u hu ↦ hbd u hu x v m hm) hBi
  have hhatF_init0 : ∀ v m, m ≠ 0 → Tendsto (fun t : ℝ ↦ hatF t v m) (𝓝[>] 0) (𝓝 0) :=
    fun v m hm ↦ by
      obtain ⟨_, _, hGη_ex, _⟩ := hreg.hinit_dom
      obtain ⟨Gη, hGη_int, hGη_f⟩ := hGη_ex |m| (abs_pos.mpr hm)
      exact tendsto_physFourier_zero_of_dom xi
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hreg.hf_meas t ht.1 v m)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
          fun t ht x ↦ hGη_f t ht x v m le_rfl) hGη_int (fun x ↦ hreg.hinit_off x v m hm)
  have hhatF_inf0 : ∀ v m, Tendsto (fun t : ℝ ↦ w t * hatF t v m) atTop (𝓝 0) := fun v m ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]; refine squeeze_zero_norm' ?_ hB0_inf
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_mul, norm_cexp_neg_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hhatF_norm t ht v m) (Real.exp_pos _).le
  have hFt_lap_eq : ∀ v m, m ≠ 0 → timeLaplace (fun t ↦ hatFt t v m) s = (s : ℂ) * F v m :=
    fun v m hm ↦ by
      rw [show timeLaplace (fun t ↦ hatFt t v m) s = timeLaplace (deriv (fun u ↦ hatF u v m)) s
          from setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            dsimp only; rw [(hhatF_deriv_t t ht v m hm).deriv],
        timeLaplace_deriv_eq (fun t ht ↦ (hhatF_deriv_t t ht v m hm).differentiableAt)
          (hF_lap_int v m) ((hFt_lap_int v m hm).congr_fun (fun t ht ↦ by
            dsimp only; rw [(hhatF_deriv_t t ht v m hm).deriv]) measurableSet_Ioi)
          (hhatF_init0 v m hm) (hhatF_inf0 v m)]
      simp [F, dualTransformF_def, hatF]
  have hpde_dual : ∀ v m, m ≠ 0 → deriv (fun m' ↦ deriv (F v) m') m +
      ((eps ^ gamma * driftFn m : ℝ) : ℂ) * deriv (F v) m -
      (freqParam eps mu s xi v + ((tumblingRate m : ℝ) : ℂ)) * F v m = 0 := fun v m hm ↦ by
    let cxv : ℂ := ((eps : ℝ) : ℂ) * Complex.I * (⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ : ℂ)
    let c₁ : ℂ := ((eps ^ gamma * driftFn m : ℝ) : ℂ)
    let c₂ : ℂ := ((eps ^ (1 + mu) : ℝ) : ℂ)
    let c₃ : ℂ := cxv + ((tumblingRate m : ℝ) : ℂ)
    have hlap0 : timeLaplace (fun t ↦
        hatFm2 t v m + c₁ * hatFm1 t v m - c₂ * hatFt t v m - c₃ * hatF t v m) s = 0 := by
      rw [timeLaplace_def, integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ by
          change w t * _ = 0
          rw [show hatFm2 t v m + c₁ * hatFm1 t v m - c₂ * hatFt t v m - c₃ * hatF t v m =
              hatFm2 t v m + ((eps ^ gamma * driftFn m : ℝ) : ℂ) * hatFm1 t v m -
                ((eps ^ (1 + mu) : ℝ) : ℂ) * hatFt t v m - cxv * hatF t v m -
                ((tumblingRate m : ℝ) : ℂ) * hatF t v m by dsimp [c₁, c₂, c₃]; ring,
            dualTransformF_hpde_fourier hf xi hreg ht v hm, mul_zero]), integral_zero]
    have i12 := integrableOn_laplace_add (hFm2_lap_int v m hm)
      (integrableOn_laplace_const_mul c₁ (hFm1_lap_int v m hm))
    have i123 := integrableOn_laplace_sub i12
      (integrableOn_laplace_const_mul c₂ (hFt_lap_int v m hm))
    rw [timeLaplace_sub i123 (integrableOn_laplace_const_mul c₃ (hF_lap_int v m)),
      timeLaplace_sub i12 (integrableOn_laplace_const_mul c₂ (hFt_lap_int v m hm)),
      timeLaplace_add (hFm2_lap_int v m hm)
        (integrableOn_laplace_const_mul c₁ (hFm1_lap_int v m hm)),
      timeLaplace_const_mul, timeLaplace_const_mul, timeLaplace_const_mul,
      hFt_lap_eq v m hm, ← (hF_deriv1 v m hm).deriv, ← (hF_deriv2 v m hm).deriv] at hlap0
    rw [show freqParam eps mu s xi v = c₂ * (s : ℂ) + cxv by
      rw [freqParam_def]; dsimp [c₂, cxv]; push_cast; ring]
    dsimp [F, dualTransformF_def, hatF, c₁, c₂, c₃, cxv] at hlap0 ⊢; linear_combination hlap0
  have hcont0 : ∀ v : VelocitySpace d, Tendsto (F v) (𝓝[>] 0) (𝓝 (F v 0)) ∧
      Tendsto (F v) (𝓝[<] 0) (𝓝 (F v 0)) ∧ F v 0 = F v 0 := fun v ↦ by
    have hcont : ContinuousAt (F v) 0 := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ Real.exp (-s * t) * ∫ x, B0 t x) (Filter.Eventually.of_forall fun m ↦
          (by fun_prop : Continuous w).aestronglyMeasurable.mul (hreg.hf_hat_meas v m))
        (Filter.Eventually.of_forall fun m ↦ ae_restrict_of_forall_mem measurableSet_Ioi
          fun t ht ↦ by
            rw [norm_mul, norm_cexp_neg_mul]
            exact mul_le_mul_of_nonneg_left (hhatF_norm t ht v m) (Real.exp_pos _).le) hB0_lap ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence (B0 t)
        (Filter.Eventually.of_forall fun m ↦
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))).aestronglyMeasurable.smul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable (hreg.hf_meas t ht v m)))
        (Filter.Eventually.of_forall fun m ↦ Filter.Eventually.of_forall fun x ↦ by
          simp only [norm_smul, norm_cexp_neg_inner, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hf_bound t ht x v m) (hB0_int t ht) ?_)
      filter_upwards with x
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (continuousAt_iff_punctured_nhds.mpr ?_)).const_smul _
      rw [← Set.Iio_union_Ioi, nhdsWithin_union]
      exact (hf.continuous_m_zero t ht x v).2.sup (hf.continuous_m_zero t ht x v).1
    exact ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds,
      hcont.tendsto.mono_left nhdsWithin_le_nhds, rfl⟩
  refine split_ode_solution_unique heps hs (physFourier rhoIn) xi F F
    (fun v m hm ↦ ⟨(hF_deriv1 v m hm.ne').differentiableAt,
      (hF_deriv2 v m hm.ne').differentiableAt⟩)
    (fun v m hm ↦ ⟨(hF_deriv1 v m hm.ne).differentiableAt,
      (hF_deriv2 v m hm.ne).differentiableAt⟩)
    (fun v m hm ↦ by
      have h := hpde_dual v m hm.ne'
      rw [driftFn_of_nonneg hm.le, tumblingRate_of_nonneg hm.le] at h
      push_cast at h; linear_combination h)
    (fun v m hm ↦ by
      have h := hpde_dual v m hm.ne; rw [driftFn_of_neg hm, tumblingRate_of_neg hm] at h
      push_cast at h; linear_combination h)
    hcont0 (dualTransformF_flux_jump heps hs hf xi hreg) fun v ↦
      ⟨tendsto_dualTransformF_zero_of_pointwise hreg fun t ht x ↦ (hf.decay_m t ht x v).1,
       tendsto_dualTransformF_zero_of_pointwise hreg fun t ht x ↦ (hf.decay_m t ht x v).2⟩

/-- Reduction of `dualTransformRho` of a `KineticSolution` to `tildeHatRhoEps`. -/
theorem dualTransformRho_eq_tildeHatRhoEps {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) (xi : EuclideanSpace ℝ (Fin d))
    (hreg : KineticTransformRegularity s xi f) :
    dualTransformRho f s xi = tildeHatRhoEps eps gamma mu s (physFourier rhoIn) xi := by
  have hF_eq := dualTransformF_eq_tildeHatF heps hs hf xi hreg
  rw [dualTransformRho_def, timeLaplace_def]
  have ht_congr : (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (macroDensity f t) xi) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ z : VelocitySpace d × ℝ,
        Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (fun x ↦ f t x z.1 z.2) xi
        ∂((velocityMeasure d).prod volume) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [physFourier_macroDensity_eq_prod hreg ht, ← integral_const_mul]
  rw [ht_congr, MeasureTheory.integral_integral_swap hreg.hfull_fubini_t,
    MeasureTheory.integral_prod _ hreg.hfull_fubini_t.integral_prod_right]
  have hvel_eq : (∫ wv : VelocitySpace d, (∫ m : ℝ, ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (fun x ↦ f t x wv m) xi)
        ∂velocityMeasure d) =
      ∫ wv : VelocitySpace d,
        ((∫ m in Set.Ioi (0 : ℝ), tildeHatFPlus eps gamma mu s (physFourier rhoIn) xi wv m) +
          (∫ m in Set.Iio (0 : ℝ), tildeHatFMinus eps gamma mu s (physFourier rhoIn) xi wv m))
        ∂velocityMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [hreg.hfull_fubini_t.integral_prod_right.prod_right_ae] with wv hwv
    rw [← integral_Ioi_add_Iio_eq_univ hwv]
    exact congrArg₂ (· + ·)
      (setIntegral_congr_fun measurableSet_Ioi fun m hm ↦ (hF_eq wv).1 m hm.le)
      (setIntegral_congr_fun measurableSet_Iio fun m hm ↦ (hF_eq wv).2 m hm.le)
  rw [hvel_eq, tildeHatRhoEps_eq_integral_tildeHatF heps hs (physFourier rhoIn) xi]

/-- Non-vacuity check: `f = 0` with `rhoIn = 0` satisfies `KineticSolution`. -/
theorem kineticSolution_zero {d : ℕ} (eps gamma mu : ℝ) :
    KineticSolution (d := d) eps gamma mu 0 0 where
  integrable_tumbling _ _ _ := by simp
  hasGrad_x _ _ _ _ _ _ := differentiableAt_const 0
  hasDeriv_t _ _ _ _ _ _ := differentiableAt_const 0
  hasDeriv2_m _ _ _ _ _ _ := ⟨differentiableAt_const 0, by simp [deriv_const]⟩
  pde _ _ _ _ _ _ := by simp [deriv_const]
  continuous_m_zero _ _ _ _ := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  flux_jump _ _ _ _ := by simp [deriv_const']
  decay_m _ _ _ _ := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  initial_data _ _ _ _ _ := by simp

/-- Non-vacuity witness showing `f = 0` satisfies `KineticTransformRegularity`. -/
theorem kineticTransformRegularity_zero {d : ℕ} (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    KineticTransformRegularity (d := d) s xi 0 where
  hB0_dom := ⟨0, fun _ _ ↦ integrable_zero _ _ _, by simp, by simp, fun _ _ _ _ _ ↦ by simp⟩
  hf_meas _ _ _ _ := aestronglyMeasurable_zero
  hf_hat_meas _ _ := by simp [physFourier_def, aestronglyMeasurable_const]
  hf_hat_int_m _ _ _ := by simp [physFourier_def]
  hBt_dom _ _ := ⟨0, fun _ _ ↦ integrable_zero _ _ _, by simp, by simp [deriv_const']⟩
  hBt_loc _ _ := ⟨0, integrable_zero _ _ _, by simp [deriv_const']⟩
  hdt_meas _ _ _ _ _ := by simp [deriv_const', aestronglyMeasurable_const]
  hdt_hat_meas _ _ _ := by simp [deriv_const', physFourier_def, aestronglyMeasurable_const]
  hgrad_int _ _ _ _ _ := by simp
  hBm1_dom _ _ := ⟨0, fun _ _ ↦ integrable_zero _ _ _, by simp, by simp [deriv_const']⟩
  hBm1_loc _ _ := ⟨0, integrable_zero _ _ _, by simp [deriv_const']⟩
  hdm1_meas _ _ _ _ _ := by simp [deriv_const', aestronglyMeasurable_const]
  hdm1_hat_meas _ _ _ := by simp [deriv_const', physFourier_def, aestronglyMeasurable_const]
  hBm2_dom _ _ := ⟨0, fun _ _ ↦ integrable_zero _ _ _, by simp, by simp [deriv_const']⟩
  hBm2_loc _ _ := ⟨0, integrable_zero _ _ _, by simp [deriv_const']⟩
  hdm2_meas _ _ _ _ _ := by simp [deriv_const', aestronglyMeasurable_const]
  hdm2_hat_meas _ _ _ := by simp [deriv_const', physFourier_def, aestronglyMeasurable_const]
  hinit_off _ _ _ _ := tendsto_const_nhds
  hinit_mom _ _ := by simp
  hf_int_m _ _ _ _ := ⟨integrable_zero _ _ _, by simp⟩
  hf_int_vm _ _ _ := integrable_zero _ _ _
  hinit_dom := ⟨0, integrable_zero _ _ _, fun _ _ ↦ ⟨0, integrable_zero _ _ _, by simp⟩, by simp⟩
  htumb_fubini_x _ _ := by simp
  htumb_fubini_t := by simp [physFourier_def]
  hloc_fubini_x _ _ _ _ _ := integrable_zero _ _ _
  hloc_meas_m _ _ _ := by simp [deriv_const', physFourier_def, aestronglyMeasurable_const]
  hloc_meas_t _ _ _ := by simp [deriv_const', physFourier_def, aestronglyMeasurable_const]
  hfull_fubini_x _ _ := integrable_zero _ _ _
  hfull_fubini_t := by simp [physFourier_def]

/-- Specialization of `dualTransformRho_eq_tildeHatRhoEps` at `kineticSolution_zero`. -/
theorem dualTransformRho_zero_eq {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) (xi : EuclideanSpace ℝ (Fin d)) :
    dualTransformRho (d := d) 0 s xi = tildeHatRhoEps eps gamma mu s (physFourier 0) xi :=
  dualTransformRho_eq_tildeHatRhoEps heps hs (kineticSolution_zero eps gamma mu) xi
    (kineticTransformRegularity_zero s xi)

/-! ### Macroscopic density integrability, measurability, and mass conservation -/

/-- Spatial `L^1` integrability of `macroDensity f t` for `t > 0`. -/
theorem macroDensity_integrable_of_reg {d : ℕ} {s : ℝ} {xi : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hreg : KineticTransformRegularity s xi f) {t : ℝ} (ht : 0 < t) :
    Integrable (macroDensity f t) volume := by
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  refine (hreg.hfull_fubini_x t ht).integral_prod_left.congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [macroDensity_def]
  exact MeasureTheory.integral_prod (fun z : VelocitySpace d × ℝ ↦ f t x z.1 z.2)
    (hreg.hf_int_vm t ht x)

/-- Strong measurability on `(0, \infty)` of `t ↦ physFourier (macroDensity f t) xi`. -/
theorem macroDensity_fourier_aestronglyMeasurable {d : ℕ} {s : ℝ}
    {xi : EuclideanSpace ℝ (Fin d)} {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hreg : KineticTransformRegularity s xi f) :
    AEStronglyMeasurable (fun t : ℝ ↦ physFourier (macroDensity f t) xi)
      (volume.restrict (Set.Ioi 0)) := by
  have : IsFiniteMeasure (velocityMeasure d) := isFiniteMeasure_velocityMeasure d
  have hint_eq : Integrable (fun t : ℝ ↦
      physFourier (macroDensity f t) xi * Complex.exp (-((s : ℂ)) * (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) :=
    hreg.hfull_fubini_t.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht ↦ by
        dsimp only; rw [integral_const_mul, ← physFourier_macroDensity_eq_prod hreg ht, mul_comm])
  exact (TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff (s : ℂ)).mp
    hint_eq.aestronglyMeasurable

private lemma physFourier_zero_eq_ofReal {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    physFourier g 0 = ((∫ x : EuclideanSpace ℝ (Fin d), g x : ℝ) : ℂ) := by
  rw [physFourier_def]
  simp_rw [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul]
  exact integral_ofReal

/-- Nonnegativity, `L^1` measurability, weighted `L^1` integrability, and exact mass-conservation
Laplace identity for nonnegative kinetic solutions under `KineticTransformRegularity s 0 f`. -/
theorem macroDensity_laplace_l1_eq {d : ℕ} [NeZero d] {eps gamma mu s : ℝ}
    (heps : 0 < eps) (hs : 0 < s) {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f)
    (hf_nonneg : ∀ {t : ℝ}, 0 < t → ∀ x v m, 0 ≤ f t x v m)
    (hreg0 : KineticTransformRegularity s 0 f) :
    (∀ {t : ℝ}, 0 < t → ∀ x, 0 ≤ macroDensity f t x) ∧
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x|)
      (volume.restrict (Set.Ioi 0)) ∧
    IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) * ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x|) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x| =
        (∫ x : EuclideanSpace ℝ (Fin d), rhoIn x) * s⁻¹ := by
  have hnonneg : ∀ {t : ℝ}, 0 < t → ∀ x, 0 ≤ macroDensity f t x := fun {t} ht x ↦
    integral_nonneg fun v ↦ integral_nonneg fun m ↦ hf_nonneg ht x v m
  have habs_eq : ∀ {t : ℝ}, 0 < t → (∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x|) =
      ∫ x : EuclideanSpace ℝ (Fin d), macroDensity f t x := fun {t} ht ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ abs_of_nonneg (hnonneg ht x))
  have hlap_eq : ∀ {t : ℝ}, 0 < t →
      Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (macroDensity f t) 0 =
        ((Real.exp (-s * t) * ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x| : ℝ) : ℂ) :=
    fun {t} ht ↦ by
      rw [physFourier_zero_eq_ofReal, habs_eq ht, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_mul, Complex.ofReal_neg]
  have hl1_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x|)
      (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_re.comp_aestronglyMeasurable
      (macroDensity_fourier_aestronglyMeasurable hreg0)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only; rw [physFourier_zero_eq_ofReal, Complex.ofReal_re, habs_eq ht])
  have hlap_int_C : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (macroDensity f t) 0) (Set.Ioi 0) :=
    hreg0.hfull_fubini_t.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht ↦ by
        dsimp only; rw [integral_const_mul, ← physFourier_macroDensity_eq_prod hreg0 ht])
  have hl1_int : IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) * ∫ x : EuclideanSpace ℝ (Fin d), |macroDensity f t x|) (Set.Ioi 0) :=
    (Complex.reCLM.integrable_comp hlap_int_C).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        change (Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (macroDensity f t) 0).re = _
        rw [hlap_eq ht, Complex.ofReal_re])
  have hdual := dualTransformRho_eq_tildeHatRhoEps heps hs hf 0 hreg0
  rw [tildeHatRhoEps_zero_xi heps hs (physFourier rhoIn), dualTransformRho_def, timeLaplace_def,
    physFourier_zero_eq_ofReal, setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ hlap_eq ht,
    integral_complex_ofReal] at hdual
  rw [show ((∫ x : EuclideanSpace ℝ (Fin d), rhoIn x : ℝ) : ℂ) * ((s : ℂ))⁻¹ =
      (((∫ x : EuclideanSpace ℝ (Fin d), rhoIn x) * s⁻¹ : ℝ) : ℂ) by push_cast; ring] at hdual
  exact ⟨hnonneg, hl1_meas, hl1_int, Complex.ofReal_inj.mp hdual⟩

/-! ### Weak space-time convergence from Laplace–Fourier convergence -/

section WeakConvergence

open scoped ZeroAtInfty CompactlySupported Convolution BoundedContinuousFunction

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integrable_fourierInv_ofReal {d : ℕ} {χ : Vec d → ℝ}
    (hχ_fint : Integrable (𝓕 (fun x : Vec d ↦ (χ x : ℂ))) volume) :
    Integrable (𝓕⁻ (fun x : Vec d ↦ (χ x : ℂ))) volume :=
  hχ_fint.comp_neg.congr
    (Filter.Eventually.of_forall fun w ↦ (Real.fourierInv_eq_fourier_neg _ w).symm)

private lemma caratheodory_prod_aestronglyMeasurable {d : ℕ} {g : ℝ → Vec d → ℝ}
    (hg_int : ∀ {t : ℝ}, 0 < t → Integrable (g t) volume) (hg_meas : ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (g t) xi) (volume.restrict (Set.Ioi 0))) :
    AEStronglyMeasurable (fun p : ℝ × Vec d ↦ physFourier (g p.1) ((2 * Real.pi) • p.2))
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
  refine (((continuous_const_smul (2 * Real.pi)).comp
      continuous_snd).aestronglyMeasurable).apply_of_forall_of_continuousAt
    (fun xi ↦ (hg_meas xi).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with p hp
  exact (((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (Complex.ofRealCLM.integrable_comp (hg_int hp))).comp (continuous_const_smul _)).congr
    (fun xi ↦ (physFourier_eq_fourier (g p.1) xi).symm)).continuousAt

private lemma abs_c0_apply_le_norm {X : Type*} [TopologicalSpace X] (f : C₀(X, ℝ)) (x : X) :
    |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    f.toBCF.norm_coe_le_norm x

private lemma heatKernel_conv_fourier_integrable {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (ψ : C_c(Vec d, ℝ)) :
    let χ : Vec d → ℝ := TauCeti.heatKernel δ ⋆ ⇑ψ
    Continuous χ ∧ Integrable χ volume ∧ Integrable (𝓕 (fun x : Vec d ↦ (χ x : ℂ))) volume ∧
    (∃ M : ℝ, ∀ x : Vec d, |χ x| ≤ M) := by
  intro χ
  have hψ_int : Integrable (ψ : Vec d → ℝ) volume :=
    ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hK_int : Integrable (TauCeti.heatKernel δ : Vec d → ℝ) volume :=
    TauCeti.integrable_heatKernel hδ
  have hχ_int := hK_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hψ_int
  let KC : Vec d → ℂ := fun x ↦ (TauCeti.heatKernel δ x : ℂ)
  let ψC : Vec d → ℂ := fun x ↦ (ψ x : ℂ)
  have hKC_int : Integrable KC volume := Complex.ofRealCLM.integrable_comp hK_int
  have hψC_int : Integrable ψC volume := Complex.ofRealCLM.integrable_comp hψ_int
  have hχC_eq : (fun x : Vec d ↦ (χ x : ℂ)) = KC ⋆[ContinuousLinearMap.lsmul ℂ ℂ] ψC := by
    ext x; simp only [χ, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, KC, ψC]
    rw [← integral_complex_ofReal]; simp only [Complex.ofReal_mul]
  have hgauss : Integrable (fun ξ : Vec d ↦ Real.exp (-(4 * Real.pi ^ 2 * δ * ‖ξ‖ ^ 2)))
      volume := by
    have hb : 0 < ((4 * Real.pi ^ 2 * δ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    convert (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Vec d)).norm using 2
      with ξ
    rw [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨ψ.hasCompactSupport.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hK_int.locallyIntegrable ψ.continuous, hχ_int,
    (hgauss.const_mul (∫ x : Vec d, ‖ψC x‖)).mono'
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
        (Complex.ofRealCLM.integrable_comp hχ_int)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_),
    ⟨‖ψ.toZeroAtInfty‖, fun x ↦ by
      have h := TauCeti.norm_heatKernel_convolution_le hδ
        (Filter.Eventually.of_forall fun y ↦ ψ.toZeroAtInfty.toBCF.norm_coe_le_norm y) x
      rwa [Real.norm_eq_abs, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h⟩⟩
  rw [hχC_eq, Real.fourier_smul_convolution_eq hKC_int hψC_int ξ, smul_eq_mul, norm_mul,
    TauCeti.fourier_heatKernel hδ ξ, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ ψC ξ) (Real.exp_pos _).le

private lemma integral_mul_eq_fourier_parseval {d : ℕ} {g χ : Vec d → ℝ}
    (hg : Integrable g volume) (hχ_cont : Continuous χ) (hχ_int : Integrable χ volume)
    (hχ_fint : Integrable (𝓕 (fun x : Vec d ↦ (χ x : ℂ))) volume) :
    ((∫ x : Vec d, g x * χ x : ℝ) : ℂ) =
      ∫ η : Vec d, 𝓕⁻ (fun x : Vec d ↦ (χ x : ℂ)) η * physFourier g ((2 * Real.pi) • η) := by
  let χC : Vec d → ℂ := fun x ↦ (χ x : ℂ); let gC : Vec d → ℂ := fun x ↦ (g x : ℂ)
  have hinv : 𝓕 (𝓕⁻ χC) = χC := (Complex.continuous_ofReal.comp hχ_cont).fourier_fourierInv_eq
    (Complex.ofRealCLM.integrable_comp hχ_int) hχ_fint
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Vec d))
    Real.continuous_fourierChar continuous_inner (integrable_fourierInv_ofReal hχ_fint)
    (Complex.ofRealCLM.integrable_comp hg)
  have hflip_eq : (innerₗ (Vec d)).flip = innerₗ (Vec d) := by ext x y; simp
  change ∫ x : Vec d, 𝓕 (𝓕⁻ χC) x • gC x = ∫ η : Vec d, 𝓕⁻ χC η •
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Vec d)).flip gC η at hflip
  rw [hinv, hflip_eq] at hflip
  have hlhs : ∫ x : Vec d, χC x • gC x = ((∫ x : Vec d, g x * χ x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1 with x; simp [χC, gC, mul_comm]
  rw [← hlhs, hflip]; congr 1 with η
  rw [smul_eq_mul, physFourier_eq_fourier, inv_smul_smul₀ (by positivity)]; rfl

private lemma integrableOn_exp_neg_mul_const {s₀ c : ℝ} (hs₀ : 0 < s₀) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * c) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs₀) 0).mul_const c

private lemma single_term_laplace_parseval {d : ℕ} {s₀ s : ℝ} (hs : s₀ ≤ s)
    {g : ℝ → Vec d → ℝ} {B : ℝ → ℝ} (hg_int : ∀ {t : ℝ}, 0 < t → Integrable (g t) volume)
    (hg_meas : ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (g t) xi) (volume.restrict (Set.Ioi 0)))
    (hg_le : ∀ {t : ℝ}, 0 < t → ∫ x : Vec d, |g t x| ≤ B t)
    (hB_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * B t) (Set.Ioi 0))
    {χ : Vec d → ℝ} (hχ_cont : Continuous χ) (hχ_int : Integrable χ volume)
    (hχ_fint : Integrable (𝓕 (fun x : Vec d ↦ (χ x : ℂ))) volume) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x : Vec d, g t x * χ x) (Set.Ioi 0) ∧
    Integrable (fun η : Vec d ↦ 𝓕⁻ (fun x : Vec d ↦ (χ x : ℂ)) η *
      timeLaplace (fun t ↦ physFourier (g t) ((2 * Real.pi) • η)) s) volume ∧
    ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ∫ x : Vec d, g t x * χ x : ℝ) : ℂ) =
      ∫ η : Vec d, 𝓕⁻ (fun x : Vec d ↦ (χ x : ℂ)) η *
        timeLaplace (fun t ↦ physFourier (g t) ((2 * Real.pi) • η)) s := by
  let χC : Vec d → ℂ := fun x ↦ (χ x : ℂ)
  have hinv_int := integrable_fourierInv_ofReal hχ_fint
  let F : ℝ → Vec d → ℂ := fun t η ↦
    𝓕⁻ χC η * (Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (g t) ((2 * Real.pi) • η))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
    (hinv_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul
      ((by fun_prop : Continuous fun p : ℝ × Vec d ↦
          Complex.exp (-(s : ℂ) * (p.1 : ℂ))).aestronglyMeasurable.mul
        (caratheodory_prod_aestronglyMeasurable hg_int hg_meas))
  have hF_prod : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine (hB_int.mul_prod hinv_int.norm).mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with p hp
    have hfour_bd : ‖physFourier (g p.1) ((2 * Real.pi) • p.2)‖ ≤ B p.1 := by
      have h1 := norm_physFourier_le (g p.1) ((2 * Real.pi) • p.2)
      simp_rw [Real.norm_eq_abs] at h1; exact h1.trans (hg_le hp)
    have hexp_le : Real.exp (-s * p.1) ≤ Real.exp (-s₀ * p.1) :=
      Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hp])
    change ‖𝓕⁻ χC p.2 *
      (Complex.exp (-(s : ℂ) * (p.1 : ℂ)) * physFourier (g p.1) ((2 * Real.pi) • p.2))‖ ≤ _
    rw [norm_mul, norm_mul, norm_cexp_neg_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hexp_le hfour_bd (norm_nonneg _)
      (Real.exp_pos _).le) (norm_nonneg _)).trans_eq (by ring)
  have hslice_t : ∀ t : ℝ, 0 < t → ∫ η : Vec d, F t η =
      ((Real.exp (-s * t) * ∫ x : Vec d, g t x * χ x : ℝ) : ℂ) := fun t ht ↦ by
    dsimp only [F]; simp_rw [mul_left_comm (𝓕⁻ χC _) (Complex.exp _)]
    rw [integral_const_mul, ← integral_mul_eq_fourier_parseval (hg_int ht) hχ_cont hχ_int hχ_fint,
      Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  refine ⟨(Complex.reCLM.integrable_comp hF_prod.integral_prod_left).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        change (∫ η : Vec d, F t η).re = _; rw [hslice_t t ht, Complex.ofReal_re]),
    hF_prod.integral_prod_right.congr (Filter.Eventually.of_forall fun η ↦ by
      dsimp only [F, Function.uncurry]; rw [integral_const_mul, timeLaplace_def]), ?_⟩
  have hswap := MeasureTheory.integral_integral_swap hF_prod
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_t, integral_complex_ofReal] at hswap
  refine hswap.trans (integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_))
  dsimp only [F]; rw [integral_const_mul, timeLaplace_def]

private lemma single_term_tendsto {d : ℕ} {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    {rhoEps : ℝ → ℝ → Vec d → ℝ} {rho : ℝ → Vec d → ℝ} {C₀ M₀ : ℝ}
    (hrhoEps_int : ∀ {eps t : ℝ}, 0 < eps → 0 < t → Integrable (rhoEps eps t) volume)
    (hrhoEps_meas : ∀ {eps : ℝ}, 0 < eps → ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (rhoEps eps t) xi)
        (volume.restrict (Set.Ioi 0)))
    (hrhoEps_l1_bound : ∀ {eps : ℝ}, 0 < eps →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * ∫ x : Vec d, |rhoEps eps t x|)
        (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s₀ * t) * ∫ x : Vec d, |rhoEps eps t x|) ≤ C₀)
    (hrho_int : ∀ {t : ℝ}, 0 < t → Integrable (rho t) volume) (hrho_meas : ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (rho t) xi) (volume.restrict (Set.Ioi 0)))
    (hrho_l1_le : ∀ {t : ℝ}, 0 < t → ∫ x : Vec d, |rho t x| ≤ M₀)
    (hlap_lim : ∀ {s' : ℝ}, s₀ ≤ s' → ∀ xi : Vec d,
      Tendsto (fun eps ↦ timeLaplace (fun t ↦ physFourier (rhoEps eps t) xi) s') (𝓝[>] 0)
        (𝓝 (timeLaplace (fun t ↦ physFourier (rho t) xi) s')))
    {χ : Vec d → ℝ} (hχ_cont : Continuous χ) (hχ_int : Integrable χ volume)
    (hχ_fint : Integrable (𝓕 (fun x : Vec d ↦ (χ x : ℂ))) volume) :
    Tendsto (fun eps : ℝ ↦
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ∫ x : Vec d, rhoEps eps t x * χ x)
      (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ∫ x : Vec d, rho t x * χ x)) := by
  let χC : Vec d → ℂ := fun x ↦ (χ x : ℂ)
  have hlp : ∀ {eps : ℝ}, 0 < eps → _ := fun {eps} heps ↦ single_term_laplace_parseval hs
    (hrhoEps_int heps) (hrhoEps_meas heps) (fun _ ↦ le_rfl) (hrhoEps_l1_bound heps).1
    hχ_cont hχ_int hχ_fint
  have hrho_eq := (single_term_laplace_parseval hs hrho_int hrho_meas
    (fun {t} ht ↦ (hrho_l1_le ht).trans (le_max_left M₀ 0))
    (integrableOn_exp_neg_mul_const (c := max M₀ 0) hs₀) hχ_cont hχ_int hχ_fint).2.2
  have hlap_bd : ∀ {eps : ℝ}, 0 < eps → ∀ xi : Vec d,
      ‖timeLaplace (fun t ↦ physFourier (rhoEps eps t) xi) s‖ ≤ max C₀ 0 := fun {eps} heps xi ↦ by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖Complex.exp (-(s : ℂ) * (t : ℂ)) * physFourier (rhoEps eps t) xi‖ ≤
          Real.exp (-s₀ * t) * ∫ x : Vec d, |rhoEps eps t x| := fun t ht ↦ by
      have h1 := norm_physFourier_le (rhoEps eps t) xi; simp_rw [Real.norm_eq_abs] at h1
      rw [norm_mul, norm_cexp_neg_mul]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp ht])) h1
        (norm_nonneg _) (Real.exp_pos _).le
    have hint := (hrhoEps_l1_bound heps).1.mono' ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(s : ℂ) * (t : ℂ))).aestronglyMeasurable.mul (hrhoEps_meas heps xi))
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint.norm (hrhoEps_l1_bound heps).1 measurableSet_Ioi hpt).trans
        ((hrhoEps_l1_bound heps).2.trans (le_max_left _ _)))
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun η : Vec d ↦ ‖𝓕⁻ χC η‖ * max C₀ 0)
    (eventually_mem_nhdsWithin.mono fun eps heps ↦ (hlp heps).2.1.aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun eps heps ↦ Filter.Eventually.of_forall fun η ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hlap_bd heps _) (norm_nonneg _))
    ((integrable_fourierInv_ofReal hχ_fint).norm.mul_const (max C₀ 0))
    (Filter.Eventually.of_forall fun η ↦ tendsto_const_nhds.mul (hlap_lim hs ((2 * Real.pi) • η)))
  rw [show (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ∫ x : Vec d, rho t x * χ x) =
      (∫ η : Vec d, 𝓕⁻ χC η *
        timeLaplace (fun t ↦ physFourier (rho t) ((2 * Real.pi) • η)) s).re by
      rw [← hrho_eq, Complex.ofReal_re]]
  refine (Complex.continuous_re.continuousAt.tendsto.comp hdom).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  change (∫ η : Vec d, 𝓕⁻ χC η *
    timeLaplace (fun t ↦ physFourier (rhoEps eps t) ((2 * Real.pi) • η)) s).re = _
  rw [← (hlp heps).2.2, Complex.ofReal_re]

open scoped Polynomial in
private lemma exists_exp_sum_near_c0 (a : C₀(ℝ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) ∧
      ∀ t : ℝ, 0 ≤ t → |a t - ∑ i : Fin n, c i * Real.exp (-s i * t)| < ε := by
  let h : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else a (-Real.log u)
  have hc : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    intro u hu; rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
      have hgt : Tendsto h (𝓝[>] 0) (𝓝 0) :=
        ((zero_at_infty a).comp ((tendsto_neg_atBot_atTop.comp
          Real.tendsto_log_nhdsGT_zero).mono_right atTop_le_cocompact)).congr'
          (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by simp [h, not_le.mpr hx])
      have hle : Tendsto h (𝓝[≤] 0) (𝓝 0) := tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun x (hx : x ≤ 0) ↦ by simp [h, hx])
      exact (hle.sup hgt).mono_left <| nhdsWithin_le_nhds.trans_eq
        (by rw [← nhdsWithin_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union])
    · refine (((map_continuous a).continuousAt.comp
        (Real.continuousAt_log hu_pos.ne').neg).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hu_pos) fun x (hx : 0 < x) ↦ by
          simp [h, not_le.mpr hx])).continuousWithinAt
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hc ε hε
  refine ⟨p.natDegree + 1, fun i ↦ p.coeff i, fun i ↦ (i : ℝ), fun i ↦ Nat.cast_nonneg i,
    fun t ht ↦ ?_⟩
  have hp_u := hp (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hp_eq : p.eval (Real.exp (-t)) =
      ∑ i : Fin (p.natDegree + 1), p.coeff i * Real.exp (-(i : ℝ) * t) := by
    rw [Polynomial.eval_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * Real.exp (-t) ^ i)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.exp_nat_mul, show ((i : ℕ) : ℝ) * (-t) = -(i : ℝ) * t by ring]
  rwa [show h (Real.exp (-t)) = a t by simp [h, not_le.mpr (Real.exp_pos (-t))],
    hp_eq, abs_sub_comm] at hp_u

private def expWeightedTest {d : ℕ} (s₀ : ℝ) (φ : ℝ → Vec d → ℝ)
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) : C_c(ℝ × Vec d, ℝ) :=
  ⟨⟨fun p : ℝ × Vec d ↦ Real.exp (s₀ * p.1) * Function.uncurry φ p,
    (by fun_prop : Continuous fun p : ℝ × Vec d ↦ Real.exp (s₀ * p.1)).mul hφ_cont⟩,
    hφ_supp.mul_left⟩

private lemma exists_exp_heatConv_approx {d : ℕ} (s₀ : ℝ) (φ : ℝ → Vec d → ℝ)
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (s : Fin n → ℝ) (χ : Fin n → Vec d → ℝ),
      (∀ i, s₀ ≤ s i ∧ Continuous (χ i) ∧ Integrable (χ i) volume ∧
        Integrable (𝓕 (fun x : Vec d ↦ (χ i x : ℂ))) volume ∧
        (∃ M : ℝ, ∀ x : Vec d, |χ i x| ≤ M)) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : Vec d,
        |φ t x - ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x| ≤ ε * Real.exp (-s₀ * t) := by
  let Φ := expWeightedTest s₀ φ hφ_cont hφ_supp
  obtain ⟨u, hu_ball, hu_span_mem⟩ := Metric.dense_iff.mp
    (ZeroAtInftyContinuousMap.dense_span_prodMul (X := ℝ) (Y := Vec d) (𝕜 := ℝ))
    Φ.toZeroAtInfty (ε / 2) (half_pos hε)
  have hu_span : ∀ v ∈ Submodule.span ℝ
      (Set.image2 (ZeroAtInftyContinuousMap.prodMul (X := ℝ) (Y := Vec d) (R := ℝ))
        Set.univ Set.univ),
      ∀ η > 0, ∃ (n : ℕ) (c : Fin n → ℝ) (s : Fin n → ℝ) (χ : Fin n → Vec d → ℝ),
        (∀ i, 0 ≤ s i ∧ Continuous (χ i) ∧ Integrable (χ i) volume ∧
          Integrable (𝓕 (fun x : Vec d ↦ (χ i x : ℂ))) volume ∧
          (∃ M : ℝ, ∀ x : Vec d, |χ i x| ≤ M)) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : Vec d,
          |v (t, x) - ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x| ≤ η := by
    intro v hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, -, b, -, rfl⟩ η hη
      let r : ℝ := min (η / (2 * (‖a‖ + 1))) 1
      have hr : 0 < r := lt_min (div_pos hη (by positivity)) one_pos
      obtain ⟨n, c, s, hs_nn, ha_bd⟩ :=
        exists_exp_sum_near_c0 a (div_pos hη (by positivity : 0 < 2 * (‖b‖ + 1)))
      obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp
        (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := Vec d) (E := ℝ))
        b (r / 2) (half_pos hr)
      obtain ⟨δ, hδ_unif, hδ_pos⟩ := ((Metric.tendstoUniformly_iff.mp
        (TauCeti.tendstoUniformly_heatKernel_convolution ψ.toZeroAtInfty.toBCF
          (CompactlySupportedContinuousMapClass.uniformContinuous ψ))
        (r / 2) (half_pos hr)).and self_mem_nhdsWithin).exists
      obtain ⟨hχ_c, hχ_i, hχ_fi, hχ_bd⟩ := heatKernel_conv_fourier_integrable hδ_pos ψ
      refine ⟨n, c, s, fun _ ↦ TauCeti.heatKernel δ ⋆ ⇑ψ,
        fun _ ↦ ⟨hs_nn _, hχ_c, hχ_i, hχ_fi, hχ_bd⟩, fun t ht x ↦ ?_⟩
      let χ : Vec d → ℝ := TauCeti.heatKernel δ ⋆ ⇑ψ
      let P : ℝ := ∑ i : Fin n, c i * Real.exp (-s i * t)
      have hχb : |χ x - b x| ≤ r := by
        have hχψ : |χ x - ψ x| < r / 2 := by rw [abs_sub_comm, ← Real.dist_eq]; exact hδ_unif x
        have hψb : |ψ x - b x| < r / 2 := (BoundedContinuousFunction.dist_coe_le_dist (x := x)
          (f := ψ.toZeroAtInfty.toBCF) (g := b.toBCF)).trans_lt (by
            rw [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, dist_comm]; exact hψ_dist)
        linarith [abs_sub_le (χ x) (ψ x) (b x)]
      have hχ_le : |χ x| ≤ ‖b‖ + 1 := by
        have := abs_c0_apply_le_norm b x; have := hχb.trans (min_le_right _ _)
        linarith [abs_sub_abs_le_abs_sub (χ x) (b x)]
      have ha_le : |a t| ≤ ‖a‖ + 1 := (abs_c0_apply_le_norm a t).trans (by linarith)
      rw [ZeroAtInftyContinuousMap.prodMul_apply, ← Finset.sum_mul,
        show a t * b x - P * χ x = (a t - P) * χ x + a t * (b x - χ x) by ring]
      have h1 : |(a t - P) * χ x| ≤ η / 2 := by
        rw [abs_mul]; exact (mul_le_mul (ha_bd t ht).le hχ_le (abs_nonneg _)
          (by positivity)).trans_eq (by field_simp [show ‖b‖ + 1 ≠ 0 by positivity])
      have h2 : |a t * (b x - χ x)| ≤ η / 2 := by
        rw [abs_mul, abs_sub_comm (b x)]
        exact (mul_le_mul ha_le (hχb.trans (min_le_left _ _)) (abs_nonneg _)
          (by positivity)).trans_eq (by field_simp [show ‖a‖ + 1 ≠ 0 by positivity])
      exact (abs_add_le _ _).trans (by linarith)
    · exact fun η hη ↦ ⟨0, 0, 0, 0, fun i ↦ i.elim0, fun _ _ _ ↦ by simp [hη.le]⟩
    · intro u₁ u₂ _ _ ih₁ ih₂ η hη
      obtain ⟨n₁, c₁, s₁, χ₁, h₁, hb₁⟩ := ih₁ (η / 2) (half_pos hη)
      obtain ⟨n₂, c₂, s₂, χ₂, h₂, hb₂⟩ := ih₂ (η / 2) (half_pos hη)
      refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append s₁ s₂, Fin.append χ₁ χ₂,
        Fin.addCases (fun j ↦ by simpa using h₁ j) (fun j ↦ by simpa using h₂ j), fun t ht x ↦ ?_⟩
      rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, FunLike.coe_add,
        Pi.add_apply, add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith [hb₁ t ht x, hb₂ t ht x])
    · intro r u _ ih η hη
      by_cases hr : r = 0
      · subst hr; exact ⟨0, 0, 0, 0, fun i ↦ i.elim0, fun _ _ _ ↦ by simp [hη.le]⟩
      · obtain ⟨n, c, s, χ, h, hb⟩ := ih (η / |r|) (div_pos hη (abs_pos.mpr hr))
        refine ⟨n, fun i ↦ r * c i, s, χ, h, fun t ht x ↦ ?_⟩
        rw [show ∑ i : Fin n, (r * c i) * Real.exp (-s i * t) * χ i x =
            r * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hb t ht x) (abs_nonneg r)).trans_eq
          (mul_div_cancel₀ η (abs_ne_zero.mpr hr))
  obtain ⟨n, c, s, χ, hreg, hbd⟩ := hu_span u hu_span_mem (ε / 2) (half_pos hε)
  refine ⟨n, c, fun i ↦ s₀ + s i, χ, fun i ↦ ⟨by linarith [(hreg i).1], (hreg i).2⟩,
    fun t ht x ↦ ?_⟩
  have hΦu : |Φ (t, x) - u (t, x)| ≤ ε / 2 := by
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist (x := (t, x))
      (f := Φ.toZeroAtInfty.toBCF) (g := u.toBCF)
    rw [Real.dist_eq, ZeroAtInftyContinuousMap.dist_toBCF_eq_dist] at hcoe
    exact hcoe.trans (dist_comm u Φ.toZeroAtInfty ▸ (Metric.mem_ball.mp hu_ball)).le
  have hsum_eq : ∑ i : Fin n, c i * Real.exp (-(s₀ + s i) * t) * χ i x =
      Real.exp (-s₀ * t) * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show -(s₀ + s i) * t = -s₀ * t + (-s i * t) by ring, Real.exp_add]; ring
  have hφ_eq : φ t x = Real.exp (-s₀ * t) * Φ (t, x) := by
    change φ t x = Real.exp (-s₀ * t) * (Real.exp (s₀ * t) * φ t x)
    rw [← mul_assoc, ← Real.exp_add, show -s₀ * t + s₀ * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hφ_eq, hsum_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
    mul_comm (Real.exp (-s₀ * t))]
  exact mul_le_mul_of_nonneg_right (by
    linarith [abs_sub_le (Φ (t, x)) (u (t, x)) (∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x),
      hbd t ht x]) (Real.exp_pos _).le

private lemma weighted_test_bound {d : ℕ} (s₀ : ℝ) (φ : ℝ → Vec d → ℝ)
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ∀ x : Vec d, |φ t x| ≤ M * Real.exp (-s₀ * t) := by
  let Φ := expWeightedTest s₀ φ hφ_cont hφ_supp
  refine ⟨‖Φ.toZeroAtInfty‖, norm_nonneg _, fun t x ↦ ?_⟩
  calc |φ t x| = Real.exp (-s₀ * t) * |Φ (t, x)| := by
        change |φ t x| = Real.exp (-s₀ * t) * |Real.exp (s₀ * t) * φ t x|
        rw [← abs_of_pos (Real.exp_pos (-s₀ * t)), ← abs_mul, ← mul_assoc, ← Real.exp_add]; simp
    _ ≤ ‖Φ.toZeroAtInfty‖ * Real.exp (-s₀ * t) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_c0_apply_le_norm Φ.toZeroAtInfty (t, x))
          (Real.exp_pos _).le

private lemma integrable_mul_weighted_test {d : ℕ} {s₀ : ℝ} {φ : ℝ → Vec d → ℝ}
    (hφ_cont : Continuous (Function.uncurry φ)) {MΦ : ℝ}
    (hφ_bd : ∀ t : ℝ, ∀ x : Vec d, |φ t x| ≤ MΦ * Real.exp (-s₀ * t))
    {g : Vec d → ℝ} (hg : Integrable g volume) (t : ℝ) :
    Integrable (fun x : Vec d ↦ g x * φ t x) volume :=
  (hg.bdd_mul (hφ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hφ_bd t x)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma exp_heatConv_sum_props {d : ℕ} {s₀ : ℝ} {n : ℕ} (c : Fin n → ℝ) {s : Fin n → ℝ}
    {χ : Fin n → Vec d → ℝ}
    (hreg : ∀ i, s₀ ≤ s i ∧ Continuous (χ i) ∧ Integrable (χ i) volume ∧
      Integrable (𝓕 (fun x : Vec d ↦ (χ i x : ℂ))) volume ∧
      (∃ M : ℝ, ∀ x : Vec d, |χ i x| ≤ M))
    {g : ℝ → Vec d → ℝ} {B : ℝ → ℝ} (hg_int : ∀ {t : ℝ}, 0 < t → Integrable (g t) volume)
    (hg_meas : ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (g t) xi) (volume.restrict (Set.Ioi 0)))
    (hg_le : ∀ {t : ℝ}, 0 < t → ∫ x : Vec d, |g t x| ≤ B t)
    (hB_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * B t) (Set.Ioi 0)) :
    (∀ {t : ℝ}, 0 < t →
      Integrable (fun x : Vec d ↦ g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x)
        volume) ∧
    (∀ {t : ℝ}, 0 < t →
      (∫ x : Vec d, g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x) =
        ∑ i : Fin n, c i * (Real.exp (-s i * t) * ∫ x : Vec d, g t x * χ i x)) ∧
    IntegrableOn (fun t : ℝ ↦
      ∫ x : Vec d, g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ),
        ∫ x : Vec d, g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x) =
      ∑ i : Fin n,
        c i * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s i * t) * ∫ x : Vec d, g t x * χ i x := by
  have hterm_x : ∀ {t : ℝ}, 0 < t → ∀ i : Fin n,
      Integrable (fun x : Vec d ↦ g t x * (c i * Real.exp (-s i * t) * χ i x)) volume :=
    fun {t} ht i ↦ by
      obtain ⟨M, hM⟩ := (hreg i).2.2.2.2
      exact (((hg_int ht).bdd_mul (hreg i).2.1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)).const_mul
        (c i * Real.exp (-s i * t))).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hsum_x : ∀ {t : ℝ}, 0 < t →
      Integrable (fun x : Vec d ↦ g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x)
        volume := fun {t} ht ↦ by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum Finset.univ fun i _ ↦ hterm_x ht i
  have hsum_eq : ∀ {t : ℝ}, 0 < t →
      (∫ x : Vec d, g t x * ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x) =
        ∑ i : Fin n, c i * (Real.exp (-s i * t) * ∫ x : Vec d, g t x * χ i x) := fun {t} ht ↦ by
    simp_rw [Finset.mul_sum]; rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_x ht i]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show (fun x : Vec d ↦ g t x * (c i * Real.exp (-s i * t) * χ i x)) =
          fun x : Vec d ↦ (c i * Real.exp (-s i * t)) * (g t x * χ i x) by ext x; ring,
        integral_const_mul, mul_assoc]
  have hterm_t : ∀ i : Fin n, IntegrableOn (fun t : ℝ ↦
      c i * (Real.exp (-s i * t) * ∫ x : Vec d, g t x * χ i x)) (Set.Ioi 0) := fun i ↦
    (single_term_laplace_parseval (hreg i).1 hg_int hg_meas hg_le hB_int
      (hreg i).2.1 (hreg i).2.2.1 (hreg i).2.2.2.1).1.const_mul _
  refine ⟨hsum_x, hsum_eq, (integrable_finsetSum Finset.univ fun i _ ↦ hterm_t i).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hsum_eq ht).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hsum_eq ht,
    integral_finsetSum Finset.univ fun i _ ↦ hterm_t i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

private lemma abs_integral_pairing_sub_le {d : ℕ} {g ψ₁ ψ₂ : Vec d → ℝ} {C : ℝ}
    (hg : Integrable g volume) (h1 : Integrable (fun x ↦ g x * ψ₁ x) volume)
    (h2 : Integrable (fun x ↦ g x * ψ₂ x) volume) (hdiff : ∀ x, |ψ₁ x - ψ₂ x| ≤ C) :
    |(∫ x, g x * ψ₁ x) - ∫ x, g x * ψ₂ x| ≤ C * ∫ x, |g x| := by
  rw [← integral_sub h1 h2]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono (h1.sub h2).norm
    (hg.abs.mul_const C) fun x ↦ ?_).trans_eq (by rw [integral_mul_const, mul_comm])
  simpa only [Real.norm_eq_abs, Pi.sub_apply, ← mul_sub, abs_mul] using
    mul_le_mul_of_nonneg_left (hdiff x) (abs_nonneg (g x))

private lemma integrableOn_spaceTime_pairing {d : ℕ} {s₀ : ℝ} {g : ℝ → Vec d → ℝ} {B : ℝ → ℝ}
    (hg_int : ∀ {t : ℝ}, 0 < t → Integrable (g t) volume) (hg_meas : ∀ xi : Vec d,
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (g t) xi) (volume.restrict (Set.Ioi 0)))
    (hg_le : ∀ {t : ℝ}, 0 < t → ∫ x : Vec d, |g t x| ≤ B t)
    (hB_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * B t) (Set.Ioi 0))
    (φ : ℝ → Vec d → ℝ) (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : Vec d, g t x * φ t x) (Set.Ioi 0) := by
  obtain ⟨MΦ, hMΦ, hφ_bd⟩ := weighted_test_bound s₀ φ hφ_cont hφ_supp
  choose n c s χ hreg happrox using fun k : ℕ ↦
    exists_exp_heatConv_approx s₀ φ hφ_cont hφ_supp (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hsum_p := fun k : ℕ ↦ exp_heatConv_sum_props (c k) (hreg k) hg_int hg_meas hg_le hB_int
  have hφt_int : ∀ {t : ℝ}, 0 < t → Integrable (fun x : Vec d ↦ g t x * φ t x) volume :=
    fun {t} ht ↦ integrable_mul_weighted_test hφ_cont hφ_bd (hg_int ht) t
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : Vec d, g t x * φ t x)
      (volume.restrict (Set.Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hsum_p k).2.2.1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) <| by
      simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.exp (-s₀ * t) * ∫ x : Vec d, |g t x|)
    rw [norm_sub_rev, Real.norm_eq_abs]
    exact (abs_integral_pairing_sub_le (hg_int ht) (hφt_int ht) ((hsum_p k).1 ht)
      (happrox k t ht.le)).trans_eq (by ring)
  refine (hB_int.const_mul MΦ).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h0 : Integrable (fun x : Vec d ↦ g t x * (0 : ℝ)) volume := by simp
  have hbd := abs_integral_pairing_sub_le (hg_int ht) (hφt_int ht) h0
    (fun x ↦ by simpa only [sub_zero] using hφ_bd t x)
  simp only [mul_zero, integral_zero, sub_zero] at hbd
  rw [Real.norm_eq_abs]
  refine hbd.trans ?_
  rw [show MΦ * Real.exp (-s₀ * t) * ∫ x : Vec d, |g t x| =
    MΦ * (Real.exp (-s₀ * t) * ∫ x : Vec d, |g t x|) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_le ht) (Real.exp_pos _).le) hMΦ

private lemma norm_setIntegral_pairing_sub_le {d : ℕ} {s₀ δ : ℝ} (hδ : 0 ≤ δ)
    {g : ℝ → Vec d → ℝ} {B : ℝ → ℝ} (hg_int : ∀ {t : ℝ}, 0 < t → Integrable (g t) volume)
    (hg_le : ∀ {t : ℝ}, 0 < t → ∫ x : Vec d, |g t x| ≤ B t)
    (hB_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * B t) (Set.Ioi 0))
    {ψ₁ ψ₂ : ℝ → Vec d → ℝ}
    (h1_int : IntegrableOn (fun t : ℝ ↦ ∫ x : Vec d, g t x * ψ₁ t x) (Set.Ioi 0))
    (h2_int : IntegrableOn (fun t : ℝ ↦ ∫ x : Vec d, g t x * ψ₂ t x) (Set.Ioi 0))
    (h1_x : ∀ {t : ℝ}, 0 < t → Integrable (fun x : Vec d ↦ g t x * ψ₁ t x) volume)
    (h2_x : ∀ {t : ℝ}, 0 < t → Integrable (fun x : Vec d ↦ g t x * ψ₂ t x) volume)
    (hdiff : ∀ t : ℝ, 0 ≤ t → ∀ x : Vec d, |ψ₁ t x - ψ₂ t x| ≤ δ * Real.exp (-s₀ * t)) :
    |(∫ t in Set.Ioi (0 : ℝ), ∫ x : Vec d, g t x * ψ₁ t x) -
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Vec d, g t x * ψ₂ t x| ≤
      δ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s₀ * t) * B t := by
  rw [← integral_sub h1_int h2_int, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (h1_int.sub h2_int).norm (hB_int.const_mul δ) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_integral_pairing_sub_le (hg_int ht) (h1_x ht) (h2_x ht) (hdiff t ht.le)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_le ht) (Real.exp_pos _).le) hδ

/-- Weak space-time convergence against compactly supported continuous tests `φ`. -/
theorem tendsto_spaceTime_integral_of_dualTransformRho_tendsto {d : ℕ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    {rhoEps : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {rho : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hrhoEps_int : ∀ {eps t : ℝ}, 0 < eps → 0 < t → Integrable (rhoEps eps t) volume)
    (hrhoEps_meas : ∀ {eps : ℝ}, 0 < eps → ∀ xi : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (rhoEps eps t) xi)
        (volume.restrict (Set.Ioi 0)))
    (hrhoEps_l1_bound : ∃ C₀ : ℝ, ∀ {eps : ℝ}, 0 < eps →
      IntegrableOn (fun t : ℝ ↦
          Real.exp (-s₀ * t) * ∫ x : EuclideanSpace ℝ (Fin d), |rhoEps eps t x|) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-s₀ * t) * ∫ x : EuclideanSpace ℝ (Fin d), |rhoEps eps t x|) ≤ C₀)
    (hrho_int : ∀ {t : ℝ}, 0 < t → Integrable (rho t) volume)
    (hrho_meas : ∀ xi : EuclideanSpace ℝ (Fin d),
      AEStronglyMeasurable (fun t : ℝ ↦ physFourier (rho t) xi)
        (volume.restrict (Set.Ioi 0)))
    (hrho_l1_le : ∃ M₀ : ℝ, ∀ {t : ℝ}, 0 < t → ∫ x : EuclideanSpace ℝ (Fin d), |rho t x| ≤ M₀)
    (hlap_lim : ∀ {s : ℝ}, s₀ ≤ s → ∀ xi : EuclideanSpace ℝ (Fin d),
      Tendsto (fun eps ↦ timeLaplace (fun t ↦ physFourier (rhoEps eps t) xi) s) (𝓝[>] 0)
        (𝓝 (timeLaplace (fun t ↦ physFourier (rho t) xi) s)))
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    (∀ {eps : ℝ}, 0 < eps →
      IntegrableOn (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), rhoEps eps t x * φ t x)
        (Set.Ioi 0)) ∧
    IntegrableOn (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d), rho t x * φ t x) (Set.Ioi 0) ∧
    Tendsto (fun eps : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
        ∫ x : EuclideanSpace ℝ (Fin d), rhoEps eps t x * φ t x) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d), rho t x * φ t x)) := by
  obtain ⟨C₀, hC₀⟩ := hrhoEps_l1_bound; obtain ⟨M₀, hM₀⟩ := hrho_l1_le
  let I : (ℝ → Vec d → ℝ) → (ℝ → Vec d → ℝ) → ℝ := fun g ψ ↦
    ∫ t in Set.Ioi (0 : ℝ), ∫ x : Vec d, g t x * ψ t x
  have hB_rho : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * max M₀ 0) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_const hs₀
  have hint_eps : ∀ {eps : ℝ}, 0 < eps →
      IntegrableOn (fun t : ℝ ↦ ∫ x : Vec d, rhoEps eps t x * φ t x) (Set.Ioi 0) :=
    fun {eps} heps ↦ integrableOn_spaceTime_pairing (hrhoEps_int heps) (hrhoEps_meas heps)
      (fun _ ↦ le_rfl) (hC₀ heps).1 φ hφ_cont hφ_supp
  have hint_rho : IntegrableOn (fun t : ℝ ↦ ∫ x : Vec d, rho t x * φ t x) (Set.Ioi 0) :=
    integrableOn_spaceTime_pairing hrho_int hrho_meas
      (fun {t} ht ↦ (hM₀ ht).trans (le_max_left _ _)) hB_rho φ hφ_cont hφ_supp
  refine ⟨hint_eps, hint_rho, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let K : ℝ := max C₀ 0 + max M₀ 0 / s₀ + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := ε / (3 * K)
  have hδ : 0 < δ := by positivity
  have hε3 : δ * K = ε / 3 := by dsimp [δ]; field_simp [hK.ne']
  obtain ⟨n, c, s, χ, hreg, happrox⟩ := exists_exp_heatConv_approx s₀ φ hφ_cont hφ_supp hδ
  obtain ⟨MΦ, _, hφ_bd⟩ := weighted_test_bound s₀ φ hφ_cont hφ_supp
  let φApp : ℝ → Vec d → ℝ := fun t x ↦ ∑ i : Fin n, c i * Real.exp (-s i * t) * χ i x
  have hsum_rho := exp_heatConv_sum_props c hreg hrho_int hrho_meas
    (fun {t} ht ↦ (hM₀ ht).trans (le_max_left _ _)) hB_rho
  have hsum_eps : ∀ {eps : ℝ}, 0 < eps → _ := fun {eps} heps ↦
    exp_heatConv_sum_props c hreg (hrhoEps_int heps) (hrhoEps_meas heps)
      (fun _ ↦ le_rfl) (hC₀ heps).1
  have herr_rho : |I rho φ - I rho φApp| < ε / 3 := by
    have hle := norm_setIntegral_pairing_sub_le hδ.le hrho_int
      (fun {t} ht ↦ (hM₀ ht).trans (le_max_left _ _)) hB_rho hint_rho hsum_rho.2.2.1
      (fun {t} ht ↦ integrable_mul_weighted_test hφ_cont hφ_bd (hrho_int ht) t)
      hsum_rho.1 happrox
    have hB_eq : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s₀ * t) * max M₀ 0 = max M₀ 0 / s₀ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hs₀) 0]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [hB_eq] at hle
    have hlt := mul_lt_mul_of_pos_left
      (show max M₀ 0 / s₀ < K by dsimp [K]; linarith [le_max_right C₀ 0]) hδ
    dsimp only [I]; linarith
  have hlim_app : Tendsto (fun eps : ℝ ↦ I (rhoEps eps) φApp) (𝓝[>] 0) (𝓝 (I rho φApp)) := by
    have hsum_lim : Tendsto (fun eps : ℝ ↦ ∑ i : Fin n, c i *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s i * t) * ∫ x : Vec d, rhoEps eps t x * χ i x)
        (𝓝[>] 0) (𝓝 (∑ i : Fin n, c i *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s i * t) * ∫ x : Vec d, rho t x * χ i x)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul <|
        single_term_tendsto hs₀ (hreg i).1 hrhoEps_int hrhoEps_meas hC₀ hrho_int hrho_meas
          hM₀ hlap_lim (hreg i).2.1 (hreg i).2.2.1 (hreg i).2.2.2.1
    dsimp only [I]; rw [hsum_rho.2.2.2]
    exact hsum_lim.congr' (eventually_mem_nhdsWithin.mono fun eps heps ↦
      ((hsum_eps heps).2.2.2).symm)
  filter_upwards [(Metric.tendsto_nhds.mp hlim_app (ε / 3) (by positivity)),
    self_mem_nhdsWithin] with eps h_app (heps : 0 < eps)
  have herr_eps : |I (rhoEps eps) φ - I (rhoEps eps) φApp| < ε / 3 := by
    have hle := norm_setIntegral_pairing_sub_le hδ.le (hrhoEps_int heps) (fun _ ↦ le_rfl)
      (hC₀ heps).1 (hint_eps heps) (hsum_eps heps).2.2.1
      (fun {t} ht ↦ integrable_mul_weighted_test hφ_cont hφ_bd (hrhoEps_int heps ht) t)
      (hsum_eps heps).1 happrox
    have hle2 := hle.trans
      (mul_le_mul_of_nonneg_left ((hC₀ heps).2.trans (le_max_left C₀ 0)) hδ.le)
    have hlt := mul_lt_mul_of_pos_left
      (show max C₀ 0 < K by dsimp [K]; linarith [div_nonneg (le_max_right M₀ 0) hs₀.le]) hδ
    dsimp only [I]; linarith
  rw [Real.dist_eq] at h_app ⊢
  have h1 := abs_sub_le (I (rhoEps eps) φ) (I (rhoEps eps) φApp) (I rho φ)
  have h2 := abs_sub_le (I (rhoEps eps) φApp) (I rho φApp) (I rho φ)
  rw [abs_sub_comm (I rho φApp)] at h2
  dsimp only [I] at h1 h2 herr_rho herr_eps ⊢; linarith

end WeakConvergence

end

end Papers.arxiv_2501_02240
