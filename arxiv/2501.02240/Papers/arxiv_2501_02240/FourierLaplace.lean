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

public import Papers.arxiv_2501_02240.LaplaceFourierODE
public import TauCeti.Analysis.Complex.LaplaceTransform
public import TauCeti.Analysis.Fourier.Decay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Spatial-Fourier, Temporal-Laplace Transforms, and Kinetic Transform Regularity

Defines the macroscopic spatial density `macroDensity`, the angular-frequency spatial Fourier
transform `physFourier`, the temporal Laplace transform `timeLaplace`, the joint transforms
`dualTransformF` and `dualTransformRho`, basic linearity/domination/IBP/parametric-derivative
lemmas, and the `Prop`-valued analytical regularity predicate `KineticTransformRegularity`.

## Main declarations

- `Papers.«arxiv-2501.02240».macroDensity`: macroscopic density
  `\rho(t, x) = \int_{\mathbb{V}} \int_{\mathbb{R}} f(t, x, v, m) \, dm \, dv`.
- `Papers.«arxiv-2501.02240».physFourier`, `Papers.«arxiv-2501.02240».physFourier_eq_fourier`,
  `Papers.«arxiv-2501.02240».physFourier_fderiv_apply`,
  `Papers.«arxiv-2501.02240».norm_physFourier_le`: angular-frequency Fourier transform on
  `\mathbb{R}^d`, directional derivative identity, and `L^1` bound.
- `Papers.«arxiv-2501.02240».timeLaplace`, `Papers.«arxiv-2501.02240».norm_timeLaplace_le`:
  temporal Laplace transform on `(0, \infty)` and `L^\infty` bound.
- `Papers.«arxiv-2501.02240».dualTransformF`, `Papers.«arxiv-2501.02240».dualTransformRho`:
  joint Laplace–Fourier transforms `\tilde{\hat{f}}(s, \xi, v, m)` and
  `\tilde{\hat{\rho}}(s, \xi)`.
- `Papers.«arxiv-2501.02240».KineticTransformRegularity`: analytical regularity, dominating
  integrable profiles, initial-layer moment control, and Fubini integrability hypotheses.

## Source correspondence

In `main.tex`:
- `\eqref{pdemodel}`, `\eqref{thmselfsimilar}`, `\eqref{thmdiffusion}`: `macroDensity`
- `\S4.1`, `\eqref{fourierlaplace2}`--`\eqref{limmtoinfty}`: `physFourier`, `timeLaplace`,
  `dualTransformF`, `dualTransformRho`, `KineticTransformRegularity`
-/

public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Complex Real Filter Topology
open scoped FourierTransform RealInnerProductSpace InnerProductSpace

noncomputable section

/-- Macroscopic particle density
`\rho(t, x) = \int_{\mathbb{V}} \int_{\mathbb{R}} f(t, x, v, m) \, dm \, dv`. -/
@[expose] def macroDensity {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v : VelocitySpace d, (∫ m : ℝ, f t x v m) ∂velocityMeasure d

/-- Unfolding lemma for `macroDensity`. -/
lemma macroDensity_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    macroDensity f t x = ∫ v : VelocitySpace d, (∫ m : ℝ, f t x v m) ∂velocityMeasure d :=
  rfl

@[simp]
lemma macroDensity_zero {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    macroDensity (d := d) 0 t x = 0 := by simp [macroDensity_def]

/-- Angular-frequency spatial Fourier transform
`\hat{g}(\xi) = \int_{\mathbb{R}^d} e^{-i \langle x, \xi \rangle} g(x) \, dx`. -/
@[expose] def physFourier {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • (g x : ℂ)

/-- Unfolding lemma for `physFourier`. -/
lemma physFourier_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier g xi =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • (g x : ℂ) :=
  rfl

@[simp]
lemma physFourier_zero {d : ℕ} (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (d := d) 0 xi = 0 := by simp [physFourier_def]

/-- Identification of `physFourier` with Mathlib's `𝓕` at `(2\pi)^{-1} \xi`. -/
lemma physFourier_eq_fourier {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier g xi =
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) ((2 * Real.pi)⁻¹ • xi) := by
  rw [physFourier_def]
  simpa using
    TauCeti.integral_exp_smul_eq_fourier (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) xi

/-- Directional derivative identity `\widehat{\partial_v g}(\xi) = i \langle \xi, v \rangle`
`\hat{g}(\xi)` for integrable differentiable `g` with integrable Fréchet derivative. -/
lemma physFourier_fderiv_apply {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_int : Integrable g) (hg_diff : Differentiable ℝ g)
    (hg_fderiv : Integrable (fderiv ℝ g))
    (v xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ fderiv ℝ g x v) xi =
      Complex.I * (⟪xi, v⟫ : ℂ) * physFourier g xi := by
  let gC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  have hgC_int : Integrable gC := Complex.ofRealCLM.integrable_comp hg_int
  have hgC_diff : Differentiable ℝ gC := Complex.ofRealCLM.differentiable.comp hg_diff
  have hfderiv_eq : fderiv ℝ gC = fun x ↦ Complex.ofRealCLM.comp (fderiv ℝ g x) := by
    ext x w
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x (hg_diff x).hasFDerivAt).fderiv
    change (fderiv ℝ (⇑Complex.ofRealCLM ∘ g) x) w = _; rw [hcomp]
  have hgC_fderiv : Integrable (fderiv ℝ gC) := by
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ ℂ
      Complex.ofRealCLM).integrable_comp hg_fderiv
  have hfun_eq : (fun x ↦ ((fderiv ℝ g x v : ℝ) : ℂ)) = fun x ↦ fderiv ℝ gC x v := by
    ext x; simp [hfderiv_eq]
  rw [physFourier_eq_fourier, physFourier_eq_fourier, hfun_eq,
    TauCeti.fourier_fderiv_apply hgC_int hgC_diff hgC_fderiv v ((2 * Real.pi)⁻¹ • xi),
    smul_eq_mul]
  congr 1; rw [real_inner_smul_left]; push_cast
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp [hpi]

lemma norm_cexp_neg_inner {d : ℕ} (x xi : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))‖ = 1 := by
  have hre : (-((⟪x, xi⟫ : ℂ) * Complex.I)).re = 0 := by simp
  simp [Complex.norm_exp, hre]

private lemma norm_cexp_neg_mul (s t : ℝ) :
    ‖Complex.exp (-(s : ℂ) * (t : ℂ))‖ = Real.exp (-s * t) := by
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]

/-- Uniform `L^1` bound `\|\hat{g}(\xi)\| \le \int_{\mathbb{R}^d} \|g(x)\| \, dx`. -/
lemma norm_physFourier_le {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖physFourier g xi‖ ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖g x‖ := by
  rw [physFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with x; simp [norm_cexp_neg_inner]

/-- Temporal Laplace transform `\tilde{h}(s) = \int_0^\infty e^{-s t} h(t) \, dt`. -/
@[expose] def timeLaplace (h : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * h t

/-- Unfolding lemma for `timeLaplace`. -/
lemma timeLaplace_def (h : ℝ → ℂ) (s : ℝ) :
    timeLaplace h s =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * h t :=
  rfl

@[simp]
lemma timeLaplace_zero (s : ℝ) : timeLaplace 0 s = 0 := by simp [timeLaplace_def]

/-- Uniform bound `\|\tilde{h}(s)\| \le M / s` when `s > 0` and `\|h(t)\| \le M` for `t > 0`. -/
lemma norm_timeLaplace_le {h : ℝ → ℂ} {s M : ℝ} (hs : 0 < s)
    (hbound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖h t‖ ≤ M) :
    ‖timeLaplace h s‖ ≤ M / s := by
  have hM : 0 ≤ M := (norm_nonneg (h 1)).trans (hbound 1 zero_lt_one)
  by_cases hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0))
  · let h₀ : ℝ → ℂ := fun t ↦ if t = 0 then 0 else h t
    have heq_Ioi : Set.EqOn h₀ h (Set.Ioi 0) :=
      fun t ht ↦ ite_eq_right_iff.mpr fun h0 ↦ (ne_of_gt ht h0).elim
    have hmeas_Ici : AEStronglyMeasurable h₀ (volume.restrict (Set.Ici 0)) := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact hmeas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (heq_Ioi ht).symm)
    have hbound_Ici : ∀ t ∈ Set.Ici (0 : ℝ), ‖h₀ t‖ ≤ M := by
      intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hpos
      · simp [h₀, hM]
      · simpa [h₀, ne_of_gt hpos] using hbound t hpos
    have htail := TauCeti.norm_integral_sub_intervalIntegral_mul_cexp_neg_mul_le
      (z := (s : ℂ)) hmeas_Ici hbound_Ici (by simpa using hs) le_rfl
    simp only [intervalIntegral.integral_same, sub_zero, Complex.ofReal_re, mul_zero,
      Real.exp_zero, mul_one, integral_Ici_eq_integral_Ioi] at htail
    have hint_eq : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) =
        ∫ t in Set.Ioi (0 : ℝ), h₀ t * Complex.exp (-(s : ℂ) * (t : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq_Ioi ht, mul_comm]
    rw [timeLaplace_def, hint_eq]; exact htail
  · have hnot : ¬ AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t)
        (volume.restrict (Set.Ioi 0)) := by
      intro hm
      exact hmeas ((TauCeti.aestronglyMeasurable_mul_cexp_neg_mul_iff (s : ℂ)).mp
        (by simpa [mul_comm] using hm))
    rw [timeLaplace_def, integral_undef (fun hint ↦ hnot hint.aestronglyMeasurable), norm_zero]
    exact div_nonneg hM hs.le

/-- Joint spatial-Fourier and temporal-Laplace transform `\tilde{\hat{f}}(s, \xi, v, m)` of a
kinetic density `f(t, x, v, m)`. -/
@[expose] def dualTransformF {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) : ℂ :=
  timeLaplace (fun t ↦ physFourier (fun x ↦ f t x v m) xi) s

/-- Unfolding lemma for `dualTransformF`. -/
lemma dualTransformF_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) :
    dualTransformF f s xi v m =
      timeLaplace (fun t ↦ physFourier (fun x ↦ f t x v m) xi) s :=
  rfl

@[simp]
lemma dualTransformF_zero {d : ℕ} (s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (v : VelocitySpace d) (m : ℝ) :
    dualTransformF (d := d) 0 s xi v m = 0 := by
  simp [dualTransformF_def, physFourier_def, timeLaplace_def]

/-- Joint spatial-Fourier and temporal-Laplace transform `\tilde{\hat{\rho}}(s, \xi)` of the
macroscopic density `\rho(t, x) = \int_{\mathbb{V}} \int_{\mathbb{R}} f(t, x, v, m) \, dm \, dv`. -/
@[expose] def dualTransformRho {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  timeLaplace (fun t ↦ physFourier (macroDensity f t) xi) s

/-- Unfolding lemma for `dualTransformRho`. -/
lemma dualTransformRho_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    dualTransformRho f s xi =
      timeLaplace (fun t ↦ physFourier (macroDensity f t) xi) s :=
  rfl

@[simp]
lemma dualTransformRho_zero {d : ℕ} (s : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    dualTransformRho (d := d) 0 s xi = 0 := by
  simp [dualTransformRho_def, physFourier_def, macroDensity_def, timeLaplace_def]

/-- Standard analytical regularity, dominating integrable profiles, initial-layer moment control,
and Fubini integrability hypotheses justifying differentiation under the integral sign,
integration by parts in `t` and `m`, and order-of-integration swaps for `f(t, x, v, m)`. -/
structure KineticTransformRegularity {d : ℕ} (s : ℝ) (xi : EuclideanSpace ℝ (Fin d))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ) : Prop where
  hB0_dom : ∃ B0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ t > 0, Integrable (B0 t)) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x, B0 t x) (Set.Ioi 0) ∧
    Tendsto (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x, B0 t x) atTop (𝓝 0) ∧
    (∀ t > 0, ∀ x v m, |f t x v m| ≤ B0 t x)
  hf_meas : ∀ t > 0, ∀ v m, AEStronglyMeasurable (fun x ↦ f t x v m) volume
  hf_hat_meas : ∀ v m, AEStronglyMeasurable
    (fun t : ℝ ↦ physFourier (fun x ↦ f t x v m) xi) (volume.restrict (Set.Ioi 0))
  hf_hat_int_m : ∀ t > 0, ∀ w, Integrable (fun m : ℝ ↦ physFourier (fun x ↦ f t x w m) xi) volume
  hBt_dom : ∀ η > 0, ∃ Bt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ t > 0, Integrable (Bt t)) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x, Bt t x) (Set.Ioi 0) ∧
    (∀ t > 0, ∀ t' ∈ Set.Ioo (t / 2) (t + 1), ∀ x v m, η ≤ |m| →
      |deriv (fun u ↦ f u x v m) t'| ≤ Bt t x)
  hBt_loc : ∀ t > 0, ∃ Bt_loc : EuclideanSpace ℝ (Fin d) → ℝ, Integrable Bt_loc ∧
    (∀ t' ∈ Set.Ioo (t / 2) (t + 1), ∀ x v m, m ≠ 0 →
      |deriv (fun u ↦ f u x v m) t'| ≤ Bt_loc x)
  hdt_meas : ∀ t > 0, ∀ v m, m ≠ 0 →
    AEStronglyMeasurable (fun x ↦ deriv (fun u ↦ f u x v m) t) volume
  hdt_hat_meas : ∀ v m, m ≠ 0 → AEStronglyMeasurable
    (fun t : ℝ ↦ physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi) (volume.restrict (Set.Ioi 0))
  hgrad_int : ∀ t > 0, ∀ v m, m ≠ 0 → Integrable (fderiv ℝ (fun x' ↦ f t x' v m))
  hBm1_dom : ∀ η > 0, ∃ Bm1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ t > 0, Integrable (Bm1 t)) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x, Bm1 t x) (Set.Ioi 0) ∧
    (∀ t > 0, ∀ x v m, η ≤ |m| → |deriv (fun m' ↦ f t x v m') m| ≤ Bm1 t x)
  hBm1_loc : ∀ t > 0, ∃ Bm1_loc : EuclideanSpace ℝ (Fin d) → ℝ, Integrable Bm1_loc ∧
    (∀ x v m, m ≠ 0 → |deriv (fun m' ↦ f t x v m') m| ≤ Bm1_loc x)
  hdm1_meas : ∀ t > 0, ∀ v m, m ≠ 0 →
    AEStronglyMeasurable (fun x ↦ deriv (fun m' ↦ f t x v m') m) volume
  hdm1_hat_meas : ∀ v m, m ≠ 0 → AEStronglyMeasurable
    (fun t : ℝ ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi)
    (volume.restrict (Set.Ioi 0))
  hBm2_dom : ∀ η > 0, ∃ Bm2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ t > 0, Integrable (Bm2 t)) ∧
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * ∫ x, Bm2 t x) (Set.Ioi 0) ∧
    (∀ t > 0, ∀ x v m, η ≤ |m| →
      |deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m| ≤ Bm2 t x)
  hBm2_loc : ∀ t > 0, ∃ Bm2_loc : EuclideanSpace ℝ (Fin d) → ℝ, Integrable Bm2_loc ∧
    (∀ x v m, m ≠ 0 →
      |deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m| ≤ Bm2_loc x)
  hdm2_meas : ∀ t > 0, ∀ v m, m ≠ 0 →
    AEStronglyMeasurable (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) volume
  hdm2_hat_meas : ∀ v m, m ≠ 0 → AEStronglyMeasurable
    (fun t : ℝ ↦ physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi)
    (volume.restrict (Set.Ioi 0))
  hinit_off : ∀ x v m, m ≠ 0 → Tendsto (fun t : ℝ ↦ f t x v m) (𝓝[>] 0) (𝓝 0)
  hinit_mom : ∀ x v, Tendsto (fun t : ℝ ↦ ∫ m, |m| * |f t x v m|) (𝓝[>] 0) (𝓝 0)
  hf_int_m : ∀ t > 0, ∀ x v,
    Integrable (fun m : ℝ ↦ f t x v m) ∧ Integrable (fun m : ℝ ↦ |m| * |f t x v m|)
  hf_int_vm : ∀ t > 0, ∀ x,
    Integrable (fun z : VelocitySpace d × ℝ ↦ f t x z.1 z.2) ((velocityMeasure d).prod volume)
  hinit_dom : ∃ G0 : EuclideanSpace ℝ (Fin d) → ℝ, Integrable G0 ∧
    (∀ η > 0, ∃ Gη : EuclideanSpace ℝ (Fin d) → ℝ, Integrable Gη ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x v m, η ≤ |m| → |f t x v m| ≤ Gη x) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x v (δ : ℝ), 0 < δ → δ < 1 →
      |∫ m in Set.Ioo (-δ) δ, f t x v m| ≤ G0 x)
  htumb_fubini_x : ∀ t > 0, Integrable (fun p : EuclideanSpace ℝ (Fin d) × (VelocitySpace d × ℝ) ↦
    Complex.exp (-((⟪p.1, xi⟫ : ℂ) * Complex.I)) •
      ((tumblingRate p.2.2 * f t p.1 p.2.1 p.2.2 : ℝ) : ℂ))
    (volume.prod ((velocityMeasure d).prod volume))
  htumb_fubini_t : Integrable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
    Complex.exp (-(s : ℂ) * (p.1 : ℂ)) *
      ((tumblingRate p.2.2 : ℂ) * physFourier (fun x ↦ f p.1 x p.2.1 p.2.2) xi))
    ((volume.restrict (Set.Ioi 0)).prod ((velocityMeasure d).prod volume))
  hloc_fubini_x : ∀ t > 0, ∀ v (δ : ℝ), 0 < δ → Integrable
    (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f t p.1 v p.2)
    (volume.prod (volume.restrict (Set.Ioo (-δ) δ)))
  hloc_meas_m : ∀ t > 0, ∀ v,
    AEStronglyMeasurable (fun m : ℝ ↦ physFourier (fun x ↦ f t x v m) xi) volume ∧
    AEStronglyMeasurable
      (fun m : ℝ ↦ physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi) volume ∧
    AEStronglyMeasurable
      (fun m : ℝ ↦ physFourier (fun x ↦ deriv (fun m' ↦ f t x v m') m) xi) volume ∧
    AEStronglyMeasurable (fun m : ℝ ↦
      physFourier (fun x ↦ deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m) xi) volume
  hloc_meas_t : ∀ v (δ : ℝ), 0 < δ →
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ m in Set.Ioo (-δ) δ, physFourier (fun x ↦ f t x v m) xi)
      (volume.restrict (Set.Ioi 0)) ∧
    AEStronglyMeasurable (fun t : ℝ ↦
      ∫ m in Set.Ioo (-δ) δ, physFourier (fun x ↦ deriv (fun u ↦ f u x v m) t) xi)
      (volume.restrict (Set.Ioi 0))
  hfull_fubini_x : ∀ t > 0, Integrable
    (fun p : EuclideanSpace ℝ (Fin d) × (VelocitySpace d × ℝ) ↦ f t p.1 p.2.1 p.2.2)
    (volume.prod ((velocityMeasure d).prod volume))
  hfull_fubini_t : Integrable (fun p : ℝ × (VelocitySpace d × ℝ) ↦
    Complex.exp (-(s : ℂ) * (p.1 : ℂ)) * physFourier (fun x ↦ f p.1 x p.2.1 p.2.2) xi)
    ((volume.restrict (Set.Ioi 0)).prod ((velocityMeasure d).prod volume))

private lemma integrable_physFourier_term {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g) (xi : EuclideanSpace ℝ (Fin d)) : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • (g x : ℂ)) :=
  by simpa using TauCeti.integrable_exp_neg_inner_smul (Complex.ofRealCLM.integrable_comp hg) xi

lemma physFourier_add {d : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ g₁ x + g₂ x) xi = physFourier g₁ xi + physFourier g₂ xi := by
  simp only [physFourier_def, Complex.ofReal_add, smul_add]
  exact integral_add (integrable_physFourier_term hg₁ xi) (integrable_physFourier_term hg₂ xi)

lemma physFourier_sub {d : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂) (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ g₁ x - g₂ x) xi = physFourier g₁ xi - physFourier g₂ xi := by
  simp only [physFourier_def, Complex.ofReal_sub, smul_sub]
  exact integral_sub (integrable_physFourier_term hg₁ xi) (integrable_physFourier_term hg₂ xi)

lemma physFourier_const_mul {d : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (xi : EuclideanSpace ℝ (Fin d)) :
    physFourier (fun x ↦ c * g x) xi = (c : ℂ) * physFourier g xi := by
  rw [physFourier_def, physFourier_def, ← integral_const_mul]
  congr 1 with x; simp [Complex.ofReal_mul, smul_eq_mul]; ring

lemma timeLaplace_add {h₁ h₂ : ℝ → ℂ} {s : ℝ}
    (hh₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₁ t) (Set.Ioi 0))
    (hh₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₂ t) (Set.Ioi 0)) :
    timeLaplace (fun t ↦ h₁ t + h₂ t) s = timeLaplace h₁ s + timeLaplace h₂ s := by
  simp only [timeLaplace_def, mul_add]; exact integral_add hh₁ hh₂

lemma timeLaplace_sub {h₁ h₂ : ℝ → ℂ} {s : ℝ}
    (hh₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₁ t) (Set.Ioi 0))
    (hh₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h₂ t) (Set.Ioi 0)) :
    timeLaplace (fun t ↦ h₁ t - h₂ t) s = timeLaplace h₁ s - timeLaplace h₂ s := by
  simp only [timeLaplace_def, mul_sub]; exact integral_sub hh₁ hh₂

lemma timeLaplace_const_mul (c : ℂ) (h : ℝ → ℂ) (s : ℝ) :
    timeLaplace (fun t ↦ c * h t) s = c * timeLaplace h s := by
  rw [timeLaplace_def, timeLaplace_def, ← integral_const_mul]; congr 1 with t; ring

private lemma integrableOn_laplace_const_mul {h : ℝ → ℂ} {s : ℝ} (c : ℂ)
    (hh : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (c * h t)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (hh.const_mul c) (fun _ _ ↦ by ring) measurableSet_Ioi

lemma integrable_of_abs_le {d : ℕ} {g B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Integrable B) (hmeas : AEStronglyMeasurable g volume) (hle : ∀ x, |g x| ≤ B x) :
    Integrable g :=
  hB.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hle x)

lemma norm_physFourier_le_bound {d : ℕ} {g B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : Integrable B) (hmeas : AEStronglyMeasurable g volume) (hle : ∀ x, |g x| ≤ B x)
    (xi : EuclideanSpace ℝ (Fin d)) : ‖physFourier g xi‖ ≤ ∫ x, B x :=
  (norm_physFourier_le g xi).trans (integral_mono (integrable_of_abs_le hB hmeas hle).norm hB
    fun x ↦ by simpa [Real.norm_eq_abs] using hle x)

lemma integrable_cexp_inner_smul_prod {d : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : EuclideanSpace ℝ (Fin d) × α → ℝ}
    (hg : Integrable g (volume.prod μ)) (xi : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × α ↦
      Complex.exp (-((⟪p.1, xi⟫ : ℂ) * Complex.I)) • ((g p : ℝ) : ℂ)) (volume.prod μ) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) := by fun_prop
  exact hg.norm.mono' ((hc.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun p ↦ by simp [norm_cexp_neg_inner])

lemma tendsto_physFourier_zero_of_dom {d : ℕ} {ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] {g : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (xi : EuclideanSpace ℝ (Fin d))
    (hmeas : ∀ᶠ i in L, AEStronglyMeasurable (g i) volume)
    (hbound : ∀ᶠ i in L, ∀ x, |g i x| ≤ B x) (hB : Integrable B)
    (hpt : ∀ x, Tendsto (fun i ↦ g i x) L (𝓝 0)) :
    Tendsto (fun i ↦ physFourier (g i) xi) L (𝓝 0) := by
  have hdom : Tendsto (fun i ↦ ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)) • ((g i x : ℝ) : ℂ)) L
      (𝓝 (∫ _x : EuclideanSpace ℝ (Fin d), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
    · filter_upwards [hmeas] with i hi
      exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))).aestronglyMeasurable.smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hi)
    · filter_upwards [hbound] with i hi; refine Filter.Eventually.of_forall fun x ↦ ?_
      simp only [norm_smul, norm_cexp_neg_inner, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hi x
    · filter_upwards with x
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpt x)).const_smul
        (Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I)))
  simpa [physFourier_def] using hdom

lemma integrableOn_laplace_of_bound {h : ℝ → ℂ} {B : ℝ → ℝ} {s : ℝ}
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi 0)))
    (hB : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * B t) (Set.Ioi 0))
    (hle : ∀ t ∈ Set.Ioi (0 : ℝ), ‖h t‖ ≤ B t) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * h t) (Set.Ioi 0) := by
  refine hB.mono' ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ))).aestronglyMeasurable.mul hmeas)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, norm_cexp_neg_mul]; exact mul_le_mul_of_nonneg_left (hle t ht) (Real.exp_pos _).le

private lemma integrableOn_laplace_mul_const {B : ℝ → ℝ} {s c : ℝ}
    (hB : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * B t) (Set.Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (B t * c)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (hB.mul_const c) (fun _ _ ↦ by ring) measurableSet_Ioi

lemma ae_ne_zero_Ioo (δ : ℝ) : ∀ᵐ m ∂(volume.restrict (Set.Ioo (-δ) δ)), m ≠ 0 := by
  refine ae_restrict_of_ae (ae_iff.mpr ?_)
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton

lemma integrableOn_Ioo_of_norm_le_ne_zero {g : ℝ → ℂ} {C δ : ℝ}
    (hmeas : AEStronglyMeasurable g volume) (hle : ∀ m : ℝ, m ≠ 0 → ‖g m‖ ≤ C) :
    IntegrableOn g (Set.Ioo (-δ) δ) := by
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)).mono' hmeas.restrict ?_
  filter_upwards [ae_ne_zero_Ioo δ] with m hm; exact hle m hm

lemma integral_Ioo_norm_le_of_ne_zero {H : ℝ → ℂ} {B δ : ℝ} (hδ : 0 < δ)
    (hmeas : AEStronglyMeasurable H volume) (hle : ∀ m : ℝ, m ≠ 0 → ‖H m‖ ≤ B) :
    ‖∫ m in Set.Ioo (-δ) δ, H m‖ ≤ B * (2 * δ) := by
  calc ‖∫ m in Set.Ioo (-δ) δ, H m‖ ≤ ∫ m in Set.Ioo (-δ) δ, ‖H m‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _m in Set.Ioo (-δ) δ, B := by
        refine setIntegral_mono_ae_restrict (integrableOn_Ioo_of_norm_le_ne_zero hmeas hle).norm
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
        filter_upwards [ae_ne_zero_Ioo δ] with m hm; exact hle m hm
    _ = B * (2 * δ) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]; ring

lemma tendsto_interval_split_Ioo {g : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn g (Set.Ioo (-δ) δ)) :
    Tendsto (fun η : ℝ ↦ (∫ m in η..δ, g m) + (∫ m in (-δ)..(-η), g m)) (𝓝[>] 0)
      (𝓝 (∫ m in Set.Ioo (-δ) δ, g m)) := by
  have hdom : Tendsto (fun η : ℝ ↦ ∫ m in Set.Ioo (-δ) δ,
      ((Set.Ioc η δ).indicator g m + (Set.Ioc (-δ) (-η)).indicator g m))
      (𝓝[>] 0) (𝓝 (∫ m in Set.Ioo (-δ) δ, g m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun m ↦ ‖g m‖ + ‖g m‖)
      (Filter.Eventually.of_forall fun η ↦
        (hint.aestronglyMeasurable.indicator measurableSet_Ioc).add
          (hint.aestronglyMeasurable.indicator measurableSet_Ioc))
      (Filter.Eventually.of_forall fun η ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun m _ ↦
        (norm_add_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _)
          (norm_indicator_le_norm_self _ _))) (hint.norm.add hint.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_zero_Ioo δ] with m hm hm0
    rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
    · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          (Set.Ioc η δ).indicator g m + (Set.Ioc (-δ) (-η)).indicator g m = g m := by
        filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hm_neg)] with η hη
        simp [Set.indicator_of_notMem (fun h : m ∈ Set.Ioc η δ ↦ by linarith [h.1, hη.1]),
          Set.indicator_of_mem (show m ∈ Set.Ioc (-δ) (-η) from ⟨hm.1, by linarith [hη.2]⟩)]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
          (Set.Ioc η δ).indicator g m + (Set.Ioc (-δ) (-η)).indicator g m = g m := by
        filter_upwards [Ioo_mem_nhdsGT hm_pos] with η hη
        simp [Set.indicator_of_mem (show m ∈ Set.Ioc η δ from ⟨hη.2, hm.2.le⟩),
          Set.indicator_of_notMem (fun h : m ∈ Set.Ioc (-δ) (-η) ↦ by linarith [h.2, hη.1])]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine hdom.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  have h1 : ∫ m in Set.Ioo (-δ) δ, (Set.Ioc η δ).indicator g m = ∫ m in η..δ, g m := by
    rw [setIntegral_indicator measurableSet_Ioc, show Set.Ioo (-δ) δ ∩ Set.Ioc η δ = Set.Ioo η δ by
      ext m; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨by linarith [hη.1, h.1], h.2⟩, h.1, h.2.le⟩⟩,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hη.2.le]
  have h2 : ∫ m in Set.Ioo (-δ) δ, (Set.Ioc (-δ) (-η)).indicator g m = ∫ m in (-δ)..(-η), g m := by
    rw [setIntegral_indicator measurableSet_Ioc,
      show Set.Ioo (-δ) δ ∩ Set.Ioc (-δ) (-η) = Set.Ioc (-δ) (-η) by
        ext m; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, by linarith [hη.1, h.2]⟩, h⟩⟩,
      intervalIntegral.integral_of_le (by linarith [hη.2])]
  rw [integral_add (hint.indicator measurableSet_Ioc) (hint.indicator measurableSet_Ioc), h1, h2]

lemma integral_Ioi_add_Iio_eq_univ {g : ℝ → ℂ} (hg : Integrable g volume) :
    (∫ m in Set.Ioi (0 : ℝ), g m) + (∫ m in Set.Iio (0 : ℝ), g m) = ∫ m : ℝ, g m := by
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic, ← Set.compl_Ioi,
    integral_add_compl measurableSet_Ioi hg]

lemma hasDerivAt_physFourier_param {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {B : EuclideanSpace ℝ (Fin d) → ℝ}
    (xi : EuclideanSpace ℝ (Fin d)) {m₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 m₀)
    (hmeas : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (fun x ↦ g x m) volume)
    (hint : Integrable (fun x ↦ g x m₀) volume)
    (hmeas' : AEStronglyMeasurable (fun x ↦ deriv (fun m' ↦ g x m') m₀) volume)
    (hdiff : ∀ x, ∀ m ∈ U, DifferentiableAt ℝ (fun m' ↦ g x m') m)
    (hbound : ∀ x, ∀ m ∈ U, |deriv (fun m' ↦ g x m') m| ≤ B x) (hB : Integrable B volume) :
    HasDerivAt (fun m ↦ physFourier (fun x ↦ g x m) xi)
      (physFourier (fun x ↦ deriv (fun m' ↦ g x m') m₀) xi) m₀ := by
  let e : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ Complex.exp (-((⟪x, xi⟫ : ℂ) * Complex.I))
  have he_cont : Continuous e := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun m x ↦ e x • ((g x m : ℝ) : ℂ))
    (F' := fun m x ↦ e x • ((deriv (fun m' ↦ g x m') m : ℝ) : ℂ)) hU ?_
    (integrable_physFourier_term hint xi)
    (he_cont.aestronglyMeasurable.smul (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas'))
    (Filter.Eventually.of_forall fun x m hm ↦ ?_) hB (Filter.Eventually.of_forall fun x m hm ↦
      (hdiff x m hm).hasDerivAt.ofReal_comp.const_smul (e x))).2
  · filter_upwards [hmeas] with m hm
    exact he_cont.aestronglyMeasurable.smul (Complex.continuous_ofReal.comp_aestronglyMeasurable hm)
  · rw [norm_smul, norm_cexp_neg_inner, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hbound x m hm

lemma hasDerivAt_timeLaplace_param
    {H : ℝ → ℝ → ℂ} {B : ℝ → ℝ} {s m₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 m₀)
    (hmeas : ∀ᶠ m in 𝓝 m₀, AEStronglyMeasurable (fun t : ℝ ↦ H t m) (volume.restrict (Set.Ioi 0)))
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t m₀) (Set.Ioi 0))
    (hmeas' : AEStronglyMeasurable (fun t : ℝ ↦ deriv (fun m' ↦ H t m') m₀)
      (volume.restrict (Set.Ioi 0)))
    (hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ m ∈ U, DifferentiableAt ℝ (fun m' ↦ H t m') m)
    (hbound : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ m ∈ U, ‖deriv (fun m' ↦ H t m') m‖ ≤ B t)
    (hB : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * B t) (Set.Ioi 0)) :
    HasDerivAt (fun m ↦ timeLaplace (fun t ↦ H t m) s)
      (timeLaplace (fun t ↦ deriv (fun m' ↦ H t m') m₀) s) m₀ := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ))
  have hw_cont : Continuous w := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun m t ↦ w t * H t m)
    (F' := fun m t ↦ w t * deriv (fun m' ↦ H t m') m) hU ?_ hint
    (hw_cont.aestronglyMeasurable.mul hmeas') (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht m hm ↦ by
        rw [norm_mul, norm_cexp_neg_mul]
        exact mul_le_mul_of_nonneg_left (hbound t ht m hm) (Real.exp_pos _).le) hB
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht m hm ↦
      (hdiff t ht m hm).hasDerivAt.const_mul (w t))).2
  filter_upwards [hmeas] with m hm; exact hw_cont.aestronglyMeasurable.mul hm

lemma timeLaplace_deriv_eq {H : ℝ → ℂ} {H₀ : ℂ} {s : ℝ}
    (hdiff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ H t)
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) (Set.Ioi 0))
    (hint' : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * deriv H t) (Set.Ioi 0))
    (h0 : Tendsto H (𝓝[>] 0) (𝓝 H₀))
    (hinf : Tendsto (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) atTop (𝓝 0)) :
    timeLaplace (deriv H) s = (s : ℂ) * timeLaplace H s - H₀ := by
  let Φ : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * H t
  let Φ' : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (deriv H t - (s : ℂ) * H t)
  have hΦ'_eq : Φ' = fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * deriv H t -
      (s : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) * H t) := by ext t; dsimp [Φ']; ring
  have hΦ'_int : IntegrableOn Φ' (Set.Ioi 0) := by rw [hΦ'_eq]; exact hint'.sub (hint.const_mul _)
  have hΦ_deriv : ∀ t > 0, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hlin : HasDerivAt (fun u : ℝ ↦ -(s : ℂ) * (u : ℂ)) (-(s : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(s : ℂ))
    have he : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ)))
        (-(s : ℂ) * Complex.exp (-(s : ℂ) * (t : ℂ))) t := by convert hlin.cexp using 1; ring
    convert he.mul (hdiff t ht).hasDerivAt using 1; dsimp [Φ']; ring
  have hIoi_a : ∀ a > 0, ∫ t in Set.Ioi a, Φ' t = -Φ a := by
    intro a ha
    have hlim_b := intervalIntegral_tendsto_integral_Ioi a
      (hΦ'_int.mono_set (Set.Ioi_subset_Ioi ha.le)) tendsto_id
    have hev_b : ∀ᶠ b in atTop, ∫ t in a..b, Φ' t = Φ b - Φ a := by
      filter_upwards [Filter.eventually_ge_atTop (a + 1)] with b hb
      have hab : a ≤ b := by linarith
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hΦ_deriv t (lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ ht).1)) ?_
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hΦ'_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le))
    have hinf_sub : Tendsto (fun b : ℝ ↦ Φ b - Φ a) atTop (𝓝 (-Φ a)) := by
      simpa [Φ] using hinf.sub_const (Φ a)
    exact tendsto_nhds_unique (hlim_b.congr' hev_b) hinf_sub
  have hlim_a : Tendsto (fun a : ℝ ↦ ∫ t in Set.Ioi a, Φ' t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi 0, Φ' t)) := by
    have hdom : Tendsto (fun a : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ioi a).indicator Φ' t)
        (𝓝[>] 0) (𝓝 (∫ t in Set.Ioi (0 : ℝ), Φ' t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖Φ' t‖)
        (Filter.Eventually.of_forall fun a ↦
          hΦ'_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Filter.Eventually.of_forall fun a ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          norm_indicator_le_norm_self _ _) hΦ'_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (Set.Ioi a).indicator Φ' t = Φ' t := by
        filter_upwards [Ioo_mem_nhdsGT ht] with a ha; exact Set.indicator_of_mem ha.2 Φ'
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    refine hdom.congr' ?_; filter_upwards [self_mem_nhdsWithin] with a ha
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (le_of_lt ha)]
  have hlim_negΦ : Tendsto (fun a : ℝ ↦ -Φ a) (𝓝[>] 0) (𝓝 (-H₀)) := by
    have he_cont : Continuous fun a : ℝ ↦ Complex.exp (-(s : ℂ) * (a : ℂ)) := by fun_prop
    have he0 : Tendsto (fun a : ℝ ↦ Complex.exp (-(s : ℂ) * (a : ℂ))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (he_cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    simpa [Φ] using (he0.mul h0).neg
  have htot : ∫ t in Set.Ioi 0, Φ' t = -H₀ := tendsto_nhds_unique
    (hlim_a.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun a ha ↦ hIoi_a a ha)) hlim_negΦ
  have hsplit : ∫ t in Set.Ioi 0, Φ' t = timeLaplace (deriv H) s - (s : ℂ) * timeLaplace H s := by
    rw [hΦ'_eq, integral_sub hint' (hint.const_mul (s : ℂ)), integral_const_mul]; rfl
  linear_combination htot - hsplit

end

end Papers.arxiv_2501_02240
