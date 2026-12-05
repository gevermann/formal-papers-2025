module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.SingleNeuronAsymptotics
public import Papers.arxiv_2508_17323.GlobalExpansion
public import Papers.arxiv_2508_17323.HemisphereMVT
public import Papers.arxiv_2508_17323.WignerGradientSpecial

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Trained-Weight Harmonic Evolution and Sharp Decay Rates (Section 4.4)

Formalizes the modal error evolution equation `\eqref{dDelljt}` and Lemma 4.1
(`\label{thm:decayrates-trainedweights}`) from Section 4.4 of `arXiv:2508.17323v1` (*Is the
Frequency Principle always valid?* by Qijia Zhai):
1. **Directional derivative and gradient-flow modal evolution**: exact active-hemisphere integral
   differentiation identity (`sphereHarmonicCoeff_activeHemisphere_inner`), tangential
   Riemannian simplification (`sphereHarmonicCoeff_activeHemisphere_sphereTangentProj`), exact
   Riemannian modal ODE `d/dt D̂_{ℓ, j} = C_{ℓ, exact}^j + G_{ℓ, exact}^j`
   (`hasDerivAt_sphereHarmonicCoeff_sphereError_riemannianGradientFlow`), Euclidean radial
   correction (`hasDerivAt_sphereHarmonicCoeff_sphereError_euclideanGradientFlow`), and scalar
   hemisphere MVT representation (`trainedDirectCoeffExact_eq_sphere_mvt`).
2. **Repaired algebraic decay bounds ($O(\ell^{-2})$ and $O(\ell^{-1})$)**: uniform upper bounds
   and asymptotic `=O[atTop]` rates for both the representative-point operators `trainedDirectCoeff`
   / `trainedRotationCoeff` and the exact surface-integral operators `trainedDirectCoeffExact` /
   `trainedRotationCoeffExact`.
3. **Sharpness and Lemma 4.1 errata disproofs**: concrete witnesses showing $\Theta(m^{-2})$ and
   $\Theta(m^{-1})$ even-degree lower bounds and refuting the paper's $O(\ell^{5/2}/2^\ell)$ and
   $O(\ell^{7/2}/2^\ell)$ exponential claims for both operator families, plus the line 1538 sign
   discrepancy in $\partial Y_\ell^j / \partial \tau$.

All proofs rely only on standard Lean axioms.

## Main declarations

* **Modal evolution**: `sphereHarmonicCoeff_activeHemisphere_inner`,
  `sphereHarmonicCoeff_activeHemisphere_sphereTangentProj`,
  `hasDerivAt_sphereHarmonicCoeff_sphereError_riemannianGradientFlow`,
  `hasDerivAt_sphereHarmonicCoeff_sphereError_euclideanGradientFlow`,
  `trainedDirectCoeffExact_eq_sphere_mvt`.
* **Repaired $O(\ell^{-2})$ and $O(\ell^{-1})$ bounds**: `norm_trainedDirectCoeff_le`,
  `isBigO_trainedDirectCoeff`, `norm_trainedDirectCoeffExact_le`, `isBigO_trainedDirectCoeffExact`,
  `norm_trainedRotationCoeff_le`, `isBigO_trainedRotationCoeff`,
  `norm_trainedRotationCoeffExact_le`, `isBigO_trainedRotationCoeffExact`,
  `isBigO_trainedCoeffSum`, `isBigO_trainedCoeffSumExact`, `tendsto_trainedCoeffSum_zero`,
  `tendsto_trainedCoeffSumExact_zero`.
* **Sharpness and errata refutations**: `trainedDirectCoeff_isTheta_even`,
  `trainedDirectCoeff_not_isBigO_exp`, `trainedDirectCoeffExact_not_isBigO_exp`,
  `trainedRotationCoeff_isTheta_even`, `trainedRotationCoeff_not_isBigO_exp`,
  `trainedRotationCoeffExact_isTheta_even`, `trainedRotationCoeffExact_not_isBigO_exp`,
  `polarHarmonic_one_zero_deriv_erratum`.

## Source correspondence

* Section 4.4 (`sphereharmoic0331.tex`, lines 1536–1668): $\partial Y_\ell^j / \partial \tau$,
  error evolution `\eqref{dDelljt}`, and Lemma 4.1 (`\label{thm:decayrates-trainedweights}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open Asymptotics Filter MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Modal Time Evolution under Riemannian and Euclidean Gradient Flows -/

private lemma integrable_toSphere_of_continuous_ev {F : Type*} [NormedAddCommGroup F] {f : S2 → F}
    (hf : Continuous f) : Integrable f (volume : Measure E3).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma intervalIntegrable_indicator_band_ev (c : ℝ) :
    IntervalIntegrable ((Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ))) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc

private lemma integral_indicator_band_toSphere_le_ev (uS : S2) {c : ℝ} (hc : 0 ≤ c) :
    (∫ ω : S2, (Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ))
      (inner ℝ (uS : E3) (ω : E3)) ∂(volume : Measure E3).toSphere) ≤ 4 * π * c := by
  rw [MvPolynomial.integral_toSphere_comp_inner_fin_three uS
      (intervalIntegrable_indicator_band_ev c),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hvol : volume (Set.Icc (-c) c) = ENNReal.ofReal (2 * c) := by
    rw [Real.volume_Icc, show c - -c = 2 * c by ring]
  have hle : (volume (Set.Ioc (-1 : ℝ) 1 ∩ Set.Icc (-c) c)).toReal ≤ 2 * c :=
    (ENNReal.toReal_mono (hvol ▸ ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)).trans_eq
      (by rw [hvol, ENNReal.toReal_ofReal (by positivity)])
  nlinarith [Real.pi_pos]

private lemma integrable_activeHemisphere_complex (w : E3) (f : S2 → ℂ) (hf : Continuous f) :
    Integrable (fun ω : S2 ↦ if 0 < inner ℝ w (ω : E3) then f ω else 0)
      (volume : Measure E3).toSphere := by
  have hcont : Continuous (fun ω : S2 ↦ inner ℝ w (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ w (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  refine ((integrable_toSphere_of_continuous_ev hf).indicator hS).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : 0 < inner ℝ w (ω : E3) <;> simp [S, h]

private lemma hasDerivAt_sphereHarmonicCoeff_relu_line {w : E3} (hw : w ≠ 0) (v : E3)
    (ℓ : ℕ) (j : ℤ) :
    HasDerivAt
      (fun s : ℝ ↦
        sphereHarmonicCoeff (fun ω ↦ (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ)) ℓ j)
      (∫ ω : S2,
        ((if 0 < inner ℝ w (ω : E3) then inner ℝ v (ω : E3) else 0 : ℝ) : ℂ) *
          star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂(volume : Measure E3).toSphere)
      0 := by
  let μS := (volume : Measure E3).toSphere
  let ψ : S2 → ℂ := fun ω ↦ star (SphericalHarmonic.sphereHarmonic3D ℓ j ω)
  have hψ_cont : Continuous ψ :=
    continuous_star.comp (SphericalHarmonic.sphereHarmonic3D ℓ j).continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (ψ northPoleSphere)).trans (hM northPoleSphere trivial)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let uS : S2 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm.ne'])⟩
  let f : ℝ → ℂ := fun s ↦
    sphereHarmonicCoeff (fun ω ↦ (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ)) ℓ j
  let L : ℂ := ∫ ω : S2,
    ((if 0 < inner ℝ w (ω : E3) then inner ℝ v (ω : E3) else 0 : ℝ) : ℂ) * ψ ω ∂μS
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := 8 * π * M * ‖v‖ ^ 2 / ‖w‖
  have hbound : ∀ s : ℝ, ‖f (0 + s) - f 0 - s • L‖ ≤ C * ‖s‖ ^ 2 := fun s ↦ by
    let r : S2 → ℝ := fun ω ↦
      Real.relu (inner ℝ (w + s • v) (ω : E3)) - Real.relu (inner ℝ w (ω : E3))
    let lin : S2 → ℝ := fun ω ↦ if 0 < inner ℝ w (ω : E3) then s * inner ℝ v (ω : E3) else 0
    let δ : S2 → ℝ := fun ω ↦ r ω - lin ω
    have hr_cont : Continuous r :=
      (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)).sub
        (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))
    have hlin_int : Integrable (fun ω : S2 ↦ (lin ω : ℂ) * ψ ω) μS := by
      have hcongr : (fun ω : S2 ↦ (lin ω : ℂ) * ψ ω) = fun ω : S2 ↦
          if 0 < inner ℝ w (ω : E3) then
            ((s * inner ℝ v (ω : E3) : ℝ) : ℂ) * ψ ω else 0 := by
        ext ω; by_cases h0 : 0 < inner ℝ w (ω : E3) <;> simp [lin, h0]
      rw [hcongr]
      exact integrable_activeHemisphere_complex w _
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.inner continuous_subtype_val))).mul hψ_cont)
    have hr_int : Integrable (fun ω : S2 ↦ (r ω : ℂ) * ψ ω) μS :=
      integrable_toSphere_of_continuous_ev ((Complex.continuous_ofReal.comp hr_cont).mul hψ_cont)
    have hδ_int : Integrable (fun ω : S2 ↦ (δ ω : ℂ) * ψ ω) μS := by
      refine (hr_int.sub hlin_int).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [δ, Pi.sub_apply, Complex.ofReal_sub, sub_mul]
    have hf0 : f 0 = ∫ ω : S2, (Real.relu (inner ℝ w (ω : E3)) : ℂ) * ψ ω ∂μS := by
      simp only [f, zero_smul, add_zero]; rw [sphereHarmonicCoeff_apply]
    have hfs :
        f (0 + s) = ∫ ω : S2, (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ) * ψ ω ∂μS := by
      simp only [f, zero_add]; rw [sphereHarmonicCoeff_apply]
    have hrelu_w_int : Integrable (fun ω : S2 ↦ (Real.relu (inner ℝ w (ω : E3)) : ℂ) * ψ ω) μS :=
      integrable_toSphere_of_continuous_ev
        ((Complex.continuous_ofReal.comp
          (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))).mul hψ_cont)
    have hrelu_ws_int : Integrable
        (fun ω : S2 ↦ (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ) * ψ ω) μS :=
      integrable_toSphere_of_continuous_ev
        ((Complex.continuous_ofReal.comp
          (Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val))).mul hψ_cont)
    have hsL : s • L = ∫ ω : S2, (lin ω : ℂ) * ψ ω ∂μS := by
      rw [Complex.real_smul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases h0 : 0 < inner ℝ w (ω : E3)
      · simp only [lin, h0, ↓reduceIte, Complex.ofReal_mul]; ring
      · simp [lin, h0]
    have hrelu_sub :
        (∫ ω : S2, (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ) * ψ ω ∂μS) -
          (∫ ω : S2, (Real.relu (inner ℝ w (ω : E3)) : ℂ) * ψ ω ∂μS) =
          ∫ ω : S2, (r ω : ℂ) * ψ ω ∂μS := by
      rw [← integral_sub hrelu_ws_int hrelu_w_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [r, Complex.ofReal_sub, sub_mul]
    have hrem : f (0 + s) - f 0 - s • L = ∫ ω : S2, (δ ω : ℂ) * ψ ω ∂μS := by
      rw [hfs, hf0, hsL, hrelu_sub, ← integral_sub hr_int hlin_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [δ, Complex.ofReal_sub, sub_mul]
    let c : ℝ := ‖s • v‖ / ‖w‖
    have hpt : ∀ ω : S2, ‖(δ ω : ℂ) * ψ ω‖ ≤ (2 * M * |s| * ‖v‖) *
        (Set.Icc (-c) c).indicator (fun _ ↦ (1 : ℝ)) (inner ℝ (uS : E3) (ω : E3)) := fun ω ↦ by
      have hψ_le : ‖ψ ω‖ ≤ M := hM ω trivial
      have hv_le : |inner ℝ v (ω : E3)| ≤ ‖v‖ :=
        (abs_real_inner_le_norm v (ω : E3)).trans (by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one])
      have hsv_le : |inner ℝ (s • v) (ω : E3)| ≤ ‖s • v‖ :=
        (abs_real_inner_le_norm (s • v) (ω : E3)).trans
          (by rw [mem_sphere_zero_iff_norm.mp ω.2, mul_one])
      have hr_le : |r ω| ≤ ‖s • v‖ := by
        have h1 : |r ω| ≤ |inner ℝ (w + s • v) (ω : E3) - inner ℝ w (ω : E3)| :=
          Real.abs_relu_sub_relu_le _ _
        rw [inner_add_left, add_sub_cancel_left] at h1
        exact h1.trans hsv_le
      have hu_rel : inner ℝ w (ω : E3) = ‖w‖ * inner ℝ (uS : E3) (ω : E3) := by
        change inner ℝ w _ = ‖w‖ * inner ℝ (‖w‖⁻¹ • w) _
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hwnorm.ne', one_mul]
      by_cases hband : inner ℝ (uS : E3) (ω : E3) ∈ Set.Icc (-c) c
      · rw [Set.indicator_of_mem hband, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlin_le : |lin ω| ≤ |s| * ‖v‖ := by
          by_cases h0 : 0 < inner ℝ w (ω : E3)
          · simp only [lin, h0, ↓reduceIte, abs_mul]
            exact mul_le_mul_of_nonneg_left hv_le (abs_nonneg s)
          · simp only [lin, h0, ↓reduceIte, abs_zero]; positivity
        have hr_le' : |r ω| ≤ |s| * ‖v‖ := hr_le.trans_eq (by rw [norm_smul, Real.norm_eq_abs])
        have hδ_le : |δ ω| ≤ 2 * |s| * ‖v‖ := by
          have htri : |r ω - lin ω| ≤ |r ω| + |lin ω| := by
            simpa only [Real.norm_eq_abs] using norm_sub_le (r ω) (lin ω)
          exact htri.trans (by linarith)
        exact (mul_le_mul hδ_le hψ_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hband, mul_zero]
        have habs_gt : c < |inner ℝ (uS : E3) (ω : E3)| :=
          lt_of_not_ge (by rwa [Set.mem_Icc, ← abs_le] at hband)
        have hw_gt : ‖s • v‖ < |inner ℝ w (ω : E3)| := by
          rw [hu_rel, abs_mul, abs_of_pos hwnorm]; exact (div_lt_iff₀' hwnorm).mp habs_gt
        have hδ0 : δ ω = 0 := by
          dsimp only [δ, r, lin]
          by_cases h0 : 0 < inner ℝ w (ω : E3)
          · have hpos' : 0 ≤ inner ℝ (w + s • v) (ω : E3) := by
              rw [inner_add_left]; linarith [abs_of_pos h0, neg_le_of_abs_le hsv_le]
            rw [Real.relu_of_nonneg hpos', Real.relu_of_nonneg h0.le, inner_add_left,
              real_inner_smul_left]
            simp only [h0, ↓reduceIte]; ring
          · have hle0 : inner ℝ w (ω : E3) ≤ 0 := not_lt.mp h0
            have hneg' : inner ℝ (w + s • v) (ω : E3) ≤ 0 := by
              rw [inner_add_left]; linarith [abs_of_nonpos hle0, le_of_abs_le hsv_le]
            simp only [h0, ↓reduceIte, Real.relu_of_nonpos hneg', Real.relu_of_nonpos hle0,
              sub_zero]
        simp [hδ0]
    have hint_band := (MvPolynomial.integrable_toSphere_comp_inner_fin_three uS
      (intervalIntegrable_indicator_band_ev c)).const_mul (2 * M * |s| * ‖v‖)
    rw [hrem]
    have hnorm_le := (norm_integral_le_integral_norm _).trans
      (integral_mono hδ_int.norm hint_band hpt)
    rw [integral_const_mul] at hnorm_le
    have hc_le := mul_le_mul_of_nonneg_left
      (integral_indicator_band_toSphere_le_ev uS (div_nonneg (norm_nonneg (s • v)) hwnorm.le))
      (by positivity : 0 ≤ 2 * M * |s| * ‖v‖)
    have hrhs : (2 * M * |s| * ‖v‖) * (4 * π * c) = C * ‖s‖ ^ 2 := by
      dsimp only [c, C]; rw [norm_smul, Real.norm_eq_abs]; field_simp [hwnorm.ne']; ring
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hCpos : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hCpos)] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have h1 : C * ‖s‖ ^ 2 ≤ (C + 1) * ‖s‖ * ‖s‖ := by
    have := mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (sq_nonneg ‖s‖)
    linarith [show (C + 1) * ‖s‖ ^ 2 = (C + 1) * ‖s‖ * ‖s‖ by ring]
  exact (hbound s).trans (h1.trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' hCpos).mp hs.le) (norm_nonneg s)))

private lemma hasDerivAt_comp_fderiv_ev {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {g : ℝ → E} {x : E}
    {g' : E} {t : ℝ} (hf : HasFDerivAt f f' x) (hg : HasDerivAt g g' t) (hgx : g t = x) :
    HasDerivAt (fun s ↦ f (g s)) (f' g') t := by
  have hfd : HasFDerivAt f f' (g t) := by rw [hgx]; exact hf
  exact hfd.comp_hasDerivAt t hg

private lemma hasDerivAt_line_ev (w v : E3) : HasDerivAt (fun s : ℝ ↦ w + s • v) v (0 : ℝ) := by
  simpa using (hasDerivAt_const (0 : ℝ) w).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)

/-- Exact spherical harmonic differentiation identity on the active hemisphere for any nonzero
direction $w \neq 0$ and vector $v \in \mathbb{R}^3$:
$\int_{\mathbb{S}^2} \mathbf{1}_{\langle w, \omega \rangle > 0} \langle v, \omega \rangle
\overline{Y_\ell^j(\omega)}\,d\sigma(\omega) =
\langle w/\|w\|, v \rangle c_\ell D_{j, 0}^{(\ell)}(w) +
\|w\| \nabla_w (c_\ell D_{j, 0}^{(\ell)})(w)(v)$. -/
theorem sphereHarmonicCoeff_activeHemisphere_inner {w : E3} (hw : w ≠ 0) (v : E3)
    (ℓ : ℕ) (j : ℤ) :
    (∫ ω : S2,
      ((if 0 < inner ℝ w (ω : E3) then inner ℝ v (ω : E3) else 0 : ℝ) : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂(volume : Measure E3).toSphere) =
      ((inner ℝ (‖w‖⁻¹ • w) v * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w +
        ((‖w‖ : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v := by
  have h1 := hasDerivAt_sphereHarmonicCoeff_relu_line hw v ℓ j
  have hnorm_line : HasDerivAt (fun s : ℝ ↦ ‖w + s • v‖) (inner ℝ (‖w‖⁻¹ • w) v) 0 := by
    refine (hasDerivAt_comp_fderiv_ev (TauCeti.hasFDerivAt_norm_of_ne hw)
      (hasDerivAt_line_ev w v) (by simp)).congr_deriv ?_
    simp [smul_apply, innerSL_apply_apply, real_inner_smul_left]
  have hwig_line : HasDerivAt
      (fun s : ℝ ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w + s • v))
      (fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v) 0 := by
    have hdiff : DifferentiableAt ℝ
        (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w :=
      (differentiableAt_wignerZonal ℓ j hw).const_mul _
    exact hasDerivAt_comp_fderiv_ev hdiff.hasFDerivAt (hasDerivAt_line_ev w v) (by simp)
  have h2_val : HasDerivAt
      (fun s : ℝ ↦ ((‖w + s • v‖ : ℝ) : ℂ) *
        (((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w + s • v)))
      (((inner ℝ (‖w‖⁻¹ • w) v : ℝ) : ℂ) *
        (((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w) +
        ((‖w‖ : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v) 0 := by
    simpa using (hnorm_line.ofReal_comp).fun_mul hwig_line
  have h2 : HasDerivAt
      (fun s : ℝ ↦
        sphereHarmonicCoeff (fun ω ↦ (Real.relu (inner ℝ (w + s • v) (ω : E3)) : ℂ)) ℓ j)
      (((inner ℝ (‖w‖⁻¹ • w) v * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j w +
        ((‖w‖ : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v) 0 := by
    refine (h2_val.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
      ?_
    · rw [sphereHarmonicCoeff_relu_inner]; push_cast; ring
    · push_cast; ring
  exact HasDerivAt.unique h1 h2

/-- Tangential Riemannian projection identity: for any unit vector $w \in \mathbb{S}^2$ and
$v \in \mathbb{R}^3$, projecting $v$ onto $T_w \mathbb{S}^2$ annihilates the radial term in
`sphereHarmonicCoeff_activeHemisphere_inner`, leaving purely
$\nabla_w (c_\ell D_{j, 0}^{(\ell)})(w)(v)$. -/
theorem sphereHarmonicCoeff_activeHemisphere_sphereTangentProj {w : E3} (hw : ‖w‖ = 1) (v : E3)
    (ℓ : ℕ) (j : ℤ) :
    (∫ ω : S2,
      ((if 0 < inner ℝ w (ω : E3) then
          inner ℝ (sphereTangentProj w v) (ω : E3) else 0 : ℝ) : ℂ) *
        star (SphericalHarmonic.sphereHarmonic3D ℓ j ω) ∂(volume : Measure E3).toSphere) =
      fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v := by
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  have hnw : ‖w‖⁻¹ • w = w := by simp [hw]
  have htp : sphereTangentProj w v = sphereTangentProj (‖w‖⁻¹ • w) v := by rw [hnw]
  rw [sphereHarmonicCoeff_activeHemisphere_inner hw0 (sphereTangentProj w v) ℓ j,
    hnw, inner_self_sphereTangentProj hw v, zero_mul, Complex.ofReal_zero,
    zero_mul, zero_add, hw, Complex.ofReal_one, one_mul,
    fderiv_const_mul_wignerZonal _ ℓ j hw0, fderiv_const_mul_wignerZonal _ ℓ j hw0,
    htp, fderiv_wignerZonal_sphereTangentProj ℓ j hw0 v]

/-- Exact Riemannian gradient-flow modal error evolution (`\eqref{dDelljt}`): when $\|w_i(t)\| = 1$
and $(a, w)$ evolves by Riemannian gradient descent on $\mathbb{S}^2$,
$\frac{d}{dt} \widehat{D(t)}_{\ell, j} = C_{\ell, \mathrm{exact}}^j +
G_{\ell, \mathrm{exact}}^j$. -/
theorem hasDerivAt_sphereHarmonicCoeff_sphereError_riemannianGradientFlow {m : ℕ}
    {a : ℝ → Fin m → ℝ} {w : ℝ → Fin m → E3} {h : S2 → ℝ}
    (hh : Integrable h (volume : Measure E3).toSphere) {t : ℝ} (hunit : ∀ i : Fin m, ‖w t i‖ = 1)
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
        ∂(volume : Measure E3).toSphere) t)
    (hw : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i)
      (-sphereTangentProj (w t i)
        (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t)
    (ℓ : ℕ) (j : ℤ) :
    HasDerivAt
      (fun s ↦ sphereHarmonicCoeff (fun ω ↦ (sphereError (a s) (w s) h ω : ℂ)) ℓ j)
      (trainedDirectCoeffExact (w t) (sphereError (a t) (w t) h) ℓ j +
        trainedRotationCoeffExact (a t) (w t) (sphereError (a t) (w t) h) ℓ j)
      t := by
  have heq : (fun s ↦ sphereHarmonicCoeff (fun ω ↦ (sphereError (a s) (w s) h ω : ℂ)) ℓ j) =
      fun s ↦ (∑ i : Fin m,
        (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i))) -
          sphereHarmonicCoeff (fun ω ↦ (h ω : ℂ)) ℓ j :=
    funext fun s ↦ sphereHarmonicCoeff_sphereError (a s) (w s) hh ℓ j
  rw [heq]
  have hterm : ∀ i : Fin m, HasDerivAt
      (fun s ↦ (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i)))
      (-(((∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
            ∂(volume : Measure E3).toSphere) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
          wignerZonal ℓ j (w t i) -
        ((a t i ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t := fun i ↦ by
    have hwi_ne : w t i ≠ 0 := by
      intro h0; have h1 := hunit i; rw [h0, norm_zero] at h1; norm_num at h1
    have hnorm_d : HasDerivAt (fun s ↦ ‖w s i‖) 0 t := by
      refine ((TauCeti.hasFDerivAt_norm_of_ne hwi_ne).comp_hasDerivAt t (hw i)).congr_deriv ?_
      simp only [smul_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul,
        sphereTangentProj_apply, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hunit i, one_pow, mul_one, sub_self, neg_zero, mul_zero]
    have ha_norm : HasDerivAt (fun s ↦ a s i * ‖w s i‖)
        (-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
          ∂(volume : Measure E3).toSphere) t := by
      refine ((ha i).fun_mul hnorm_d).congr_deriv ?_
      rw [hunit i, mul_one, mul_zero, add_zero]
    have hwig_d : HasDerivAt
        (fun s ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i))
        (fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
          (-sphereTangentProj (w t i)
            (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)))) t := by
      have hdiff : DifferentiableAt ℝ
          (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i) :=
        (differentiableAt_wignerZonal ℓ j hwi_ne).const_mul _
      exact hasDerivAt_comp_fderiv_ev hdiff.hasFDerivAt (hw i) rfl
    have hwig_deriv_eq :
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
          (-sphereTangentProj (w t i)
            (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) =
        -((a t i : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) := by
      have hsmul : sphereTangentProj (w t i)
          (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) =
          a t i • sphereTangentProj (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) := by
        simp [sphereTangentProj_apply, real_inner_smul_right, smul_sub, smul_smul]
      have hnw : ‖w t i‖⁻¹ • w t i = w t i := by simp [hunit i]
      have htp : sphereTangentProj (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) =
          sphereTangentProj (‖w t i‖⁻¹ • w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) := by rw [hnw]
      rw [map_neg, hsmul, map_smul, Complex.real_smul, fderiv_const_mul_wignerZonal _ ℓ j hwi_ne,
        fderiv_const_mul_wignerZonal _ ℓ j hwi_ne, htp,
        fderiv_wignerZonal_sphereTangentProj ℓ j hwi_ne]
      ring
    have hprod : HasDerivAt
        (fun s ↦ (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i)))
        ((((-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
              ∂(volume : Measure E3).toSphere : ℝ) : ℂ) *
            (((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w t i))) +
          ((a t i * ‖w t i‖ : ℝ) : ℂ) *
            fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
              (-sphereTangentProj (w t i)
                (a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))))
        t :=
      (ha_norm.ofReal_comp.fun_mul hwig_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; push_cast; ring)
    refine hprod.congr_deriv ?_
    rw [hwig_deriv_eq, hunit i, mul_one]; push_cast; ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).sub_const
    (sphereHarmonicCoeff (fun ω ↦ (h ω : ℂ)) ℓ j)
  refine hsum.congr_deriv ?_
  rw [trainedDirectCoeffExact_apply, trainedRotationCoeffExact_eq_activeHemisphereMoment]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- Euclidean gradient-flow modal error evolution: when $\|w_i(t)\| = 1$ and $(a, w)$ evolves
by unconstrained Euclidean gradient descent, $\frac{d}{dt} \widehat{D(t)}_{\ell, j}$ equals
$C_{\ell, \mathrm{exact}}^j + G_{\ell, \mathrm{exact}}^j$ minus the radial norm-change term
$\sum_{i=1}^m a_i^2 \langle w_i, M_i \rangle c_\ell D_{j, 0}^{(\ell)}(w_i)$. -/
theorem hasDerivAt_sphereHarmonicCoeff_sphereError_euclideanGradientFlow {m : ℕ}
    {a : ℝ → Fin m → ℝ} {w : ℝ → Fin m → E3} {h : S2 → ℝ}
    (hh : Integrable h (volume : Measure E3).toSphere) {t : ℝ} (hunit : ∀ i : Fin m, ‖w t i‖ = 1)
    (ha : ∀ i : Fin m, HasDerivAt (fun s ↦ a s i)
      (-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
        ∂(volume : Measure E3).toSphere) t)
    (hw : ∀ i : Fin m, HasDerivAt (fun s ↦ w s i)
      (-(a t i • activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t)
    (ℓ : ℕ) (j : ℤ) :
    HasDerivAt
      (fun s ↦ sphereHarmonicCoeff (fun ω ↦ (sphereError (a s) (w s) h ω : ℂ)) ℓ j)
      (trainedDirectCoeffExact (w t) (sphereError (a t) (w t) h) ℓ j +
        trainedRotationCoeffExact (a t) (w t) (sphereError (a t) (w t) h) ℓ j -
        ∑ i : Fin m,
          ((a t i ^ 2 *
            inner ℝ (w t i) (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) *
            reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w t i))
      t := by
  have heq : (fun s ↦ sphereHarmonicCoeff (fun ω ↦ (sphereError (a s) (w s) h ω : ℂ)) ℓ j) =
      fun s ↦ (∑ i : Fin m,
        (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i))) -
          sphereHarmonicCoeff (fun ω ↦ (h ω : ℂ)) ℓ j :=
    funext fun s ↦ sphereHarmonicCoeff_sphereError (a s) (w s) hh ℓ j
  rw [heq]
  have hterm : ∀ i : Fin m, HasDerivAt
      (fun s ↦ (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i)))
      (-(((∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
            ∂(volume : Measure E3).toSphere) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
          wignerZonal ℓ j (w t i) -
        ((a t i ^ 2 : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) -
        ((a t i ^ 2 *
          inner ℝ (w t i) (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)) *
          reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w t i)) t := fun i ↦ by
    have hwi_ne : w t i ≠ 0 := by
      intro h0; have h1 := hunit i; rw [h0, norm_zero] at h1; norm_num at h1
    have hnorm_d : HasDerivAt (fun s ↦ ‖w s i‖)
        (-(a t i *
          inner ℝ (w t i) (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h)))) t := by
      refine ((TauCeti.hasFDerivAt_norm_of_ne hwi_ne).comp_hasDerivAt t (hw i)).congr_deriv ?_
      simp only [smul_apply, innerSL_apply_apply, inner_neg_right, real_inner_smul_right,
        smul_eq_mul, hunit i, inv_one, one_mul]
    have ha_norm := (ha i).fun_mul hnorm_d
    have hwig_d : HasDerivAt
        (fun s ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i))
        (-((a t i : ℝ) : ℂ) *
          fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
            (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) t := by
      refine (((differentiableAt_wignerZonal ℓ j hwi_ne).const_mul _).hasFDerivAt.comp_hasDerivAt
        t (hw i)).congr_deriv ?_
      rw [map_neg, map_smul, Complex.real_smul]; ring
    have hprod : HasDerivAt
        (fun s ↦ (((a s i * ‖w s i‖ * reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w s i)))
        ((((-∫ ω', sphereError (a t) (w t) h ω' * Real.relu (inner ℝ (w t i) (ω' : E3))
                ∂(volume : Measure E3).toSphere) * ‖w t i‖ +
              a t i * -(a t i *
                inner ℝ (w t i) (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))) :
              ℝ) : ℂ) *
            (((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w t i)) +
          ((a t i * ‖w t i‖ : ℝ) : ℂ) *
            (-((a t i : ℝ) : ℂ) *
              fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w t i)
                (activeHemisphereMoment (w t i) (sphereError (a t) (w t) h))))
        t :=
      (ha_norm.ofReal_comp.fun_mul hwig_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by dsimp only; push_cast; ring)
    refine hprod.congr_deriv ?_
    rw [hunit i, mul_one]; push_cast; ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).sub_const
    (sphereHarmonicCoeff (fun ω ↦ (h ω : ℂ)) ℓ j)
  refine hsum.congr_deriv ?_
  rw [trainedDirectCoeffExact_apply, trainedRotationCoeffExact_eq_activeHemisphereMoment]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; ring

/-- Scalar hemisphere Mean Value Theorem representation of `trainedDirectCoeffExact`: for unit
directions $\|w_i\| = 1$ and continuous $D \in C(\mathbb{S}^2, \mathbb{R})$, there exist active
hemisphere points $\omega_i^* \in \mathbb{S}^2$ ($\langle w_i, \omega_i^* \rangle \ge 0$) such
that $C_{\ell, \mathrm{exact}}^j = -\sum_{i=1}^m \pi D(\omega_i^*) c_\ell D_{j, 0}^{(\ell)}(w_i)$
simultaneously for all $\ell$ and $j$. -/
theorem trainedDirectCoeffExact_eq_sphere_mvt {m : ℕ} {w : Fin m → E3}
    (hw : ∀ i : Fin m, ‖w i‖ = 1) {D : S2 → ℝ} (hD : Continuous D) :
    ∃ ωStar : Fin m → S2, (∀ i : Fin m, 0 ≤ inner ℝ (w i) (ωStar i : E3)) ∧
      ∀ (ℓ : ℕ) (j : ℤ), trainedDirectCoeffExact w D ℓ j =
        -∑ i : Fin m, ((π * D (ωStar i) * reluHarmonicCoeff ℓ : ℝ) : ℂ) *
          wignerZonal ℓ j (w i) := by
  have hex : ∀ i : Fin m, ∃ ωi : S2, 0 ≤ inner ℝ (w i) (ωi : E3) ∧
      (∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere) =
        π * D ωi :=
    fun i ↦ exists_hemisphere_relu_mvt (hw i) hD
  refine ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).1,
    fun ℓ j ↦ ?_⟩
  rw [trainedDirectCoeffExact_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Classical.choose_spec (hex i)).2]

/-! ### 2. Repaired Decay Bounds ($O(\ell^{-2})$ and $O(\ell^{-1})$) for Lemma 4.1 -/

/-- Explicit inverse-square upper bound on `‖trainedDirectCoeff w D τStar φStar ℓ j‖` valid for
every $\ell \ge 1$ and all $j \in \mathbb{Z}$. -/
theorem norm_trainedDirectCoeff_le {m : ℕ} (w : Fin m → E3) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℤ) :
    ‖trainedDirectCoeff w D τStar φStar ℓ j‖ ≤
      (∑ i : Fin m, π * |D (τStar i) (φStar i)| * |Real.sin (2 * τStar i)|) *
        Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2 := by
  rw [trainedDirectCoeff_apply, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖((π * D (τStar i) (φStar i) * Real.sin (2 * τStar i) *
          reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)‖ ≤
        (π * |D (τStar i) (φStar i)| * |Real.sin (2 * τStar i)|) *
          (Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2) := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg Real.pi_pos.le]
    calc π * |D (τStar i) (φStar i)| * |Real.sin (2 * τStar i)| * |reluHarmonicCoeff ℓ| *
          ‖wignerZonal ℓ j (w i)‖
        ≤ (π * |D (τStar i) (φStar i)| * |Real.sin (2 * τStar i)|) *
            (Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2) * 1 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_reluHarmonicCoeff_le hℓ) (by positivity))
            (norm_wignerZonal_le_one ℓ j (w i)) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_mul, mul_div_assoc'])

/-- Asymptotic decay rate `trainedDirectCoeff w D τStar φStar · j =O[atTop] (ℓ ↦ (ℓ^2)⁻¹)`. -/
theorem isBigO_trainedDirectCoeff {m : ℕ} (w : Fin m → E3) (D : ℝ → ℝ → ℝ)
    (τStar φStar : Fin m → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦ trainedDirectCoeff w D τStar φStar ℓ j) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound
    ((∑ i : Fin m, π * |D (τStar i) (φStar i)| * |Real.sin (2 * τStar i)|) * Real.sqrt (5 * π))
    (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (ℓ : ℝ))), ← div_eq_mul_inv]
  exact norm_trainedDirectCoeff_le w D τStar φStar hℓ j

/-- Explicit inverse-square upper bound on `‖trainedDirectCoeffExact w D ℓ j‖` valid for every
$\ell \ge 1$ and all $j \in \mathbb{Z}$. -/
theorem norm_trainedDirectCoeffExact_le {m : ℕ} (w : Fin m → E3) (D : S2 → ℝ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (j : ℤ) :
    ‖trainedDirectCoeffExact w D ℓ j‖ ≤
      (∑ i : Fin m, |∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3))
        ∂(volume : Measure E3).toSphere|) * Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2 := by
  rw [trainedDirectCoeffExact_apply, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖(((∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere) *
          reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j (w i)‖ ≤
        |∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere| *
          (Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2) := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere| *
          |reluHarmonicCoeff ℓ| * ‖wignerZonal ℓ j (w i)‖
        ≤ (|∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3)) ∂(volume : Measure E3).toSphere| *
            (Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_reluHarmonicCoeff_le hℓ) (abs_nonneg _))
            (norm_wignerZonal_le_one ℓ j (w i)) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_mul, mul_div_assoc'])

/-- Asymptotic decay rate `trainedDirectCoeffExact w D · j =O[atTop] (ℓ ↦ (ℓ^2)⁻¹)`. -/
theorem isBigO_trainedDirectCoeffExact {m : ℕ} (w : Fin m → E3) (D : S2 → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦ trainedDirectCoeffExact w D ℓ j) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound
    ((∑ i : Fin m, |∫ ω, D ω * Real.relu (inner ℝ (w i) (ω : E3))
      ∂(volume : Measure E3).toSphere|) * Real.sqrt (5 * π))
    (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (ℓ : ℝ))), ← div_eq_mul_inv]
  exact norm_trainedDirectCoeffExact_le w D hℓ j

private lemma norm_reluHarmonicCoeff_mul_fderiv_wignerZonal_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℤ)
    {w : E3} (hw : w ≠ 0) (v : E3) :
    ‖fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) w v‖ ≤
      (‖v‖ / ‖w‖) * (2 * Real.sqrt (5 * π) / (ℓ : ℝ)) := by
  rw [fderiv_const_mul_wignerZonal _ ℓ j hw v, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hℓ_ge : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hfac : ((ℓ : ℝ) + 1) / (ℓ : ℝ) ^ 2 ≤ 2 / (ℓ : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hℓ_pos) hℓ_pos]; nlinarith
  calc |reluHarmonicCoeff ℓ| * ‖fderiv ℝ (wignerZonal ℓ j) w v‖
      ≤ (Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2) * (((ℓ : ℝ) + 1) * ‖v‖ / ‖w‖) :=
        mul_le_mul (abs_reluHarmonicCoeff_le hℓ) (norm_fderiv_wignerZonal_le_add_one ℓ j hw v)
          (norm_nonneg _) (by positivity)
    _ = (‖v‖ / ‖w‖) * (Real.sqrt (5 * π) * (((ℓ : ℝ) + 1) / (ℓ : ℝ) ^ 2)) := by ring
    _ ≤ (‖v‖ / ‖w‖) * (Real.sqrt (5 * π) * (2 / (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfac (Real.sqrt_nonneg _)) (by positivity)
    _ = (‖v‖ / ‖w‖) * (2 * Real.sqrt (5 * π) / (ℓ : ℝ)) := by ring

/-- Explicit $O(\ell^{-1})$ upper bound on `‖trainedRotationCoeff a w D τDag φDag ℓ j‖` valid for
all nonzero directions $w_i \neq 0$, $\ell \ge 1$, and $j \in \mathbb{Z}$. -/
theorem norm_trainedRotationCoeff_le {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (j : ℤ) :
    ‖trainedRotationCoeff a w D τDag φDag ℓ j‖ ≤
      (∑ i : Fin m, a i ^ 2 *
        (π * |D (τDag i) (φDag i)| * ‖hemisphereAvgVec (τDag i) (φDag i)‖) / ‖w i‖) *
        (2 * Real.sqrt (5 * π)) / (ℓ : ℝ) := by
  rw [trainedRotationCoeff_apply, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          ((π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i))‖ ≤
        (a i ^ 2 * (π * |D (τDag i) (φDag i)| * ‖hemisphereAvgVec (τDag i) (φDag i)‖) / ‖w i‖) *
          (2 * Real.sqrt (5 * π) / (ℓ : ℝ)) := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]
    have hnorm_v : ‖(π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i)‖ =
        π * |D (τDag i) (φDag i)| * ‖hemisphereAvgVec (τDag i) (φDag i)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le, mul_assoc]
    have hbd := norm_reluHarmonicCoeff_mul_fderiv_wignerZonal_le hℓ j (hw i)
      ((π * D (τDag i) (φDag i)) • hemisphereAvgVec (τDag i) (φDag i))
    rw [hnorm_v] at hbd
    exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg (a i))).trans_eq (by ring)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_mul, mul_div_assoc'])

/-- Asymptotic decay rate `trainedRotationCoeff a w D τDag φDag · j =O[atTop] (ℓ ↦ ℓ⁻¹)`
for nonzero directions $w_i \neq 0$. -/
theorem isBigO_trainedRotationCoeff {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : ℝ → ℝ → ℝ) (τDag φDag : Fin m → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦ trainedRotationCoeff a w D τDag φDag ℓ j) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) := by
  refine IsBigO.of_bound
    ((∑ i : Fin m, a i ^ 2 *
      (π * |D (τDag i) (φDag i)| * ‖hemisphereAvgVec (τDag i) (φDag i)‖) / ‖w i‖) *
      (2 * Real.sqrt (5 * π)))
    (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ℓ)), ← div_eq_mul_inv]
  exact norm_trainedRotationCoeff_le a hw D τDag φDag hℓ j

/-- Explicit $O(\ell^{-1})$ upper bound on `‖trainedRotationCoeffExact a w D ℓ j‖` valid for
all nonzero directions $w_i \neq 0$, $\ell \ge 1$, and $j \in \mathbb{Z}$. -/
theorem norm_trainedRotationCoeffExact_le {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : S2 → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (j : ℤ) :
    ‖trainedRotationCoeffExact a w D ℓ j‖ ≤
      (∑ i : Fin m, a i ^ 2 * ‖activeHemisphereMoment (w i) D‖ / ‖w i‖) *
        (2 * Real.sqrt (5 * π)) / (ℓ : ℝ) := by
  rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : Fin m,
      ‖((a i ^ 2 : ℝ) : ℂ) *
        fderiv ℝ (fun u ↦ ((reluHarmonicCoeff ℓ : ℝ) : ℂ) * wignerZonal ℓ j u) (w i)
          (activeHemisphereMoment (w i) D)‖ ≤
        (a i ^ 2 * ‖activeHemisphereMoment (w i) D‖ / ‖w i‖) *
          (2 * Real.sqrt (5 * π) / (ℓ : ℝ)) := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sq]
    have hbd := norm_reluHarmonicCoeff_mul_fderiv_wignerZonal_le hℓ j (hw i)
      (activeHemisphereMoment (w i) D)
    exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg (a i))).trans_eq (by ring)
  exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [← Finset.sum_mul, mul_div_assoc'])

/-- Asymptotic decay rate `trainedRotationCoeffExact a w D · j =O[atTop] (ℓ ↦ ℓ⁻¹)` for nonzero
directions $w_i \neq 0$. -/
theorem isBigO_trainedRotationCoeffExact {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : S2 → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦ trainedRotationCoeffExact a w D ℓ j) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) := by
  refine IsBigO.of_bound
    ((∑ i : Fin m, a i ^ 2 * ‖activeHemisphereMoment (w i) D‖ / ‖w i‖) *
      (2 * Real.sqrt (5 * π)))
    (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ℓ)), ← div_eq_mul_inv]
  exact norm_trainedRotationCoeffExact_le a hw D hℓ j

private lemma isBigO_inv_sq_inv :
    (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) =O[Filter.atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) := by
  refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (ℓ : ℝ))),
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg ℓ)), one_mul,
    inv_le_inv₀ (sq_pos_of_pos (Nat.cast_pos.mpr hℓ)) (Nat.cast_pos.mpr hℓ)]
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  nlinarith

/-- Combined asymptotic decay `C_ℓ^j + G_ℓ^j = O(ℓ⁻¹)` for the representative-point operators. -/
theorem isBigO_trainedCoeffSum {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : ℝ → ℝ → ℝ) (τStar φStar τDag φDag : Fin m → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦
        trainedDirectCoeff w D τStar φStar ℓ j + trainedRotationCoeff a w D τDag φDag ℓ j) =O[
        Filter.atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) :=
  ((isBigO_trainedDirectCoeff w D τStar φStar j).trans isBigO_inv_sq_inv).add
    (isBigO_trainedRotationCoeff a hw D τDag φDag j)

/-- Combined asymptotic decay `C_{ℓ, exact}^j + G_{ℓ, exact}^j = O(ℓ⁻¹)` for the exact
surface-integral operators. -/
theorem isBigO_trainedCoeffSumExact {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : S2 → ℝ) (j : ℤ) :
    (fun ℓ : ℕ ↦ trainedDirectCoeffExact w D ℓ j + trainedRotationCoeffExact a w D ℓ j) =O[
        Filter.atTop] (fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹) :=
  ((isBigO_trainedDirectCoeffExact w D j).trans isBigO_inv_sq_inv).add
    (isBigO_trainedRotationCoeffExact a hw D j)

/-- Convergence `C_ℓ^j + G_ℓ^j → 0` as `ℓ → ∞` for arbitrary nonzero directions $w_i \neq 0$. -/
theorem tendsto_trainedCoeffSum_zero {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : ℝ → ℝ → ℝ) (τStar φStar τDag φDag : Fin m → ℝ) (j : ℤ) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦
        trainedDirectCoeff w D τStar φStar ℓ j + trainedRotationCoeff a w D τDag φDag ℓ j)
      Filter.atTop (nhds 0) :=
  (isBigO_trainedCoeffSum a hw D τStar φStar τDag φDag j).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- Convergence `C_{ℓ, exact}^j + G_{ℓ, exact}^j → 0` as `ℓ → ∞` for nonzero directions
$w_i \neq 0$. -/
theorem tendsto_trainedCoeffSumExact_zero {m : ℕ} (a : Fin m → ℝ) {w : Fin m → E3}
    (hw : ∀ i : Fin m, w i ≠ 0) (D : S2 → ℝ) (j : ℤ) :
    Filter.Tendsto
      (fun ℓ : ℕ ↦ trainedDirectCoeffExact w D ℓ j + trainedRotationCoeffExact a w D ℓ j)
      Filter.atTop (nhds 0) :=
  (isBigO_trainedCoeffSumExact a hw D j).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-! ### 3. Sharpness, Lemma 4.1 Errata Refutations, and Line 1538 Sign Check -/

private lemma pow_seven_div_thirtytwo_le_four_pow {m : ℕ} (hm : 8 ≤ m) :
    (m : ℝ) ^ 7 / 32 ≤ (4 : ℝ) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : (((8 + (k + 1) : ℕ) : ℝ) ^ 7) / 32 ≤
        4 * ((((8 + k : ℕ) : ℝ) ^ 7) / 32) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hle : ((8 + (k + 1) : ℕ) : ℝ) ≤ (9 / 8 : ℝ) * ((8 + k : ℕ) : ℝ) := by
        push_cast; linarith
      have hpow7 : (((8 + (k + 1) : ℕ) : ℝ) ^ 7) ≤
          ((9 / 8 : ℝ) * ((8 + k : ℕ) : ℝ)) ^ 7 :=
        pow_le_pow_left₀ (by positivity) hle 7
      have h98 : (9 / 8 : ℝ) ^ 7 ≤ 4 := by norm_num
      have h8k : (0 : ℝ) ≤ ((8 + k : ℕ) : ℝ) ^ 7 := by positivity
      calc (((8 + (k + 1) : ℕ) : ℝ) ^ 7) / 32
          ≤ ((9 / 8 : ℝ) ^ 7 * ((8 + k : ℕ) : ℝ) ^ 7) / 32 := by
            rw [mul_pow] at hpow7; gcongr
        _ ≤ (4 * ((8 + k : ℕ) : ℝ) ^ 7) / 32 := by gcongr
        _ = 4 * ((((8 + k : ℕ) : ℝ) ^ 7) / 32) := by ring
    calc (((8 + (k + 1) : ℕ) : ℝ) ^ 7) / 32
        ≤ 4 * ((((8 + k : ℕ) : ℝ) ^ 7) / 32) := hstep
      _ ≤ 4 * (4 : ℝ) ^ (8 + k) := by linarith
      _ = (4 : ℝ) ^ (8 + (k + 1)) := by rw [← add_assoc, pow_succ']

private lemma not_isBigO_exp_of_even_inv {f : ℕ → ℂ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ m : ℕ, 1 ≤ m → c / (m : ℝ) ≤ ‖f (2 * m)‖) :
    ¬ (f =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (7 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro hO
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨M, hM⟩ := exists_nat_gt (512 * C / c)
  let m : ℕ := max (max N 8) M
  have hmN : N ≤ 2 * m := le_trans (le_trans (le_max_left N 8) (le_max_left _ M)) (by omega)
  have hm8 : 8 ≤ m := le_trans (le_max_right N 8) (le_max_left _ M)
  have hm1 : 1 ≤ m := by omega
  have hmM : 512 * C / c < (m : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast le_max_right (max N 8) M)
  have hbd := hN (2 * m) hmN
  have hrhs_nn : 0 ≤ (((2 * m : ℕ) : ℝ) ^ (7 / 2 : ℝ) / (2 : ℝ) ^ (2 * m)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nn] at hbd
  have hrpow : (((2 * m : ℕ) : ℝ) ^ (7 / 2 : ℝ)) ≤ (((2 * m : ℕ) : ℝ) ^ (4 : ℕ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ 2 * m by omega)) (by norm_num)
  have hcomb : c / (m : ℝ) ≤ C * ((2 * (m : ℝ)) ^ 4 / (4 : ℝ) ^ m) := by
    calc c / (m : ℝ) ≤ ‖f (2 * m)‖ := hlow m hm1
      _ ≤ C * (((2 * m : ℕ) : ℝ) ^ (7 / 2 : ℝ) / (2 : ℝ) ^ (2 * m)) := hbd
      _ ≤ C * (((2 * m : ℕ) : ℝ) ^ (4 : ℕ) / (2 : ℝ) ^ (2 * m)) := by gcongr
      _ = C * ((2 * (m : ℝ)) ^ 4 / (4 : ℝ) ^ m) := by
          rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; push_cast; rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h4m_le : (4 : ℝ) ^ m ≤ (16 * C / c) * (m : ℝ) ^ 5 := by
    have hmul : c * (4 : ℝ) ^ m ≤ C * (2 * (m : ℝ)) ^ 4 * (m : ℝ) := by
      rwa [div_le_iff₀ hm_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h4m_pos] at hcomb
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h16 : C * (2 * (m : ℝ)) ^ 4 * (m : ℝ) = 16 * C * (m : ℝ) ^ 5 := by ring
    linarith
  have hdeg7 : (m : ℝ) ^ 7 / 32 ≤ (16 * C / c) * (m : ℝ) ^ 5 :=
    (pow_seven_div_thirtytwo_le_four_pow hm8).trans h4m_le
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := by positivity
  have hsq : (m : ℝ) ^ 2 ≤ 512 * C / c := by
    have h1 : (m : ℝ) ^ 2 / 32 * (m : ℝ) ^ 5 ≤ (16 * C / c) * (m : ℝ) ^ 5 := by
      calc (m : ℝ) ^ 2 / 32 * (m : ℝ) ^ 5 = (m : ℝ) ^ 7 / 32 := by ring
        _ ≤ (16 * C / c) * (m : ℝ) ^ 5 := hdeg7
    have h2 : (m : ℝ) ^ 2 / 32 ≤ 16 * C / c := le_of_mul_le_mul_right h1 hm5_pos
    have h512 : 32 * (16 * C / c) = 512 * C / c := by ring
    linarith
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hlin : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  linarith

/-- Concrete non-degenerate witness showing sharp even-degree $\Theta(m^{-2})$ decay for
`trainedDirectCoeff` ($m = 1$, $w = (e_3)$, $D \equiv 1$, $\tau^* = \pi/4$, $j = 0$). -/
theorem trainedDirectCoeff_isTheta_even :
    let w : Fin 1 → E3 := ![northPole]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τStar : Fin 1 → ℝ := ![π / 4]
    let φStar : Fin 1 → ℝ := ![0]
    (fun m : ℕ ↦ ‖trainedDirectCoeff w D τStar φStar (2 * m) 0‖) =Θ[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  intro w D τStar φStar
  have heq : ∀ ℓ : ℕ, ‖trainedDirectCoeff w D τStar φStar ℓ 0‖ =
      π * |reluHarmonicCoeff ℓ| := fun ℓ ↦ by
    rw [trainedDirectCoeff_apply, Fin.sum_univ_one]
    simp only [w, D, τStar, φStar, Matrix.cons_val_zero, mul_one, show 2 * (π / 4) = π / 2 by ring,
      Real.sin_pi_div_two, wignerZonal_northPole, ↓reduceIte, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le]
  simp_rw [heq]
  exact isTheta_abs_reluHarmonicCoeff_even.const_mul_left Real.pi_pos.ne'

/-- Refutation of Lemma 4.1's exponential claim $|C_\ell^j| = O(\ell^{5/2} / 2^\ell)$ on the
concrete witness `trainedDirectCoeff_isTheta_even`. -/
theorem trainedDirectCoeff_not_isBigO_exp :
    let w : Fin 1 → E3 := ![northPole]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τStar : Fin 1 → ℝ := ![π / 4]
    let φStar : Fin 1 → ℝ := ![0]
    ¬ ((fun ℓ : ℕ ↦ trainedDirectCoeff w D τStar φStar ℓ 0) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro w D τStar φStar hO
  apply not_isBigO_reluHarmonicCoeff_exp
  have heq : reluHarmonicCoeff = fun ℓ : ℕ ↦
      -(π⁻¹ * (trainedDirectCoeff w D τStar φStar ℓ 0).re) := by
    ext ℓ
    rw [trainedDirectCoeff_apply, Fin.sum_univ_one]
    simp only [w, D, τStar, φStar, Matrix.cons_val_zero, mul_one, show 2 * (π / 4) = π / 2 by ring,
      Real.sin_pi_div_two, wignerZonal_northPole, ↓reduceIte, Complex.neg_re, Complex.ofReal_re]
    field_simp [Real.pi_pos.ne']
  have hre : (fun ℓ : ℕ ↦ (trainedDirectCoeff w D τStar φStar ℓ 0).re) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ :=
    (Complex.reCLM.isBigO_comp (fun ℓ : ℕ ↦ trainedDirectCoeff w D τStar φStar ℓ 0)
      Filter.atTop).trans hO
  exact heq ▸ (hre.const_mul_left (π⁻¹)).neg_left

/-- Refutation of Lemma 4.1's exponential claim
$|C_{\ell, \mathrm{exact}}^j| = O(\ell^{5/2}/2^\ell)$ on the exact surface-integral operator
($m = 1$, $a = (0)$, $w = (e_3)$, $h = -1$, $D \equiv 1$). -/
theorem trainedDirectCoeffExact_not_isBigO_exp :
    let w : Fin 1 → E3 := ![northPole]
    let D : S2 → ℝ := sphereError ![0] ![northPole] (fun _ ↦ (-1 : ℝ))
    ¬ ((fun ℓ : ℕ ↦ trainedDirectCoeffExact w D ℓ 0) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro w D hO
  apply not_isBigO_reluHarmonicCoeff_exp
  have hD_one : D = fun _ ↦ (1 : ℝ) := by ext ω; simp [D]
  have heq : reluHarmonicCoeff = fun ℓ : ℕ ↦
      -(π⁻¹ * (trainedDirectCoeffExact w D ℓ 0).re) := by
    ext ℓ
    rw [trainedDirectCoeffExact_apply, Fin.sum_univ_one]
    simp only [w, hD_one, Matrix.cons_val_zero, one_mul, integral_relu_inner_sphere norm_northPole,
      wignerZonal_northPole, ↓reduceIte, mul_one, Complex.neg_re, Complex.ofReal_re]
    field_simp [Real.pi_pos.ne']
  have hre : (fun ℓ : ℕ ↦ (trainedDirectCoeffExact w D ℓ 0).re) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ :=
    (Complex.reCLM.isBigO_comp (fun ℓ : ℕ ↦ trainedDirectCoeffExact w D ℓ 0) Filter.atTop).trans hO
  exact heq ▸ (hre.const_mul_left (π⁻¹)).neg_left

/-- Concrete non-degenerate witness showing sharp even-degree $\Theta(m^{-1})$ decay for
`trainedRotationCoeff` ($m = 1$, $a = (1)$, $w = (e_3)$, $D \equiv 1$, $\tau^\dagger = \pi/4$,
$\phi^\dagger = \pi/2$, $j = 1$). -/
theorem trainedRotationCoeff_isTheta_even :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τDag : Fin 1 → ℝ := ![π / 4]
    let φDag : Fin 1 → ℝ := ![π / 2]
    (fun m : ℕ ↦ ‖trainedRotationCoeff a w D τDag φDag (2 * m) 1‖) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  intro a w D τDag φDag
  have havg : hemisphereAvgVec (π / 4) (π / 2) = EuclideanSpace.single 0 1 + northPole := by
    ext i; fin_cases i
    · simp [hemisphereAvgVec_zero, show 2 * (π / 4) = π / 2 by ring]
    · simp [hemisphereAvgVec_one]
    · simp [hemisphereAvgVec_two, Real.sin_pi_div_four]; ring_nf; norm_num
  have hnorm_eq : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ‖trainedRotationCoeff a w D τDag φDag ℓ 1‖ =
        (π / 2) * (|reluHarmonicCoeff ℓ| * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) := fun ℓ hℓ ↦ by
    rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
    simp only [a, w, D, τDag, φDag, Matrix.cons_val_zero, one_pow, Complex.ofReal_one, one_mul,
      mul_one, havg, norm_neg]
    rw [fderiv_const_mul_wignerZonal _ ℓ 1 northPole_ne_zero, map_smul, map_add,
      fderiv_wignerZonal_self ℓ 1 northPole_ne_zero, add_zero,
      fderiv_wignerZonal_one_northPole hℓ, Complex.real_smul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
      abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound (π * Real.sqrt (5 * π)) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [norm_norm, hnorm_eq (2 * m) (by omega), Real.norm_eq_abs,
      show |(m : ℝ)⁻¹| = (m : ℝ)⁻¹ from abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    have hc := abs_reluHarmonicCoeff_le (show 1 ≤ 2 * m by omega)
    push_cast at hc
    have hsqrt : Real.sqrt ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) ≤ 4 * (m : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    calc (π / 2) * (|reluHarmonicCoeff (2 * m)| * Real.sqrt (((2 * m : ℕ) : ℝ) *
            (((2 * m : ℕ) : ℝ) + 1)))
        ≤ (π / 2) * ((Real.sqrt (5 * π) / ((2 * m : ℕ) : ℝ) ^ 2) * (4 * (m : ℝ))) := by
          push_cast; gcongr
      _ = (π * Real.sqrt (5 * π) / 2) * (m : ℝ)⁻¹ := by push_cast; field_simp; ring
      _ ≤ (π * Real.sqrt (5 * π)) * (m : ℝ)⁻¹ := by
          have hpi : 0 < π := Real.pi_pos
          have h5 : 0 ≤ Real.sqrt (5 * π) := Real.sqrt_nonneg _
          exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hpi.le h5]) (by positivity)
  · refine IsBigO.of_bound (8 / (π * Real.sqrt π)) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [norm_norm, hnorm_eq (2 * m) (by omega), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    have hc := le_abs_reluHarmonicCoeff_two_mul hm
    have hsqrt : 2 * (m : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
      refine Real.le_sqrt_of_sq_le ?_; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    have hlow : (π * Real.sqrt π / 8) * (m : ℝ)⁻¹ ≤
        (π / 2) * (|reluHarmonicCoeff (2 * m)| *
          Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1))) := by
      calc (π * Real.sqrt π / 8) * (m : ℝ)⁻¹
          = (π / 2) * (((Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2) * (2 * (m : ℝ))) := by
            field_simp; ring
        _ ≤ (π / 2) * (|reluHarmonicCoeff (2 * m)| *
              Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1))) := by
            push_cast; gcongr
    have hpi : 0 < π * Real.sqrt π := mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)
    calc (m : ℝ)⁻¹ = (8 / (π * Real.sqrt π)) * ((π * Real.sqrt π / 8) * (m : ℝ)⁻¹) := by
          field_simp
      _ ≤ (8 / (π * Real.sqrt π)) * ((π / 2) * (|reluHarmonicCoeff (2 * m)| *
            Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)))) := by gcongr

/-- Refutation of Lemma 4.1's exponential claim $|G_\ell^j| = O(\ell^{7/2} / 2^\ell)$ on
`trainedRotationCoeff_isTheta_even`. -/
theorem trainedRotationCoeff_not_isBigO_exp :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τDag : Fin 1 → ℝ := ![π / 4]
    let φDag : Fin 1 → ℝ := ![π / 2]
    ¬ ((fun ℓ : ℕ ↦ trainedRotationCoeff a w D τDag φDag ℓ 1) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (7 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro a w D τDag φDag
  have havg : hemisphereAvgVec (π / 4) (π / 2) = EuclideanSpace.single 0 1 + northPole := by
    ext i; fin_cases i
    · simp [hemisphereAvgVec_zero, show 2 * (π / 4) = π / 2 by ring]
    · simp [hemisphereAvgVec_one]
    · simp [hemisphereAvgVec_two, Real.sin_pi_div_four]; ring_nf; norm_num
  have hc_pos : 0 < π * Real.sqrt π / 8 :=
    mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)) (by norm_num)
  refine not_isBigO_exp_of_even_inv hc_pos fun m hm ↦ ?_
  rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
  simp only [a, w, D, τDag, φDag, Matrix.cons_val_zero, one_pow, Complex.ofReal_one, one_mul,
    mul_one, havg, norm_neg]
  rw [fderiv_const_mul_wignerZonal _ (2 * m) 1 northPole_ne_zero, map_smul, map_add,
    fderiv_wignerZonal_self (2 * m) 1 northPole_ne_zero, add_zero,
    fderiv_wignerZonal_one_northPole (by omega), Complex.real_smul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le,
    abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc := le_abs_reluHarmonicCoeff_two_mul hm
  have hsqrt : 2 * (m : ℝ) ≤ Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) := by
    refine Real.le_sqrt_of_sq_le ?_; push_cast; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
  calc π * Real.sqrt π / 8 / (m : ℝ)
      = π * ((Real.sqrt π / 2 / (2 * (m : ℝ)) ^ 2) * (2 * (m : ℝ)) / 2) := by field_simp; ring
    _ ≤ π * (|reluHarmonicCoeff (2 * m)| *
          Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) / 2) := by gcongr
    _ = |reluHarmonicCoeff (2 * m)| *
          (π * (Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) / 2)) := by ring

private lemma activeHemisphereMoment_northPole_coord0 :
    activeHemisphereMoment northPole (fun ω : S2 ↦ (ω : E3) 0) =
      (2 * π / 3 : ℝ) • EuclideanSpace.single 0 1 := by
  let D : S2 → ℝ := fun ω ↦ (ω : E3) 0
  have hD : Continuous D :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val
  have hsmul_int : Integrable (fun ω : S2 ↦ (if 0 < inner ℝ northPole (ω : E3) then D ω else 0) •
      (ω : E3)) (volume : Measure E3).toSphere := by
    have hcont : Continuous (fun ω : S2 ↦ inner ℝ northPole (ω : E3)) :=
      continuous_const.inner continuous_subtype_val
    let S : Set S2 := {ω : S2 | 0 < inner ℝ northPole (ω : E3)}
    have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
    refine ((integrable_toSphere_of_continuous_ev (hD.smul continuous_subtype_val)).indicator
      hS).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases h : 0 < inner ℝ northPole (ω : E3) <;> simp [S, h]
  have hcoord (k : Fin 3) :
      activeHemisphereMoment northPole D k =
        ∫ ω : S2, (if 0 < inner ℝ northPole (ω : E3) then D ω else 0) * (ω : E3) k
          ∂(volume : Measure E3).toSphere ∧
        Integrable (fun ω : S2 ↦ (if 0 < inner ℝ northPole (ω : E3) then D ω else 0) * (ω : E3) k)
          (volume : Measure E3).toSphere := by
    let proj : E3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
    have hk_cont : Continuous (fun ω : S2 ↦ (ω : E3) k) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_subtype_val
    have hcont : Continuous (fun ω : S2 ↦ inner ℝ northPole (ω : E3)) :=
      continuous_const.inner continuous_subtype_val
    let S : Set S2 := {ω : S2 | 0 < inner ℝ northPole (ω : E3)}
    have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
    have hint_k : Integrable
        (fun ω : S2 ↦ (if 0 < inner ℝ northPole (ω : E3) then D ω else 0) * (ω : E3) k)
        (volume : Measure E3).toSphere :=
      ((integrable_toSphere_of_continuous_ev (hD.mul hk_cont)).indicator hS).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : 0 < inner ℝ northPole (ω : E3) <;> simp [S, h])
    refine ⟨?_, hint_k⟩
    change proj (activeHemisphereMoment northPole D) = _
    rw [activeHemisphereMoment_def, ← ContinuousLinearMap.integral_comp_comm proj hsmul_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      by_cases h0 : 0 < inner ℝ northPole (ω : E3) <;> simp [proj, h0])
  ext k; fin_cases k
  · change activeHemisphereMoment northPole D 0 = (2 * π / 3 : ℝ) * 1
    rw [(hcoord 0).1, SphericalHarmonic.integral_unitSphere3D_real (hcoord 0).2]
    have hinner : ∀ τ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * π),
          (if 0 < inner ℝ northPole (SphericalHarmonic.colatSpherePoint τ φ : E3) then
            D (SphericalHarmonic.colatSpherePoint τ φ) else 0) *
            (SphericalHarmonic.colatSpherePoint τ φ : E3) 0) * Real.sin τ =
        if 0 < Real.cos τ then π * (Real.sin τ) ^ 3 else 0 := fun τ ↦ by
      simp_rw [inner_northPole_colatSpherePoint]
      by_cases hcos : 0 < Real.cos τ
      · simp only [hcos, ↓reduceIte]
        have hφ : (fun φ ↦
            D (SphericalHarmonic.colatSpherePoint τ φ) *
              (SphericalHarmonic.colatSpherePoint τ φ : E3) 0) =
            fun φ ↦ (Real.sin τ) ^ 2 * (Real.cos φ) ^ 2 := by
          ext φ; simp [D]; ring
        rw [hφ, intervalIntegral.integral_const_mul, integral_cos_sq, Real.sin_two_pi,
          Real.sin_zero]
        ring
      · simp only [hcos, ↓reduceIte]
        have hφ : (fun φ ↦
            (0 : ℝ) * (SphericalHarmonic.colatSpherePoint τ φ : E3) 0) = fun _ ↦ 0 := by
          ext φ; simp
        rw [hφ, intervalIntegral.integral_zero, zero_mul]
    simp_rw [hinner]
    let f : ℝ → ℝ := fun τ ↦ if 0 < Real.cos τ then π * (Real.sin τ) ^ 3 else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_lt measurable_const Real.continuous_cos.measurable)
        (measurable_const.mul (Real.continuous_sin.measurable.pow_const 3)) measurable_const
    have hf_int : ∀ {a b : ℝ}, a ≤ b → IntervalIntegrable f volume a b := fun {a b} hab ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.aestronglyMeasurable π
        (ae_of_all _ fun τ ↦ ?_)
      dsimp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le, abs_pow]
        have hsin : |Real.sin τ| ^ 3 ≤ 1 :=
          (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one τ) 3).trans_eq (one_pow 3)
        nlinarith [Real.pi_pos]
      · simp [Real.pi_pos.le]
    have hsplit : ∫ τ in (0 : ℝ)..π, f τ =
        (∫ τ in (0 : ℝ)..(π / 2), f τ) + ∫ τ in (π / 2)..π, f τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int (by positivity : (0 : ℝ) ≤ π / 2))
        (hf_int (by linarith [Real.pi_pos] : π / 2 ≤ π))).symm
    have hupper : ∫ τ in (π / 2)..π, f τ = 0 := by
      refine (intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hτ
      have hnc : ¬ (0 < Real.cos τ) := not_lt.mpr
        (Real.cos_nonpos_of_pi_div_two_le_of_le hτ.1 (by linarith [hτ.2, Real.pi_pos]))
      simp [f, hnc]
    have hlower : ∫ τ in (0 : ℝ)..(π / 2), f τ = 2 * π / 3 := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
        integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ τ in Set.Ioo (0 : ℝ) (π / 2), f τ =
          ∫ τ in Set.Ioo (0 : ℝ) (π / 2), π * (Real.sin τ) ^ 3 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        have hpos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩
        simp [f, hpos]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
        intervalIntegral.integral_const_mul, integral_sin_pow_three]
      simp; ring
    have hfin := hsplit
    rw [hupper, add_zero, hlower] at hfin
    simpa [f] using hfin.trans (by ring)
  · change activeHemisphereMoment northPole D 1 = (2 * π / 3 : ℝ) * 0
    rw [(hcoord 1).1, SphericalHarmonic.integral_unitSphere3D_real (hcoord 1).2, mul_zero]
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp_rw [inner_northPole_colatSpherePoint]
    have hφ : (fun φ ↦
        (if 0 < Real.cos τ then D (SphericalHarmonic.colatSpherePoint τ φ) else 0) *
          (SphericalHarmonic.colatSpherePoint τ φ : E3) 1) =
        fun φ ↦ ((if 0 < Real.cos τ then (1 : ℝ) else 0) * (Real.sin τ) ^ 2) *
          (Real.cos φ * Real.sin φ) := by
      ext φ
      by_cases hcos : 0 < Real.cos τ
      · simp [D, hcos]; ring
      · simp [hcos]
    rw [hφ, intervalIntegral.integral_const_mul]
    have hcs : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.sin φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ : ℝ ↦ (Real.sin φ) ^ 2 / 2)
        (fun φ _ ↦ (((Real.hasDerivAt_sin φ).fun_pow 2).div_const (2 : ℝ)).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))]
      simp
    rw [hcs, mul_zero, zero_mul]
  · change activeHemisphereMoment northPole D 2 = (2 * π / 3 : ℝ) * 0
    rw [(hcoord 2).1, SphericalHarmonic.integral_unitSphere3D_real (hcoord 2).2, mul_zero]
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp_rw [inner_northPole_colatSpherePoint]
    have hφ : (fun φ ↦
        (if 0 < Real.cos τ then D (SphericalHarmonic.colatSpherePoint τ φ) else 0) *
          (SphericalHarmonic.colatSpherePoint τ φ : E3) 2) =
        fun φ ↦ ((if 0 < Real.cos τ then (1 : ℝ) else 0) * Real.sin τ * Real.cos τ) *
          Real.cos φ := by
      ext φ
      by_cases hcos : 0 < Real.cos τ
      · simp [D, hcos]; ring
      · simp [hcos]
    rw [hφ, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, mul_zero, zero_mul]

/-- Concrete non-degenerate witness showing sharp even-degree $\Theta(m^{-1})$ decay for the
exact surface-integral operator `trainedRotationCoeffExact` on the continuous residual
$D(\omega) = \omega_0$ ($m = 1$, $a = (1)$, $w = (e_3)$, $j = 1$). -/
theorem trainedRotationCoeffExact_isTheta_even :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : S2 → ℝ := sphereError ![0] ![northPole] (fun ω ↦ -((ω : E3) 0))
    (fun m : ℕ ↦ ‖trainedRotationCoeffExact a w D (2 * m) 1‖) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  intro a w D
  have hD_eq : D = fun ω : S2 ↦ (ω : E3) 0 := by ext ω; simp [D]
  have hnorm_eq : ∀ ℓ : ℕ, 1 ≤ ℓ →
      ‖trainedRotationCoeffExact a w D ℓ 1‖ =
        (π / 3) * (|reluHarmonicCoeff ℓ| * Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1))) := fun ℓ hℓ ↦ by
    rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, Fin.sum_univ_one]
    simp only [a, w, hD_eq, Matrix.cons_val_zero, one_pow, Complex.ofReal_one, one_mul, norm_neg,
      activeHemisphereMoment_northPole_coord0]
    rw [fderiv_const_mul_wignerZonal _ ℓ 1 northPole_ne_zero, map_smul,
      fderiv_wignerZonal_one_northPole hℓ, Complex.real_smul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * π / 3),
      abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound (2 * π * Real.sqrt (5 * π)) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [norm_norm, hnorm_eq (2 * m) (by omega), Real.norm_eq_abs,
      show |(m : ℝ)⁻¹| = (m : ℝ)⁻¹ from abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    have hc := abs_reluHarmonicCoeff_le (show 1 ≤ 2 * m by omega)
    push_cast at hc
    have hsqrt : Real.sqrt ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) ≤ 4 * (m : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    calc (π / 3) * (|reluHarmonicCoeff (2 * m)| * Real.sqrt (((2 * m : ℕ) : ℝ) *
            (((2 * m : ℕ) : ℝ) + 1)))
        ≤ (π / 3) * ((Real.sqrt (5 * π) / ((2 * m : ℕ) : ℝ) ^ 2) * (4 * (m : ℝ))) := by
          push_cast; gcongr
      _ = (π * Real.sqrt (5 * π) / 3) * (m : ℝ)⁻¹ := by push_cast; field_simp; ring
      _ ≤ (2 * π * Real.sqrt (5 * π)) * (m : ℝ)⁻¹ := by
          have hpi : 0 < π := Real.pi_pos
          have h5 : 0 ≤ Real.sqrt (5 * π) := Real.sqrt_nonneg _
          exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hpi.le h5]) (by positivity)
  · refine IsBigO.of_bound (12 / (π * Real.sqrt π)) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [norm_norm, hnorm_eq (2 * m) (by omega), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    have hc := le_abs_reluHarmonicCoeff_two_mul hm
    have hsqrt : 2 * (m : ℝ) ≤ Real.sqrt ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1)) := by
      refine Real.le_sqrt_of_sq_le ?_; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
    have hlow : (π * Real.sqrt π / 12) * (m : ℝ)⁻¹ ≤
        (π / 3) * (|reluHarmonicCoeff (2 * m)| *
          Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1))) := by
      calc (π * Real.sqrt π / 12) * (m : ℝ)⁻¹
          = (π / 3) * (((Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2) * (2 * (m : ℝ))) := by
            field_simp; ring
        _ ≤ (π / 3) * (|reluHarmonicCoeff (2 * m)| *
              Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1))) := by
            push_cast; gcongr
    have hpi : 0 < π * Real.sqrt π := mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)
    calc (m : ℝ)⁻¹ = (12 / (π * Real.sqrt π)) * ((π * Real.sqrt π / 12) * (m : ℝ)⁻¹) := by
          field_simp
      _ ≤ (12 / (π * Real.sqrt π)) * ((π / 3) * (|reluHarmonicCoeff (2 * m)| *
            Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)))) := by gcongr

/-- Refutation of Lemma 4.1's exponential claim
$|G_{\ell, \mathrm{exact}}^j| = O(\ell^{7/2}/2^\ell)$ on the exact surface-integral operator
(`trainedRotationCoeffExact_isTheta_even`). -/
theorem trainedRotationCoeffExact_not_isBigO_exp :
    let a : Fin 1 → ℝ := ![1]
    let w : Fin 1 → E3 := ![northPole]
    let D : S2 → ℝ := sphereError ![0] ![northPole] (fun ω ↦ -((ω : E3) 0))
    ¬ ((fun ℓ : ℕ ↦ trainedRotationCoeffExact a w D ℓ 1) =O[Filter.atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (7 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro a w D
  have hD_eq : D = fun ω : S2 ↦ (ω : E3) 0 := by ext ω; simp [D]
  have hc_pos : 0 < π * Real.sqrt π / 12 :=
    mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr Real.pi_pos)) (by norm_num)
  refine not_isBigO_exp_of_even_inv hc_pos fun m hm ↦ ?_
  rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, Fin.sum_univ_one]
  simp only [a, w, hD_eq, Matrix.cons_val_zero, one_pow, Complex.ofReal_one, one_mul, norm_neg,
    activeHemisphereMoment_northPole_coord0]
  rw [fderiv_const_mul_wignerZonal _ (2 * m) 1 northPole_ne_zero, map_smul,
    fderiv_wignerZonal_one_northPole (by omega), Complex.real_smul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * π / 3),
    abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc := le_abs_reluHarmonicCoeff_two_mul hm
  have hsqrt : 2 * (m : ℝ) ≤ Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) := by
    refine Real.le_sqrt_of_sq_le ?_; push_cast; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
  calc π * Real.sqrt π / 12 / (m : ℝ)
      = (2 * π / 3) * ((Real.sqrt π / 2 / (2 * (m : ℝ)) ^ 2) * (2 * (m : ℝ)) / 2) := by
        field_simp; ring
    _ ≤ (2 * π / 3) * (|reluHarmonicCoeff (2 * m)| *
          Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) / 2) := by gcongr
    _ = |reluHarmonicCoeff (2 * m)| * ((2 * π / 3) *
          (Real.sqrt (((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1)) / 2)) := by ring

/-- Counterexample to the sign of $\partial Y_\ell^j / \partial \tau$ at line 1538: for
$(\ell, j) = (1, 0)$ at $(\tau, \phi) = (\pi/2, 0)$, the true derivative is $-\sqrt{3/(4\pi)}$,
whereas the printed formula with $-\sin\tau$ evaluates to $+\sqrt{3/(4\pi)}$. -/
theorem polarHarmonic_one_zero_deriv_erratum :
    let τ : ℝ := π / 2
    let paperExpr : ℂ := ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) * (-Real.sin τ) *
      (((1 * Real.cos τ * Real.cos τ - 1 * 1) / (Real.sin τ) ^ 2 : ℝ) : ℂ)
    deriv (fun t : ℝ ↦ polarHarmonic 1 0 t 0) τ = -((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) ∧
      paperExpr = ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) ∧
      deriv (fun t : ℝ ↦ polarHarmonic 1 0 t 0) τ ≠ paperExpr := by
  intro τ paperExpr
  have heq : (fun t : ℝ ↦ polarHarmonic 1 0 t 0) =
      fun t : ℝ ↦ ((Real.sqrt (3 / (4 * π)) * Real.cos t : ℝ) : ℂ) := by
    ext t
    rw [polarHarmonic_zero_right, Polynomial.legendre_one, Polynomial.eval_X]
    norm_num
  have hderiv : HasDerivAt (fun t : ℝ ↦ polarHarmonic 1 0 t 0)
      (-((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ)) τ := by
    rw [heq]
    have hc : HasDerivAt (fun t : ℝ ↦ Real.sqrt (3 / (4 * π)) * Real.cos t)
        (Real.sqrt (3 / (4 * π)) * (-Real.sin τ)) τ :=
      (Real.hasDerivAt_cos τ).const_mul _
    refine hc.ofReal_comp.congr_deriv ?_
    simp [τ]
  have hpaper : paperExpr = ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) := by
    dsimp only [paperExpr, τ]
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hne : -((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) ≠ ((Real.sqrt (3 / (4 * π)) : ℝ) : ℂ) := by
    intro h
    rw [← Complex.ofReal_neg] at h
    have hre := Complex.ofReal_injective h
    have hpos : 0 < Real.sqrt (3 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  exact ⟨hderiv.deriv, hpaper, hderiv.deriv.symm ▸ hpaper.symm ▸ hne⟩

end Papers.arxiv_2508_17323
