module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2509_00133.SmoothQuantizers

/-!
# Exponential Decay, Distributional Convergence, and Singular Integrals

This module formalizes Sections 4.1–4.2 (`lem:tanh_uniform`, `lem:dirac_convergence`,
`lem:uniform_singular`, lines 553–638) of Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field
Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth Quantization and STE
Limits* (`arXiv:2509.00133v1`).

## Main declarations

* `smoothSignDeriv_eq_four_div_exp`, `smoothSignDeriv_le_four_div_mul_exp`,
  `integrable_smoothSignDeriv`, `integral_smoothSignDeriv`,
  `abs_integral_mul_smoothSignDeriv_le`: exponential tail bound, exact mass `2`, and uniform `L¹`
  pairing bound for `smoothSignDeriv ε` (`lem:tanh_uniform`).
* `tendsto_smoothSign_nhdsGT_zero`, `tendsto_integral_smoothSignDeriv_mul_of_continuousAt`,
  `tendsto_integral_smoothSignDeriv_schwartz`, `smoothSignDerivDistribution`,
  `tendsto_smoothSignDerivDistribution_nhdsGT_zero`: pointwise limit `sgn_ε(z) → sign(z)` and
  tempered-distribution convergence `sgn_ε' → 2 δ₀` in `𝓢'(ℝ, ℂ)` (`lem:dirac_convergence`).
* `not_uniform_singular_bound_dirac_witness`: Dirac-measure witness on the compact box
  `‖w‖_∞ ≤ M_★` showing that singular integrals against arbitrary probability measures grow as
  `ε⁻¹` rather than being uniformly bounded by `2 ‖φ‖_∞`.
* `abs_integral_rowZeroMeanCoord_smoothSignDeriv_le`: repaired uniform singular-integral bound when
  the pushforward measure along `rowZeroMeanCoord m j` has a bounded Lebesgue density.

## Source correspondence

* Section 4.1 (`lem:tanh_uniform`, `lem:dirac_convergence`, lines 553–610):
  `smoothSignDeriv_eq_four_div_exp`, `smoothSignDeriv_le_four_div_mul_exp`,
  `integrable_smoothSignDeriv`, `integral_smoothSignDeriv`,
  `abs_integral_mul_smoothSignDeriv_le`, `tendsto_smoothSign_nhdsGT_zero`,
  `tendsto_integral_smoothSignDeriv_schwartz`, `tendsto_smoothSignDerivDistribution_nhdsGT_zero`.
* Section 4.2 (`lem:uniform_singular`, lines 611–638):
  `not_uniform_singular_bound_dirac_witness`,
  `abs_integral_rowZeroMeanCoord_smoothSignDeriv_le`.

## Formalization Notes

* **Statement discrepancy in Lemma 4.3 (`lem:uniform_singular`, `main.tex` lines 615–637)
  (`arXiv:2509.00133v1`)**: The source states that for *every* probability measure `μ` supported in
  `𝒦 = {w : ‖w‖_∞ ≤ M_★}` and every bounded measurable `φ : 𝒦 → ℝ`,
  `|∫ φ(w) sgn_ε'(P^(ℓ)(w)_{ij}) dμ(w)| ≤ 2 ‖φ‖_∞` uniformly in `ε ∈ (0, 1]`. Its proof invokes
  Lemma 4.1(iii) (which integrates against Lebesgue measure `dz`) against the pushforward measure
  `ν = (P^(ℓ)(·)_{ij})_# μ`. When `μ = δ_0` (supported in `𝒦` for every `M_★ ≥ 0`) and `φ ≡ 1`,
  `P^(ℓ)(0)_{ij} = 0`, so the integral equals `sgn_ε'(0) = ε⁻¹ > 2` for every `ε ∈ (0, 1 / 2)`
  (`not_uniform_singular_bound_dirac_witness`). When `ν` has a bounded Lebesgue density `ρ`
  (`‖ρ‖_∞ ≤ C_ρ`), the singular integral is uniformly bounded by `2 C_ρ ‖φ‖_∞`
  (`abs_integral_rowZeroMeanCoord_smoothSignDeriv_le`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2509_00133

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-! ### Exponential decay and uniform Lebesgue bounds (Lemma 4.1) -/

/-- Exact exponential representation `sgn_ε'(z) = (4 / ε) / (exp(|z| / ε) + exp(-|z| / ε))²`. -/
theorem smoothSignDeriv_eq_four_div_exp {ε : ℝ} (hε : ε ≠ 0) (z : ℝ) :
    smoothSignDeriv ε z = (4 / ε) / (Real.exp (|z| / ε) + Real.exp (-|z| / ε)) ^ 2 := by
  have hsum : Real.exp (z / ε) + Real.exp (-(z / ε)) =
      Real.exp (|z| / ε) + Real.exp (-|z| / ε) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, neg_div]
    · rw [abs_of_nonpos hz, neg_div, neg_neg, add_comm]
  have hpos : 0 < Real.exp (|z| / ε) + Real.exp (-|z| / ε) := by positivity
  rw [smoothSignDeriv_def, Real.cosh_eq, hsum]; field_simp [hε, hpos.ne']; ring

/-- Exponential tail bound `sgn_ε'(z) ≤ (4 / ε) exp(-2 |z| / ε)` for `0 < ε` and all `z : ℝ`. -/
theorem smoothSignDeriv_le_four_div_mul_exp {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    smoothSignDeriv ε z ≤ (4 / ε) * Real.exp (-2 * |z| / ε) := by
  rw [smoothSignDeriv_eq_four_div_exp hε.ne' z]
  have hexp_pos : 0 < Real.exp (|z| / ε) := Real.exp_pos _
  have hden : Real.exp (|z| / ε) ^ 2 ≤ (Real.exp (|z| / ε) + Real.exp (-|z| / ε)) ^ 2 :=
    pow_le_pow_left₀ hexp_pos.le (le_add_of_nonneg_right (Real.exp_pos _).le) 2
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hexp_pos) hden).trans_eq ?_
  rw [div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 2; ring

private lemma tendsto_const_mul_atBot_of_neg {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (hc : c < 0) (hf : Filter.Tendsto f l Filter.atTop) :
    Filter.Tendsto (fun x ↦ c * f x) l Filter.atBot := by
  have h := Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (neg_pos.mpr hc) hf)
  simpa only [Function.comp_def, neg_mul, neg_neg] using h

private lemma tendsto_real_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
  have heq : (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u))) = Real.tanh := by
    ext u; rw [Real.tanh_eq]
    have hmul : Real.exp u * (1 - Real.exp (-2 * u)) = Real.exp u - Real.exp (-u) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hden : Real.exp u * (1 + Real.exp (-2 * u)) = Real.exp u + Real.exp (-u) := by
      rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    rw [← mul_div_mul_left _ _ (Real.exp_pos u).ne', hmul, hden]
  have hexp : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id)
  have hlim : Filter.Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
      Filter.atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp).div (tendsto_const_nhds.add hexp) (by norm_num)
  simpa only [heq, sub_zero, add_zero, div_one] using hlim

private lemma tendsto_real_tanh_atBot : Filter.Tendsto Real.tanh Filter.atBot (𝓝 (-1)) := by
  simpa only [Function.comp_def, ← Real.tanh_neg, neg_neg] using
    (tendsto_real_tanh_atTop.comp Filter.tendsto_neg_atBot_atTop).neg

private lemma tendsto_smoothSign_atTop {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (smoothSign ε) Filter.atTop (𝓝 1) :=
  tendsto_real_tanh_atTop.comp (Filter.Tendsto.atTop_div_const hε Filter.tendsto_id)

private lemma tendsto_smoothSign_atBot {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (smoothSign ε) Filter.atBot (𝓝 (-1)) :=
  tendsto_real_tanh_atBot.comp (Filter.Tendsto.atBot_div_const hε Filter.tendsto_id)

/-- For `0 < ε`, `smoothSignDeriv ε` is Lebesgue integrable on `ℝ`. -/
theorem integrable_smoothSignDeriv {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (smoothSignDeriv ε) := by
  have hIoi : MeasureTheory.IntegrableOn (smoothSignDeriv ε) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
      (fun z _ ↦ hasDerivAt_smoothSign ε z)
      (fun z _ ↦ (smoothSignDeriv_pos hε z).le) (tendsto_smoothSign_atTop hε)
  have hIic : MeasureTheory.IntegrableOn (smoothSignDeriv ε) (Set.Iic 0) := by
    have himg : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext z; simp
    have hneg : MeasureTheory.IntegrableOn (fun z ↦ smoothSignDeriv ε (-z)) (Set.Iio 0) := by
      rw [← himg]
      exact (MeasureTheory.Measure.measurePreserving_neg
        MeasureTheory.volume).integrableOn_comp_preimage measurableEmbedding_neg |>.mpr hIoi
    simp only [smoothSignDeriv_neg] at hneg
    exact hneg.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Exact mass identity `∫ z, smoothSignDeriv ε z = 2` for every `0 < ε`. -/
theorem integral_smoothSignDeriv {ε : ℝ} (hε : 0 < ε) : ∫ z, smoothSignDeriv ε z = 2 := by
  linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun z ↦ hasDerivAt_smoothSign ε z)
    (integrable_smoothSignDeriv hε) (tendsto_smoothSign_atBot hε) (tendsto_smoothSign_atTop hε)]

/-- Any bounded measurable function multiplied by `smoothSignDeriv ε` (`0 < ε`) is integrable. -/
theorem integrable_mul_smoothSignDeriv {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hφm : MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume) {M : ℝ}
    (hM : ∀ z, |φ z| ≤ M) :
    MeasureTheory.Integrable (fun z ↦ φ z * smoothSignDeriv ε z) :=
  ((integrable_smoothSignDeriv hε).const_mul M).mono'
    (hφm.mul (contDiff_smoothSignDeriv ε).continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (smoothSignDeriv_pos hε z)]
      exact mul_le_mul_of_nonneg_right (hM z) (smoothSignDeriv_pos hε z).le)

/-- Uniform `L¹` pairing bound `|∫ z, φ z * smoothSignDeriv ε z| ≤ 2 * M` for any bounded
measurable test function `|φ| ≤ M` and `0 < ε`. -/
theorem abs_integral_mul_smoothSignDeriv_le {ε : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ}
    (hφm : MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume) {M : ℝ}
    (hM : ∀ z, |φ z| ≤ M) : |∫ z, φ z * smoothSignDeriv ε z| ≤ 2 * M := by
  refine MeasureTheory.abs_integral_le_integral_abs.trans ((MeasureTheory.integral_mono
    (integrable_mul_smoothSignDeriv hε hφm hM).norm
    ((integrable_smoothSignDeriv hε).const_mul M) fun z ↦ ?_).trans_eq ?_)
  · dsimp; rw [abs_mul, abs_of_pos (smoothSignDeriv_pos hε z)]
    exact mul_le_mul_of_nonneg_right (hM z) (smoothSignDeriv_pos hε z).le
  · rw [MeasureTheory.integral_const_mul, integral_smoothSignDeriv hε, mul_comm]

/-! ### Pointwise sign limit and tempered-distribution Dirac convergence (Lemma 4.2) -/

/-- Pointwise convergence `smoothSign ε z → Real.sign z` as `ε → 0⁺`. -/
theorem tendsto_smoothSign_nhdsGT_zero (z : ℝ) :
    Filter.Tendsto (fun ε ↦ smoothSign ε z) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sign z)) := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [Real.sign_of_neg hz]
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ z / ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      simp_rw [div_eq_mul_inv]; exact tendsto_const_mul_atBot_of_neg hz tendsto_inv_nhdsGT_zero
    exact tendsto_real_tanh_atBot.comp hdiv
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hz]
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ z / ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      simp_rw [div_eq_mul_inv]; exact Filter.Tendsto.const_mul_atTop hz tendsto_inv_nhdsGT_zero
    exact tendsto_real_tanh_atTop.comp hdiv

private lemma tendsto_integral_smoothSignDeriv_smul_of_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E}
    (hφm : MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume) {M : ℝ}
    (hM : ∀ z, ‖φ z‖ ≤ M) (hφ0 : ContinuousAt φ 0) :
    Filter.Tendsto (fun ε ↦ ∫ z, smoothSignDeriv ε z • φ z)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((2 : ℝ) • φ 0)) := by
  have hcongr : (fun ε : ℝ ↦ ∫ u : ℝ, smoothSignDeriv 1 u • φ (ε * u)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε ↦ ∫ z : ℝ, smoothSignDeriv ε z • φ z := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun z ↦ smoothSignDeriv ε z • φ z) ε
    simp only [abs_inv, abs_of_pos hε] at hsub
    have hscale : ∀ u : ℝ, smoothSignDeriv ε (ε * u) • φ (ε * u) =
        ε⁻¹ • (smoothSignDeriv 1 u • φ (ε * u)) := fun u ↦ by
      simp only [smoothSignDeriv_def, mul_div_cancel_left₀ u hε.ne', div_one, inv_one, one_mul,
        mul_smul]
    simp_rw [hscale, MeasureTheory.integral_smul] at hsub
    simpa only [smul_inv_smul₀ hε.ne'] using congrArg (ε • ·) hsub
  have hdct : Filter.Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, smoothSignDeriv 1 u • φ (ε * u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ u : ℝ, smoothSignDeriv 1 u • φ 0)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ smoothSignDeriv 1 u * M) ?_ ?_ ((integrable_smoothSignDeriv zero_lt_one).mul_const M)
      ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (contDiff_smoothSignDeriv 1).continuous.aestronglyMeasurable.smul
        (hφm.comp_quasiMeasurePreserving
          (MeasureTheory.Measure.quasiMeasurePreserving_smul MeasureTheory.volume hε.ne'))
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact Filter.Eventually.of_forall fun u ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (smoothSignDeriv_pos zero_lt_one u)]
        exact mul_le_mul_of_nonneg_left (hM (ε * u)) (smoothSignDeriv_pos zero_lt_one u).le
    · exact Filter.Eventually.of_forall fun u ↦ by
        have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * u) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
          simpa using
            (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).mul_const u
        exact tendsto_const_nhds.smul (hφ0.tendsto.comp hmul)
  rw [integral_smul_const, integral_smoothSignDeriv zero_lt_one] at hdct
  exact hdct.congr' hcongr

/-- Approximate-identity limit `∫ z, smoothSignDeriv ε z * φ z → 2 * φ 0` as `ε → 0⁺` for any
bounded measurable function `φ` continuous at `0`. -/
theorem tendsto_integral_smoothSignDeriv_mul_of_continuousAt {φ : ℝ → ℝ}
    (hφm : MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume) {M : ℝ}
    (hM : ∀ z, |φ z| ≤ M) (hφ0 : ContinuousAt φ 0) :
    Filter.Tendsto (fun ε ↦ ∫ z, smoothSignDeriv ε z * φ z)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * φ 0)) := by
  simpa only [smul_eq_mul] using
    tendsto_integral_smoothSignDeriv_smul_of_continuousAt hφm
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hM z) hφ0

/-- Schwartz-space pairing limit `∫ z, smoothSignDeriv ε z * φ z → 2 * φ 0` as `ε → 0⁺`. -/
theorem tendsto_integral_smoothSignDeriv_schwartz (φ : SchwartzMap ℝ ℝ) :
    Filter.Tendsto (fun ε ↦ ∫ z, smoothSignDeriv ε z * φ z)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * φ 0)) :=
  tendsto_integral_smoothSignDeriv_mul_of_continuousAt φ.continuous.aestronglyMeasurable
    (fun z ↦ by
      simpa only [Real.norm_eq_abs, SchwartzMap.toBoundedContinuousFunction_apply] using
        φ.toBoundedContinuousFunction.norm_coe_le_norm z)
    φ.continuous.continuousAt

private def sechStepPoly (P : Polynomial ℝ) : Polynomial ℝ :=
  P.derivative * (1 - Polynomial.X ^ 2)

private lemma iteratedDeriv_eval_tanh (P : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ ↦ P.eval (Real.tanh u)) =
      fun u : ℝ ↦ (sechStepPoly^[n] P).eval (Real.tanh u) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    have hderiv : deriv (fun u : ℝ ↦ P.eval (Real.tanh u)) =
        fun u : ℝ ↦ (sechStepPoly P).eval (Real.tanh u) := by
      ext u
      have hd : HasDerivAt (fun x : ℝ ↦ P.eval (Real.tanh x))
          (P.derivative.eval (Real.tanh u) * (Real.cosh u)⁻¹ ^ 2) u :=
        (P.hasDerivAt (Real.tanh u)).comp u (hasDerivAt_real_tanh u)
      have hsech : (Real.cosh u)⁻¹ ^ 2 = 1 - Real.tanh u ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        have hsq := Real.cosh_sq_sub_sinh_sq u
        field_simp [(Real.cosh_pos u).ne']; linarith
      rw [hd.deriv, hsech]; simp [sechStepPoly]
    rw [iteratedDeriv_succ', hderiv, ih (sechStepPoly P), Function.iterate_succ_apply]

private lemma hasTemperateGrowth_sech_sq :
    Function.HasTemperateGrowth (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) := by
  let P₀ : Polynomial ℝ := 1 - Polynomial.X ^ 2
  have heq : (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) = fun u : ℝ ↦ P₀.eval (Real.tanh u) := by
    ext u
    simp only [P₀, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      Real.tanh_eq_sinh_div_cosh]
    have hsq := Real.cosh_sq_sub_sinh_sq u
    field_simp [(Real.cosh_pos u).ne']; linarith
  have hfun : (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) = smoothSignDeriv 1 :=
    funext fun u ↦ by simp [smoothSignDeriv_def]
  refine ⟨hfun ▸ contDiff_smoothSignDeriv 1, fun n ↦ ?_⟩
  let Q : Polynomial ℝ := sechStepPoly^[n] P₀
  refine ⟨0, ∑ i ∈ Q.support, |Q.coeff i|, fun u ↦ ?_⟩
  rw [heq, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eval_tanh]
  dsimp only
  rw [pow_zero, mul_one, Real.norm_eq_abs, Polynomial.eval_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one u).le)

/-- `smoothSignDeriv ε` has temperate growth on `ℝ` for every `ε : ℝ`. -/
theorem hasTemperateGrowth_smoothSignDeriv (ε : ℝ) :
    Function.HasTemperateGrowth (smoothSignDeriv ε) := by
  have hfun : (fun z : ℝ ↦ z / ε) = ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight ε⁻¹) :=
    funext fun z ↦ by simp [div_eq_mul_inv]
  have hscale : Function.HasTemperateGrowth (fun z : ℝ ↦ z / ε) := by
    rw [hfun]; exact ((ContinuousLinearMap.id ℝ ℝ).smulRight ε⁻¹).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const ε⁻¹).mul (hasTemperateGrowth_sech_sq.comp hscale)

theorem hasTemperateGrowth_ofReal_smoothSignDeriv (ε : ℝ) :
    Function.HasTemperateGrowth (fun z : ℝ ↦ (smoothSignDeriv ε z : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_smoothSignDeriv ε)

/-- `smoothSignDeriv ε` embedded as an element of `TemperedDistribution ℝ ℂ` (`𝓢'(ℝ, ℂ)`). -/
def smoothSignDerivDistribution (ε : ℝ) : TemperedDistribution ℝ ℂ :=
  Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume
    (hasTemperateGrowth_ofReal_smoothSignDeriv ε)

theorem smoothSignDerivDistribution_def (ε : ℝ) :
    smoothSignDerivDistribution ε =
      Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume
        (hasTemperateGrowth_ofReal_smoothSignDeriv ε) := rfl

@[simp, grind =]
theorem smoothSignDerivDistribution_apply (ε : ℝ) (g : SchwartzMap ℝ ℂ) :
    smoothSignDerivDistribution ε g = ∫ z : ℝ, g z * (smoothSignDeriv ε z : ℂ) := rfl

/-- Distributional convergence `smoothSignDeriv ε → 2 δ₀` in `TemperedDistribution ℝ ℂ` as
`ε → 0⁺`. -/
theorem tendsto_smoothSignDerivDistribution_nhdsGT_zero :
    Filter.Tendsto smoothSignDerivDistribution (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((2 : ℂ) • TemperedDistribution.delta (0 : ℝ))) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro g
  have hlim := tendsto_integral_smoothSignDeriv_smul_of_continuousAt
    g.continuous.aestronglyMeasurable
    (fun z ↦ by
      simpa only [SchwartzMap.toBoundedContinuousFunction_apply] using
        g.toBoundedContinuousFunction.norm_coe_le_norm z)
    g.continuous.continuousAt
  have heq : (fun ε : ℝ ↦ ∫ z : ℝ, smoothSignDeriv ε z • g z) =
      fun ε ↦ smoothSignDerivDistribution ε g :=
    funext fun ε ↦ by simp only [smoothSignDerivDistribution_apply, Complex.real_smul, mul_comm]
  have htarget : ((2 : ℝ) • g 0 : ℂ) =
      ((2 : ℂ) • TemperedDistribution.delta (0 : ℝ)) g := by
    change ((2 : ℝ) • g 0 : ℂ) = (2 : ℂ) * g 0
    simp [Complex.real_smul]
  rwa [heq, htarget] at hlim

/-! ### Singular integrals along zero-mean projections and Erratum 3 (Lemma 4.3) -/

/-- Exact value of the singular integral against the Dirac probability measure `δ₀` on
`EuclideanSpace ℝ (Fin m)`: `∫ w, 1 * sgn_ε'(P(w)_j) dδ₀(w) = ε⁻¹`. -/
theorem integral_dirac_zero_smoothSignDeriv (m : ℕ) (j : Fin m) (ε : ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin m),
      (1 : ℝ) * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂Measure.dirac 0 = ε⁻¹ := by
  rw [integral_dirac]
  simp [rowZeroMeanCoord_apply, smoothSignDeriv_def]

/-- Counterexample witness for Lemma 4.3 (`lem:uniform_singular`): for any `M_★ ≥ 0` and any
`ε ∈ (0, 1 / 2)`, the Dirac probability measure `μ = δ₀` is supported in `{w | vecMaxNorm w ≤ M_★}`
and `φ ≡ 1` satisfies `|φ w| ≤ 1`, yet `|∫ w, φ w * sgn_ε'(P(w)_j) dμ(w)| = ε⁻¹ > 2`. -/
theorem not_uniform_singular_bound_dirac_witness (m : ℕ) (j : Fin m) {Mstar : ℝ} (hM : 0 ≤ Mstar)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ {w : EuclideanSpace ℝ (Fin m) | vecMaxNorm w ≤ Mstar} ∧
      (∀ _w : EuclideanSpace ℝ (Fin m), |(1 : ℝ)| ≤ 1) ∧
      2 * (1 : ℝ) < |∫ w : EuclideanSpace ℝ (Fin m),
        (1 : ℝ) * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂Measure.dirac 0| := by
  refine ⟨?_, fun _ ↦ by norm_num, ?_⟩
  · change vecMaxNorm (0 : EuclideanSpace ℝ (Fin m)) ≤ Mstar
    rw [vecMaxNorm_le_iff hM]; intro q; simp [hM]
  · rw [integral_dirac_zero_smoothSignDeriv, abs_of_pos (inv_pos.mpr hε0), mul_one]
    have h2 : (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
    rw [h2]
    exact inv_strictAnti₀ hε0 hεhalf

/-- Repaired Lemma 4.3 (`lem:uniform_singular`): if the pushforward of a measure `μ` along
`rowZeroMeanCoord m j` has Lebesgue density `ρ` bounded by `C_ρ`, then for any bounded measurable
`φ : EuclideanSpace ℝ (Fin m) → ℝ` with `|φ w| ≤ M`,
`|∫ w, φ w * sgn_ε'(rowZeroMeanCoord m j w) dμ(w)| ≤ 2 * C_ρ * M` uniformly in `ε > 0`. -/
theorem abs_integral_rowZeroMeanCoord_smoothSignDeriv_le {m : ℕ} (j : Fin m)
    (μ : Measure (EuclideanSpace ℝ (Fin m)))
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {Cρ : ℝ} (hCρ : ∀ z, |ρ z| ≤ Cρ)
    (hdens : μ.map (rowZeroMeanCoord m j) = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z))
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφm : AEStronglyMeasurable φ μ) {M : ℝ}
    (hM : ∀ w, |φ w| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    |∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ| ≤ 2 * Cρ * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hCρ0 : 0 ≤ Cρ := (abs_nonneg _).trans (hCρ 0)
  have hcoord : Measurable (rowZeroMeanCoord m j) := (rowZeroMeanCoord m j).continuous.measurable
  let r : ℝ → ℝ := fun z ↦ (ENNReal.ofReal (ρ z)).toReal
  have hr_meas : Measurable r := hρm.ennreal_ofReal.ennreal_toReal
  have hr_bd : ∀ z, |r z| ≤ Cρ := fun z ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_ofReal']
    exact max_le ((le_abs_self (ρ z)).trans (hCρ z)) ((abs_nonneg (ρ z)).trans (hCρ z))
  have hint_map : Integrable (fun z : ℝ ↦ M * smoothSignDeriv ε z)
      (μ.map (rowZeroMeanCoord m j)) := by
    rw [hdens, integrable_withDensity_iff hρm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_mul_smoothSignDeriv hε (M := Cρ * M)
      (hr_meas.aestronglyMeasurable.const_mul M) fun z ↦ ?_).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · rw [abs_mul, abs_of_nonneg hM0, mul_comm Cρ M]
      exact mul_le_mul_of_nonneg_left (hr_bd z) hM0
    · dsimp [r]; ring
  have hdom : Integrable (fun w ↦ M * smoothSignDeriv ε (rowZeroMeanCoord m j w)) μ :=
    (integrable_map_measure hint_map.aestronglyMeasurable hcoord.aemeasurable).mp hint_map
  have hintφ : Integrable (fun w ↦ φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w)) μ := by
    refine hdom.mono' (hφm.mul ((contDiff_smoothSignDeriv ε).continuous.comp
      (rowZeroMeanCoord m j).continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (smoothSignDeriv_pos hε _)]
    exact mul_le_mul_of_nonneg_right (hM w) (smoothSignDeriv_pos hε _).le
  have habs : |∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ| ≤
      ∫ w, M * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ := by
    refine abs_integral_le_integral_abs.trans (integral_mono hintφ.norm hdom fun w ↦ ?_)
    dsimp; rw [abs_mul, abs_of_pos (smoothSignDeriv_pos hε _)]
    exact mul_le_mul_of_nonneg_right (hM w) (smoothSignDeriv_pos hε _).le
  have hpush : ∫ w, M * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ =
      ∫ z : ℝ, (M * r z) * smoothSignDeriv ε z := by
    rw [← integral_map hcoord.aemeasurable hint_map.aestronglyMeasurable, hdens,
      integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, r]; ring
  calc
    |∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ|
      ≤ ∫ z : ℝ, (M * r z) * smoothSignDeriv ε z := habs.trans_eq hpush
    _ ≤ |∫ z : ℝ, (M * r z) * smoothSignDeriv ε z| := le_abs_self _
    _ ≤ 2 * (Cρ * M) := by
        refine abs_integral_mul_smoothSignDeriv_le hε (hr_meas.aestronglyMeasurable.const_mul M)
          fun z ↦ ?_
        rw [abs_mul, abs_of_nonneg hM0, mul_comm Cρ M]
        exact mul_le_mul_of_nonneg_left (hr_bd z) hM0
    _ = 2 * Cρ * M := by ring

end Papers.arxiv_2509_00133
