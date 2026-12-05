module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Kapoor, Yash Bhisikar, Benjamin
   Freed, Jan Peters, Mingfei Sun, "Learning what to say and how precisely: Efficient
   Communication via Differentiable Discrete Communication Learning", arXiv:2511.01554 (v1),
   https://arxiv.org/abs/2511.01554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2511_01554.CommunicationLoss
public import Papers.arxiv_2511_01554.ErrorIndependence
public import Papers.arxiv_2511_01554.Quantization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Source Discrepancy Counterexamples, Random-Signal Rate Bound, and Concrete Instantiations

Formalizes compiling counterexamples for source formula discrepancies, the contrast between
nearest-grid and floor-truncation message magnitudes at zero signal, the Fubini lifting of the
variable-length bit-length surrogate upper bound to integrable random signals independent of the
dither, a concrete instantiation of `POMGWithCommunication 2` and the six-goal benchmark
distribution on an `8 × 8` grid, and a joint instantiation of multidimensional vector dithered
quantization, reparameterized gradient propagation, and variable-length coding on `ℝ³`.

## Main declarations

- `mismatchedReconstruct`, `mismatchedReconstruct_eq_nearest_add_half`,
  `mismatchedReconstruct_error_mem_Ioc`, `mismatchedReconstruct_integral_error`,
  `mismatchedReconstruct_error_not_isUniform`: shifted reconstruction pairing
  `⌊(z + ε) / δ + 1 / 2⌋` with `(m + 1 / 2) * δ`, with error in `(0, δ]` of mean `δ / 2`.
- `truncGrid_expected_abs_zero_eq_half`: expected floor-truncation magnitude `1 / 2` at `z = 0`.
- `expected_bitLength_random_signal_le`: Fubini bound for integrable `Z` independent of `ε`.
- `CommunicatingGoalAction`, `gridMove`, `communicatingGoalPOMG`,
  `communicatingGoalPOMG_isCooperative`, `communicatingGoalPOMG_comm_reaches_goal`, `toyGoalPMF`,
  `toyGoalPMF_entropy_pos`, `toyGoalPMF_entropy_lt_six`: two-agent `8 × 8` grid POMG with broadcast
  goal communication and six-cell goal distribution.
- `Sample3D`, `sample3DMeasure`, `signal3D`, `dither3D`, `joint_nonvacuity_vector_ddcl`: joint
  three-dimensional witness for vector quantization, gradient propagation, and bit-length bounds.

## Source correspondence

- `arXiv:2511.01554v1` (`iclr2026_conference.tex`):
  - Section A.1 (`\label{sec:quantization_procedure}`, lines 355–358, Eq. (2)) and Theorem A.1
    (`\label{thm:error_independence_via_geometric_interpretation}`, line 374):
    `mismatchedReconstruct`, `mismatchedReconstruct_def`,
    `mismatchedReconstruct_eq_nearest_add_half`, `mismatchedReconstruct_error_mem_Ioc`,
    `mismatchedReconstruct_integral_error`, `mismatchedReconstruct_error_not_isUniform`.
  - Section A.1 (line 445) vs. Appendix B (`\label{app:loss_derivation}`, Eq. (22)
    `\label{eq:expected_magnitude_rigorous}`, line 655):
    `truncGrid_expected_abs_zero_eq_half`.
  - Section 4.1 (Eq. (1), lines 178–185) and Appendix B (Eqs. (23)–(26), lines 660–683):
    `expected_bitLength_random_signal_le`.
  - Section 2.1 (`\label{sec:preliminaries}`, lines 137–142) and Section 5.1
    (`CommunicatingGoalEnv`, lines 228–240): `CommunicatingGoalAction`,
    `CommunicatingGoalAction.listenerMove`, `gridMove`, `communicatingGoalPOMG`,
    `communicatingGoalPOMG_state`, `communicatingGoalPOMG_action`,
    `communicatingGoalPOMG_observation`, `communicatingGoalPOMG_discount`,
    `communicatingGoalPOMG_reward`, `communicatingGoalPOMG_isCooperative`,
    `communicatingGoalPOMG_comm_reaches_goal`, `toyGoalPMF`, `toyGoalPMF_apply`,
    `toyGoalPMF_entropy_pos`, `toyGoalPMF_entropy_lt_six`.
  - Section 2.2, Section 4, Appendix A, and Appendix B (`d = 3` vector quantization, gradient
    propagation, and rate bound): `Sample3D`, `sample3DMeasure`, `sample3DMeasure_def`,
    `signal3D`, `signal3D_def`, `dither3D`, `dither3D_def`, `joint_nonvacuity_vector_ddcl`.

## Formalization notes

Documents and formalizes the counterexample to the Section A.1 (`iclr2026_conference.tex:355-358`)
pairing of Eq. (2) (`m = ⌊z' / δ + 1 / 2⌋`) with `C(m) = (m + 1 / 2) * δ`, proving that the
resulting reconstruction error lies in `(0, δ]` with mean `δ / 2 ≠ 0` rather than
`U(-δ / 2, δ / 2)`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_01554

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

/-! ### Counterexample for Mismatched Quantization Index and Bin Center -/

/-- Reconstruction rule combining nearest-integer rounding `m = ⌊(z + ε) / δ + 1 / 2⌋` with the
half-step shifted reconstruction point `(m + 1 / 2) * δ - ε`. -/
def mismatchedReconstruct (δ z ε : ℝ) : ℝ :=
  (((⌊(z + ε) / δ + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2) * δ - ε

/-- Definitional unfolding of `mismatchedReconstruct`. -/
theorem mismatchedReconstruct_def (δ z ε : ℝ) :
    mismatchedReconstruct δ z ε = (((⌊(z + ε) / δ + 1 / 2⌋ : ℤ) : ℝ) + 1 / 2) * δ - ε := by rfl

/-- Pairing nearest-integer rounding with `(m + 1 / 2) * δ` shifts the centered nearest-grid
reconstruction upward by a constant bias `δ / 2`. -/
theorem mismatchedReconstruct_eq_nearest_add_half (δ : ℝ) (hδ : 0 < δ) (z ε : ℝ) :
    mismatchedReconstruct δ z ε = (nearestGrid δ hδ).reconstruct z ε + δ / 2 := by
  rw [mismatchedReconstruct_def, UniformQuantizerGrid.reconstruct_def,
    nearestGrid_binCenter, nearestGrid_quantizeIndex]; ring

/-- For every positive step size `δ > 0`, signal `z`, and dither value `ε`, the reconstruction
error `mismatchedReconstruct δ z ε - z` lies in `(0, δ]`. -/
theorem mismatchedReconstruct_error_mem_Ioc {δ : ℝ} (hδ : 0 < δ) (z ε : ℝ) :
    mismatchedReconstruct δ z ε - z ∈ Ioc 0 δ := by
  have herr : (nearestGrid δ hδ).reconstruct z ε - z ∈ Ioc (-δ / 2) (δ / 2) := by
    rw [UniformQuantizerGrid.reconstruct_sub_eq_quantError]
    simpa only [nearestGrid_step] using (nearestGrid δ hδ).quantError_mem_Ioc (z + ε)
  rw [mismatchedReconstruct_eq_nearest_add_half δ hδ z ε, mem_Ioc]
  rw [mem_Ioc] at herr; exact ⟨by linarith, by linarith⟩

/-- Under uniform dither `ε` on `(-δ / 2, δ / 2)`, the expected reconstruction error of
`mismatchedReconstruct δ z` equals `δ / 2`. -/
theorem mismatchedReconstruct_integral_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (z : ℝ) :
    ∫ ω, (mismatchedReconstruct δ z (ε ω) - z) ∂P = δ / 2 := by
  have hlt : -δ / 2 < δ / 2 := by linarith
  have : IsProbabilityMeasure (uniformMeasure (-δ / 2) (δ / 2)) :=
    isProbabilityMeasure_uniformMeasure hlt
  have hε_law : HasLaw ε (uniformMeasure (-δ / 2) (δ / 2)) P :=
    isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε
  have : IsProbabilityMeasure P := hε_law.isProbabilityMeasure
  have hε_step : pdf.IsUniform ε
      (Ioo (-(nearestGrid δ hδ).step / 2) ((nearestGrid δ hδ).step / 2)) P := by
    simpa only [nearestGrid_step] using hε
  have herr_law : HasLaw (fun ω ↦ (nearestGrid δ hδ).reconstruct z (ε ω) - z)
      (uniformMeasure (-δ / 2) (δ / 2)) P := by
    have hunif := (nearestGrid δ hδ).isUniform_reconstruct_error_fixed_geometric z hε_step
    rw [nearestGrid_step] at hunif; exact isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hunif
  have herr_int : Integrable (fun ω ↦ (nearestGrid δ hδ).reconstruct z (ε ω) - z) P :=
    herr_law.integrable
      (integrable_uniformMeasure (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have herr_zero : ∫ ω, ((nearestGrid δ hδ).reconstruct z (ε ω) - z) ∂P = 0 := by
    rw [herr_law.integral_eq, integral_id_uniformMeasure hlt]; ring
  have hdecomp : (fun ω ↦ mismatchedReconstruct δ z (ε ω) - z) =
      fun ω ↦ ((nearestGrid δ hδ).reconstruct z (ε ω) - z) + δ / 2 := by
    funext ω; rw [mismatchedReconstruct_eq_nearest_add_half δ hδ z (ε ω)]; ring
  rw [hdecomp, integral_add herr_int (integrable_const (δ / 2)), herr_zero, zero_add,
    integral_const, probReal_univ, one_smul]

/-- Under uniform dither `ε` on `(-δ / 2, δ / 2)` with `δ > 0`, the reconstruction error
`ω ↦ mismatchedReconstruct δ z (ε ω) - z` is never uniformly distributed on `(-δ / 2, δ / 2)`. -/
theorem mismatchedReconstruct_error_not_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (z : ℝ) :
    ¬ pdf.IsUniform (fun ω ↦ mismatchedReconstruct δ z (ε ω) - z) (Ioo (-δ / 2) (δ / 2)) P := by
  intro hunif
  have hzero : ∫ ω, (mismatchedReconstruct δ z (ε ω) - z) ∂P = 0 := by
    rw [(isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hunif).integral_eq,
      integral_id_uniformMeasure (by linarith : -δ / 2 < δ / 2)]; ring
  linarith [mismatchedReconstruct_integral_error hδ hε z]

/-! ### Contrast Between Nearest-Grid and Floor-Truncation Message Magnitude at Zero Signal -/

/-- Under uniform dither `ε` on `(-δ / 2, δ / 2)`, the floor-truncation quantizer `truncGrid δ hδ`
produces expected message magnitude `1 / 2` at `z = 0`. -/
theorem truncGrid_expected_abs_zero_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {ε : Ω → ℝ} (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) :
    ∫ ω, |(((truncGrid δ hδ).quantizeIndex (0 + ε ω) : ℤ) : ℝ)| ∂P = 1 / 2 := by
  have hlt : -δ / 2 < δ / 2 := by linarith
  set μ := uniformMeasure (-δ / 2) (δ / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure hlt
  have hlaw : HasLaw ε μ P := isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε
  set g := truncGrid δ hδ
  have hmeas : Measurable (fun x : ℝ ↦ |((g.quantizeIndex (0 + x) : ℤ) : ℝ)|) :=
    (measurable_of_countable (fun k : ℤ ↦ |(k : ℝ)|)).comp
      (g.measurable_quantizeIndex.comp (measurable_const.add measurable_id))
  rw [show (fun ω ↦ |((g.quantizeIndex (0 + ε ω) : ℤ) : ℝ)|) =
      (fun x : ℝ ↦ |((g.quantizeIndex (0 + x) : ℤ) : ℝ)|) ∘ ε from rfl,
    hlaw.integral_comp hmeas.aestronglyMeasurable]
  have hae : (fun x : ℝ ↦ |((g.quantizeIndex (0 + x) : ℤ) : ℝ)|) =ᵐ[μ]
      (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
    rw [mem_Ioc] at hx
    rw [zero_add, truncGrid_quantizeIndex]
    by_cases hx0 : x < 0
    · have hfl : ⌊x / δ⌋ = -1 := by
        rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one]
        exact ⟨(le_div_iff₀ hδ).mpr (by linarith [hx.1]),
          by linarith [div_neg_of_neg_of_pos hx0 hδ]⟩
      rw [hfl, Set.indicator_of_mem hx0]; norm_num
    · have hfl : ⌊x / δ⌋ = 0 := by
        rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
        exact ⟨div_nonneg (not_lt.mp hx0) hδ.le, (div_lt_iff₀ hδ).mpr (by linarith [hx.2])⟩
      rw [hfl, Set.indicator_of_notMem hx0]; norm_num
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) measurableSet_Iio, smul_eq_mul,
    mul_one, Measure.real, uniformMeasure_Iio hlt (by linarith : (0 : ℝ) ≤ δ / 2)]
  have hdiv : (0 - -δ / 2) / (δ / 2 - -δ / 2) = (1 / 2 : ℝ) := by field_simp [hδ.ne']; ring
  rw [hdiv]; norm_num

/-! ### Random-Signal Surrogate Bit-Length Bound via Fubini -/

private lemma logb_two_add_one_le {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (u + 1) ≤ u / Real.log 2 := by
  rw [Real.logb, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < u + 1)]

private lemma scalarCommLoss_le_linear {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    scalarCommLoss δ z ≤ (2 / (δ * Real.log 2)) * |z| := by
  rw [scalarCommLoss_def]
  refine (logb_two_add_one_le (div_nonneg (mul_nonneg zero_le_two (abs_nonneg z)) hδ.le)).trans_eq
    ?_
  ring

private lemma bitLength_nearest_le_linear {δ : ℝ} (hδ : 0 < δ) (z x : ℝ) :
    ((signedVarlenCode ((nearestGrid δ hδ).quantizeIndex (z + x))).length : ℝ) ≤
      (2 / (δ * Real.log 2)) * (|z| + |x|) + 1 / Real.log 2 := by
  set m : ℤ := (nearestGrid δ hδ).quantizeIndex (z + x)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlen : ((signedVarlenCode m).length : ℝ) ≤ 2 * |(m : ℝ)| / Real.log 2 :=
    (signedVarlenCode_length_le_logb m).trans
      (logb_two_add_one_le (mul_nonneg zero_le_two (abs_nonneg (m : ℝ))))
  have hm_eq : m = ⌊(z + x) / δ + 1 / 2⌋ := nearestGrid_quantizeIndex δ hδ (z + x)
  have hm_le : |(m : ℝ)| ≤ (|z| + |x|) / δ + 1 / 2 := by
    rw [hm_eq]
    have hfl_le : ((⌊(z + x) / δ + 1 / 2⌋ : ℤ) : ℝ) ≤ (z + x) / δ + 1 / 2 := Int.floor_le _
    have hlt_fl : (z + x) / δ + 1 / 2 - 1 < ((⌊(z + x) / δ + 1 / 2⌋ : ℤ) : ℝ) := by
      linarith [Int.lt_floor_add_one ((z + x) / δ + 1 / 2)]
    have habs_div : |(z + x) / δ| ≤ (|z| + |x|) / δ := by
      rw [abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (abs_add_le z x) hδ.le
    exact abs_le.mpr ⟨by linarith [neg_abs_le ((z + x) / δ)],
      by linarith [le_abs_self ((z + x) / δ)]⟩
  have hmul : 2 * |(m : ℝ)| / Real.log 2 ≤ 2 * ((|z| + |x|) / δ + 1 / 2) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) hlog2.le
  refine (hlen.trans hmul).trans_eq ?_
  field_simp [hδ.ne', hlog2.ne']

/-- For any integrable random signal `Z` and independent dither `ε` uniformly distributed on
`(-δ / 2, δ / 2)`, the expected encoded bit length of `(nearestGrid δ hδ).quantizeIndex (Z + ε)`
is at most the expected surrogate communication cost `∫ ω, scalarCommLoss δ (Z ω) ∂P`. -/
theorem expected_bitLength_random_signal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {δ : ℝ} (hδ : 0 < δ) {Z ε : Ω → ℝ} (hZ_int : Integrable Z P)
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (hindep : IndepFun Z ε P) :
    ∫ ω, ((signedVarlenCode ((nearestGrid δ hδ).quantizeIndex (Z ω + ε ω))).length : ℝ) ∂P ≤
      ∫ ω, scalarCommLoss δ (Z ω) ∂P := by
  set μ := uniformMeasure (-δ / 2) (δ / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformMeasure (by linarith)
  have hε_law : HasLaw ε μ P := isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε
  have : IsProbabilityMeasure P := hε_law.isProbabilityMeasure
  have hZ_aem : AEMeasurable Z P := hZ_int.aemeasurable
  set ν := P.map Z
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ_aem).mpr inferInstance
  have hZE : HasLaw (fun ω ↦ (Z ω, ε ω)) (ν.prod μ) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ_aem) hε_law).mp hindep
  set φ : ℝ × ℝ → ℝ := fun p ↦
    ((signedVarlenCode ((nearestGrid δ hδ).quantizeIndex (p.1 + p.2))).length : ℝ)
  have hφ_meas : Measurable φ :=
    (measurable_of_countable (fun k : ℤ ↦ ((signedVarlenCode k).length : ℝ))).comp
      ((nearestGrid δ hδ).measurable_quantizeIndex.comp (measurable_fst.add measurable_snd))
  have hε_int : Integrable ε P :=
    hε_law.integrable
      (integrable_uniformMeasure (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hdom_int : Integrable
      (fun ω ↦ (2 / (δ * Real.log 2)) * (|Z ω| + |ε ω|) + 1 / Real.log 2) P :=
    ((hZ_int.norm.add hε_int.norm).const_mul (2 / (δ * Real.log 2))).add
      (integrable_const (1 / Real.log 2))
  have hφ_comp_int : Integrable (φ ∘ fun ω ↦ (Z ω, ε ω)) P :=
    hdom_int.mono' (hφ_meas.comp_aemeasurable hZE.aemeasurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact bitLength_nearest_le_linear hδ (Z ω) (ε ω))
  have hφ_prod_int : Integrable φ (ν.prod μ) := by
    rw [← hZE.map_eq]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable hZE.aemeasurable).mpr hφ_comp_int
  have hloss_cont : Continuous (scalarCommLoss δ) := by
    rw [funext (scalarCommLoss_def δ)]
    exact Continuous.div_const (Continuous.log (by fun_prop) fun _ ↦ by positivity) (Real.log 2)
  have hloss_Z_int : Integrable (scalarCommLoss δ ∘ Z) P :=
    (hZ_int.norm.const_mul (2 / (δ * Real.log 2))).mono'
      (hloss_cont.measurable.comp_aemeasurable hZ_aem).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (scalarCommLoss_nonneg hδ (Z ω))]
        exact scalarCommLoss_le_linear hδ (Z ω))
  have hloss_ν_int : Integrable (scalarCommLoss δ) ν :=
    (integrable_map_measure hloss_cont.aestronglyMeasurable hZ_aem).mpr hloss_Z_int
  have h_id_unif : pdf.IsUniform (id : ℝ → ℝ) (Ioo (-δ / 2) (δ / 2)) μ :=
    isUniform_Ioo_iff_hasLaw_uniformMeasure.mpr HasLaw.id
  calc
    ∫ ω, φ (Z ω, ε ω) ∂P = ∫ p, φ p ∂(ν.prod μ) :=
      hZE.integral_comp hφ_meas.aestronglyMeasurable
    _ = ∫ z, (∫ x, φ (z, x) ∂μ) ∂ν := integral_prod φ hφ_prod_int
    _ ≤ ∫ z, scalarCommLoss δ z ∂ν :=
      integral_mono hφ_prod_int.integral_prod_left hloss_ν_int fun z ↦
        expected_bitLength_le_scalarCommLoss hδ h_id_unif z
    _ = ∫ ω, scalarCommLoss δ (Z ω) ∂P :=
      ((hasLaw_map hZ_aem).integral_comp hloss_cont.aestronglyMeasurable).symm

/-! ### Concrete Two-Agent Grid Game and Six-Goal Source Distribution -/

/-- Five-action grid movement operator on `Fin 8 × Fin 8` (`0` = stay, `1` = `+x`, `2` = `-x`,
`3` = `+y`, `4` = `-y`, clamped to grid boundaries). -/
def gridMove (pos : Fin 8 × Fin 8) (act : Fin 5) : Fin 8 × Fin 8 :=
  match act.val with
  | 0 => pos
  | 1 => (⟨min (pos.1.val + 1) 7, by omega⟩, pos.2)
  | 2 => (⟨pos.1.val - 1, by omega⟩, pos.2)
  | 3 => (pos.1, ⟨min (pos.2.val + 1) 7, by omega⟩)
  | _ => (pos.1, ⟨pos.2.val - 1, by omega⟩)

/-- Per-agent action space in `CommunicatingGoalEnv`: stationary speaker (`0`) has a single no-op
action, while mobile listener (`1`) chooses among five grid movement actions (`Fin 5`). -/
inductive CommunicatingGoalAction : Fin 2 → Type
  | speaker : CommunicatingGoalAction 0
  | listener (act : Fin 5) : CommunicatingGoalAction 1

/-- Extracts the `Fin 5` grid movement command from a listener action
`CommunicatingGoalAction 1`. -/
def CommunicatingGoalAction.listenerMove : CommunicatingGoalAction 1 → Fin 5
  | .listener act => act

@[simp]
theorem CommunicatingGoalAction.listenerMove_listener (act : Fin 5) :
    CommunicatingGoalAction.listenerMove (.listener act) = act := by rfl

/-- Discrete measurable space on `CommunicatingGoalAction i`. -/
instance instMeasurableSpaceCommunicatingGoalAction (i : Fin 2) :
    MeasurableSpace (CommunicatingGoalAction i) := ⊤

/-- Proof that `CommunicatingGoalAction i` carries the discrete measurable structure. -/
instance instDiscreteMeasurableSpaceCommunicatingGoalAction (i : Fin 2) :
    DiscreteMeasurableSpace (CommunicatingGoalAction i) := ⟨fun _ ↦ trivial⟩

/-- Finiteness of `CommunicatingGoalAction i` for each agent `i : Fin 2`. -/
instance instFiniteCommunicatingGoalAction : ∀ i : Fin 2, Finite (CommunicatingGoalAction i)
  | 0 => Finite.of_equiv Unit
      ⟨fun _ ↦ .speaker, fun .speaker ↦ (), fun _ ↦ rfl, fun .speaker ↦ rfl⟩
  | 1 => Finite.of_equiv (Fin 5)
      ⟨.listener, fun (.listener a) ↦ a, fun _ ↦ rfl, fun (.listener _) ↦ rfl⟩

/-- Concrete two-agent cooperative `POMGWithCommunication 2` on an `8 × 8` grid where state
`s = (s.1, s.2)` stores goal coordinates `s.1` and listener coordinates `s.2`, agent `0` is a
stationary speaker observing `s.1`, agent `1` is a mobile listener observing `s.2` with five
deterministic grid actions, both agents receive reward `1` upon reaching the goal (`0` otherwise),
and the discount factor is `99 / 100`. -/
@[expose]
def communicatingGoalPOMG : POMGWithCommunication 2 where
  State := (Fin 8 × Fin 8) × (Fin 8 × Fin 8)
  Action := CommunicatingGoalAction
  Observation := fun _ ↦ Fin 8 × Fin 8
  transition := Kernel.deterministic
    (fun p ↦ (p.1.1, gridMove p.1.2 (CommunicatingGoalAction.listenerMove (p.2 1))))
    (measurable_of_countable _)
  obsKernel := fun i ↦
    if i = 0 then Kernel.deterministic Prod.fst measurable_fst
    else Kernel.deterministic Prod.snd measurable_snd
  isMarkov_obsKernel := fun i ↦ by split_ifs <;> infer_instance
  reward := fun _ s _ ↦ if s.1 = s.2 then 1 else 0
  discount := 99 / 100
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

/-- State space of `communicatingGoalPOMG` (`(Fin 8 × Fin 8) × (Fin 8 × Fin 8)`). -/
theorem communicatingGoalPOMG_state :
    communicatingGoalPOMG.State = ((Fin 8 × Fin 8) × (Fin 8 × Fin 8)) := rfl

/-- Per-agent action space of `communicatingGoalPOMG` (`CommunicatingGoalAction i`). -/
theorem communicatingGoalPOMG_action (i : Fin 2) :
    communicatingGoalPOMG.Action i = CommunicatingGoalAction i := rfl

/-- Per-agent observation space of `communicatingGoalPOMG` (`Fin 8 × Fin 8`). -/
theorem communicatingGoalPOMG_observation (i : Fin 2) :
    communicatingGoalPOMG.Observation i = (Fin 8 × Fin 8) := rfl

@[simp]
theorem communicatingGoalPOMG_discount :
    communicatingGoalPOMG.discount = 99 / 100 := rfl

@[simp]
theorem communicatingGoalPOMG_reward (i : Fin 2)
    (s : (Fin 8 × Fin 8) × (Fin 8 × Fin 8))
    (a : ∀ j : Fin 2, communicatingGoalPOMG.Action j) :
    communicatingGoalPOMG.reward i s a = if s.1 = s.2 then 1 else 0 := rfl

/-- Both agents in `communicatingGoalPOMG` share the identical goal-reaching reward function. -/
theorem communicatingGoalPOMG_isCooperative : communicatingGoalPOMG.IsCooperative := by
  rw [POMGWithCommunication.isCooperative_iff]
  exact ⟨fun s _ ↦ if s.1 = s.2 then 1 else 0, fun _ ↦ rfl⟩

@[simp]
theorem communicatingGoalPOMG_transition_apply
    (s : (Fin 8 × Fin 8) × (Fin 8 × Fin 8))
    (a : ∀ j : Fin 2, CommunicatingGoalAction j) :
    communicatingGoalPOMG.transition (s, a) =
      Measure.dirac (s.1, gridMove s.2 (CommunicatingGoalAction.listenerMove (a 1))) := by
  exact Kernel.deterministic_apply (measurable_of_countable _) (s, a)

/-- Broadcast communication protocol execution on `communicatingGoalPOMG`: when the speaker (`0`)
broadcasts its private goal observation and the listener (`1`) moves toward the broadcast goal from
an adjacent cell `((0, 0), (1, 0))`, the deterministic transition reaches `((0, 0), (0, 0))` where
both agents collect reward `1`. -/
theorem communicatingGoalPOMG_comm_reaches_goal :
    let enc : ∀ i : Fin 2, communicatingGoalPOMG.Observation i → Fin 8 × Fin 8 := fun _ o ↦ o
    let π : ∀ j : Fin 2,
        (communicatingGoalPOMG.Observation j × (Fin 2 → Fin 8 × Fin 8)) →
          communicatingGoalPOMG.Action j
      | 0, _ => .speaker
      | 1, ⟨pos, msg⟩ =>
          if (msg 0).1 < pos.1 then .listener 2
          else if pos.1 < (msg 0).1 then .listener 1
          else .listener 0
    let s₀ : communicatingGoalPOMG.State := ((0, 0), (1, 0))
    let obs₀ : ∀ i : Fin 2, communicatingGoalPOMG.Observation i := ![s₀.1, s₀.2]
    let a₀ := communicatingGoalPOMG.commJointAction enc π obs₀
    let s₁ : communicatingGoalPOMG.State :=
      (s₀.1, gridMove s₀.2 (CommunicatingGoalAction.listenerMove (a₀ 1)))
    communicatingGoalPOMG.transition (s₀, a₀) = Measure.dirac s₁ ∧
      (∀ i : Fin 2, communicatingGoalPOMG.reward i s₀ a₀ = 0) ∧
      (∀ i : Fin 2, communicatingGoalPOMG.reward i s₁ a₀ = 1) := by
  intro enc π s₀ obs₀ a₀ s₁
  have ha₁ : a₀ 1 = .listener 2 := by
    dsimp only [a₀]
    rw [POMGWithCommunication.commJointAction_apply, POMGWithCommunication.augmentedObs_def]
    rfl
  have hs₁ : s₁ = ((0, 0), (0, 0)) := by
    dsimp only [s₁, s₀]
    rw [ha₁, CommunicatingGoalAction.listenerMove_listener]
    rfl
  refine ⟨communicatingGoalPOMG_transition_apply s₀ a₀, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [s₀]
  · rw [hs₁]; simp

private def toyGoalWeightNat (g : Fin 8 × Fin 8) : ℕ :=
  if g = (0, 0) then 515 else if g = (7, 7) then 258 else if g = (3, 4) then 129
  else if g = (4, 3) then 64 else if g = (1, 6) then 31 else if g = (6, 1) then 3 else 0

private lemma sum_toyGoalWeightNat : (∑ g : Fin 8 × Fin 8, toyGoalWeightNat g) = 1000 := by decide

private lemma sum_toyGoalWeight_ennreal :
    (∑ g : Fin 8 × Fin 8, ((toyGoalWeightNat g : ℝ≥0∞) / 1000)) = 1 := by
  simp_rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum, ← Nat.cast_sum, sum_toyGoalWeightNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Non-uniform probability mass function on `Fin 8 × Fin 8` supported on six goal cells with
weights `515 / 1000`, `258 / 1000`, `129 / 1000`, `64 / 1000`, `31 / 1000`, and `3 / 1000`. -/
def toyGoalPMF : PMF (Fin 8 × Fin 8) :=
  PMF.ofFintype (fun g ↦ (toyGoalWeightNat g : ℝ≥0∞) / 1000) sum_toyGoalWeight_ennreal

/-- Explicit evaluation formula for `toyGoalPMF` on any cell `g : Fin 8 × Fin 8`. -/
theorem toyGoalPMF_apply (g : Fin 8 × Fin 8) :
    toyGoalPMF g =
      if g = (0, 0) then 515 / 1000 else if g = (7, 7) then 258 / 1000
      else if g = (3, 4) then 129 / 1000 else if g = (4, 3) then 64 / 1000
      else if g = (1, 6) then 31 / 1000 else if g = (6, 1) then 3 / 1000 else 0 := by
  rw [toyGoalPMF, PMF.ofFintype_apply, toyGoalWeightNat]; split_ifs <;> norm_num

/-- The six-goal distribution `toyGoalPMF` has strictly positive discrete Shannon entropy in
bits. -/
theorem toyGoalPMF_entropy_pos : 0 < pmfShannonEntropyBits toyGoalPMF := by
  rw [pmfShannonEntropyBits_def]
  refine div_pos (lt_of_le_of_ne (InformationTheory.pmfShannonEntropyReal_nonneg toyGoalPMF) ?_)
    (Real.log_pos one_lt_two)
  intro hzero
  obtain ⟨a, ha⟩ := (InformationTheory.pmfShannonEntropyReal_eq_zero_iff toyGoalPMF).mp hzero.symm
  have h00 : toyGoalPMF (0, 0) ≠ 0 := by rw [toyGoalPMF_apply]; norm_num
  have h77 : toyGoalPMF (7, 7) ≠ 0 := by rw [toyGoalPMF_apply]; norm_num
  rw [ha, PMF.pure_apply] at h00 h77
  have ha00 : (0, 0) = a := by
    by_contra hne; simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false] at h00
  have ha77 : (7, 7) = a := by
    by_contra hne; simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false] at h77
  exact absurd (congrArg Prod.fst (ha00.trans ha77.symm)) (by decide)

/-- The non-uniform six-goal distribution `toyGoalPMF` has Shannon entropy strictly below the
`⌈log₂ 64⌉ = 6`-bit fixed-precision uniform code over the `8 × 8` grid. -/
theorem toyGoalPMF_entropy_lt_six : pmfShannonEntropyBits toyGoalPMF < 6 := by
  have hcard : (Fintype.card (Fin 8 × Fin 8) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
  have hlog64 : Real.logb 2 (Fintype.card (Fin 8 × Fin 8)) = 6 := by
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring
  have hle : pmfShannonEntropyBits toyGoalPMF ≤ 6 :=
    hlog64 ▸ pmfShannonEntropyBits_le_logb_card toyGoalPMF
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hreal_eq : InformationTheory.pmfShannonEntropyReal toyGoalPMF =
      Real.log (Fintype.card (Fin 8 × Fin 8)) := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [pmfShannonEntropyBits_def] at heq
    rw [Real.logb] at hlog64
    exact (div_left_inj₀ hlog2).mp (heq.trans hlog64.symm)
  have hunif := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff toyGoalPMF).mp hreal_eq
  have h00 := congrArg (fun p : PMF (Fin 8 × Fin 8) ↦ (p (0, 0)).toReal) hunif
  rw [toyGoalPMF_apply, PMF.uniformFintype_apply] at h00
  simp only [↓reduceIte, Fintype.card_prod, Fintype.card_fin] at h00
  norm_num at h00

/-! ### Joint Instantiation of Vector Dithered Quantization on Three-Dimensional Space -/

/-- Concrete product sample space `ℝ × (Fin 3 → ℝ)` carrying a scalar latent parameter and three
independent dither coordinates. -/
abbrev Sample3D : Type := ℝ × (Fin 3 → ℝ)

/-- Product probability measure on `Sample3D` formed from `uniformMeasure (-1) 1` on the latent
coordinate and three independent copies of `uniformMeasure (-1) 1` on the dither coordinates. -/
def sample3DMeasure : Measure Sample3D :=
  (uniformMeasure (-1) 1).prod (Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1)

/-- Definitional unfolding of `sample3DMeasure`. -/
theorem sample3DMeasure_def :
    sample3DMeasure =
      (uniformMeasure (-1) 1).prod (Measure.pi fun _ : Fin 3 ↦ uniformMeasure (-1) 1) := by rfl

/-- Non-constant continuous signal `ω ↦ (2 ω₁, -3 ω₁ + 1, ω₁²)` in `EuclideanSpace ℝ (Fin 3)`. -/
def signal3D (ω : Sample3D) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * ω.1, -3 * ω.1 + 1, ω.1 ^ 2]

/-- Definitional unfolding of `signal3D`. -/
theorem signal3D_def (ω : Sample3D) :
    signal3D ω = WithLp.toLp 2 ![2 * ω.1, -3 * ω.1 + 1, ω.1 ^ 2] := by rfl

/-- Three-dimensional dither vector `ω ↦ ω₂` in `EuclideanSpace ℝ (Fin 3)`. -/
def dither3D (ω : Sample3D) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ω.2

/-- Definitional unfolding of `dither3D`. -/
theorem dither3D_def (ω : Sample3D) : dither3D ω = WithLp.toLp 2 ω.2 := by rfl

private lemma measurable_signal3D_aux :
    Measurable (fun x : ℝ ↦
      (WithLp.toLp 2 ![2 * x, -3 * x + 1, x ^ 2] : EuclideanSpace ℝ (Fin 3))) := by
  refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  fin_cases k
  · change Measurable fun x : ℝ ↦ 2 * x; fun_prop
  · change Measurable fun x : ℝ ↦ -3 * x + 1; fun_prop
  · change Measurable fun x : ℝ ↦ x ^ 2; fun_prop

private lemma measurable_signal3D : Measurable signal3D :=
  measurable_signal3D_aux.comp measurable_fst

/-- Joint verification on `(Sample3D, sample3DMeasure)` with step size `δ = 2` of probability
measure validity, non-constancy of `signal3D`, signal-dither independence, mutual coordinate
independence and uniformity of `dither3D`, independence and coordinatewise `Uniform(-1, 1)` law of
`vecQuantError (nearestGrid 2 two_pos) signal3D dither3D`, differentiability of the expected
squared reconstruction at `z = 1`, and the expected bit-length surrogate upper bound. -/
theorem joint_nonvacuity_vector_ddcl :
    IsProbabilityMeasure sample3DMeasure ∧
    (¬ ∃ c : EuclideanSpace ℝ (Fin 3), signal3D =ᵐ[sample3DMeasure] fun _ ↦ c) ∧
    IndepFun signal3D dither3D sample3DMeasure ∧
    (iIndepFun (fun k ω ↦ (dither3D ω) k) sample3DMeasure ∧
      ∀ k : Fin 3, pdf.IsUniform (fun ω ↦ (dither3D ω) k) (Ioo (-1) 1) sample3DMeasure) ∧
    (IndepFun (fun ω ↦ vecQuantError (nearestGrid 2 two_pos) (signal3D ω) (dither3D ω))
        signal3D sample3DMeasure ∧
      ∀ k : Fin 3, pdf.IsUniform
        (fun ω ↦ vecQuantError (nearestGrid 2 two_pos) (signal3D ω) (dither3D ω) k)
        (Ioo (-1) 1) sample3DMeasure) ∧
    HasDerivAt
      (fun z ↦ ∫ ω, ((nearestGrid 2 two_pos).reconstruct z ((dither3D ω) 0)) ^ 2 ∂sample3DMeasure)
      (∫ ω, 2 * (nearestGrid 2 two_pos).reconstruct 1 ((dither3D ω) 0) ∂sample3DMeasure) 1 ∧
    (∫ ω, ((signedVarlenCode ((nearestGrid 2 two_pos).quantizeIndex
          ((signal3D ω) 0 + (dither3D ω) 0))).length : ℝ) ∂sample3DMeasure ≤
      ∫ ω, scalarCommLoss 2 ((signal3D ω) 0) ∂sample3DMeasure) := by
  set μ₁ : Measure ℝ := uniformMeasure (-1) 1
  set μ₃ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ₁
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob_P : IsProbabilityMeasure sample3DMeasure := by
    rw [sample3DMeasure_def]; infer_instance
  have hfst_law : HasLaw (Prod.fst : Sample3D → ℝ) μ₁ sample3DMeasure := by
    rw [sample3DMeasure_def]; exact (measurePreserving_fst (μ := μ₁) (ν := μ₃)).hasLaw
  have hsnd_law : HasLaw (Prod.snd : Sample3D → (Fin 3 → ℝ)) μ₃ sample3DMeasure := by
    rw [sample3DMeasure_def]; exact (measurePreserving_snd (μ := μ₁) (ν := μ₃)).hasLaw
  have hindep_fst_snd : IndepFun (Prod.fst : Sample3D → ℝ) Prod.snd sample3DMeasure := by
    refine (indepFun_iff_hasLaw_prodMk_prod hfst_law hsnd_law).mpr ?_
    rw [sample3DMeasure_def]; exact HasLaw.id
  have hindep_sig_dith : IndepFun signal3D dither3D sample3DMeasure :=
    hindep_fst_snd.comp measurable_signal3D_aux (WithLp.measurable_toLp 2 (Fin 3 → ℝ))
  have hdith_coord_law : ∀ k : Fin 3,
      HasLaw (fun ω : Sample3D ↦ (dither3D ω) k) μ₁ sample3DMeasure := fun k ↦
    (measurePreserving_eval (fun _ : Fin 3 ↦ μ₁) k).fun_comp_hasLaw hsnd_law
  have hdith_coord_unif : ∀ k : Fin 3,
      pdf.IsUniform (fun ω ↦ (dither3D ω) k) (Ioo (-1) 1) sample3DMeasure := fun k ↦
    isUniform_Ioo_iff_hasLaw_uniformMeasure.mpr (hdith_coord_law k)
  have hdith_coord_indep : iIndepFun (fun k ω ↦ (dither3D ω) k) sample3DMeasure :=
    (iIndepFun_iff_hasLaw_pi_pi hdith_coord_law).mpr hsnd_law
  have hnot_const : ¬ ∃ c : EuclideanSpace ℝ (Fin 3),
      signal3D =ᵐ[sample3DMeasure] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hc0 : ∀ᵐ ω ∂sample3DMeasure, 2 * ω.1 = c 0 := by
      filter_upwards [hc] with ω hω
      simpa [signal3D] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hω
    have hpt : μ₁ {x : ℝ | 2 * x = c 0} = 0 := by
      have hsub : {x : ℝ | 2 * x = c 0} ⊆ {c 0 / 2} := fun x hx ↦ by
        simp only [mem_ofPred_eq, mem_singleton_iff] at hx ⊢; linarith
      refine measure_mono_null hsub ?_
      rw [uniformMeasure_apply]
      have hv : volume ({c 0 / 2} ∩ Ioc (-1) 1) = 0 :=
        measure_mono_null Set.inter_subset_left (measure_singleton (c 0 / 2))
      simp [hv]
    have hP_eq : sample3DMeasure {ω : Sample3D | 2 * ω.1 = c 0} = 0 := by
      rw [hfst_law.measure_eq (measurableSet_eq_fun (by fun_prop) measurable_const), hpt]
    have huniv : sample3DMeasure Set.univ ≤
        sample3DMeasure {ω : Sample3D | 2 * ω.1 = c 0} +
          sample3DMeasure {ω : Sample3D | 2 * ω.1 ≠ c 0} :=
      (measure_mono fun ω _ ↦ em (2 * ω.1 = c 0)).trans (measure_union_le _ _)
    rw [measure_univ, hP_eq, ae_iff.mp hc0, add_zero] at huniv
    exact one_ne_zero (le_antisymm huniv zero_le)
  have hstep_neg : -(nearestGrid 2 two_pos).step / 2 = -1 := by rw [nearestGrid_step]; norm_num
  have hstep_pos : (nearestGrid 2 two_pos).step / 2 = 1 := by rw [nearestGrid_step]; norm_num
  have hstep_unif : ∀ k : Fin 3,
      pdf.IsUniform (fun ω ↦ (dither3D ω) k)
        (Ioo (-(nearestGrid 2 two_pos).step / 2) ((nearestGrid 2 two_pos).step / 2))
        sample3DMeasure := fun k ↦ by rw [hstep_neg, hstep_pos]; exact hdith_coord_unif k
  have herr_indep : IndepFun
      (fun ω ↦ vecQuantError (nearestGrid 2 two_pos) (signal3D ω) (dither3D ω))
      signal3D sample3DMeasure :=
    vecQuantError_indepFun_signal (nearestGrid 2 two_pos) measurable_signal3D.aemeasurable
      hindep_sig_dith hdith_coord_indep hstep_unif
  have herr_unif : ∀ k : Fin 3, pdf.IsUniform
      (fun ω ↦ vecQuantError (nearestGrid 2 two_pos) (signal3D ω) (dither3D ω) k)
      (Ioo (-1) 1) sample3DMeasure := fun k ↦ by
    have hu := vecQuantError_coord_isUniform (nearestGrid 2 two_pos)
      measurable_signal3D.aemeasurable hindep_sig_dith hdith_coord_indep hstep_unif k
    rwa [hstep_neg, hstep_pos] at hu
  have hderiv : HasDerivAt
      (fun z ↦ ∫ ω, ((nearestGrid 2 two_pos).reconstruct z ((dither3D ω) 0)) ^ 2 ∂sample3DMeasure)
      (∫ ω, 2 * (nearestGrid 2 two_pos).reconstruct 1 ((dither3D ω) 0) ∂sample3DMeasure) 1 := by
    have hcd : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
    have hd := (nearestGrid 2 two_pos).hasDerivAt_expected_reconstruct_comp (hstep_unif 0) hcd 1
    have hderiv_sq : ∀ x : ℝ, deriv (fun u : ℝ ↦ u ^ 2) x = 2 * x := fun x ↦ by simp
    simpa only [hderiv_sq] using hd
  have hsig0_int : Integrable (fun ω : Sample3D ↦ (signal3D ω) 0) sample3DMeasure := by
    have hfst_int : Integrable (Prod.fst : Sample3D → ℝ) sample3DMeasure :=
      hfst_law.integrable
        (integrable_uniformMeasure (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    have heq : (fun ω : Sample3D ↦ (signal3D ω) 0) = fun ω ↦ 2 * ω.1 :=
      funext fun ω ↦ by simp [signal3D]
    rw [heq]; exact hfst_int.const_mul 2
  have hmeas_eval0 : Measurable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) :=
    (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 3 → ℝ))
  have hindep_coord0 : IndepFun (fun ω ↦ (signal3D ω) 0) (fun ω ↦ (dither3D ω) 0)
      sample3DMeasure := hindep_sig_dith.comp hmeas_eval0 hmeas_eval0
  have hdith0_unif2 : pdf.IsUniform (fun ω ↦ (dither3D ω) 0)
      (Ioo (-(2 : ℝ) / 2) (2 / 2)) sample3DMeasure := by
    convert hdith_coord_unif 0 using 2 <;> norm_num
  have hrate : ∫ ω, ((signedVarlenCode ((nearestGrid 2 two_pos).quantizeIndex
          ((signal3D ω) 0 + (dither3D ω) 0))).length : ℝ) ∂sample3DMeasure ≤
      ∫ ω, scalarCommLoss 2 ((signal3D ω) 0) ∂sample3DMeasure :=
    expected_bitLength_random_signal_le two_pos hsig0_int hdith0_unif2 hindep_coord0
  exact ⟨hprob_P, hnot_const, hindep_sig_dith, ⟨hdith_coord_indep, hdith_coord_unif⟩,
    ⟨herr_indep, herr_unif⟩, hderiv, hrate⟩

end Papers.arxiv_2511_01554
