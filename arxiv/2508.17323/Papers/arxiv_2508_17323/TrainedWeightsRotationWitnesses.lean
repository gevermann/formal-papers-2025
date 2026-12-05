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

public import Papers.arxiv_2508_17323.TrainedWeightsEvolution

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rotation-Induced Frequency Principle Violations and Pythagorean Witnesses (Section 4.4)

Formalizes Remark 6 from Section 4.4 of `arXiv:2508.17323v1` (*Is the Frequency Principle always
valid?* by Qijia Zhai):
1. **General rotation-induced violation criteria**: combined norm dominance
   (`violatesFP_add_of_norm_add_le`), exact low-mode cancellation
   (`violatesFP_add_of_exact_cancellation`), rotation dominance
   (`violatesFP_add_of_rotation_dominance`), and the normalized ratio condition
   (`violatesFP_add_of_ratio_le`).
2. **Concrete non-degenerate Pythagorean $(1, 2)$ witnesses**: for the unit direction
   $w_0 = (3/5, 0, 4/5)$ and smooth strictly positive residual $D(\omega) = 1 + \frac{1}{2} \langle
   v_{\mathrm{tan}}, \omega \rangle \in [1/2, 3/2]$, the direct component $C_\ell^0$ obeys
   `AdheresFPMagnitude` at $(1, 2)$ (`trainedDirectCoeffExact_pythagorean`), while directional
   rotation mixing $G_\ell^0$ (`trainedRotationCoeffExact_pythagorean`) causes either exact mode-$1$
   cancellation at $a_0 = 2$ (`trainedCoeffExact_pythagorean_cancellation_witness`) or strict
   nonzero amplification $\|C_1^0 + G_1^0\| < \|C_2^0 + G_2^0\|$ at $a_0 = 3$
   (`trainedCoeffExact_pythagorean_violation_witness`), with the corresponding representative-point
   witness at $a_0 = 2$ (`trainedCoeff_pythagorean_violation_witness`).

All proofs rely only on standard Lean axioms.

## Main declarations

* **Violation criteria**: `violatesFP_add_of_norm_add_le`, `violatesFP_add_of_exact_cancellation`,
  `violatesFP_add_of_rotation_dominance`, `violatesFP_add_of_ratio_le`.
* **Pythagorean $(1, 2)$ rotation witnesses**: `trainedDirectCoeffExact_pythagorean`,
  `trainedRotationCoeffExact_pythagorean`, `trainedCoeffExact_pythagorean_cancellation_witness`,
  `trainedCoeffExact_pythagorean_violation_witness`, `trainedCoeff_pythagorean_violation_witness`.

## Source correspondence

* Section 4.4 (`sphereharmoic0331.tex`, lines 1794–1803): Remark 6 on rotation-driven Frequency
  Principle violations under trained weights.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open Asymptotics Filter MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. General Rotation-Induced Violation Criteria (Remark 6) -/

/-- General Frequency Principle violation criterion for combined updates $C + G$: if $\ell_1 <
\ell_2$ and $\|C_{\ell_1}^j + G_{\ell_1}^j\| \le \|C_{\ell_2}^j + G_{\ell_2}^j\|$, then
`ViolatesFP` holds. -/
theorem violatesFP_add_of_norm_add_le (C G : ℕ → ℤ → ℂ) (j : ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂)
    (hle : ‖C ℓ₁ j + G ℓ₁ j‖ ≤ ‖C ℓ₂ j + G ℓ₂ j‖) :
    ViolatesFP (fun ℓ m ↦ C ℓ m + G ℓ m) j ℓ₁ ℓ₂ := by
  rw [violatesFP_iff]
  exact ⟨hℓ, hle⟩

/-- Exact cancellation criterion (Remark 6): if $C_{\ell_1}^j + G_{\ell_1}^j = 0$ for $\ell_1 <
\ell_2$, then `ViolatesFP` holds (and strictly so whenever $C_{\ell_2}^j + G_{\ell_2}^j \neq 0$). -/
theorem violatesFP_add_of_exact_cancellation (C G : ℕ → ℤ → ℂ) (j : ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂)
    (hcancel : C ℓ₁ j + G ℓ₁ j = 0) :
    ViolatesFP (fun ℓ m ↦ C ℓ m + G ℓ m) j ℓ₁ ℓ₂ := by
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  rw [hcancel, norm_zero]
  exact norm_nonneg _

/-- Rotation-dominance criterion (Remark 6): if $\|G_{\ell_2}^j\|$ overwhelms the direct
contribution at $\ell_2$ together with the total update at $\ell_1$ ($\|C_{\ell_1}^j\| +
\|G_{\ell_1}^j\| + \|C_{\ell_2}^j\| \le \|G_{\ell_2}^j\|$), then `ViolatesFP` holds on
$(\ell_1, \ell_2)$. -/
theorem violatesFP_add_of_rotation_dominance (C G : ℕ → ℤ → ℂ) (j : ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂)
    (hdom : ‖C ℓ₁ j‖ + ‖G ℓ₁ j‖ + ‖C ℓ₂ j‖ ≤ ‖G ℓ₂ j‖) :
    ViolatesFP (fun ℓ m ↦ C ℓ m + G ℓ m) j ℓ₁ ℓ₂ := by
  rw [violatesFP_iff]
  refine ⟨hℓ, ?_⟩
  have h1 : ‖C ℓ₁ j + G ℓ₁ j‖ ≤ ‖C ℓ₁ j‖ + ‖G ℓ₁ j‖ := norm_add_le _ _
  have h2 : ‖G ℓ₂ j‖ - ‖C ℓ₂ j‖ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ := by
    have htri : ‖G ℓ₂ j‖ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ + ‖C ℓ₂ j‖ := by
      calc ‖G ℓ₂ j‖ = ‖(C ℓ₂ j + G ℓ₂ j) - C ℓ₂ j‖ := by ring_nf
        _ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ + ‖C ℓ₂ j‖ := norm_sub_le _ _
    linarith
  linarith

/-- Normalized ratio criterion for rotation-induced Frequency Principle failure (Remark 6):
if $C_{\ell_1}^j \neq 0$ and the relative combined update at $\ell_1$ satisfies
$\|C_{\ell_1}^j + G_{\ell_1}^j\| / \|C_{\ell_1}^j\| \le
(\|G_{\ell_2}^j\| - \|C_{\ell_2}^j\|) / \|C_{\ell_1}^j\|$, then `ViolatesFP` holds on
$(\ell_1, \ell_2)$. -/
theorem violatesFP_add_of_ratio_le (C G : ℕ → ℤ → ℂ) (j : ℤ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂)
    (hC1 : C ℓ₁ j ≠ 0)
    (hratio : ‖C ℓ₁ j + G ℓ₁ j‖ / ‖C ℓ₁ j‖ ≤ (‖G ℓ₂ j‖ - ‖C ℓ₂ j‖) / ‖C ℓ₁ j‖) :
    ViolatesFP (fun ℓ m ↦ C ℓ m + G ℓ m) j ℓ₁ ℓ₂ := by
  have hC_pos : 0 < ‖C ℓ₁ j‖ := norm_pos_iff.mpr hC1
  have hle : ‖C ℓ₁ j + G ℓ₁ j‖ ≤ ‖G ℓ₂ j‖ - ‖C ℓ₂ j‖ :=
    (div_le_div_iff_of_pos_right hC_pos).mp hratio
  have h2 : ‖G ℓ₂ j‖ - ‖C ℓ₂ j‖ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ := by
    have htri : ‖G ℓ₂ j‖ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ + ‖C ℓ₂ j‖ := by
      calc ‖G ℓ₂ j‖ = ‖(C ℓ₂ j + G ℓ₂ j) - C ℓ₂ j‖ := by ring_nf
        _ ≤ ‖C ℓ₂ j + G ℓ₂ j‖ + ‖C ℓ₂ j‖ := norm_sub_le _ _
    linarith
  rw [violatesFP_iff]
  exact ⟨hℓ, hle.trans h2⟩

/-! ### 2. Concrete Pythagorean $(1, 2)$ Rotation-Induced Violation Witnesses -/

private def pythDir : E3 := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
private def pythTan : E3 := WithLp.toLp 2 ![4 / 5, 0, -3 / 5]
private def pythResidual : S2 → ℝ := fun ω ↦ 1 + (1 / 2 : ℝ) * inner ℝ pythTan (ω : E3)

private lemma norm_pythDir : ‖pythDir‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [pythDir]; norm_num

private lemma pythDir_ne_zero : pythDir ≠ 0 := by
  intro h0; have hn := norm_pythDir; rw [h0, norm_zero] at hn; norm_num at hn

private lemma norm_pythTan : ‖pythTan‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [pythTan]; norm_num

private def pythDirSphere : S2 := ⟨pythDir, mem_sphere_zero_iff_norm.mpr norm_pythDir⟩
private def pythTanSphere : S2 := ⟨pythTan, mem_sphere_zero_iff_norm.mpr norm_pythTan⟩

private lemma inner_pythTan_pythDir : inner ℝ pythTan pythDir = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [pythTan, pythDir]; norm_num

private lemma continuous_pythResidual : Continuous pythResidual :=
  continuous_const.add (continuous_const.mul (continuous_const.inner continuous_subtype_val))

private lemma pythResidual_bounds (ω : S2) : 1 / 2 ≤ pythResidual ω ∧ pythResidual ω ≤ 3 / 2 := by
  have hle : |inner ℝ pythTan (ω : E3)| ≤ 1 :=
    (abs_real_inner_le_norm pythTan (ω : E3)).trans
      (by rw [norm_pythTan, mem_sphere_zero_iff_norm.mp ω.2, mul_one])
  rcases abs_le.mp hle with ⟨h1, h2⟩
  dsimp only [pythResidual]
  constructor <;> linarith

private lemma integral_relu_pythDir_mul_inner_pythTan :
    (∫ ω : S2, Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3)
      ∂(volume : Measure E3).toSphere) = 0 := by
  let Z1 := MvPolynomial.zonalHarmonic 1 pythTanSphere
  have hZ1 : ∀ ω : S2, (Z1 : C(S2, ℝ)) ω = 3 * inner ℝ pythTan (ω : E3) := fun ω ↦ by
    rw [MvPolynomial.zonalHarmonic_fin_three_apply, Polynomial.legendre_one, Polynomial.eval_X]
    change (2 * ((1 : ℕ) : ℝ) + 1) * inner ℝ pythTan (ω : E3) = 3 * inner ℝ pythTan (ω : E3)
    ring
  have hfun : (fun ω : S2 ↦ Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3)) =
      fun ω : S2 ↦
        (1 / 3 : ℝ) * (Real.relu (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z1.1 ω) := by
    ext ω
    change Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3) =
      (1 / 3 : ℝ) * (Real.relu (inner ℝ pythDir (ω : E3)) * (Z1 : C(S2, ℝ)) ω)
    rw [hZ1 ω]; ring
  rw [hfun, integral_const_mul,
    MvPolynomial.integral_toSphere_funkHecke_fin_three pythDirSphere
      (Real.continuous_relu.intervalIntegrable (-1) 1) Z1]
  have hzero : (Z1 : C(S2, ℝ)) pythDirSphere = 0 := by
    rw [hZ1 pythDirSphere]
    change 3 * inner ℝ pythTan pythDir = 0
    rw [inner_pythTan_pythDir, mul_zero]
  change (1 / 3 : ℝ) * (MvPolynomial.funkHeckeEigenvalue 1 Real.relu *
    (Z1 : C(S2, ℝ)) pythDirSphere) = 0
  rw [hzero, mul_zero, mul_zero]

private lemma integral_pythResidual_mul_relu_pythDir :
    (∫ ω : S2, pythResidual ω * Real.relu (inner ℝ pythDir (ω : E3))
      ∂(volume : Measure E3).toSphere) = π := by
  let μS := (volume : Measure E3).toSphere
  have h1_cont : Continuous (fun ω : S2 ↦ Real.relu (inner ℝ pythDir (ω : E3))) :=
    Real.continuous_relu.comp (continuous_const.inner continuous_subtype_val)
  have h1_int : Integrable (fun ω : S2 ↦ Real.relu (inner ℝ pythDir (ω : E3))) μS :=
    h1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2_cont : Continuous (fun ω : S2 ↦
      (1 / 2 : ℝ) * (Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3))) :=
    continuous_const.mul (h1_cont.mul (continuous_const.inner continuous_subtype_val))
  have h2_int : Integrable (fun ω : S2 ↦
      (1 / 2 : ℝ) * (Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3))) μS :=
    h2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : (fun ω : S2 ↦ pythResidual ω * Real.relu (inner ℝ pythDir (ω : E3))) =
      fun ω : S2 ↦ Real.relu (inner ℝ pythDir (ω : E3)) +
        (1 / 2 : ℝ) * (Real.relu (inner ℝ pythDir (ω : E3)) * inner ℝ pythTan (ω : E3)) := by
    ext ω; dsimp only [pythResidual]; ring
  rw [hsplit, integral_add h1_int h2_int, integral_const_mul,
    integral_relu_inner_sphere norm_pythDir, integral_relu_pythDir_mul_inner_pythTan,
    mul_zero, add_zero]

private lemma inner_pythTan_activeHemisphereMoment_pythResidual :
    inner ℝ pythTan (activeHemisphereMoment pythDir pythResidual) = π / 3 := by
  let μS := (volume : Measure E3).toSphere
  let fStep : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  have hf_meas : Measurable fStep :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const
  have hf_int : IntervalIntegrable fStep volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hf_meas.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [fStep]; split_ifs <;> norm_num
  have hcont_ind : Continuous (fun ω : S2 ↦ inner ℝ pythDir (ω : E3)) :=
    continuous_const.inner continuous_subtype_val
  let S : Set S2 := {ω : S2 | 0 < inner ℝ pythDir (ω : E3)}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont_ind).measurableSet
  have hsmul_int : Integrable (fun ω : S2 ↦
      (if 0 < inner ℝ pythDir (ω : E3) then pythResidual ω else 0) • (ω : E3)) μS :=
    ((continuous_pythResidual.smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hS |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h0 : 0 < inner ℝ pythDir (ω : E3) <;> simp [S, h0])
  have hinner_comm : inner ℝ pythTan (activeHemisphereMoment pythDir pythResidual) =
      ∫ ω : S2, inner ℝ pythTan ((if 0 < inner ℝ pythDir (ω : E3) then pythResidual ω else 0) •
        (ω : E3)) ∂μS := by
    change innerSL ℝ pythTan (activeHemisphereMoment pythDir pythResidual) = _
    rw [activeHemisphereMoment_def, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ pythTan)
      hsmul_int]
    rfl
  let Z1 := MvPolynomial.zonalHarmonic 1 pythTanSphere
  let Z2 := MvPolynomial.zonalHarmonic 2 pythTanSphere
  have hZ1 : ∀ ω : S2, (Z1 : C(S2, ℝ)) ω = 3 * inner ℝ pythTan (ω : E3) := fun ω ↦ by
    rw [MvPolynomial.zonalHarmonic_fin_three_apply, Polynomial.legendre_one, Polynomial.eval_X]
    change (2 * ((1 : ℕ) : ℝ) + 1) * inner ℝ pythTan (ω : E3) = 3 * inner ℝ pythTan (ω : E3)
    ring
  have hZ2 : ∀ ω : S2, (Z2 : C(S2, ℝ)) ω = 5 * ((3 * inner ℝ pythTan (ω : E3) ^ 2 - 1) / 2) :=
    fun ω ↦ MvPolynomial.zonalHarmonic_fin_three_two_apply pythTanSphere ω
  have hint1 : Integrable (fun ω : S2 ↦
      (1 / 3 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z1.1 ω)) μS :=
    (MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic pythDirSphere hf_int Z1).const_mul _
  have hint_step : Integrable (fun ω : S2 ↦
      (1 / 6 : ℝ) * fStep (inner ℝ (pythDirSphere : E3) (ω : E3))) μS :=
    (MvPolynomial.integrable_toSphere_comp_inner_fin_three pythDirSphere hf_int).const_mul _
  have hint2 : Integrable (fun ω : S2 ↦
      (1 / 15 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z2.1 ω)) μS :=
    (MvPolynomial.integrable_toSphere_comp_inner_mul_harmonic pythDirSphere hf_int Z2).const_mul _
  have hint_sum2 : Integrable (fun ω : S2 ↦
      (1 / 6 : ℝ) * fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) +
        (1 / 15 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z2.1 ω)) μS :=
    hint_step.add hint2
  have hdecomp : (fun ω : S2 ↦
      inner ℝ pythTan ((if 0 < inner ℝ pythDir (ω : E3) then pythResidual ω else 0) •
        (ω : E3))) =
      fun ω : S2 ↦
        (1 / 3 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z1.1 ω) +
          ((1 / 6 : ℝ) * fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) +
            (1 / 15 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z2.1 ω)) := by
    ext ω
    change inner ℝ pythTan ((if 0 < inner ℝ pythDir (ω : E3) then pythResidual ω else 0) •
        (ω : E3)) =
      (1 / 3 : ℝ) * (fStep (inner ℝ pythDir (ω : E3)) * (Z1 : C(S2, ℝ)) ω) +
        ((1 / 6 : ℝ) * fStep (inner ℝ pythDir (ω : E3)) +
          (1 / 15 : ℝ) * (fStep (inner ℝ pythDir (ω : E3)) * (Z2 : C(S2, ℝ)) ω))
    rw [real_inner_smul_right, hZ1 ω, hZ2 ω]
    by_cases h0 : 0 < inner ℝ pythDir (ω : E3)
    · simp only [fStep, h0, ↓reduceIte, pythResidual]; ring
    · simp [fStep, h0]
  have hI1 : (∫ ω : S2, fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z1.1 ω ∂μS) = 0 := by
    rw [MvPolynomial.integral_toSphere_funkHecke_fin_three pythDirSphere hf_int Z1]
    have hZ1_0 : (Z1 : C(S2, ℝ)) pythDirSphere = 0 := by
      rw [hZ1 pythDirSphere]
      change 3 * inner ℝ pythTan pythDir = 0
      rw [inner_pythTan_pythDir, mul_zero]
    change MvPolynomial.funkHeckeEigenvalue 1 fStep * (Z1 : C(S2, ℝ)) pythDirSphere = 0
    rw [hZ1_0, mul_zero]
  have hI_step : (∫ ω : S2, fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) ∂μS) = 2 * π := by
    rw [MvPolynomial.integral_toSphere_comp_inner_fin_three pythDirSphere hf_int]
    have hf_01 : IntervalIntegrable fStep volume (-1) 0 :=
      hf_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hf_12 : IntervalIntegrable fStep volume 0 1 :=
      hf_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_01 hf_12]
    have hneg : ∫ t in (-1 : ℝ)..0, fStep t = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      have hcongr : ∫ t in Set.Ioc (-1 : ℝ) 0, fStep t = ∫ _ in Set.Ioc (-1 : ℝ) 0, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [fStep, not_lt.mpr ht.2]
      rw [hcongr, integral_zero]
    have hpos : ∫ t in (0 : ℝ)..1, fStep t = 1 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1, fStep t = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [fStep, ht.1]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [hneg, hpos, zero_add, mul_one]
  have hI2 : (∫ ω : S2, fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z2.1 ω ∂μS) = 0 := by
    rw [MvPolynomial.integral_toSphere_funkHecke_fin_three pythDirSphere hf_int Z2]
    have hfk : MvPolynomial.funkHeckeEigenvalue 2 fStep = 0 := by
      rw [MvPolynomial.funkHeckeEigenvalue_def]
      let g2 : ℝ → ℝ := fun t ↦ (Polynomial.legendre 2).eval t * fStep t
      have hg2_meas : Measurable g2 :=
        (Polynomial.legendre 2).continuous.measurable.mul hf_meas
      have hg2_int : IntervalIntegrable g2 volume (-1) 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        refine IntegrableOn.of_bound measure_Ioc_lt_top hg2_meas.aestronglyMeasurable 2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
        change |(Polynomial.legendre 2).eval t * fStep t| ≤ 2
        have hP2 : |(Polynomial.legendre 2).eval t| ≤ 2 := by
          rw [Polynomial.legendre_two]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
        have hf_bd : |fStep t| ≤ 1 := by dsimp only [fStep]; split_ifs <;> norm_num
        have hmul := mul_le_mul hP2 hf_bd (abs_nonneg _) (by positivity)
        rw [mul_one] at hmul
        rw [abs_mul]
        exact hmul
      have hg2_01 : IntervalIntegrable g2 volume (-1) 0 :=
        hg2_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
      have hg2_12 : IntervalIntegrable g2 volume 0 1 :=
        hg2_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
      have hsplit :
          ∫ t in (-1 : ℝ)..1, g2 t = (∫ t in (-1 : ℝ)..0, g2 t) + ∫ t in (0 : ℝ)..1, g2 t :=
        (intervalIntegral.integral_add_adjacent_intervals hg2_01 hg2_12).symm
      have hneg : ∫ t in (-1 : ℝ)..0, g2 t = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        have hcongr : ∫ t in Set.Ioc (-1 : ℝ) 0, g2 t = ∫ _ in Set.Ioc (-1 : ℝ) 0, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            simp [g2, fStep, not_lt.mpr ht.2]
        rw [hcongr, integral_zero]
      have hpos : ∫ t in (0 : ℝ)..1, g2 t = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1, g2 t =
            ∫ t in Set.Ioc (0 : ℝ) 1, (3 * t ^ 2 - 1) / 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            simp only [g2, fStep, ht.1, ↓reduceIte, mul_one, Polynomial.legendre_two,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X]
            ring
        rw [hcongr, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ (t ^ 3 - t) / 2)
          (fun t _ ↦ ((((hasDerivAt_id t).pow 3).sub (hasDerivAt_id t)).div_const
            (2 : ℝ)).congr_deriv (by simp))
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        norm_num
      change 2 * π * (∫ t in (-1 : ℝ)..1, g2 t) = 0
      rw [hsplit, hneg, hpos, add_zero, mul_zero]
    change MvPolynomial.funkHeckeEigenvalue 2 fStep * (Z2 : C(S2, ℝ)) pythDirSphere = 0
    rw [hfk, zero_mul]
  have hI_sum2 : (∫ ω : S2,
      (1 / 6 : ℝ) * fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) +
        (1 / 15 : ℝ) * (fStep (inner ℝ (pythDirSphere : E3) (ω : E3)) * Z2.1 ω) ∂μS) =
      π / 3 := by
    rw [integral_add hint_step hint2, integral_const_mul, integral_const_mul, hI_step, hI2]
    ring
  rw [hinner_comm, hdecomp, integral_add hint1 hint_sum2, integral_const_mul, hI1,
    mul_zero, zero_add, hI_sum2]

private lemma wignerZonal_one_zero_pythDir : wignerZonal 1 0 pythDir = ((4 / 5 : ℝ) : ℂ) := by
  rw [wignerZonal_one_zero pythDir_ne_zero, norm_pythDir, div_one]
  rfl

private lemma wignerZonal_two_zero_pythDir : wignerZonal 2 0 pythDir = ((23 / 50 : ℝ) : ℂ) := by
  rw [wignerZonal_two_zero pythDir_ne_zero, norm_pythDir, div_one]
  have hdir2 : pythDir 2 = 4 / 5 := by rfl
  rw [hdir2]
  norm_num

private lemma fderiv_wignerZonal_one_zero_pythDir (v : E3) :
    fderiv ℝ (wignerZonal 1 0) pythDir v = ((-(3 / 5) * inner ℝ pythTan v : ℝ) : ℂ) := by
  rw [fderiv_wignerZonal_one_zero pythDir_ne_zero v, norm_pythDir, div_one, inv_one, one_smul,
    div_one]
  have hdir2 : pythDir 2 = 4 / 5 := by rfl
  have hin : v 2 - pythDir 2 * inner ℝ pythDir v = -(3 / 5) * inner ℝ pythTan v := by
    rw [hdir2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [pythDir, pythTan]; ring
  rw [hin]

private lemma fderiv_wignerZonal_two_zero_pythDir (v : E3) :
    fderiv ℝ (wignerZonal 2 0) pythDir v = ((-(36 / 25) * inner ℝ pythTan v : ℝ) : ℂ) := by
  rw [fderiv_wignerZonal_two_zero pythDir_ne_zero v, norm_pythDir, div_one, inv_one, one_smul,
    div_one]
  have hdir2 : pythDir 2 = 4 / 5 := by rfl
  have hin : 3 * pythDir 2 * (v 2 - pythDir 2 * inner ℝ pythDir v) =
      -(36 / 25) * inner ℝ pythTan v := by
    rw [hdir2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [pythDir, pythTan]; ring
  rw [hin]

private lemma mul_c1_lt_mul_c2 {p q : ℝ} (hq : 0 ≤ q)
    (h : 3 * (p / 3) ^ 2 < 5 * (q / 8) ^ 2) :
    p * reluHarmonicCoeff 1 < q * reluHarmonicCoeff 2 := by
  rw [reluHarmonicCoeff_one, reluHarmonicCoeff_two]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hsq1 : (p * (Real.sqrt (3 * π) / 3)) ^ 2 = 3 * (p / 3) ^ 2 * π := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq2 : (q * (Real.sqrt (5 * π) / 8)) ^ 2 = 5 * (q / 8) ^ 2 * π := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq1, hsq2]
  exact mul_lt_mul_of_pos_right h Real.pi_pos

private lemma mul_c2_lt_mul_c1 {p q : ℝ} (hp : 0 ≤ p)
    (h : 5 * (q / 8) ^ 2 < 3 * (p / 3) ^ 2) :
    q * reluHarmonicCoeff 2 < p * reluHarmonicCoeff 1 := by
  rw [reluHarmonicCoeff_one, reluHarmonicCoeff_two]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have hsq1 : (p * (Real.sqrt (3 * π) / 3)) ^ 2 = 3 * (p / 3) ^ 2 * π := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq2 : (q * (Real.sqrt (5 * π) / 8)) ^ 2 = 5 * (q / 8) ^ 2 * π := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq1, hsq2]
  exact mul_lt_mul_of_pos_right h Real.pi_pos

/-- Exact degree-$1$ and degree-$2$ evaluation of `trainedDirectCoeffExact` on the Pythagorean
unit direction `w₀ = (3/5, 0, 4/5)` and smooth positive residual `D(ω) = 1 + (1/2) ⟪v_tan, ω⟫`,
showing that the direct term $C_\ell^0$ alone strictly satisfies `AdheresFPMagnitude` at $(1, 2)$.
-/
theorem trainedDirectCoeffExact_pythagorean :
    let w : Fin 1 → E3 := ![WithLp.toLp 2 ![3 / 5, 0, 4 / 5]]
    let D : S2 → ℝ := fun ω ↦ 1 + (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![4 / 5, 0, -3 / 5]) (ω : E3)
    trainedDirectCoeffExact w D 1 0 = -(((4 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) ∧
      trainedDirectCoeffExact w D 2 0 = -(((23 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) ∧
      AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m) 0 1 2 := by
  intro w D
  have hC1 : trainedDirectCoeffExact ![pythDir] pythResidual 1 0 =
      -(((4 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [trainedDirectCoeffExact_apply, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, integral_pythResidual_mul_relu_pythDir,
      wignerZonal_one_zero_pythDir]
    push_cast; ring
  have hC2 : trainedDirectCoeffExact ![pythDir] pythResidual 2 0 =
      -(((23 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [trainedDirectCoeffExact_apply, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, integral_pythResidual_mul_relu_pythDir,
      wignerZonal_two_zero_pythDir]
    push_cast; ring
  change trainedDirectCoeffExact ![pythDir] pythResidual 1 0 = _ ∧
    trainedDirectCoeffExact ![pythDir] pythResidual 2 0 = _ ∧
    AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeffExact ![pythDir] pythResidual ℓ m) 0 1 2
  refine ⟨hC1, hC2, ?_⟩
  rw [adheresFPMagnitude_iff]
  refine ⟨by norm_num, ?_⟩
  rw [hC1, hC2, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hc1 : 0 ≤ reluHarmonicCoeff 1 := by rw [reluHarmonicCoeff_one]; positivity
  have hc2 : 0 ≤ reluHarmonicCoeff 2 := by rw [reluHarmonicCoeff_two]; positivity
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hpi : 0 < π := Real.pi_pos
  have hmul := mul_c2_lt_mul_c1 (p := 4 / 5) (q := 23 / 50) (by norm_num) (by norm_num)
  nlinarith

/-- Exact degree-$1$ and degree-$2$ evaluation of `trainedRotationCoeffExact` on the Pythagorean
unit direction `w₀ = (3/5, 0, 4/5)` and residual `D(ω) = 1 + (1/2) ⟪v_tan, ω⟫` for any
scalar outer weight `a₀`. -/
theorem trainedRotationCoeffExact_pythagorean (a₀ : ℝ) :
    let a : Fin 1 → ℝ := ![a₀]
    let w : Fin 1 → E3 := ![WithLp.toLp 2 ![3 / 5, 0, 4 / 5]]
    let D : S2 → ℝ := fun ω ↦ 1 + (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![4 / 5, 0, -3 / 5]) (ω : E3)
    trainedRotationCoeffExact a w D 1 0 =
        ((a₀ ^ 2 * (π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) ∧
      trainedRotationCoeffExact a w D 2 0 =
        ((a₀ ^ 2 * (12 * π / 25) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
  intro a w D
  change trainedRotationCoeffExact ![a₀] ![pythDir] pythResidual 1 0 = _ ∧
    trainedRotationCoeffExact ![a₀] ![pythDir] pythResidual 2 0 = _
  refine ⟨?_, ?_⟩
  · rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, fderiv_const_mul_wignerZonal _ 1 0 pythDir_ne_zero,
      fderiv_wignerZonal_one_zero_pythDir, inner_pythTan_activeHemisphereMoment_pythResidual]
    push_cast; ring
  · rw [trainedRotationCoeffExact_eq_activeHemisphereMoment, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, fderiv_const_mul_wignerZonal _ 2 0 pythDir_ne_zero,
      fderiv_wignerZonal_two_zero_pythDir, inner_pythTan_activeHemisphereMoment_pythResidual]
    push_cast; ring

/-- Exact-cancellation witness for Remark 6 (`a₀ = 2`, `w₀ = (3/5, 0, 4/5)`, continuous target):
the residual `D = sphereError a w h` satisfies `1/2 ≤ D ω ≤ 3/2` everywhere on $\mathbb{S}^2$,
`trainedDirectCoeffExact` obeys `AdheresFPMagnitude` at $(1, 2)$, rotation cancels mode $1$
exactly ($C_{1, \mathrm{exact}}^0 + G_{1, \mathrm{exact}}^0 = 0$), mode $2$ remains strictly
nonzero, and `ViolatesFP` holds on $(1, 2)$. -/
theorem trainedCoeffExact_pythagorean_cancellation_witness :
    let a : Fin 1 → ℝ := ![2]
    let w : Fin 1 → E3 := ![WithLp.toLp 2 ![3 / 5, 0, 4 / 5]]
    let h : S2 → ℝ := fun ω ↦ 2 * Real.relu (inner ℝ (w 0) (ω : E3)) -
      (1 + (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![4 / 5, 0, -3 / 5]) (ω : E3))
    let D : S2 → ℝ := sphereError a w h
    Continuous h ∧
      (∀ ω : S2, 1 / 2 ≤ D ω ∧ D ω ≤ 3 / 2) ∧
      AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m) 0 1 2 ∧
      trainedDirectCoeffExact w D 1 0 + trainedRotationCoeffExact a w D 1 0 = 0 ∧
      trainedDirectCoeffExact w D 2 0 + trainedRotationCoeffExact a w D 2 0 =
        (((73 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) ∧
      trainedDirectCoeffExact w D 2 0 + trainedRotationCoeffExact a w D 2 0 ≠ 0 ∧
      ViolatesFP
        (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
        0 1 2 := by
  intro a w h D
  have hh : Continuous h :=
    (continuous_const.mul (Real.continuous_relu.comp (continuous_const.inner
      continuous_subtype_val))).sub continuous_pythResidual
  have hD_eq : D = pythResidual := by
    ext ω
    simp only [D, sphereError_apply, shallowReluSphere_apply, Fin.sum_univ_one, a,
      Matrix.cons_val_zero, h, pythResidual, pythTan]
    ring
  rw [hD_eq]
  have hC := trainedDirectCoeffExact_pythagorean
  have hG := trainedRotationCoeffExact_pythagorean 2
  have hC1 : trainedDirectCoeffExact w pythResidual 1 0 =
      -(((4 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := hC.1
  have hC2 : trainedDirectCoeffExact w pythResidual 2 0 =
      -(((23 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := hC.2.1
  have hG1 : trainedRotationCoeffExact a w pythResidual 1 0 =
      (((2 : ℝ) ^ 2 * (π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := hG.1
  have hG2 : trainedRotationCoeffExact a w pythResidual 2 0 =
      (((2 : ℝ) ^ 2 * (12 * π / 25) * reluHarmonicCoeff 2 : ℝ) : ℂ) := hG.2
  have hsum1 : trainedDirectCoeffExact w pythResidual 1 0 +
      trainedRotationCoeffExact a w pythResidual 1 0 = 0 := by
    rw [hC1, hG1]; push_cast; ring
  have hsum2 : trainedDirectCoeffExact w pythResidual 2 0 +
      trainedRotationCoeffExact a w pythResidual 2 0 =
      (((73 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [hC2, hG2]; push_cast; ring
  have hne2 : trainedDirectCoeffExact w pythResidual 2 0 +
      trainedRotationCoeffExact a w pythResidual 2 0 ≠ 0 := by
    rw [hsum2, ne_eq, Complex.ofReal_eq_zero]
    have hc2 : 0 < reluHarmonicCoeff 2 := by rw [reluHarmonicCoeff_two]; positivity
    have hpi : 0 < π := Real.pi_pos
    positivity
  exact ⟨hh, pythResidual_bounds, hC.2.2, hsum1, hsum2, hne2,
    violatesFP_add_of_exact_cancellation _ _ 0 (by norm_num) hsum1⟩

/-- Strict nonzero rotation-amplification witness for Remark 6 (`a₀ = 3`, `w₀ = (3/5, 0, 4/5)`,
continuous target): `D = sphereError a w h ∈ [1/2, 3/2]` everywhere on $\mathbb{S}^2$,
`trainedDirectCoeffExact` satisfies `AdheresFPMagnitude` at $(1, 2)$, both $C_\ell^0 + G_\ell^0$
terms are nonzero, $\|C_\ell^0\| < \|G_\ell^0\|$ for $\ell = 1, 2$, $\|G_1^0\| < \|G_2^0\|$, and
strictly $\|C_{1, \mathrm{exact}}^0 + G_{1, \mathrm{exact}}^0\| <
\|C_{2, \mathrm{exact}}^0 + G_{2, \mathrm{exact}}^0\|$, violating the Frequency Principle. -/
theorem trainedCoeffExact_pythagorean_violation_witness :
    let a : Fin 1 → ℝ := ![3]
    let w : Fin 1 → E3 := ![WithLp.toLp 2 ![3 / 5, 0, 4 / 5]]
    let h : S2 → ℝ := fun ω ↦ 3 * Real.relu (inner ℝ (w 0) (ω : E3)) -
      (1 + (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 ![4 / 5, 0, -3 / 5]) (ω : E3))
    let D : S2 → ℝ := sphereError a w h
    Continuous h ∧
      (∀ ω : S2, 1 / 2 ≤ D ω ∧ D ω ≤ 3 / 2) ∧
      AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m) 0 1 2 ∧
      trainedDirectCoeffExact w D 1 0 + trainedRotationCoeffExact a w D 1 0 ≠ 0 ∧
      trainedDirectCoeffExact w D 2 0 + trainedRotationCoeffExact a w D 2 0 ≠ 0 ∧
      ‖trainedDirectCoeffExact w D 1 0‖ < ‖trainedRotationCoeffExact a w D 1 0‖ ∧
      ‖trainedDirectCoeffExact w D 2 0‖ < ‖trainedRotationCoeffExact a w D 2 0‖ ∧
      ‖trainedRotationCoeffExact a w D 1 0‖ < ‖trainedRotationCoeffExact a w D 2 0‖ ∧
      ‖trainedDirectCoeffExact w D 1 0 + trainedRotationCoeffExact a w D 1 0‖ <
        ‖trainedDirectCoeffExact w D 2 0 + trainedRotationCoeffExact a w D 2 0‖ ∧
      ViolatesFP
        (fun ℓ m ↦ trainedDirectCoeffExact w D ℓ m + trainedRotationCoeffExact a w D ℓ m)
        0 1 2 := by
  intro a w h D
  have hh : Continuous h :=
    (continuous_const.mul (Real.continuous_relu.comp (continuous_const.inner
      continuous_subtype_val))).sub continuous_pythResidual
  have hD_eq : D = pythResidual := by
    ext ω
    simp only [D, sphereError_apply, shallowReluSphere_apply, Fin.sum_univ_one, a,
      Matrix.cons_val_zero, h, pythResidual, pythTan]
    ring
  rw [hD_eq]
  have hC := trainedDirectCoeffExact_pythagorean
  have hG := trainedRotationCoeffExact_pythagorean 3
  have hC1 : trainedDirectCoeffExact w pythResidual 1 0 =
      -(((4 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := hC.1
  have hC2 : trainedDirectCoeffExact w pythResidual 2 0 =
      -(((23 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := hC.2.1
  have hG1_raw : trainedRotationCoeffExact a w pythResidual 1 0 =
      (((3 : ℝ) ^ 2 * (π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := hG.1
  have hG2_raw : trainedRotationCoeffExact a w pythResidual 2 0 =
      (((3 : ℝ) ^ 2 * (12 * π / 25) * reluHarmonicCoeff 2 : ℝ) : ℂ) := hG.2
  have hG1 : trainedRotationCoeffExact a w pythResidual 1 0 =
      (((9 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [hG1_raw]; push_cast; ring
  have hG2 : trainedRotationCoeffExact a w pythResidual 2 0 =
      (((108 * π / 25) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [hG2_raw]; push_cast; ring
  have hsum1 : trainedDirectCoeffExact w pythResidual 1 0 +
      trainedRotationCoeffExact a w pythResidual 1 0 =
      ((π * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [hC1, hG1]; push_cast; ring
  have hsum2 : trainedDirectCoeffExact w pythResidual 2 0 +
      trainedRotationCoeffExact a w pythResidual 2 0 =
      (((193 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [hC2, hG2]; push_cast; ring
  have hc1 : 0 < reluHarmonicCoeff 1 := by rw [reluHarmonicCoeff_one]; positivity
  have hc2 : 0 < reluHarmonicCoeff 2 := by rw [reluHarmonicCoeff_two]; positivity
  have hpi : 0 < π := Real.pi_pos
  have hne1 : trainedDirectCoeffExact w pythResidual 1 0 +
      trainedRotationCoeffExact a w pythResidual 1 0 ≠ 0 := by
    rw [hsum1, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hne2 : trainedDirectCoeffExact w pythResidual 2 0 +
      trainedRotationCoeffExact a w pythResidual 2 0 ≠ 0 := by
    rw [hsum2, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hC1_lt_G1 : ‖trainedDirectCoeffExact w pythResidual 1 0‖ <
      ‖trainedRotationCoeffExact a w pythResidual 1 0‖ := by
    rw [hC1, hG1, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hC2_lt_G2 : ‖trainedDirectCoeffExact w pythResidual 2 0‖ <
      ‖trainedRotationCoeffExact a w pythResidual 2 0‖ := by
    rw [hC2, hG2, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hG1_lt_G2 : ‖trainedRotationCoeffExact a w pythResidual 1 0‖ <
      ‖trainedRotationCoeffExact a w pythResidual 2 0‖ := by
    rw [hG1, hG2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hmul := mul_c1_lt_mul_c2 (p := 9 / 5) (q := 108 / 25) (by norm_num) (by norm_num)
    nlinarith
  have hS1_lt_S2 : ‖trainedDirectCoeffExact w pythResidual 1 0 +
      trainedRotationCoeffExact a w pythResidual 1 0‖ <
      ‖trainedDirectCoeffExact w pythResidual 2 0 +
      trainedRotationCoeffExact a w pythResidual 2 0‖ := by
    rw [hsum1, hsum2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hmul := mul_c1_lt_mul_c2 (p := 1) (q := 193 / 50) (by norm_num) (by norm_num)
    nlinarith
  have hviol : ViolatesFP
      (fun ℓ m ↦ trainedDirectCoeffExact w pythResidual ℓ m +
        trainedRotationCoeffExact a w pythResidual ℓ m) 0 1 2 := by
    rw [violatesFP_iff]
    exact ⟨by norm_num, hS1_lt_S2.le⟩
  exact ⟨hh, pythResidual_bounds, hC.2.2, hne1, hne2, hC1_lt_G1, hC2_lt_G2, hG1_lt_G2, hS1_lt_S2,
    hviol⟩

/-- Strict nonzero rotation-amplification witness for Remark 6 on the representative-point
operators (`a₀ = 2`, `w₀ = (3/5, 0, 4/5)`, `D ≡ 1`, `τ* = τ† = π/4`, `φ* = φ† = 0`):
`trainedDirectCoeff` alone satisfies `AdheresFPMagnitude` at $(1, 2)$, both $C_\ell^0 + G_\ell^0$
terms are nonzero, $\|C_\ell^0\| < \|G_\ell^0\|$ for $\ell = 1, 2$, $\|G_1^0\| < \|G_2^0\|$, and
strictly $\|C_1^0 + G_1^0\| < \|C_2^0 + G_2^0\|$, violating `ViolatesFP`. -/
theorem trainedCoeff_pythagorean_violation_witness :
    let a : Fin 1 → ℝ := ![2]
    let w : Fin 1 → E3 := ![WithLp.toLp 2 ![3 / 5, 0, 4 / 5]]
    let D : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let τStar : Fin 1 → ℝ := ![π / 4]
    let φStar : Fin 1 → ℝ := ![0]
    let τDag : Fin 1 → ℝ := ![π / 4]
    let φDag : Fin 1 → ℝ := ![0]
    AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m) 0 1 2 ∧
      trainedDirectCoeff w D τStar φStar 1 0 + trainedRotationCoeff a w D τDag φDag 1 0 ≠ 0 ∧
      trainedDirectCoeff w D τStar φStar 2 0 + trainedRotationCoeff a w D τDag φDag 2 0 ≠ 0 ∧
      ‖trainedDirectCoeff w D τStar φStar 1 0‖ < ‖trainedRotationCoeff a w D τDag φDag 1 0‖ ∧
      ‖trainedDirectCoeff w D τStar φStar 2 0‖ < ‖trainedRotationCoeff a w D τDag φDag 2 0‖ ∧
      ‖trainedRotationCoeff a w D τDag φDag 1 0‖ < ‖trainedRotationCoeff a w D τDag φDag 2 0‖ ∧
      ‖trainedDirectCoeff w D τStar φStar 1 0 + trainedRotationCoeff a w D τDag φDag 1 0‖ <
        ‖trainedDirectCoeff w D τStar φStar 2 0 + trainedRotationCoeff a w D τDag φDag 2 0‖ ∧
      ViolatesFP
        (fun ℓ m ↦ trainedDirectCoeff w D τStar φStar ℓ m +
          trainedRotationCoeff a w D τDag φDag ℓ m)
        0 1 2 := by
  intro a w D τStar φStar τDag φDag
  have hC1 : trainedDirectCoeff ![pythDir] D τStar φStar 1 0 =
      -(((4 * π / 5) * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [trainedDirectCoeff_apply, Fin.sum_univ_one]
    simp only [D, τStar, φStar, Matrix.cons_val_zero, mul_one,
      show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, wignerZonal_one_zero_pythDir]
    push_cast; ring
  have hC2 : trainedDirectCoeff ![pythDir] D τStar φStar 2 0 =
      -(((23 * π / 50) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [trainedDirectCoeff_apply, Fin.sum_univ_one]
    simp only [D, τStar, φStar, Matrix.cons_val_zero, mul_one,
      show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, wignerZonal_two_zero_pythDir]
    push_cast; ring
  have htan_avg : inner ℝ pythTan (hemisphereAvgVec (π / 4) 0) = 4 / 5 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [pythTan, hemisphereAvgVec_zero, hemisphereAvgVec_one, hemisphereAvgVec_two,
      show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two, Real.sin_pi_div_four, Real.cos_zero,
      Real.sin_zero]
    ring_nf; norm_num
  have hG1 : trainedRotationCoeff a ![pythDir] D τDag φDag 1 0 =
      (((48 * π / 25) * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
    simp only [a, D, τDag, φDag, Matrix.cons_val_zero, mul_one,
      fderiv_const_mul_wignerZonal _ 1 0 pythDir_ne_zero, fderiv_wignerZonal_one_zero_pythDir,
      real_inner_smul_right, htan_avg]
    push_cast; ring
  have hG2 : trainedRotationCoeff a ![pythDir] D τDag φDag 2 0 =
      (((576 * π / 125) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [trainedRotationCoeff_apply, Fin.sum_univ_one]
    simp only [a, D, τDag, φDag, Matrix.cons_val_zero, mul_one,
      fderiv_const_mul_wignerZonal _ 2 0 pythDir_ne_zero, fderiv_wignerZonal_two_zero_pythDir,
      real_inner_smul_right, htan_avg]
    push_cast; ring
  change AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeff ![pythDir] D τStar φStar ℓ m) 0 1 2 ∧
    trainedDirectCoeff ![pythDir] D τStar φStar 1 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 1 0 ≠ 0 ∧
    trainedDirectCoeff ![pythDir] D τStar φStar 2 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 2 0 ≠ 0 ∧
    ‖trainedDirectCoeff ![pythDir] D τStar φStar 1 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ ∧
    ‖trainedDirectCoeff ![pythDir] D τStar φStar 2 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ ∧
    ‖trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ ∧
    ‖trainedDirectCoeff ![pythDir] D τStar φStar 1 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ <
      ‖trainedDirectCoeff ![pythDir] D τStar φStar 2 0 +
        trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ ∧
    ViolatesFP (fun ℓ m ↦ trainedDirectCoeff ![pythDir] D τStar φStar ℓ m +
      trainedRotationCoeff a ![pythDir] D τDag φDag ℓ m) 0 1 2
  have hsum1 : trainedDirectCoeff ![pythDir] D τStar φStar 1 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 1 0 =
      (((28 * π / 25) * reluHarmonicCoeff 1 : ℝ) : ℂ) := by
    rw [hC1, hG1]; push_cast; ring
  have hsum2 : trainedDirectCoeff ![pythDir] D τStar φStar 2 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 2 0 =
      (((1037 * π / 250) * reluHarmonicCoeff 2 : ℝ) : ℂ) := by
    rw [hC2, hG2]; push_cast; ring
  have hc1 : 0 < reluHarmonicCoeff 1 := by rw [reluHarmonicCoeff_one]; positivity
  have hc2 : 0 < reluHarmonicCoeff 2 := by rw [reluHarmonicCoeff_two]; positivity
  have hpi : 0 < π := Real.pi_pos
  have hadhC :
      AdheresFPMagnitude (fun ℓ m ↦ trainedDirectCoeff ![pythDir] D τStar φStar ℓ m) 0 1 2 := by
    rw [adheresFPMagnitude_iff]
    refine ⟨by norm_num, ?_⟩
    rw [hC1, hC2, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hmul := mul_c2_lt_mul_c1 (p := 4 / 5) (q := 23 / 50) (by norm_num) (by norm_num)
    nlinarith
  have hne1 : trainedDirectCoeff ![pythDir] D τStar φStar 1 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 1 0 ≠ 0 := by
    rw [hsum1, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hne2 : trainedDirectCoeff ![pythDir] D τStar φStar 2 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 2 0 ≠ 0 := by
    rw [hsum2, ne_eq, Complex.ofReal_eq_zero]; positivity
  have hC1_lt_G1 : ‖trainedDirectCoeff ![pythDir] D τStar φStar 1 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ := by
    rw [hC1, hG1, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hC2_lt_G2 : ‖trainedDirectCoeff ![pythDir] D τStar φStar 2 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ := by
    rw [hC2, hG2, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  have hG1_lt_G2 : ‖trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ <
      ‖trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ := by
    rw [hG1, hG2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hmul := mul_c1_lt_mul_c2 (p := 48 / 25) (q := 576 / 125) (by norm_num) (by norm_num)
    nlinarith
  have hS1_lt_S2 : ‖trainedDirectCoeff ![pythDir] D τStar φStar 1 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 1 0‖ <
      ‖trainedDirectCoeff ![pythDir] D τStar φStar 2 0 +
      trainedRotationCoeff a ![pythDir] D τDag φDag 2 0‖ := by
    rw [hsum1, hsum2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hmul := mul_c1_lt_mul_c2 (p := 28 / 25) (q := 1037 / 250) (by norm_num) (by norm_num)
    nlinarith
  have hviol : ViolatesFP
      (fun ℓ m ↦ trainedDirectCoeff ![pythDir] D τStar φStar ℓ m +
        trainedRotationCoeff a ![pythDir] D τDag φDag ℓ m) 0 1 2 := by
    rw [violatesFP_iff]
    exact ⟨by norm_num, hS1_lt_S2.le⟩
  exact ⟨hadhC, hne1, hne2, hC1_lt_G1, hC2_lt_G2, hG1_lt_G2, hS1_lt_S2, hviol⟩

end Papers.arxiv_2508_17323
