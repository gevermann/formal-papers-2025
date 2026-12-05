module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06453.MixingAssumptions

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Counterexamples for Statement Discrepancies in Locally Stationary FTS (E1–E4)

This module constructs explicit probability spaces, locally stationary arrays, and kernels
demonstrating the sharpness of repaired hypotheses E1–E4 in the formalization of
`arXiv:2504.06453v1` under standard Lean axioms. Heavy-tailed response and bandwidth lower-bound
counterexamples (E5) live in `Papers/arxiv-2504.06453/ErrataHeavyTail.lean`.

## Main declarations

* **Canonical kernels and Type-II kernel geometry (E2)**: `tentTimeKernel`,
  `isSymmetricTimeKernel_tentTimeKernel`, `linearTypeIIKernel`,
  `isTypeIISpaceKernel_linearTypeIIKernel`, `not_lipschitz_real_of_pos_zero_support_nonneg`,
  `one_lt_at_zero_of_isTypeIISpaceKernel`.
* **Local-stationarity moment exponent `ρ ≥ 1` and `C_U ^ (1 / ρ)` scaling (E1)**:
  `e1PerturbedStatProcess`, `e1PerturbedArray`, `isLocallyStationaryArray_e1PerturbedArray`,
  `lt_expected_kernel2_sub_e1PerturbedArray`, `e1SpikeStatProcess`, `e1SpikeArray`,
  `e1SpikeBandwidth`, `isLocallyStationaryArray_e1SpikeArray`,
  `tendsto_mul_expected_kernel2_sub_e1SpikeArray_atTop`,
  `not_eventually_expected_kernel2_sub_le_div_e1SpikeArray`.
* **Small-ball locality in radius and covariate domain (E3)**:
  `not_smallBall_power_lower_all_pos_radii`, `not_uniform_smallBall_pos_lower_normedSpace`,
  `nontrivial_lp_two_unitIntervalMeasure`, `not_uniform_smallBall_pos_lower_lp_unitInterval`.
* **Omitted mixing hypothesis in Proposition 4 (E4)**: `swapIntervals`, `e4Bandwidth`,
  `e4Covariate`, `isLocallyStationaryArray_e4Covariate`, `hasVolumetricSmallBall_e4Covariate`,
  `isSmallBallProcess_e4Covariate`, `isRegularBandwidth_e4Bandwidth`,
  `not_isAsymptoticBigOInProbability_nwJ_inv_e4Covariate`.

## Source correspondence

Corresponds to statement discrepancies documented in `README.md#formalization-notes` for
`wasslsfts.tex` (`arXiv:2504.06453v1`):
* Assumption 1 (`\label{Assumption: X is lsp}`) and Proposition 3(i) (`\label{Lemma: E of K2}`,
  lines 324–328, 814, 951–960).
* Assumption 2 (`\label{Assumption: kernel functions}`, lines 330–338, 951, 970).
* Assumption 3 (`\label{Assumption: small ball}`, lines 342–349).
* Proposition 4 (`\label{lemma: J1 is Op(1)}`, lines 822–827).

## Formalization notes

Demonstrates that: (E1) Proposition 3(i) requires `C_U ^ (1 / ρ)` for `ρ > 1` and fails at rate
`O(1 / (T * h))` when `0 < ρ < 1`; (E2) Type-II space kernels with `K₂ 0 > 0` and `K₂ = 0` on
`(-∞, 0)` cannot be globally Lipschitz on `ℝ` and satisfy `1 < K₂ 0`; (E3) power-law small-ball
lower bounds cannot hold for all `h > 0` or uniformly over all `x` in a nontrivial normed space;
and (E4) Proposition 4 requires mixing/weak dependence beyond marginal small-ball bounds.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Canonical Kernels and Type-II Space Kernel Discrepancies (E2) -/

/-- Canonical tent symmetric time kernel `K₁(v) = max 0 (1 - |v|)` supported on `[-1, 1]`. -/
def tentTimeKernel (v : ℝ) : ℝ := max 0 (1 - |v|)

/-- Definitional unfolding of `tentTimeKernel`. -/
theorem tentTimeKernel_def (v : ℝ) : tentTimeKernel v = max 0 (1 - |v|) := by
  rfl

/-- Evaluation of `tentTimeKernel` at `v`. -/
@[simp, grind =]
theorem tentTimeKernel_apply (v : ℝ) : tentTimeKernel v = max 0 (1 - |v|) := by
  rfl

/-- `tentTimeKernel` satisfies `IsSymmetricTimeKernel` with support bound `C₁ = 1` and Lipschitz
constant `L₁ = 1`. -/
theorem isSymmetricTimeKernel_tentTimeKernel :
    IsSymmetricTimeKernel tentTimeKernel 1 1 where
  C₁_pos := zero_lt_one
  L₁_nonneg := zero_le_one
  nonneg _ := le_max_left _ _
  symm v := by simp [tentTimeKernel_apply]
  support_subset v hv := by
    rw [tentTimeKernel_apply]
    exact max_eq_left (by linarith)
  lipschitz u v := by
    simp only [tentTimeKernel_apply, one_mul]
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left ha, max_eq_left hb]
    refine (hmax (1 - |u|) (1 - |v|)).trans ?_
    rw [show (1 - |u|) - (1 - |v|) = |v| - |u| by ring, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub u v
  integral_eq_one := by
    have hind : (Set.Icc (-1 : ℝ) 1).indicator tentTimeKernel = tentTimeKernel := by
      ext z
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · simp [hz]
      · have hgt : 1 < |z| := lt_of_not_ge fun hle ↦ hz (abs_le.mp hle)
        simp [hz, tentTimeKernel_apply, max_eq_left (by linarith : 1 - |z| ≤ 0)]
    rw [← hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont : Continuous tentTimeKernel := by
      unfold tentTimeKernel; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have h1 : (∫ x in (-1 : ℝ)..0, tentTimeKernel x) = ∫ x in (-1 : ℝ)..0, (1 + x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      rw [tentTimeKernel_apply, abs_of_nonpos hx.2, sub_neg_eq_add,
        max_eq_right (by linarith [hx.1])]
    have h2 : (∫ x in (0 : ℝ)..1, tentTimeKernel x) = ∫ x in (0 : ℝ)..1, (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      rw [tentTimeKernel_apply, abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]
    have hint1 : (∫ x in (-1 : ℝ)..0, (1 + x)) = 1 / 2 := by
      let F : ℝ → ℝ := fun x ↦ x + x ^ 2 / 2
      have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (1 + x) x := fun x _ ↦ by
        exact (hasDerivAt_id' x).add (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
      norm_num [F]
    have hint2 : (∫ x in (0 : ℝ)..1, (1 - x)) = 1 / 2 := by
      let G : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2
      have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (1 - x) x := fun x _ ↦ by
        exact (hasDerivAt_id' x).sub (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num [G]
    rw [h1, h2, hint1, hint2]
    norm_num

/-- Canonical linear Type-II space kernel `K₂(v) = 2 * (1 - v)` on `[0, 1]` and `0` outside. -/
def linearTypeIIKernel (v : ℝ) : ℝ :=
  if v ∈ Set.Icc (0 : ℝ) 1 then 2 * (1 - v) else 0

/-- Definitional unfolding of `linearTypeIIKernel`. -/
theorem linearTypeIIKernel_def (v : ℝ) :
    linearTypeIIKernel v = if v ∈ Set.Icc (0 : ℝ) 1 then 2 * (1 - v) else 0 := by
  rfl

/-- Evaluation of `linearTypeIIKernel` at `v`. -/
@[simp, grind =]
theorem linearTypeIIKernel_apply (v : ℝ) :
    linearTypeIIKernel v = if v ∈ Set.Icc (0 : ℝ) 1 then 2 * (1 - v) else 0 := by
  rfl

/-- `linearTypeIIKernel` satisfies `IsTypeIISpaceKernel` with constant derivative `-2` on `[0, 1]`
and Lipschitz constant `L₂ = 2`. -/
theorem isTypeIISpaceKernel_linearTypeIIKernel :
    IsTypeIISpaceKernel linearTypeIIKernel (fun _ ↦ -2) (-2) (-2) 2 where
  C₁'_le_C₂' := le_rfl
  C₂'_neg := by norm_num
  L₂_nonneg := by norm_num
  nonneg v := by
    rw [linearTypeIIKernel_apply]
    split_ifs with hv
    · linarith [hv.2]
    · exact le_rfl
  support_subset v hv := by simp [linearTypeIIKernel_apply, hv]
  pos_zero := by simp [linearTypeIIKernel_apply]
  zero_at_one := by simp [linearTypeIIKernel_apply]
  hasDerivWithinAt v hv := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) (Set.Icc 0 1) v := by
      have hd : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x)) (-2) v :=
        (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).const_mul 2).congr_deriv (by ring)
      exact hd.hasDerivWithinAt
    exact hlin.congr (fun x hx ↦ by simp [linearTypeIIKernel_apply, hx])
      (by simp [linearTypeIIKernel_apply, hv])
  deriv_lower _ _ := le_rfl
  deriv_upper _ _ := le_rfl
  lipschitz_Icc u hu v hv := by
    simp only [linearTypeIIKernel_apply, hu, hv, ↓reduceIte]
    rw [show 2 * (1 - u) - 2 * (1 - v) = -(2 * (u - v)) by ring, abs_neg, abs_mul,
      abs_of_pos zero_lt_two]
  integral_eq_one := by
    have heq : Set.EqOn linearTypeIIKernel (fun z : ℝ ↦ 2 * (1 - z)) (Set.Icc 0 1) :=
      fun z hz ↦ by simp [linearTypeIIKernel_apply, hz]
    rw [setIntegral_congr_fun measurableSet_Icc heq, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun z ↦ 2 * z - z ^ 2
    have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * (1 - z)) z := fun z _ ↦ by
      have hd := ((hasDerivAt_id' z).const_mul 2).sub (hasDerivAt_pow 2 z)
      exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num [F]

/-- No real function `K₂ : ℝ → ℝ` with `0 < K₂ 0` and `K₂ v = 0` for all `v < 0` can be globally
Lipschitz on `ℝ`, since it has a jump discontinuity at `0`. -/
theorem not_lipschitz_real_of_pos_zero_support_nonneg :
    ¬ ∃ (K₂ : ℝ → ℝ) (L₂ : ℝ), 0 < K₂ 0 ∧ (∀ v : ℝ, v < 0 → K₂ v = 0) ∧
      ∀ u v : ℝ, |K₂ u - K₂ v| ≤ L₂ * |u - v| := by
  rintro ⟨K₂, L₂, hpos, hneg, hlip⟩
  have hL₂_nn : 0 ≤ L₂ := by
    have h1 := hlip (-1) (-2)
    rw [hneg (-1) (by norm_num), hneg (-2) (by norm_num), sub_self, abs_zero] at h1
    norm_num at h1
    exact h1
  let δ : ℝ := K₂ 0 / (2 * (L₂ + 1))
  have hδ_pos : 0 < δ := div_pos hpos (by positivity)
  have h0 := hlip 0 (-δ)
  rw [hneg (-δ) (neg_lt_zero.mpr hδ_pos), sub_zero, abs_of_pos hpos, sub_neg_eq_add, zero_add,
    abs_of_pos hδ_pos] at h0
  have hlt : L₂ * δ < K₂ 0 := by
    dsimp [δ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Every Type-II space kernel `K₂` satisfying `IsTypeIISpaceKernel` strictly exceeds `1` at the
origin (`1 < K₂ 0`), refuting any simultaneous bound `K₂ ≤ 1` alongside unit integral on
`[0, 1]`. -/
theorem one_lt_at_zero_of_isTypeIISpaceKernel {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}
    (hK₂ : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) : 1 < K₂ 0 := by
  have hcont01 : ContinuousOn K₂ (Set.Icc 0 1) :=
    fun x hx ↦ (hK₂.hasDerivWithinAt x hx).continuousWithinAt
  have hupper : ∀ z ∈ Set.Icc (0 : ℝ) 1, K₂ z ≤ K₂ 0 + C₂' * z := fun z hz ↦ by
    have hcont : ContinuousOn K₂ (Set.Icc 0 z) :=
      hcont01.mono (Set.Icc_subset_Icc_right hz.2)
    let B : ℝ → ℝ := fun x ↦ K₂ 0 + C₂' * x
    have hB_deriv : ∀ x ∈ Set.Ico 0 z, HasDerivWithinAt B C₂' (Set.Ici x) x := fun x _ ↦
      (((hasDerivAt_id' x).const_mul C₂').const_add (K₂ 0)
        |>.congr_deriv (by ring)).hasDerivWithinAt
    have hK_deriv : ∀ x ∈ Set.Ico 0 z, HasDerivWithinAt K₂ (K₂' x) (Set.Ici x) x := fun x hx ↦
      (hK₂.hasDerivWithinAt x ⟨hx.1, hx.2.le.trans hz.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hx.1, hx.2.trans_le hz.2⟩)
    exact image_le_of_deriv_right_le_deriv_boundary hcont hK_deriv
      (by simp [B]) (by fun_prop) hB_deriv
      (fun x hx ↦ hK₂.deriv_upper x ⟨hx.1, hx.2.le.trans hz.2⟩) ⟨hz.1, le_rfl⟩
  have hint_K : IntegrableOn K₂ (Set.Icc 0 1) volume := hcont01.integrableOn_Icc
  have hint_B : IntegrableOn (fun z : ℝ ↦ K₂ 0 + C₂' * z) (Set.Icc 0 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hle_int : (∫ z in Set.Icc (0 : ℝ) 1, K₂ z) ≤
      ∫ z in Set.Icc (0 : ℝ) 1, (K₂ 0 + C₂' * z) :=
    setIntegral_mono_on hint_K hint_B measurableSet_Icc hupper
  have hB_val : (∫ z in Set.Icc (0 : ℝ) 1, (K₂ 0 + C₂' * z)) = K₂ 0 + C₂' / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun z ↦ K₂ 0 * z + C₂' * (z ^ 2 / 2)
    have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (K₂ 0 + C₂' * z) z := fun z _ ↦ by
      have hd := ((hasDerivAt_id' z).const_mul (K₂ 0)).add
        (((hasDerivAt_pow 2 z).div_const 2).const_mul C₂')
      exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [F]; ring
  rw [hK₂.integral_eq_one, hB_val] at hle_int
  linarith [hK₂.C₂'_neg]

/-! ### 2. Local-Stationarity Moment Exponent and Scaling Discrepancies (E1) -/

/-- Stationary covariate family `X_t(u)(ω) = 1 / 2 + ω / 4` on `([0, 1], unitIntervalMeasure)`. -/
def e1PerturbedStatProcess (_u : ℝ) (_T : ℕ) (_t : Fin _T) (ω : ℝ) : ℝ :=
  1 / 2 + ω / 4

/-- Definitional unfolding of `e1PerturbedStatProcess`. -/
theorem e1PerturbedStatProcess_def (u : ℝ) (T : ℕ) (t : Fin T) (ω : ℝ) :
    e1PerturbedStatProcess u T t ω = 1 / 2 + ω / 4 := by
  rfl

/-- Locally stationary perturbed array `X_{t,T}(ω) = 1 / 2 + ω / 4 - (9 / 20) / T` on `[0, 1]`. -/
def e1PerturbedArray (T : ℕ) (_t : Fin T) (ω : ℝ) : ℝ :=
  1 / 2 + ω / 4 - (9 / 20 : ℝ) / (T : ℝ)

/-- Definitional unfolding of `e1PerturbedArray`. -/
theorem e1PerturbedArray_def (T : ℕ) (t : Fin T) (ω : ℝ) :
    e1PerturbedArray T t ω = 1 / 2 + ω / 4 - (9 / 20 : ℝ) / (T : ℝ) := by
  rfl

/-- Constant dominating variable `U_{t,T}(u) = 9 / 20` satisfying `𝔼[U ^ 2] = 81 / 400 < 1 / 4`. -/
def e1PerturbedDom (_u : ℝ) (_T : ℕ) (_t : Fin _T) (_ω : ℝ) : ℝ := 9 / 20

/-- Definitional unfolding of `e1PerturbedDom`. -/
theorem e1PerturbedDom_def (u : ℝ) (T : ℕ) (t : Fin T) (ω : ℝ) :
    e1PerturbedDom u T t ω = 9 / 20 := by
  rfl

/-- `e1PerturbedArray` satisfies `IsLocallyStationaryArray` with `ρ = 2` and `C_U = 1 / 4`. -/
theorem isLocallyStationaryArray_e1PerturbedArray :
    IsLocallyStationaryArray e1PerturbedArray e1PerturbedStatProcess e1PerturbedDom
      (fun _ ↦ unitIntervalMeasure) 2 (1 / 4) where
  ρ_pos := zero_lt_two
  C_U_pos := by norm_num
  measurable_X _ _ := by unfold e1PerturbedArray; fun_prop
  measurable_Xstat _ _ _ _ := by unfold e1PerturbedStatProcess; fun_prop
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ by norm_num [e1PerturbedDom]
  dist_le u _ T t := Eventually.of_forall fun ω ↦ by
    simp only [e1PerturbedArray, e1PerturbedStatProcess, e1PerturbedDom, Real.dist_eq]
    rw [show 1 / 2 + ω / 4 - (9 / 20 : ℝ) / (T : ℝ) - (1 / 2 + ω / 4) =
      -((9 / 20 : ℝ) / (T : ℝ)) by ring, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (9 / 20 : ℝ) / (T : ℝ)),
      show (9 / 20 : ℝ) / (T : ℝ) = (1 / (T : ℝ)) * (9 / 20) by ring]
    have hnn : 0 ≤ |rescaledTime T t - u| := abs_nonneg _
    nlinarith
  integrable_rpow_U _ _ _ _ := by
    simp only [e1PerturbedDom_def]
    exact integrable_const _
  integral_rpow_U_lt _ _ _ _ := by
    simp only [e1PerturbedDom_def, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [Real.rpow_two]
    norm_num
  identDistrib_Xstat _ _ _ _ _ := rfl

/-- At `ρ = 2`, `C_U = 1 / 4`, `L₂ = 2`, `x = 0`, and `h = 1`, the spatial kernel expectation
difference equals `(9 / 10) / T` and strictly exceeds the un-exponentiated quantity
`(L₂ * C_U) / (T * h) = (1 / 2) / T` for every `T ≥ 1` and `a : Fin T`. -/
theorem lt_expected_kernel2_sub_e1PerturbedArray (T : ℕ) (a : Fin T) :
    (2 * (1 / 4 : ℝ)) / ((T : ℝ) * 1) <
      ∫ ω, (scaledKernel linearTypeIIKernel 1 (dist (0 : ℝ) (e1PerturbedArray T a ω)) -
        scaledKernel linearTypeIIKernel 1
          (dist (0 : ℝ) (e1PerturbedStatProcess (rescaledTime T a) T a ω)))
        ∂unitIntervalMeasure := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr a.pos
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast a.pos
  have hshift_le : (9 / 20 : ℝ) / (T : ℝ) ≤ 9 / 20 := div_le_self (by norm_num) hT_ge1
  have hae : ∀ᵐ ω ∂unitIntervalMeasure,
      scaledKernel linearTypeIIKernel 1 (dist (0 : ℝ) (e1PerturbedArray T a ω)) -
        scaledKernel linearTypeIIKernel 1
          (dist (0 : ℝ) (e1PerturbedStatProcess (rescaledTime T a) T a ω)) =
      (9 / 10 : ℝ) / (T : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    have hX_mem : e1PerturbedArray T a ω ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [e1PerturbedArray, Set.mem_Icc]
      exact ⟨by linarith [hω.1],
        by linarith [hω.2, show (0 : ℝ) ≤ (9 / 20 : ℝ) / (T : ℝ) by positivity]⟩
    have hXs_mem : e1PerturbedStatProcess (rescaledTime T a) T a ω ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [e1PerturbedStatProcess, Set.mem_Icc]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hK_X : linearTypeIIKernel (e1PerturbedArray T a ω) =
        2 * (1 - e1PerturbedArray T a ω) := by
      simp only [linearTypeIIKernel_apply, hX_mem, ↓reduceIte]
    have hK_Xs : linearTypeIIKernel (e1PerturbedStatProcess (rescaledTime T a) T a ω) =
        2 * (1 - e1PerturbedStatProcess (rescaledTime T a) T a ω) := by
      simp only [linearTypeIIKernel_apply, hXs_mem, ↓reduceIte]
    rw [scaledKernel_apply, scaledKernel_apply, div_one, div_one, Real.dist_eq, Real.dist_eq,
      zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hX_mem.1, abs_of_nonneg hXs_mem.1,
      hK_X, hK_Xs, e1PerturbedArray_def, e1PerturbedStatProcess_def]
    ring
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  exact div_lt_div_of_pos_right (by norm_num) hT_pos

/-- Stationary rare-spike process `X_t(u)(ω) = 1_{[0, (T + 1) ^ (-3 / 5)]}(ω)` at moment exponent
`ρ = 1 / 2 < 1`. -/
def e1SpikeStatProcess (_u : ℝ) (T : ℕ) (_t : Fin T) (ω : ℝ) : ℝ :=
  if ω ∈ Set.Icc (0 : ℝ) (((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))) then 1 else 0

/-- Definitional unfolding of `e1SpikeStatProcess`. -/
theorem e1SpikeStatProcess_def (u : ℝ) (T : ℕ) (t : Fin T) (ω : ℝ) :
    e1SpikeStatProcess u T t ω =
      if ω ∈ Set.Icc (0 : ℝ) (((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))) then 1 else 0 := by
  rfl

/-- Constant zero covariate array `X_{t,T}(ω) = 0` paired with `e1SpikeStatProcess`. -/
def e1SpikeArray (T : ℕ) (_t : Fin T) (_ω : ℝ) : ℝ := 0

/-- Definitional unfolding of `e1SpikeArray`. -/
theorem e1SpikeArray_def (T : ℕ) (t : Fin T) (ω : ℝ) : e1SpikeArray T t ω = 0 := by
  rfl

/-- Dominating variable `U_{t,T}(u)(ω) = T * 1_{[0, (T + 1) ^ (-3 / 5)]}(ω)` with bounded `(1/2)`-th
moment `𝔼[U ^ (1 / 2)] ≤ (T + 1) ^ (-1 / 10) ≤ 1 < 2` and diverging `L¹` expectation. -/
def e1SpikeDom (_u : ℝ) (T : ℕ) (_t : Fin T) (ω : ℝ) : ℝ :=
  if ω ∈ Set.Icc (0 : ℝ) (((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))) then (T : ℝ) else 0

/-- Definitional unfolding of `e1SpikeDom`. -/
theorem e1SpikeDom_def (u : ℝ) (T : ℕ) (t : Fin T) (ω : ℝ) :
    e1SpikeDom u T t ω =
      if ω ∈ Set.Icc (0 : ℝ) (((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))) then (T : ℝ) else 0 := by
  rfl

/-- Polynomial bandwidth schedule `h(T) = (T + 1) ^ (-1 / 5)`. -/
def e1SpikeBandwidth (T : ℕ) : ℝ := ((T : ℝ) + 1) ^ (-(1 / 5 : ℝ))

/-- Definitional unfolding of `e1SpikeBandwidth`. -/
theorem e1SpikeBandwidth_def (T : ℕ) : e1SpikeBandwidth T = ((T : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
  rfl

private lemma unitIntervalMeasure_real_Icc_of_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitIntervalMeasure.real (Set.Icc 0 p) = p := by
  rw [Measure.real, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hp1), Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hp0]

/-- `e1SpikeArray` and `e1SpikeStatProcess` satisfy `IsLocallyStationaryArray` with moment exponent
`ρ = 1 / 2 ∈ (0, 1)` and moment bound `C_U = 2`. -/
theorem isLocallyStationaryArray_e1SpikeArray :
    IsLocallyStationaryArray e1SpikeArray e1SpikeStatProcess e1SpikeDom
      (fun _ ↦ unitIntervalMeasure) (1 / 2) 2 where
  ρ_pos := by norm_num
  C_U_pos := zero_lt_two
  measurable_X _ _ := measurable_const
  measurable_Xstat _ _ _ _ := Measurable.ite measurableSet_Icc measurable_const measurable_const
  aemeasurable_U _ _ _ _ :=
    (Measurable.ite measurableSet_Icc measurable_const measurable_const).aemeasurable
  U_nonneg _ _ T _ := Eventually.of_forall fun ω ↦ by
    rw [e1SpikeDom_def]; split_ifs <;> positivity
  dist_le u _ T t := Eventually.of_forall fun ω ↦ by
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr t.pos
    simp only [e1SpikeArray_def, e1SpikeStatProcess_def, e1SpikeDom_def, Real.dist_eq]
    split_ifs
    · rw [zero_sub, abs_neg, abs_one]
      have h1 : (1 : ℝ) = (1 / (T : ℝ)) * (T : ℝ) := by field_simp
      nlinarith [abs_nonneg (rescaledTime T t - u)]
    · simp
  integrable_rpow_U u _ T t := by
    have hm : Measurable (fun ω : ℝ ↦ (e1SpikeDom u T t ω) ^ (1 / 2 : ℝ)) :=
      (Measurable.ite measurableSet_Icc measurable_const measurable_const).pow_const (1 / 2 : ℝ)
    refine (integrable_const ((T : ℝ) ^ (1 / 2 : ℝ))).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [e1SpikeDom_def]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)]
    · rw [Real.zero_rpow (by norm_num), norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg T) _
  integral_rpow_U_lt u _ T t := by
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    let p : ℝ := ((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))
    have hp0 : 0 ≤ p := Real.rpow_nonneg (by positivity) _
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hfun : (fun ω : ℝ ↦ (e1SpikeDom u T t ω) ^ (1 / 2 : ℝ)) =
        (Set.Icc 0 p).indicator (fun _ ↦ (T : ℝ) ^ (1 / 2 : ℝ)) := by
      ext ω; simp only [e1SpikeDom_def, p, Set.indicator_apply]
      split_ifs <;> simp
    rw [hfun, integral_indicator_const _ measurableSet_Icc,
      unitIntervalMeasure_real_Icc_of_sub hp0 hp1, smul_eq_mul, mul_comm]
    have hle1 : (T : ℝ) ^ (1 / 2 : ℝ) ≤ ((T : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hT_nn (by linarith) (by norm_num)
    calc (T : ℝ) ^ (1 / 2 : ℝ) * p
        ≤ ((T : ℝ) + 1) ^ (1 / 2 : ℝ) * ((T : ℝ) + 1) ^ (-(3 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle1 hp0
      _ = ((T : ℝ) + 1) ^ (-(1 / 10 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      _ < 2 := one_lt_two
  identDistrib_Xstat _ _ _ _ _ := rfl

private lemma expected_kernel2_sub_e1SpikeArray_eq {T : ℕ} (hT : 1 ≤ T) (a : Fin T) :
    ∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth T) (dist (0 : ℝ) (e1SpikeArray T a ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth T)
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime T a) T a ω)))
      ∂unitIntervalMeasure = 2 * ((T : ℝ) + 1) ^ (-(3 / 5 : ℝ)) := by
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  let p : ℝ := ((T : ℝ) + 1) ^ (-(3 / 5 : ℝ))
  have hp0 : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hh_pos : 0 < e1SpikeBandwidth T := Real.rpow_pos_of_pos (by positivity) _
  have hh_lt1 : e1SpikeBandwidth T < 1 := by
    have hgt1 : (1 : ℝ) < (T : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hT
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
  have h1_gt : 1 < 1 / e1SpikeBandwidth T := (one_lt_div hh_pos).mpr hh_lt1
  have hK_zero : linearTypeIIKernel (1 / e1SpikeBandwidth T) = 0 :=
    isTypeIISpaceKernel_linearTypeIIKernel.support_subset _ fun hm ↦ not_le_of_gt h1_gt hm.2
  have hfun : (fun ω : ℝ ↦
      scaledKernel linearTypeIIKernel (e1SpikeBandwidth T) (dist (0 : ℝ) (e1SpikeArray T a ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth T)
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime T a) T a ω))) =
      (Set.Icc 0 p).indicator (fun _ ↦ (2 : ℝ)) := by
    ext ω
    rw [e1SpikeArray_def, e1SpikeStatProcess_def, scaledKernel_apply, scaledKernel_apply,
      Set.indicator_apply]
    split_ifs with hω
    · rw [dist_self, zero_div, Real.dist_eq, zero_sub, abs_neg, abs_one, hK_zero]
      simp [linearTypeIIKernel_apply]
    · simp [linearTypeIIKernel_apply]
  rw [hfun, integral_indicator_const _ measurableSet_Icc,
    unitIntervalMeasure_real_Icc_of_sub hp0 hp1, smul_eq_mul, mul_comm]

/-- At `ρ = 1 / 2 < 1`, `(T + 1) * h(T + 1)` times the spatial kernel expectation difference
diverges to `+∞` as `T → ∞` for every observation index sequence `a`. -/
theorem tendsto_mul_expected_kernel2_sub_e1SpikeArray_atTop
    (a : ∀ T : ℕ, Fin (T + 1)) :
    Tendsto (fun T : ℕ ↦ ((T + 1 : ℕ) : ℝ) * e1SpikeBandwidth (T + 1) *
      |∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeArray (T + 1) (a T) ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime (T + 1) (a T)) (T + 1) (a T) ω)))
        ∂unitIntervalMeasure|) atTop atTop := by
  have hbase : Tendsto (fun T : ℕ ↦ (((T + 1 : ℕ) : ℝ) + 1) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat 1)))
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with T _
  have hT1 : 1 ≤ T + 1 := Nat.le_add_left 1 T
  rw [expected_kernel2_sub_e1SpikeArray_eq hT1 (a T),
    abs_of_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) _)),
    e1SpikeBandwidth_def]
  set M : ℝ := ((T + 1 : ℕ) : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have h2T : M ≤ 2 * ((T + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast hT1
    dsimp [M]; linarith
  calc M ^ (1 / 5 : ℝ)
      = M * (M ^ (-(1 / 5 : ℝ)) * M ^ (-(3 / 5 : ℝ))) := by
          rw [← Real.rpow_add hM_pos, ← Real.rpow_one_add' hM_pos.le (by norm_num)]
          norm_num
    _ ≤ (2 * ((T + 1 : ℕ) : ℝ)) * (M ^ (-(1 / 5 : ℝ)) * M ^ (-(3 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_right h2T (by positivity)
    _ = ((T + 1 : ℕ) : ℝ) * M ^ (-(1 / 5 : ℝ)) * (2 * M ^ (-(3 / 5 : ℝ))) := by ring

/-- At moment exponent `ρ = 1 / 2 < 1`, there exists no constant `C` eventually bounding the
spatial kernel expectation difference on `e1SpikeArray` by `C / (T * e1SpikeBandwidth T)`. -/
theorem not_eventually_expected_kernel2_sub_le_div_e1SpikeArray :
    ¬ ∃ C : ℝ, ∀ᶠ T in atTop, ∀ a : Fin T,
      ∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth T)
          (dist (0 : ℝ) (e1SpikeArray T a ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth T)
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime T a) T a ω)))
        ∂unitIntervalMeasure ≤ C / ((T : ℝ) * e1SpikeBandwidth T) := by
  rintro ⟨C, hC⟩
  have hdiv := tendsto_mul_expected_kernel2_sub_e1SpikeArray_atTop (fun T ↦ ⟨0, Nat.succ_pos T⟩)
  have hevC : ∀ᶠ T in atTop, ((T + 1 : ℕ) : ℝ) * e1SpikeBandwidth (T + 1) *
      |∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeArray (T + 1) ⟨0, Nat.succ_pos T⟩ ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime (T + 1) ⟨0, Nat.succ_pos T⟩)
            (T + 1) ⟨0, Nat.succ_pos T⟩ ω)))
        ∂unitIntervalMeasure| ≤ max C 0 := by
    have hshift : ∀ᶠ T in atTop, ∀ a : Fin (T + 1),
        ∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
            (dist (0 : ℝ) (e1SpikeArray (T + 1) a ω)) -
          scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
            (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime (T + 1) a) (T + 1) a ω)))
          ∂unitIntervalMeasure ≤ C / (((T + 1 : ℕ) : ℝ) * e1SpikeBandwidth (T + 1)) :=
      (tendsto_add_atTop_nat 1).eventually hC
    filter_upwards [hshift] with T hT
    have hpos_int : 0 < ∫ ω, (scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeArray (T + 1) ⟨0, Nat.succ_pos T⟩ ω)) -
        scaledKernel linearTypeIIKernel (e1SpikeBandwidth (T + 1))
          (dist (0 : ℝ) (e1SpikeStatProcess (rescaledTime (T + 1) ⟨0, Nat.succ_pos T⟩)
            (T + 1) ⟨0, Nat.succ_pos T⟩ ω))) ∂unitIntervalMeasure := by
      rw [expected_kernel2_sub_e1SpikeArray_eq (Nat.le_add_left 1 T) ⟨0, Nat.succ_pos T⟩]
      exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (by positivity) _)
    have hTh_pos : 0 < ((T + 1 : ℕ) : ℝ) * e1SpikeBandwidth (T + 1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    rw [abs_of_pos hpos_int]
    have hle := (le_div_iff₀' hTh_pos).mp (hT ⟨0, Nat.succ_pos T⟩)
    exact hle.trans (le_max_left C 0)
  obtain ⟨T, hT_le, hT_gt⟩ :=
    (hevC.and (hdiv.eventually_gt_atTop (max C 0))).exists
  exact not_lt_of_ge hT_le hT_gt

/-! ### 3. Unbounded Small-Ball Radius and Domain Discrepancies (E3) -/

/-- For any probability measure `ν`, positive constants `C' > 0`, `ψx > 0`, and power exponent
`τ₀ > 0`, no `ℋ`-valued random variable `Z` can satisfy the power-law small-ball lower bound
`C' * h ^ τ₀ * ψx ≤ ν.real {ω | dist x (Z ω) ≤ h}` for all positive radii `h > 0`. -/
theorem not_smallBall_power_lower_all_pos_radii
    {Ω₀ ℋ : Type*} [MeasurableSpace Ω₀] [PseudoMetricSpace ℋ]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] (x : ℋ)
    {C' ψx τ₀ : ℝ} (hC' : 0 < C') (hψ : 0 < ψx) (hτ₀ : 0 < τ₀) :
    ¬ ∃ Z : Ω₀ → ℋ, ∀ h : ℝ, 0 < h → C' * h ^ τ₀ * ψx ≤ ν.real {ω | dist x (Z ω) ≤ h} := by
  rintro ⟨Z, hZ⟩
  let h : ℝ := (2 / (C' * ψx)) ^ (1 / τ₀)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hpow : h ^ τ₀ = 2 / (C' * ψx) := by
    dsimp [h]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ₀.ne', Real.rpow_one]
  have hlb := hZ h hh_pos
  have hub : ν.real {ω | dist x (Z ω) ≤ h} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlhs : C' * h ^ τ₀ * ψx = 2 := by
    rw [hpow]; field_simp
  linarith

/-- On any nontrivial real normed space `E` equipped with an opens-measurable `σ`-algebra and any
probability measure `ν`, no fixed radius `h > 0` admits a uniform positive small-ball lower bound
`c > 0` across all centers `x ∈ E`. -/
theorem not_uniform_smallBall_pos_lower_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    ¬ ∀ x : E, c ≤ ν.real (Metric.closedBall x h) := by
  intro hall
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : ℕ → E := fun k ↦ ((k : ℝ) * (3 * h / ‖v‖)) • v
  have hdisj : Pairwise fun j k : ℕ ↦
      Disjoint (Metric.closedBall (x j) h) (Metric.closedBall (x k) h) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun z hzj hzk ↦ ?_
    have hdist_le : dist (x j) (x k) ≤ 2 * h := by
      have h1 : dist (x j) z ≤ h := by simpa [Metric.mem_closedBall, dist_comm] using hzj
      have h2 : dist z (x k) ≤ h := by simpa [Metric.mem_closedBall] using hzk
      linarith [dist_triangle (x j) z (x k)]
    have hgap_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdist_eq : dist (x j) (x k) = |(j : ℝ) - (k : ℝ)| * (3 * h) := by
      simp only [x, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * h / ‖v‖)]
      field_simp
    have h3h : 3 * h ≤ dist (x j) (x k) := by
      rw [hdist_eq]; nlinarith
    linarith
  let N : ℕ := ⌊1 / c⌋₊ + 2
  have hNc_gt : 1 < (N : ℝ) * c := by
    have hgt : 1 / c < (N : ℝ) := by
      dsimp [N]; push_cast
      linarith [Nat.lt_floor_add_one (1 / c)]
    exact (div_lt_iff₀ hc).mp hgt
  have hsum_le : (∑ k ∈ Finset.range N, ν.real (Metric.closedBall (x k) h)) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
      (fun k _ ↦ Metric.isClosed_closedBall.measurableSet)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum_ge : (N : ℝ) * c ≤ ∑ k ∈ Finset.range N, ν.real (Metric.closedBall (x k) h) := by
    calc (N : ℝ) * c = ∑ _ ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N, ν.real (Metric.closedBall (x k) h) :=
          Finset.sum_le_sum fun k _ ↦ hall (x k)
  linarith

/-- `Lp ℝ 2 unitIntervalMeasure` (`L²([0, 1])`) is nontrivial since the constant function `1` has
norm `1 ≠ 0`. -/
theorem nontrivial_lp_two_unitIntervalMeasure : Nontrivial (Lp ℝ 2 unitIntervalMeasure) := by
  refine ⟨⟨0, MemLp.toLp (fun _ : ℝ ↦ (1 : ℝ)) (memLp_const (1 : ℝ)), fun h0 ↦ ?_⟩⟩
  have hn := congrArg norm h0
  rw [norm_zero, Lp.norm_toLp,
    eLpNorm_const (1 : ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) (NeZero.ne unitIntervalMeasure)] at hn
  simp at hn

/-- For any Borel probability measure `ν` on `Lp ℝ 2 unitIntervalMeasure`, no fixed radius `h > 0`
admits a uniform positive small-ball lower bound `c > 0` across all
`x ∈ Lp ℝ 2 unitIntervalMeasure`. -/
theorem not_uniform_smallBall_pos_lower_lp_unitInterval
    {m : MeasurableSpace (Lp ℝ 2 unitIntervalMeasure)}
    (hm : @OpensMeasurableSpace (Lp ℝ 2 unitIntervalMeasure) inferInstance m)
    (ν : @Measure (Lp ℝ 2 unitIntervalMeasure) m)
    [@IsProbabilityMeasure (Lp ℝ 2 unitIntervalMeasure) m ν]
    {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    ¬ ∀ x : Lp ℝ 2 unitIntervalMeasure, c ≤ ν.real (Metric.closedBall x h) := by
  have _ : Nontrivial (Lp ℝ 2 unitIntervalMeasure) := nontrivial_lp_two_unitIntervalMeasure
  exact @not_uniform_smallBall_pos_lower_normedSpace (Lp ℝ 2 unitIntervalMeasure)
    inferInstance inferInstance _ m hm ν _ h c hh hc

/-! ### 4. Omitted Mixing Hypothesis in Proposition 4 (E4) -/

/-- Measure-preserving involution on `[0, 1]` swapping `[0, δ)` with `[b, b + δ)`. -/
def swapIntervals (δ b ω : ℝ) : ℝ :=
  if ω ∈ Set.Ico 0 δ then ω + b
  else if ω ∈ Set.Ico b (b + δ) then ω - b
  else ω

/-- Definitional unfolding of `swapIntervals`. -/
theorem swapIntervals_def (δ b ω : ℝ) :
    swapIntervals δ b ω =
      if ω ∈ Set.Ico 0 δ then ω + b else if ω ∈ Set.Ico b (b + δ) then ω - b else ω := by
  rfl

private lemma measurable_swapIntervals (δ b : ℝ) : Measurable (swapIntervals δ b) :=
  Measurable.ite measurableSet_Ico (measurable_id.add_const b)
    (Measurable.ite measurableSet_Ico (measurable_id.sub_const b) measurable_id)

private lemma map_swapIntervals_unitIntervalMeasure {δ b : ℝ}
    (hδ : 0 ≤ δ) (hb : δ ≤ b) (hb1 : b + δ ≤ 1) :
    Measure.map (swapIntervals δ b) unitIntervalMeasure = unitIntervalMeasure := by
  ext A hA
  rw [Measure.map_apply (measurable_swapIntervals δ b) hA,
    Measure.restrict_apply ((measurable_swapIntervals δ b) hA), Measure.restrict_apply hA]
  let P₁ : Set ℝ := Set.Ico 0 δ
  let P₂ : Set ℝ := Set.Ico b (b + δ)
  let P₃ : Set ℝ := Set.Icc 0 1 \ (P₁ ∪ P₂)
  have hP₁_sub : P₁ ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.le.trans (hb.trans (by linarith))⟩
  have hP₂_sub : P₂ ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hδ.trans (hb.trans hx.1), hx.2.le.trans hb1⟩
  have hdisj12 : Disjoint P₁ P₂ :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge (hb.trans hx2.1) hx1.2
  have hdisj3 : Disjoint (P₁ ∪ P₂) P₃ := disjoint_sdiff_self_right
  have hpart : P₁ ∪ P₂ ∪ P₃ = Set.Icc 0 1 :=
    Set.union_sdiff_cancel (Set.union_subset hP₁_sub hP₂_sub)
  have hmP₃ : MeasurableSet P₃ :=
    measurableSet_Icc.diff (measurableSet_Ico.union measurableSet_Ico)
  let f : ℝ → ℝ := swapIntervals δ b
  have hf1 : f ⁻¹' A ∩ P₁ = (fun ω ↦ ω + b) ⁻¹' (A ∩ P₂) := by
    ext ω
    constructor
    · rintro ⟨hAω, h0, hlt⟩
      have hmem : ω ∈ Set.Ico 0 δ := ⟨h0, hlt⟩
      have hval : f ω = ω + b := by simp only [f, swapIntervals_def, hmem, ↓reduceIte]
      exact ⟨show ω + b ∈ A from hval ▸ hAω, by linarith, by linarith⟩
    · rintro ⟨hAω, hb_le, hlt⟩
      have hmem : ω ∈ Set.Ico 0 δ := ⟨by linarith, by linarith⟩
      have hval : f ω = ω + b := by simp only [f, swapIntervals_def, hmem, ↓reduceIte]
      exact ⟨show f ω ∈ A from hval.symm ▸ hAω, hmem.1, hmem.2⟩
  have hf2 : f ⁻¹' A ∩ P₂ = (fun ω ↦ ω + (-b)) ⁻¹' (A ∩ P₁) := by
    ext ω
    constructor
    · rintro ⟨hAω, hb_le, hlt⟩
      have hnot1 : ω ∉ Set.Ico 0 δ := fun hm ↦ not_lt_of_ge (hb.trans hb_le) hm.2
      have hmem2 : ω ∈ Set.Ico b (b + δ) := ⟨hb_le, hlt⟩
      have hval : f ω = ω - b := by simp only [f, swapIntervals_def, hnot1, hmem2, ↓reduceIte]
      exact ⟨show ω + (-b) ∈ A by simpa [sub_eq_add_neg] using (hval ▸ hAω : ω - b ∈ A),
        by linarith, by linarith⟩
    · rintro ⟨hAω, h0, hlt⟩
      have hnot1 : ω ∉ Set.Ico 0 δ := fun hm ↦ not_lt_of_ge (by linarith) hm.2
      have hmem2 : ω ∈ Set.Ico b (b + δ) := ⟨by linarith, by linarith⟩
      have hval : f ω = ω - b := by simp only [f, swapIntervals_def, hnot1, hmem2, ↓reduceIte]
      exact ⟨show f ω ∈ A by rw [hval, sub_eq_add_neg]; exact hAω, hmem2.1, hmem2.2⟩
  have hf3 : f ⁻¹' A ∩ P₃ = A ∩ P₃ := by
    ext ω
    constructor
    · rintro ⟨hAω, hIcc, hnot⟩
      have hnot1 : ω ∉ Set.Ico 0 δ := fun hm ↦ hnot (Or.inl hm)
      have hnot2 : ω ∉ Set.Ico b (b + δ) := fun hm ↦ hnot (Or.inr hm)
      have hval : f ω = ω := by simp only [f, swapIntervals_def, hnot1, hnot2, ↓reduceIte]
      exact ⟨hval ▸ hAω, hIcc, hnot⟩
    · rintro ⟨hAω, hIcc, hnot⟩
      have hnot1 : ω ∉ Set.Ico 0 δ := fun hm ↦ hnot (Or.inl hm)
      have hnot2 : ω ∉ Set.Ico b (b + δ) := fun hm ↦ hnot (Or.inr hm)
      have hval : f ω = ω := by simp only [f, swapIntervals_def, hnot1, hnot2, ↓reduceIte]
      exact ⟨show f ω ∈ A from hval.symm ▸ hAω, hIcc, hnot⟩
  have hsplit : ∀ B : Set ℝ, MeasurableSet B →
      volume (B ∩ Set.Icc 0 1) = volume (B ∩ P₁) + volume (B ∩ P₂) + volume (B ∩ P₃) := by
    intro B hB
    rw [← hpart, Set.inter_union_distrib_left,
      measure_union (hdisj3.mono inf_le_right inf_le_right) (hB.inter hmP₃),
      Set.inter_union_distrib_left,
      measure_union (hdisj12.mono inf_le_right inf_le_right) (hB.inter measurableSet_Ico)]
  rw [hsplit (f ⁻¹' A) ((measurable_swapIntervals δ b) hA), hsplit A hA, hf1, hf2, hf3,
    measure_preimage_add_right volume b (A ∩ P₂),
    measure_preimage_add_right volume (-b) (A ∩ P₁),
    add_comm (volume (A ∩ P₂)) (volume (A ∩ P₁))]

/-- Polynomial bandwidth schedule `h(T) = (T + 2) ^ (-1 / 6)`. -/
def e4Bandwidth (T : ℕ) : ℝ := ((T : ℝ) + 2) ^ (-(1 / 6 : ℝ))

/-- Definitional unfolding of `e4Bandwidth`. -/
theorem e4Bandwidth_def (T : ℕ) : e4Bandwidth T = ((T : ℝ) + 2) ^ (-(1 / 6 : ℝ)) := by
  rfl

/-- Row-wise Uniform`[0, 1]` covariate array whose active observations near `u = 1 / 2` swap
`[0, h(T) / 2)` with disjoint intervals inside `[1 / 2, 3 / 4)`. -/
def e4Covariate (T : ℕ) (a : Fin T) (ω : ℝ) : ℝ :=
  if T / 2 ≤ a.1 ∧ a.1 < T / 2 + ⌊1 / (2 * e4Bandwidth T)⌋₊ ∧ e4Bandwidth T ≤ 1 / 4 then
    swapIntervals (e4Bandwidth T / 2)
      (1 / 2 + ((a.1 - T / 2 : ℕ) : ℝ) * (e4Bandwidth T / 2)) ω
  else ω

/-- Definitional unfolding of `e4Covariate`. -/
theorem e4Covariate_def (T : ℕ) (a : Fin T) (ω : ℝ) :
    e4Covariate T a ω =
      if T / 2 ≤ a.1 ∧ a.1 < T / 2 + ⌊1 / (2 * e4Bandwidth T)⌋₊ ∧ e4Bandwidth T ≤ 1 / 4 then
        swapIntervals (e4Bandwidth T / 2)
          (1 / 2 + ((a.1 - T / 2 : ℕ) : ℝ) * (e4Bandwidth T / 2)) ω
      else ω := by
  rfl

private lemma measurable_e4Covariate (T : ℕ) (a : Fin T) : Measurable (e4Covariate T a) := by
  unfold e4Covariate
  split_ifs
  · exact measurable_swapIntervals _ _
  · exact measurable_id

private lemma map_e4Covariate_eq (T : ℕ) (a : Fin T) :
    Measure.map (e4Covariate T a) unitIntervalMeasure = unitIntervalMeasure := by
  unfold e4Covariate
  split_ifs with hc
  · rcases hc with ⟨ha_ge, ha_lt, hh_le⟩
    have hh_pos : 0 < e4Bandwidth T := Real.rpow_pos_of_pos (by positivity) _
    let δ : ℝ := e4Bandwidth T / 2
    let j : ℕ := a.1 - T / 2
    have hj_lt : j < ⌊1 / (2 * e4Bandwidth T)⌋₊ := by dsimp [j]; omega
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 1 / (2 * e4Bandwidth T) := by
      calc ((j + 1 : ℕ) : ℝ) ≤ (⌊1 / (2 * e4Bandwidth T)⌋₊ : ℝ) := by exact_mod_cast hj_lt
        _ ≤ 1 / (2 * e4Bandwidth T) := Nat.floor_le (by positivity)
    have hmul_le : ((j + 1 : ℕ) : ℝ) * δ ≤ 1 / 4 := by
      calc ((j + 1 : ℕ) : ℝ) * δ ≤ (1 / (2 * e4Bandwidth T)) * (e4Bandwidth T / 2) :=
            mul_le_mul_of_nonneg_right hj1_le (by positivity)
        _ = 1 / 4 := by field_simp; ring
    exact map_swapIntervals_unitIntervalMeasure (by positivity)
      (by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) * δ := by positivity
        dsimp [δ, j] at hj_nn ⊢; linarith)
      (by
        have heq : 1 / 2 + (j : ℝ) * δ + δ = 1 / 2 + ((j + 1 : ℕ) : ℝ) * δ := by push_cast; ring
        dsimp [δ, j] at heq hmul_le ⊢
        linarith)
  · exact Measure.map_id

/-- `e4Covariate` satisfies `IsLocallyStationaryArray` with `X = Xstat` (`U = 0`, `ρ = 2`,
`C_U = 1`). -/
theorem isLocallyStationaryArray_e4Covariate :
    IsLocallyStationaryArray e4Covariate (fun _ ↦ e4Covariate) (fun _ _ _ _ ↦ 0)
      (fun _ ↦ unitIntervalMeasure) 2 1 where
  ρ_pos := zero_lt_two
  C_U_pos := zero_lt_one
  measurable_X := measurable_e4Covariate
  measurable_Xstat _ _ := measurable_e4Covariate
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ le_rfl
  dist_le _ _ _ _ := Eventually.of_forall fun _ ↦ by simp
  integrable_rpow_U _ _ _ _ := integrable_const _
  integral_rpow_U_lt _ _ _ _ := by simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  identDistrib_Xstat _ _ T t s := by rw [map_e4Covariate_eq T t, map_e4Covariate_eq T s]

/-- The linear small-ball function `φ(h) = h` (`id`) satisfies `HasVolumetricSmallBall` on `(0, 1]`
with `c_φ = 1 / 2`. -/
theorem hasVolumetricSmallBall_e4Covariate : HasVolumetricSmallBall id 1 (1 / 2) where
  integrableOn_φ_scale _ _ := (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  c_φ_pos := by norm_num
  integral_φ_ge h _ := by
    simp only [id_eq]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun s ↦ (s ^ 2 / 2) * h
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (s * h) s := fun s _ ↦
      (((hasDerivAt_pow 2 s).div_const 2).mul_const h).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [F]

/-- `e4Covariate` satisfies `IsSmallBallProcess` around `S = {0}` with `φ(h) = h` and `h₀ = 1`. -/
theorem isSmallBallProcess_e4Covariate :
    IsSmallBallProcess (fun _ ↦ e4Covariate) (fun _ ↦ unitIntervalMeasure) {0} id (fun _ ↦ 1)
      1 1 1 1 1 where
  S_nonempty := Set.singleton_nonempty 0
  h₀_pos := zero_lt_one
  C_low_pos := zero_lt_one
  C_low_le_C_high := le_rfl
  ψ_min_pos := zero_lt_one
  ψ_min_le_ψ_max := le_rfl
  ψ_bounds _ _ := ⟨le_rfl, le_rfl⟩
  φ_pos _ hh := hh.1
  tendsto_φ_zero := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  smallBall_lower _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx]
    have hpre : {ω : ℝ | dist (0 : ℝ) (e4Covariate T t ω) ≤ h} =
        e4Covariate T t ⁻¹' Set.Icc (-h) h := by
      ext ω; simp [Real.dist_eq, abs_le]
    have hmeas : Measurable (e4Covariate T t) := measurable_e4Covariate T t
    have hprob : unitIntervalMeasure.real {ω : ℝ | dist (0 : ℝ) (e4Covariate T t ω) ≤ h} = h := by
      rw [hpre, Measure.real, ← Measure.map_apply hmeas measurableSet_Icc,
        map_e4Covariate_eq T t, Measure.restrict_apply measurableSet_Icc]
      have hint : Set.Icc (-h) h ∩ Set.Icc 0 1 = Set.Icc 0 h := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, hz2⟩, ⟨hz0, _⟩⟩ ↦ ⟨hz0, hz2⟩,
          fun ⟨hz0, hzh⟩ ↦ ⟨⟨by linarith [hh.1], hzh⟩, ⟨hz0, hzh.trans hh.2⟩⟩⟩
      rw [hint, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh.1.le]
    rw [hprob]; simp
  smallBall_upper _ _ x hx h hh T t := by
    rw [Set.mem_singleton_iff.mp hx]
    have hpre : {ω : ℝ | dist (0 : ℝ) (e4Covariate T t ω) ≤ h} =
        e4Covariate T t ⁻¹' Set.Icc (-h) h := by
      ext ω; simp [Real.dist_eq, abs_le]
    have hmeas : Measurable (e4Covariate T t) := measurable_e4Covariate T t
    have hprob : unitIntervalMeasure.real {ω : ℝ | dist (0 : ℝ) (e4Covariate T t ω) ≤ h} = h := by
      rw [hpre, Measure.real, ← Measure.map_apply hmeas measurableSet_Icc,
        map_e4Covariate_eq T t, Measure.restrict_apply measurableSet_Icc]
      have hint : Set.Icc (-h) h ∩ Set.Icc 0 1 = Set.Icc 0 h := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, hz2⟩, ⟨hz0, _⟩⟩ ↦ ⟨hz0, hz2⟩,
          fun ⟨hz0, hzh⟩ ↦ ⟨⟨by linarith [hh.1], hzh⟩, ⟨hz0, hzh.trans hh.2⟩⟩⟩
      rw [hint, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hh.1.le]
    rw [hprob]; simp

/-- `e4Bandwidth` satisfies `IsRegularBandwidth` for `φ(h) = h` (`√T * h(T)² ~ T ^ (1 / 6) → ∞`). -/
theorem isRegularBandwidth_e4Bandwidth : IsRegularBandwidth e4Bandwidth id where
  eventually_pos := Eventually.of_forall fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
  tendsto_zero :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  tendsto_rate_atTop := by
    have hbase : Tendsto (fun T : ℕ ↦ (1 / 2 : ℝ) * ((T : ℝ) + 2) ^ (1 / 6 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop 2] with T hT
    simp only [id_eq, e4Bandwidth_def]
    set M : ℝ := (T : ℝ) + 2
    have hM_pos : 0 < M := by positivity
    have hT_ge : M / 4 ≤ (T : ℝ) := by
      have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      dsimp [M]; linarith
    have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_ge : (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) ≤ √(T : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc (1 / 2 : ℝ) * √M = √(M / 4) := by rw [Real.sqrt_div hM_pos.le, hsqrt4]; ring
        _ ≤ √(T : ℝ) := Real.sqrt_le_sqrt hT_ge
    calc (1 / 2 : ℝ) * M ^ (1 / 6 : ℝ)
        = ((1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) * M ^ (-(1 / 6 : ℝ)) * M ^ (-(1 / 6 : ℝ)) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; norm_num
      _ ≤ √(T : ℝ) * M ^ (-(1 / 6 : ℝ)) * M ^ (-(1 / 6 : ℝ)) := by gcongr

/-- Although `(e4Covariate, tentTimeKernel, linearTypeIIKernel, e4Bandwidth)` satisfies
`IsLocallyStationaryArray`, `IsSymmetricTimeKernel`, `IsTypeIISpaceKernel`, `IsSmallBallProcess`,
`HasVolumetricSmallBall`, and `IsRegularBandwidth`, with midpoint rescaled time eventually inside
`interiorTimeInterval 1 (e4Bandwidth (T + 2))`, the reciprocal denominator `nwJ⁻¹` is not `O_P(1)`
in absence of a mixing condition. -/
theorem not_isAsymptoticBigOInProbability_nwJ_inv_e4Covariate :
    (∀ᶠ T in atTop,
      rescaledTime (T + 2) ⟨(T + 2) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ ∈
        interiorTimeInterval 1 (e4Bandwidth (T + 2))) ∧
    ¬ IsAsymptoticBigOInProbability (fun _ ↦ unitIntervalMeasure)
      (fun T ω ↦ (nwJ tentTimeKernel linearTypeIIKernel
        (e4Bandwidth (T + 2)) (e4Bandwidth (T + 2))
        (fun a ↦ e4Covariate (T + 2) a ω)
        (rescaledTime (T + 2) ⟨(T + 2) / 2, Nat.div_lt_self (by omega) one_lt_two⟩) 0)⁻¹)
      (fun _ ↦ 1) := by
  have hh_zero : Tendsto (fun T : ℕ ↦ e4Bandwidth (T + 2)) atTop (𝓝 0) :=
    isRegularBandwidth_e4Bandwidth.tendsto_zero.comp (tendsto_add_atTop_nat 2)
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 6,
      hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with T hT6 hh_le
    rw [mem_interiorTimeInterval_iff, one_mul]
    set N : ℕ := T + 2
    have hN8 : 8 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlo : 1 / 2 ≤ rescaledTime N ⟨N / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
      rw [rescaledTime_apply, le_div_iff₀ hN_pos]
      have : N ≤ 2 * (N / 2 + 1) := by omega
      have hcast : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) + 1 : ℝ) := by exact_mod_cast this
      linarith
    have hhi : rescaledTime N ⟨N / 2, Nat.div_lt_self (by omega) one_lt_two⟩ ≤ 5 / 8 := by
      rw [rescaledTime_apply, div_le_iff₀ hN_pos]
      have : 8 * (N / 2 + 1) ≤ 5 * N := by omega
      have hcast : 8 * ((N / 2 : ℕ) + 1 : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast this
      linarith
    exact ⟨by linarith, by linarith⟩
  · intro hbigO
    rw [isAsymptoticBigOInProbability_iff] at hbigO
    obtain ⟨C, hC_pos, hevC⟩ := hbigO (1 / 8) (by norm_num)
    have hTh2_top : Tendsto (fun T : ℕ ↦
        ((T + 2 : ℕ) : ℝ) * (e4Bandwidth (T + 2)) * (e4Bandwidth (T + 2))) atTop atTop :=
      isRegularBandwidth_e4Bandwidth.tendsto_mul_atTop.comp (tendsto_add_atTop_nat 2)
    obtain ⟨T, ⟨⟨⟨⟨hT6, hh_le⟩, hTh2_ge1⟩, hTh2_gtC⟩, htail⟩⟩ :=
      (eventually_ge_atTop 6
        |>.and (hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
        |>.and (hTh2_top.eventually_ge_atTop 1)
        |>.and (hTh2_top.eventually_gt_atTop (2 * C + 1))
        |>.and hevC).exists
    set N : ℕ := T + 2
    set hN : ℝ := e4Bandwidth N
    have hhN_pos : 0 < hN := Real.rpow_pos_of_pos (by positivity) _
    let δ : ℝ := hN / 2
    have hδ_pos : 0 < δ := half_pos hhN_pos
    let k : ℕ := ⌊1 / (2 * hN)⌋₊
    let E : Set ℝ := Set.Ico (1 / 2 : ℝ) (1 / 2 + (k : ℝ) * δ)
    have hk_le : (k : ℝ) ≤ 1 / (2 * hN) := Nat.floor_le (by positivity)
    have hkδ_le : (k : ℝ) * δ ≤ 1 / 4 := by
      calc (k : ℝ) * δ ≤ (1 / (2 * hN)) * (hN / 2) := mul_le_mul_of_nonneg_right hk_le hδ_pos.le
        _ = 1 / 4 := by field_simp; ring
    have hkδ_gt : 1 / 8 < (k : ℝ) * δ := by
      have hfl : 1 / (2 * hN) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have hmul := mul_lt_mul_of_pos_right hfl hδ_pos
      have h1 : (1 / (2 * hN) - 1) * (hN / 2) = 1 / 4 - hN / 2 := by field_simp; ring
      dsimp [δ] at hmul ⊢
      linarith
    have hk_lt_N2 : N / 2 + k < N := by
      have hk_real : (k : ℝ) ≤ (N : ℝ) / 8 := by
        calc (k : ℝ) ≤ 1 / (2 * hN) := hk_le
          _ ≤ ((N : ℝ) * hN * hN) / (2 * hN) :=
              div_le_div_of_nonneg_right hTh2_ge1 (by positivity)
          _ = (N : ℝ) * hN / 2 := by field_simp
          _ ≤ (N : ℝ) * (1 / 4) / 2 := by gcongr
          _ = (N : ℝ) / 8 := by ring
      have hk_nat : 8 * k ≤ N := by exact_mod_cast (by linarith : 8 * (k : ℝ) ≤ (N : ℝ))
      omega
    have hE_meas : (1 / 8 : ℝ) ≤ unitIntervalMeasure.real E := by
      have hsubIcc : E ⊆ Set.Icc 0 1 := fun ω hω ↦ ⟨by linarith [hω.1], by linarith [hω.2]⟩
      rw [Measure.real, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.mpr hsubIcc, Real.volume_Ico,
        show 1 / 2 + (k : ℝ) * δ - 1 / 2 = (k : ℝ) * δ by ring,
        ENNReal.toReal_ofReal (by linarith)]
      linarith
    let t0 : Fin N := ⟨N / 2, Nat.div_lt_self (by omega) one_lt_two⟩
    have hE_sub : E ⊆ {ω : ℝ | C * |(1 : ℝ)| <
        |(nwJ tentTimeKernel linearTypeIIKernel hN hN
          (fun a ↦ e4Covariate N a ω) (rescaledTime N t0) 0)⁻¹|} := by
      intro ω hω
      have hω0 : 0 ≤ (ω - 1 / 2) / δ := div_nonneg (by linarith [hω.1]) hδ_pos.le
      have hωk : (ω - 1 / 2) / δ < (k : ℝ) := (div_lt_iff₀ hδ_pos).mpr (by linarith [hω.2])
      have hk_pos : 0 < k := by
        by_contra hk0; push Not at hk0
        have hk_eq0 : k = 0 := Nat.le_zero.mp hk0
        simp [hk_eq0] at hkδ_gt; linarith
      let j₀ : ℕ := ⌊(ω - 1 / 2) / δ⌋₊
      have hj₀_lt : j₀ < k := (Nat.floor_lt hω0).mpr hωk
      let a₀ : Fin N := ⟨N / 2 + j₀, by omega⟩
      have hω_a₀ : ω ∈ Set.Ico (1 / 2 + (j₀ : ℝ) * δ) (1 / 2 + (j₀ : ℝ) * δ + δ) := by
        have h1 := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hω0)
        have h2 := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((ω - 1 / 2) / δ))
        exact ⟨by linarith, by linarith⟩
      have hX_a₀ : e4Covariate N a₀ ω = ω - (1 / 2 + (j₀ : ℝ) * δ) := by
        have hk_eq : k = ⌊1 / (2 * e4Bandwidth N)⌋₊ := rfl
        have hc : N / 2 ≤ a₀.1 ∧ a₀.1 < N / 2 + ⌊1 / (2 * e4Bandwidth N)⌋₊ ∧
            e4Bandwidth N ≤ 1 / 4 :=
          ⟨by dsimp [a₀]; omega, by rw [← hk_eq]; dsimp [a₀]; omega, hh_le⟩
        have hsub_eq : a₀.1 - N / 2 = j₀ := by dsimp [a₀]; omega
        have hnot1 : ω ∉ Set.Ico 0 (e4Bandwidth N / 2) := fun hm ↦ by
          have : e4Bandwidth N / 2 ≤ 1 / 8 := by linarith [hh_le]
          linarith [hm.2, hω.1]
        have hmem2 : ω ∈ Set.Ico (1 / 2 + (j₀ : ℝ) * (e4Bandwidth N / 2))
            (1 / 2 + (j₀ : ℝ) * (e4Bandwidth N / 2) + e4Bandwidth N / 2) := hω_a₀
        rw [e4Covariate_def, ite_eq_left_iff.mpr (fun h ↦ (h hc).elim), hsub_eq, swapIntervals_def]
        simp only [hnot1, hmem2, ↓reduceIte]
        rfl
      have hterm_pos : 0 < scaledKernel tentTimeKernel hN (rescaledTime N t0 - rescaledTime N a₀) *
          scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a₀ ω)) := by
        have ht_diff : |rescaledTime N t0 - rescaledTime N a₀| / hN < 1 := by
          rw [rescaledTime_sub_rescaledTime]
          have hval : (t0 : ℝ) - (a₀ : ℝ) = -(j₀ : ℝ) := by
            dsimp [t0, a₀]; push_cast; ring
          rw [hval, neg_div, abs_neg, abs_of_nonneg (by positivity), div_div]
          calc (j₀ : ℝ) / ((N : ℝ) * hN) < (k : ℝ) / ((N : ℝ) * hN) :=
                div_lt_div_of_pos_right (by exact_mod_cast hj₀_lt) (by positivity)
            _ ≤ (1 / (2 * hN)) / ((N : ℝ) * hN) :=
                div_le_div_of_nonneg_right hk_le (by positivity)
            _ = 1 / (2 * ((N : ℝ) * hN * hN)) := by field_simp
            _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
            _ < 1 := by norm_num
        have hK1_pos : 0 < scaledKernel tentTimeKernel hN
            (rescaledTime N t0 - rescaledTime N a₀) := by
          rw [scaledKernel_apply, tentTimeKernel_apply, abs_div, abs_of_pos hhN_pos]
          exact lt_max_of_lt_right (by linarith)
        have hX_mem : dist (0 : ℝ) (e4Covariate N a₀ ω) / hN ∈ Set.Icc (0 : ℝ) 1 ∧
            dist (0 : ℝ) (e4Covariate N a₀ ω) / hN < 1 / 2 := by
          rw [hX_a₀, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hω_a₀.1])]
          have hlt_half : (ω - (1 / 2 + (j₀ : ℝ) * δ)) / hN < 1 / 2 := by
            rw [div_lt_iff₀ hhN_pos]
            dsimp [δ] at hω_a₀ ⊢
            linarith [hω_a₀.2]
          exact ⟨⟨div_nonneg (by linarith [hω_a₀.1]) hhN_pos.le, by linarith⟩, hlt_half⟩
        have hK2_pos : 0 < scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a₀ ω)) := by
          rw [scaledKernel_apply, linearTypeIIKernel_apply]
          simp only [hX_mem.1, ↓reduceIte]
          linarith [hX_mem.2]
        exact mul_pos hK1_pos hK2_pos
      have hterm_le2 : scaledKernel tentTimeKernel hN (rescaledTime N t0 - rescaledTime N a₀) *
          scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a₀ ω)) ≤ 2 := by
        have h1 : tentTimeKernel ((rescaledTime N t0 - rescaledTime N a₀) / hN) ≤ 1 := by
          have := isSymmetricTimeKernel_tentTimeKernel.le_mul
            ((rescaledTime N t0 - rescaledTime N a₀) / hN)
          linarith
        have h2 : linearTypeIIKernel (dist 0 (e4Covariate N a₀ ω) / hN) ≤ 2 := by
          have := isTypeIISpaceKernel_linearTypeIIKernel.le_at_zero
            (dist 0 (e4Covariate N a₀ ω) / hN)
          simpa [linearTypeIIKernel_apply] using this
        have h1nn := isSymmetricTimeKernel_tentTimeKernel.nonneg
          ((rescaledTime N t0 - rescaledTime N a₀) / hN)
        have h2nn := isTypeIISpaceKernel_linearTypeIIKernel.nonneg
          (dist 0 (e4Covariate N a₀ ω) / hN)
        change tentTimeKernel _ * linearTypeIIKernel _ ≤ 2
        nlinarith
      have hother_zero : ∀ a : Fin N, a ≠ a₀ →
          scaledKernel tentTimeKernel hN (rescaledTime N t0 - rescaledTime N a) *
            scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a ω)) = 0 := by
        intro a ha_ne
        have hXa : e4Covariate N a ω = ω := by
          rw [e4Covariate_def]
          split_ifs with hc
          · have hj_ne : a.1 - N / 2 ≠ j₀ := fun heq ↦ ha_ne (Fin.ext (by
              dsimp [a₀]; omega))
            have hnot1 : ω ∉ Set.Ico 0 δ := fun hm ↦ by
              have : δ ≤ 1 / 8 := by dsimp [δ]; linarith
              linarith [hm.2, hω.1]
            have hnot2 : ω ∉ Set.Ico (1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * δ)
                (1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * δ + δ) := fun hm ↦ by
              rcases lt_or_gt_of_ne hj_ne with hlt | hgt
              · have hle : ((a.1 - N / 2 : ℕ) : ℝ) + 1 ≤ (j₀ : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt hlt
                have : 1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * δ + δ ≤ 1 / 2 + (j₀ : ℝ) * δ := by
                  nlinarith
                linarith [hm.2, hω_a₀.1]
              · have hle : (j₀ : ℝ) + 1 ≤ ((a.1 - N / 2 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt hgt
                have : 1 / 2 + (j₀ : ℝ) * δ + δ ≤ 1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * δ := by
                  nlinarith
                linarith [hω_a₀.2, hm.1]
            simp only [swapIntervals_def,
              show ω ∉ Set.Ico 0 (e4Bandwidth N / 2) from hnot1,
              show ω ∉ Set.Ico (1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * (e4Bandwidth N / 2))
                (1 / 2 + ((a.1 - N / 2 : ℕ) : ℝ) * (e4Bandwidth N / 2) + e4Bandwidth N / 2)
                from hnot2, ↓reduceIte]
          · rfl
        have hK2_0 : scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a ω)) = 0 := by
          rw [hXa, scaledKernel_apply, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg (by linarith [hω.1])]
          apply isTypeIISpaceKernel_linearTypeIIKernel.support_subset
          intro hm
          have hgt1 : 1 < ω / hN := (one_lt_div hhN_pos).mpr (by linarith [hω.1])
          exact not_le_of_gt hgt1 hm.2
        rw [hK2_0, mul_zero]
      have hsum_eq : nwDenomSum tentTimeKernel linearTypeIIKernel hN
          (fun a ↦ e4Covariate N a ω) (rescaledTime N t0) 0 =
          scaledKernel tentTimeKernel hN (rescaledTime N t0 - rescaledTime N a₀) *
            scaledKernel linearTypeIIKernel hN (dist 0 (e4Covariate N a₀ ω)) := by
        rw [nwDenomSum_def]
        exact Finset.sum_eq_single a₀ (fun a _ ha ↦ hother_zero a ha)
          (fun hnot ↦ (hnot (Finset.mem_univ a₀)).elim)
      have hJ_pos : 0 < nwJ tentTimeKernel linearTypeIIKernel hN hN
          (fun a ↦ e4Covariate N a ω) (rescaledTime N t0) 0 := by
        rw [nwJ_def, hsum_eq]
        exact mul_pos (by positivity) hterm_pos
      have hJ_le : nwJ tentTimeKernel linearTypeIIKernel hN hN
          (fun a ↦ e4Covariate N a ω) (rescaledTime N t0) 0 ≤ 2 / ((N : ℝ) * hN * hN) := by
        rw [nwJ_def, hsum_eq, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hterm_le2 (by positivity)
      simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_inv, abs_of_pos hJ_pos]
      have hinv_ge : ((N : ℝ) * hN * hN) / 2 ≤
          (nwJ tentTimeKernel linearTypeIIKernel hN hN
            (fun a ↦ e4Covariate N a ω) (rescaledTime N t0) 0)⁻¹ := by
        rw [show ((N : ℝ) * hN * hN) / 2 = (2 / ((N : ℝ) * hN * hN))⁻¹ by field_simp]
        exact inv_anti₀ hJ_pos hJ_le
      linarith
    have hmeas_ge := hE_meas.trans (measureReal_mono hE_sub)
    linarith

end Papers.arxiv_2504_06453

end
