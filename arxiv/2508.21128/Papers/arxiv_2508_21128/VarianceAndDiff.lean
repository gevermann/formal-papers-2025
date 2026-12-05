module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.Model
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Variance Estimation Bound and Lag-Differenced Sequence Properties

This module formalizes Proposition 1 and Lemma 1 of the STAD paper (`arXiv:2508.21128v1`), under
standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2508_21128.stdNormalIQR_pos`: positivity of the standard normal IQR.
- `Papers.arxiv_2508_21128.varianceLowerConst`,
  `Papers.arxiv_2508_21128.varianceUpperConst`: explicit constants `0 < C₄ ≤ 1` and `1 ≤ C₅`.
- `Papers.arxiv_2508_21128.varianceGridRadius`,
  `Papers.arxiv_2508_21128.varianceFailFactor`: grid radius and prefactor for Proposition 1.
- `Papers.arxiv_2508_21128.proposition_varianceEstimate_bound`,
  `Papers.arxiv_2508_21128.proposition_varianceEstimate`,
  `Papers.arxiv_2508_21128.proposition_varianceEstimate_exists`: finite-sample concentration and
  asymptotic consistency of the first-difference IQR scale estimator `iqrScaleEstimate`.
- `Papers.arxiv_2508_21128.diffAnomalyPartition`,
  `Papers.arxiv_2508_21128.diffAnomalyMu`,
  `Papers.arxiv_2508_21128.diffTrendPolyCoeffs`,
  `Papers.arxiv_2508_21128.diffCovMatrix`: differenced anomaly partition, magnitudes,
  reduced-degree trend polynomial coefficients, and tridiagonal Toeplitz covariance matrix.
- `Papers.arxiv_2508_21128.diffVec_seasonVector`,
  `Papers.arxiv_2508_21128.diffVec_trendDesignMatrix`,
  `Papers.arxiv_2508_21128.diffVec_anomalySignal`,
  `Papers.arxiv_2508_21128.segmentLengthTrendAssump_diffAnomalyPartition`,
  `Papers.arxiv_2508_21128.anomalyLengthTrendAssump_diffAnomalyPartition`,
  `Papers.arxiv_2508_21128.hasLaw_diffNoise`,
  `Papers.arxiv_2508_21128.lemma_differencedSequence`: componentwise decomposition,
  assumption transfer (under `(max 2 (Q + 1)) * D ≤ n`), and multivariate Gaussian law of `ε_D`.
-/

public section

namespace Papers.arxiv_2508_21128

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal Topology

/-! ### Part 1: Variance Estimator Bounds (`Proposition 1`) -/

section VarianceEstimate

/-- The interquartile range of the standard Gaussian distribution is strictly positive. -/
lemma stdNormalIQR_pos : 0 < stdNormalIQR := by
  rw [stdNormalIQR_def,
    TauCeti.Probability.quantile_gaussianReal_zero_one (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo 0 1),
    TauCeti.Probability.quantile_gaussianReal_zero_one (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo 0 1),
    show (2 * (3 / 4 : ℝ) - 1) = (1 / 2 : ℝ) by norm_num,
    show (2 * (1 / 4 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.erfInv_neg]
  have herf : 0 < Real.erfInv (1 / 2 : ℝ) := Real.erfInv_pos_iff.mpr (by norm_num)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Explicit lower-bound constant `0 < C₄ ≤ 1` for `iqrScaleEstimate`. -/
noncomputable def varianceLowerConst : ℝ := min (Real.sqrt 2 / (16 * stdNormalIQR)) 1

lemma varianceLowerConst_def :
    varianceLowerConst = min (Real.sqrt 2 / (16 * stdNormalIQR)) 1 := by rfl

lemma varianceLowerConst_pos : 0 < varianceLowerConst := by
  rw [varianceLowerConst_def]
  exact lt_min (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (mul_pos (by norm_num) stdNormalIQR_pos)) one_pos

lemma varianceLowerConst_le_one : varianceLowerConst ≤ 1 := min_le_right _ _

/-- Explicit upper-bound constant `1 ≤ C₅` for `iqrScaleEstimate`, depending only on `C₂`. -/
noncomputable def varianceUpperConst (C₂ : ℝ) : ℝ :=
  max (Real.sqrt 2 * (2 * C₂ + 6) / stdNormalIQR) 1

lemma varianceUpperConst_def (C₂ : ℝ) :
    varianceUpperConst C₂ = max (Real.sqrt 2 * (2 * C₂ + 6) / stdNormalIQR) 1 := by rfl

lemma one_le_varianceUpperConst (C₂ : ℝ) : 1 ≤ varianceUpperConst C₂ := le_max_right _ _

lemma varianceUpperConst_pos (C₂ : ℝ) : 0 < varianceUpperConst C₂ :=
  lt_of_lt_of_le one_pos (one_le_varianceUpperConst C₂)

/-- Half-count of covering grid intervals around zero used in the IQR lower bound. -/
noncomputable def varianceGridRadius (C₂ : ℝ) : ℕ := Nat.ceil (16 * (2 * C₂ + 6)) + 1

lemma varianceGridRadius_def (C₂ : ℝ) :
    varianceGridRadius C₂ = Nat.ceil (16 * (2 * C₂ + 6)) + 1 := by rfl

/-- Constant prefactor `(4 * M + 6)` in the exponential concentration bound of Proposition 1. -/
noncomputable def varianceFailFactor (C₂ : ℝ) : ℝ := 4 * (varianceGridRadius C₂ : ℝ) + 6

lemma varianceFailFactor_def (C₂ : ℝ) :
    varianceFailFactor C₂ = 4 * (varianceGridRadius C₂ : ℝ) + 6 := by rfl

lemma varianceFailFactor_pos (C₂ : ℝ) : 0 < varianceFailFactor C₂ := by
  rw [varianceFailFactor_def]; positivity

private lemma count_jumpIndices_le {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) :
    (Finset.univ.filter fun i : Fin (n - 1) ↦
      A.signal μ ⟨i.1 + 1, by omega⟩ ≠ A.signal μ ⟨i.1, by omega⟩).card ≤ 2 * A.K := by
  classical
  let atVal : ℕ → Finset (Fin (n - 1)) := fun t ↦ Finset.univ.filter fun i ↦ i.1 + 1 = t
  let cover : Finset (Fin (n - 1)) :=
    Finset.univ.biUnion fun k : Fin A.K ↦ atVal (A.start k) ∪ atVal (A.stop k)
  have hsub : (Finset.univ.filter fun i : Fin (n - 1) ↦
      A.signal μ ⟨i.1 + 1, by omega⟩ ≠ A.signal μ ⟨i.1, by omega⟩) ⊆ cover := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnot; apply hi; rw [AnomalyPartition.signal_def, AnomalyPartition.signal_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cover, atVal, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, not_exists, not_or] at hnot
    have hne := hnot k; have hlt := A.lt_of k
    simp only [show (A.start k ≤ i.1 + 1 ∧ i.1 + 1 < A.stop k) ↔
      (A.start k ≤ i.1 ∧ i.1 < A.stop k) by omega]
  have hcard1 : ∀ t, (atVal t).card ≤ 1 := fun t ↦ Finset.card_le_one.mpr fun _ ha _ hb ↦ by
    simp only [atVal, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega)
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ k : Fin A.K, (atVal (A.start k) ∪ atVal (A.stop k)).card
      ≤ ∑ _k : Fin A.K, (1 + 1) := Finset.sum_le_sum fun k _ ↦
        (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard1 _) (hcard1 _))
    _ = 2 * A.K := by simp [Nat.mul_comm]

private lemma hasLaw_stdGaussian_of_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n) (i : Fin n) :
    HasLaw (fun ω ↦ model.ε ω i / model.σ₀) (gaussianReal 0 1) P := by
  convert gaussianReal_div_const (model.hlaw i) model.σ₀ using 2
  · norm_num
  · have hne : (⟨model.σ₀ ^ 2, sq_nonneg model.σ₀⟩ : ℝ≥0) ≠ 0 := fun h ↦
      pow_ne_zero 2 model.hσ₀.ne' (congrArg NNReal.toReal h)
    exact (div_self hne).symm

private lemma hasLaw_diff_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (model : STADNoiseModel P n) {i j : Fin n} (hij : i ≠ j) :
    HasLaw (fun ω ↦ (model.ε ω i - model.ε ω j) / (Real.sqrt 2 * model.σ₀))
      (gaussianReal 0 1) P := by
  have hprod : HasLaw (fun ω ↦ (model.ε ω i / model.σ₀, model.ε ω j / model.σ₀))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_stdGaussian_of_noise model i)
      (hasLaw_stdGaussian_of_noise model j)).mp
      ((model.hindep.indepFun hij).comp (measurable_div_const model.σ₀)
        (measurable_div_const model.σ₀))
  have hab : (1 / Real.sqrt 2) ^ 2 + (-(1 / Real.sqrt 2)) ^ 2 = 1 := by
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlin : HasLaw (fun p : ℝ × ℝ ↦ (1 / Real.sqrt 2) * p.1 + (-(1 / Real.sqrt 2)) * p.2)
      (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_linear_combination _ _ hab⟩
  convert hlin.fun_comp hprod using 1
  ext ω; have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [model.hσ₀.ne', hs2]; ring

private lemma iIndepFun_pair_of_injective {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n)
    (idx : ι → Bool → Fin n) (hidx : Function.Injective (Function.uncurry idx))
    (φ : ι → ℝ → ℝ → ℝ) (hφ : ∀ r, Measurable (Function.uncurry (φ r))) :
    iIndepFun (fun r ω ↦ φ r (model.ε ω (idx r false)) (model.ε ω (idx r true))) P := by
  let piSet : ι → Set (Set Ω) := fun r ↦ {S | ∃ A B : Set ℝ, MeasurableSet A ∧
    MeasurableSet B ∧ S = (fun ω ↦ model.ε ω (idx r false)) ⁻¹' A ∩
      (fun ω ↦ model.ε ω (idx r true)) ⁻¹' B}
  have hpi : ∀ r, IsPiSystem (piSet r) := by
    rintro r _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂,
      by ext; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
  let mPair : ι → MeasurableSpace Ω := fun r ↦
    MeasurableSpace.comap (fun ω ↦ (model.ε ω (idx r false), model.ε ω (idx r true)))
      inferInstance
  have hle_gen : ∀ r, mPair r ≤ MeasurableSpace.generateFrom (piSet r) := fun r ↦ by
    rw [show mPair r = MeasurableSpace.comap (fun ω ↦ model.ε ω (idx r false)) inferInstance ⊔
        MeasurableSpace.comap (fun ω ↦ model.ε ω (idx r true)) inferInstance from by
      change MeasurableSpace.comap
        (fun ω ↦ (model.ε ω (idx r false), model.ε ω (idx r true)))
        (MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd _) = _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl]
    exact sup_le
      (fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by ext; simp⟩)
      (fun _ ⟨B, hB, hEq⟩ ↦ hEq ▸ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext; simp⟩)
  have hgen_le : ∀ r, MeasurableSpace.generateFrom (piSet r) ≤ ‹MeasurableSpace Ω› := fun r ↦
    MeasurableSpace.generateFrom_le fun _ ⟨_, _, hA, hB, hEq⟩ ↦
      hEq ▸ ((model.hmeas _ hA).inter (model.hmeas _ hB))
  have hind_pair_eps : iIndepFun (fun p : ι × Bool ↦ fun ω ↦ model.ε ω (idx p.1 p.2)) P :=
    model.hindep.precomp hidx
  have hind_sets : iIndepSets piSet P := by
    intro S s hs; simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    choose A B hA hB hs_eq using fun r (hr : r ∈ S) ↦ hs r hr
    classical
    let f : ι × Bool → Set Ω := fun p ↦ if hp : p.1 ∈ S then
      (fun ω ↦ model.ε ω (idx p.1 p.2)) ⁻¹' (if p.2 then B p.1 hp else A p.1 hp) else Set.univ
    have hf_meas : ∀ p ∈ S ×ˢ (Finset.univ : Finset Bool), MeasurableSet[
        (inferInstance : MeasurableSpace ℝ).comap (fun ω ↦ model.ε ω (idx p.1 p.2))] (f p) :=
      fun p hp ↦ by
        have hpS : p.1 ∈ S := (Finset.mem_product.mp hp).1; simp only [f, hpS, ↓reduceDIte]
        cases p.2 <;> [exact ⟨A p.1 hpS, hA p.1 hpS, rfl⟩; exact ⟨B p.1 hpS, hB p.1 hpS, rfl⟩]
    have hinter_eq : (⋂ r ∈ S, s r) = ⋂ p ∈ S ×ˢ (Finset.univ : Finset Bool), f p := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, f]
      refine ⟨fun h p hp ↦ ?_, fun h r hr ↦ ?_⟩
      · simp only [hp, ↓reduceDIte]; have hsr := hs_eq p.1 hp ▸ h p.1 hp
        cases hp2 : p.2 <;> [simpa [hp2] using hsr.1; simpa [hp2] using hsr.2]
      · rw [hs_eq r hr]
        exact ⟨by simpa [hr] using h (r, false) hr, by simpa [hr] using h (r, true) hr⟩
    rw [hinter_eq, hind_pair_eps.meas_biInter hf_meas, Finset.prod_product,
      show (∏ r ∈ S, ∏ b : Bool, P (f (r, b))) = ∏ r ∈ S, (P (f (r, false)) * P (f (r, true)))
        from Finset.prod_congr rfl fun _ _ ↦ by simp [mul_comm]]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hind2 := (hind_pair_eps.indepFun (by simp : (r, false) ≠ (r, true))).meas_inter
      ⟨A r hr, hA r hr, rfl⟩ ⟨B r hr, hB r hr, rfl⟩
    dsimp only at hind2
    rw [hs_eq r hr, show f (r, false) = (fun ω ↦ model.ε ω (idx r false)) ⁻¹' A r hr by
      simp [f, hr], show f (r, true) = (fun ω ↦ model.ε ω (idx r true)) ⁻¹' B r hr by
      simp [f, hr]]
    exact hind2.symm
  have hind_pair : iIndepFun (fun r ω ↦ (model.ε ω (idx r false), model.ε ω (idx r true))) P :=
    iIndep_of_iIndep_of_le (iIndepSets.iIndep hgen_le piSet hpi (fun _ ↦ rfl) hind_sets) hle_gen
  exact hind_pair.comp (fun r ↦ Function.uncurry (φ r)) hφ

private lemma gaussianReal_zero_one_Ioi_four_lt :
    (gaussianReal 0 1).real (Set.Ioi 4) < 1 / 10 := by
  have hcomb : (gaussianReal 0 1).real (Set.Ioi (4 : ℝ)) ≤ Real.exp (-8 : ℝ) := by
    refine (measureReal_mono (Set.Ioi_subset_Ici_self (a := (4 : ℝ)))).trans
      ((measure_ge_le_exp_mul_mgf 4 (by norm_num)
        (integrable_exp_mul_gaussianReal 4)).trans_eq ?_)
    rw [mgf_fun_id_gaussianReal, NNReal.coe_one, ← Real.exp_add]; ring_nf
  have hexp4 : (5 : ℝ) < Real.exp 4 := by
    linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hexp_inv : Real.exp (-8 : ℝ) < 1 / 25 := by
    have hsq : (25 : ℝ) < Real.exp 4 * Real.exp 4 := by nlinarith
    rw [show (-8 : ℝ) = -(4 + 4) by norm_num, Real.exp_neg, Real.exp_add, inv_eq_one_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma gaussianReal_zero_one_Iio_neg_four_lt :
    (gaussianReal 0 1).real (Set.Iio (-4)) < 1 / 10 := by
  have h1 := measureReal_mono (μ := gaussianReal 0 1) (Set.Iio_subset_Iic_self (a := (-4 : ℝ)))
  have hsym : (gaussianReal 0 1).real (Set.Iic (-4 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (4 : ℝ)) := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith [gaussianReal_zero_one_Ioi_four_lt]

private lemma gaussianReal_zero_one_Icc_bound {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ Real.sqrt 2 / 8) :
    (gaussianReal 0 1).real (Set.Icc a b) < 1 / 12 := by
  have hmeas : (gaussianReal 0 1).real (Set.Icc a b) = ∫ t in a..b, gaussianPDFReal 0 1 t := by
    have hcdf := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab
      Set.Ioo_subset_Icc_self Set.Subset.rfl
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] at hcdf
    rw [hcdf, TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one,
      TauCeti.Probability.intervalIntegral_gaussianPDFReal]
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  have hmono : ∫ t in a..b, gaussianPDFReal 0 1 t ≤ (b - a) * (Real.sqrt (2 * π))⁻¹ := by
    refine (intervalIntegral.integral_mono_on hab
      (integrable_gaussianPDFReal 0 1).intervalIntegrable intervalIntegrable_const
      fun t _ ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hspipos : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hbound : (b - a) * (Real.sqrt (2 * π))⁻¹ ≤ (1 / 8 : ℝ) * (Real.sqrt π)⁻¹ :=
    (mul_le_mul_of_nonneg_right hlen (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (by
      rw [Real.sqrt_mul (by norm_num) π, mul_inv]; field_simp [hs2pos.ne', hspipos.ne'])
  have hsqrt_pi : (3 : ℝ) / 2 < Real.sqrt π := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three] : (9 / 4 : ℝ) < π)
    rwa [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have hinv : (Real.sqrt π)⁻¹ < 2 / 3 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hspipos (by norm_num)]; linarith
  linarith

private lemma bernoulli_sum_hoeffding {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : iIndepFun (fun i ω ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {p t : ℝ} (hp : ∀ i ∈ s, P.real (E i) ≤ p) (ht : 0 ≤ t - (s.card : ℝ) * p) :
    P.real {ω | t ≤ ∑ i ∈ s, (E i).indicator (fun _ ↦ (1 : ℝ)) ω} ≤
      Real.exp (-(2 * (t - (s.card : ℝ) * p) ^ 2 / (s.card : ℝ))) := by
  let X : ι → Ω → ℝ := fun i ω ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hsubG : ∀ i ∈ s,
      HasSubgaussianMGF (fun ω ↦ X i ω - P[X i]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun i _ ↦
    hasSubgaussianMGF_of_mem_Icc (measurable_const.indicator (hE i)).aemeasurable <|
      Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E i <;> simp [X, hω]
  have hind_cent : iIndepFun (fun i ω ↦ X i ω - P[X i]) P :=
    (hind.comp (fun i x ↦ x - P[X i]) fun _ ↦ by fun_prop :
      iIndepFun (fun i ↦ (fun x ↦ x - P[X i]) ∘ fun ω ↦ X i ω) P)
  have hsubset :
      {ω | t ≤ ∑ i ∈ s, X i ω} ⊆ {ω | t - (s.card : ℝ) * p ≤ ∑ i ∈ s, (X i ω - P[X i])} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; rw [Finset.sum_sub_distrib]
    have hsum_le : ∑ i ∈ s, P[X i] ≤ (s.card : ℝ) * p :=
      (Finset.sum_le_sum fun i hi ↦ (integral_indicator_one (hE i)).symm ▸ hp i hi).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    linarith
  refine (measureReal_mono hsubset).trans
    ((HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_cent hsubG ht).trans_eq ?_)
  have hsumc : (↑(∑ _i ∈ s, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) : ℝ) = (s.card : ℝ) / 4 := by
    simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, sub_zero,
      nnNorm_one, NNReal.coe_one]; norm_num [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsumc]; congr 1; ring

private def evenIdx (m : ℕ) (r : Fin ((m + 1) / 2)) : Fin m := ⟨2 * r.1, by omega⟩

private def oddIdx (m : ℕ) (r : Fin (m / 2)) : Fin m := ⟨2 * r.1 + 1, by omega⟩

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun := Sum.elim (evenIdx m) (oddIdx m)
  invFun i := if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    rcases x with r | r
    · simp only [Sum.elim_inl, evenIdx, Nat.mul_mod_right, ↓reduceDIte, Sum.inl.injEq,
        Fin.ext_iff]; omega
    · simp only [Sum.elim_inr, oddIdx, show (2 * r.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte,
        Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv i := by
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl, evenIdx, Fin.ext_iff]; omega
    · simp only [h, ↓reduceDIte, Sum.elim_inr, oddIdx, Fin.ext_iff]; omega

private lemma exists_nat_mem_unit_cover (k : ℕ) (a u : ℝ) (ha : a ≤ u)
    (hb : u ≤ a + (k : ℝ) + 1) :
    ∃ j : ℕ, j ≤ k ∧ a + (j : ℝ) ≤ u ∧ u ≤ a + (j : ℝ) + 1 := by
  induction k with
  | zero => refine ⟨0, le_rfl, by simpa using ha, by simpa using hb⟩
  | succ k ih =>
    rcases le_or_gt u (a + (k : ℝ) + 1) with hle | hgt
    · obtain ⟨j, hjle, hjl, hjr⟩ := ih hle; exact ⟨j, hjle.trans (Nat.le_succ k), hjl, hjr⟩
    · exact ⟨k + 1, le_rfl, by push_cast; linarith, by push_cast at hb ⊢; linarith⟩

private lemma exists_grid_cover {C₂ σ₀ x : ℝ} (hσ₀ : 0 < σ₀)
    (hx_lo : -(2 * C₂ + 6) * σ₀ ≤ x) (hx_hi : x ≤ (2 * C₂ + 6) * σ₀) :
    ∃ j : Fin (2 * varianceGridRadius C₂ + 1),
      let c : ℝ := ((j.1 : ℝ) - (varianceGridRadius C₂ : ℝ)) * (2 * (1 / 16 : ℝ) * σ₀)
      c - (1 / 16 : ℝ) * σ₀ ≤ x ∧ x ≤ c + (1 / 16 : ℝ) * σ₀ := by
  let M : ℕ := varianceGridRadius C₂
  have hM : 2 * C₂ + 6 ≤ (M : ℝ) * (1 / 16 : ℝ) := by
    have := Nat.le_ceil (16 * (2 * C₂ + 6))
    have : (M : ℝ) = (Nat.ceil (16 * (2 * C₂ + 6)) : ℝ) + 1 := by
      simp [M, varianceGridRadius_def]
    linarith
  let step : ℝ := 2 * (1 / 16 : ℝ) * σ₀
  have hstep : 0 < step := by positivity
  have hu_lo : -(M : ℝ) - 1 / 2 ≤ x / step := by
    rw [le_div_iff₀ hstep, show (-(M : ℝ) - 1 / 2) * step =
      -((M : ℝ) * (1 / 8 : ℝ) + (1 / 16 : ℝ)) * σ₀ by dsimp [step]; ring]; nlinarith
  have hu_hi : x / step ≤ -(M : ℝ) - 1 / 2 + ((2 * M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hstep, show (-(M : ℝ) - 1 / 2 + ((2 * M : ℕ) : ℝ) + 1) * step =
      ((M : ℝ) * (1 / 8 : ℝ) + (1 / 16 : ℝ)) * σ₀ by dsimp [step]; push_cast; ring]; nlinarith
  obtain ⟨j, hjle, hjl, hjr⟩ := exists_nat_mem_unit_cover (2 * M) (-(M : ℝ) - 1 / 2) _ hu_lo hu_hi
  have hustep : (x / step) * step = x := div_mul_cancel₀ x hstep.ne'
  refine ⟨⟨j, Nat.lt_succ_of_le hjle⟩, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hjl hstep.le
    dsimp only [M, step] at this hustep ⊢; rw [hustep] at this; linarith
  · have := mul_le_mul_of_nonneg_right hjr hstep.le
    dsimp only [M, step] at this hustep ⊢; rw [hustep] at this; linarith

private lemma half_pair_hoeffding {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m mHalf : ℕ} (model : STADNoiseModel P n)
    (hm_pos : 0 < m) (hmHalf_le : mHalf ≤ m)
    (jumpSet : Finset (Fin m)) (E : Fin m → Set Ω) (hE_meas : ∀ i : Fin m, MeasurableSet (E i))
    (halfIdx : Fin mHalf → Fin m)
    (idx : Fin mHalf → Bool → Fin n) (hidx : Function.Injective (Function.uncurry idx))
    (hE_pair : ∀ r : Fin mHalf, ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
      E (halfIdx r) = (fun ω ↦ (model.ε ω (idx r false), model.ε ω (idx r true))) ⁻¹' S)
    {p tHalf : ℝ} (hp_nonneg : 0 ≤ p) (hp : ∀ i : Fin m, i ∉ jumpSet → P.real (E i) ≤ p)
    (hgap : (m : ℝ) / 20 ≤ tHalf - (mHalf : ℝ) * p) :
    P.real {ω | tHalf ≤ ∑ r ∈ Finset.univ.filter (fun r ↦ halfIdx r ∉ jumpSet),
      (E (halfIdx r)).indicator (fun _ ↦ (1 : ℝ)) ω} ≤ Real.exp (-((m : ℝ) / 200)) := by
  classical
  let sH := Finset.univ.filter fun r : Fin mHalf ↦ halfIdx r ∉ jumpSet
  have hInd : iIndepFun (fun r : Fin mHalf ↦ fun ω ↦
      (E (halfIdx r)).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    let φ : Fin mHalf → ℝ → ℝ → ℝ := fun r x y ↦
      if (x, y) ∈ Classical.choose (hE_pair r) then 1 else 0
    have hφ : ∀ r, Measurable (Function.uncurry (φ r)) := fun r ↦
      measurable_const.indicator (Classical.choose_spec (hE_pair r)).1
    have hind := iIndepFun_pair_of_injective model idx hidx φ hφ
    have hfun : (fun r ω ↦ (E (halfIdx r)).indicator (fun _ ↦ (1 : ℝ)) ω) =
        fun r ω ↦ φ r (model.ε ω (idx r false)) (model.ε ω (idx r true)) := by
      funext r ω
      have hmem : ω ∈ E (halfIdx r) ↔
          (model.ε ω (idx r false), model.ε ω (idx r true)) ∈ Classical.choose (hE_pair r) :=
        Iff.of_eq (congrArg (ω ∈ ·) (Classical.choose_spec (hE_pair r)).2)
      by_cases h : ω ∈ E (halfIdx r) <;> [simp [h, φ, hmem.mp h]; simp [h, φ, mt hmem.mpr h]]
    rwa [hfun]
  rcases Nat.eq_zero_or_pos sH.card with h0 | hpos
  · have hmt : {ω | tHalf ≤ ∑ r ∈ sH, (E (halfIdx r)).indicator (fun _ ↦ (1 : ℝ)) ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Finset.card_eq_zero.mp h0, Finset.sum_empty]
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      nlinarith [show (0 : ℝ) ≤ (mHalf : ℝ) * p by positivity]
    rw [hmt, measureReal_empty]; exact (Real.exp_pos _).le
  · have hsH_le : (sH.card : ℝ) ≤ (mHalf : ℝ) := by
      exact_mod_cast (Finset.card_le_univ sH).trans_eq (Fintype.card_fin mHalf)
    have hgap_sH : (m : ℝ) / 20 ≤ tHalf - (sH.card : ℝ) * p := by nlinarith
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hhoeff := bernoulli_sum_hoeffding sH (fun r ↦ E (halfIdx r)) (fun r ↦ hE_meas _) hInd
      (fun r hr ↦ hp _ (Finset.mem_filter.mp hr).2) (by linarith)
    refine hhoeff.trans (Real.exp_le_exp.mpr ?_)
    have hsH_pos : (0 : ℝ) < (sH.card : ℝ) := Nat.cast_pos.mpr hpos
    have hsH_le_m : (sH.card : ℝ) ≤ (m : ℝ) := le_trans hsH_le (by exact_mod_cast hmHalf_le)
    have hdiv1 : 2 * ((m : ℝ) / 20) ^ 2 / (m : ℝ) ≤
        2 * (tHalf - (sH.card : ℝ) * p) ^ 2 / (sH.card : ℝ) :=
      div_le_div₀ (by positivity) (by nlinarith) hsH_pos hsH_le_m
    have hdiv2 : (m : ℝ) / 200 = 2 * ((m : ℝ) / 20) ^ 2 / (m : ℝ) := by
      field_simp [hm_pos_r.ne']; ring
    linarith

private lemma pair_hoeffding_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (model : STADNoiseModel P n) (K_bound : ℕ)
    (jumpSet : Finset (Fin (n - 1))) (E : Fin (n - 1) → Set Ω)
    (hE_meas : ∀ i : Fin (n - 1), MeasurableSet (E i))
    (hE_pair : ∀ i : Fin (n - 1), ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
      E i = (fun ω ↦ (model.ε ω ⟨i.1, by omega⟩, model.ε ω ⟨i.1 + 1, by omega⟩)) ⁻¹' S)
    {p : ℝ} (hp_nonneg : 0 ≤ p) (hp : ∀ i : Fin (n - 1), i ∉ jumpSet → P.real (E i) ≤ p)
    {α : ℝ} (hn : 40 * K_bound + 41 ≤ n)
    (hmargin : ∀ m : ℕ, 40 * K_bound + 40 ≤ m →
      (m : ℝ) / 20 ≤ (α * (m : ℝ) / 2 - (K_bound : ℝ)) - (((m + 1) / 2 : ℕ) : ℝ) * p) :
    P.real {ω | α * ((n - 1 : ℕ) : ℝ) - 2 * (K_bound : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ i ∉ jumpSet),
        (E i).indicator (fun _ ↦ (1 : ℝ)) ω} ≤
      2 * Real.exp (-(((n - 1 : ℕ) : ℝ) / 200)) := by
  classical
  let m : ℕ := n - 1
  have hm_ge : 40 * K_bound + 40 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let mE : ℕ := (m + 1) / 2; let mO : ℕ := m / 2
  let tHalf : ℝ := α * (m : ℝ) / 2 - (K_bound : ℝ)
  let sE := Finset.univ.filter fun r : Fin mE ↦ evenIdx m r ∉ jumpSet
  let sO := Finset.univ.filter fun r : Fin mO ↦ oddIdx m r ∉ jumpSet
  let EV_E : Set Ω := {ω | tHalf ≤ ∑ r ∈ sE, (E (evenIdx m r)).indicator (fun _ ↦ (1 : ℝ)) ω}
  let EV_O : Set Ω := {ω | tHalf ≤ ∑ r ∈ sO, (E (oddIdx m r)).indicator (fun _ ↦ (1 : ℝ)) ω}
  have hsub_union :
      {ω | α * (m : ℝ) - 2 * (K_bound : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ jumpSet),
          (E i).indicator (fun _ ↦ (1 : ℝ)) ω} ⊆ EV_E ∪ EV_O := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω
    have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ jumpSet),
          (E i).indicator (fun _ ↦ (1 : ℝ)) ω) =
        (∑ r ∈ sE, (E (evenIdx m r)).indicator (fun _ ↦ (1 : ℝ)) ω) +
          (∑ r ∈ sO, (E (oddIdx m r)).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      simp only [Finset.sum_filter, sE, sO]
      rw [← Fintype.sum_equiv (evenOddEquiv m)
        (fun x ↦ if evenOddEquiv m x ∉ jumpSet
          then (E (evenOddEquiv m x)).indicator (fun _ ↦ (1 : ℝ)) ω else 0)
        (fun i ↦ if i ∉ jumpSet then (E i).indicator (fun _ ↦ (1 : ℝ)) ω else 0) (fun _ ↦ rfl),
        Fintype.sum_sum_type]; rfl
    rw [hsplit] at hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, EV_E, EV_O, tHalf] at hnot
    linarith
  let idxE : Fin mE → Bool → Fin n := fun r b ↦
    if b then ⟨2 * r.1 + 1, by omega⟩ else ⟨2 * r.1, by omega⟩
  have hidxE : Function.Injective (Function.uncurry idxE) := by
    rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h; have hv := congrArg Fin.val h
    cases b₁ <;> cases b₂ <;> simp [Function.uncurry, idxE] at hv <;>
      first | exact Prod.ext (Fin.ext (by omega)) rfl | omega
  let idxO : Fin mO → Bool → Fin n := fun r b ↦
    if b then ⟨2 * r.1 + 2, by omega⟩ else ⟨2 * r.1 + 1, by omega⟩
  have hidxO : Function.Injective (Function.uncurry idxO) := by
    rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h; have hv := congrArg Fin.val h
    cases b₁ <;> cases b₂ <;> simp [Function.uncurry, idxO] at hv <;>
      first | exact Prod.ext (Fin.ext (by omega)) rfl | omega
  have hgapO : (m : ℝ) / 20 ≤ tHalf - (mO : ℝ) * p := by
    have : (mO : ℝ) ≤ (mE : ℝ) := by exact_mod_cast (by dsimp [mO, mE]; omega : mO ≤ mE)
    have := hmargin m hm_ge; dsimp only [tHalf] at *; nlinarith
  have hEV_E := half_pair_hoeffding model hm_pos (by omega) jumpSet E hE_meas (evenIdx m)
    idxE hidxE (fun r ↦ hE_pair (evenIdx m r)) hp_nonneg hp (hmargin m hm_ge)
  have hEV_O := half_pair_hoeffding model hm_pos (by omega) jumpSet E hE_meas (oddIdx m)
    idxO hidxO (fun r ↦ hE_pair (oddIdx m r)) hp_nonneg hp hgapO
  exact (measureReal_mono hsub_union).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma margin_of_ge {K_bound : ℕ} {α p : ℝ} (hα : 1 / 4 ≤ α) (hp : p ≤ 1 / 10)
    {m : ℕ} (hm : 40 * K_bound + 40 ≤ m) :
    (m : ℝ) / 20 ≤ (α * (m : ℝ) / 2 - (K_bound : ℝ)) - (((m + 1) / 2 : ℕ) : ℝ) * p := by
  have hhalf : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
    have : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((m + 1) / 2) ≤ m + 1)
    linarith
  have hm_r : (40 : ℝ) * (K_bound : ℝ) + 40 ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : (((m + 1) / 2 : ℕ) : ℝ) * p ≤ (((m : ℝ) + 1) / 2) * (1 / 10) := by
    rcases le_or_gt 0 p with hp0 | hp0
    · exact mul_le_mul hhalf hp hp0 (by positivity)
    · have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ((m + 1) / 2)) hp0.le
      linarith [show 0 ≤ (((m : ℝ) + 1) / 2) * (1 / 10) by positivity]
  nlinarith

private lemma count_good_sub_jump_le {Ω : Type*} {m K : ℕ} (ω : Ω)
    (jumpSet S : Finset (Fin m)) (hjump : jumpSet.card ≤ 2 * K) (E : Fin m → Set Ω)
    (hSE : ∀ i ∈ S, i ∉ jumpSet → ω ∈ E i) :
    (S.card : ℝ) - 2 * (K : ℝ) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ jumpSet),
        (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  have hcard_le : S.card ≤ (S \ jumpSet).card + jumpSet.card := by
    have := Finset.card_sdiff_add_card_inter S jumpSet
    have := Finset.card_le_card (Finset.inter_subset_right : S ∩ jumpSet ⊆ jumpSet); omega
  have h1 : ((S \ jumpSet).card : ℝ) =
      ∑ i ∈ (S \ jumpSet), (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    rw [Finset.sum_congr rfl fun i hi ↦
      Set.indicator_of_mem (hSE i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2) _]; simp
  have h2 : ∑ i ∈ (S \ jumpSet), (E i).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ jumpSet),
        (E i).indicator (fun _ ↦ (1 : ℝ)) ω :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by simp only [Finset.mem_sdiff] at hi; simp [hi.2])
      (fun i _ _ ↦ by by_cases hmem : ω ∈ E i <;> simp [hmem])
  have : (jumpSet.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hjump
  have : (S.card : ℝ) ≤ ((S \ jumpSet).card : ℝ) + (jumpSet.card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Finite-sample exponential concentration bound for `iqrScaleEstimate` (`Proposition 1`). -/
theorem proposition_varianceEstimate_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (model : STADNoiseModel P n)
    (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (T S : Fin n → ℝ) (y : Ω → Fin n → ℝ)
    (hy : ∀ ω i, y ω i = A.signal μ i + T i + S i + model.ε ω i)
    {C₂ : ℝ} (hTS : TrendSeasonalBoundAssump T S model.σ₀ C₂)
    (hn : 40 * A.K + 41 ≤ n) :
    1 - varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) ≤
      P.real {ω | varianceLowerConst * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
        iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀} := by
  classical
  have h1n : 1 < n := by omega
  let m : ℕ := n - 1
  have hm_pos : 0 < m := Nat.sub_pos_of_lt h1n
  have hσ₀ : 0 < model.σ₀ := model.hσ₀
  have hden_pos : 0 < Real.sqrt 2 * model.σ₀ := by positivity
  let Ctilde : ℝ := 2 * C₂ + 6; let δ : ℝ := 1 / 16; let M : ℕ := varianceGridRadius C₂
  let d : Fin m → ℝ := fun i ↦
    (T ⟨i.1 + 1, by omega⟩ - T ⟨i.1, by omega⟩) + (S ⟨i.1 + 1, by omega⟩ - S ⟨i.1, by omega⟩)
  have hd_bound : ∀ i : Fin m, |d i| ≤ 2 * C₂ * model.σ₀ := fun i ↦
    (abs_add_le _ _).trans (by linarith [hTS.htrend i, hTS.hseason i])
  let jumpSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    A.signal μ ⟨i.1 + 1, by omega⟩ ≠ A.signal μ ⟨i.1, by omega⟩
  have hjump_card : jumpSet.card ≤ 2 * A.K := count_jumpIndices_le A μ
  have hdiff_eq : ∀ (ω : Ω) (i : Fin m), i ∉ jumpSet →
      firstDiff (y ω) i = d i + (model.ε ω ⟨i.1 + 1, by omega⟩ - model.ε ω ⟨i.1, by omega⟩) := by
    intro ω i hi; simp only [jumpSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [firstDiff_apply, hy, hy, hi]; dsimp only [d]; ring
  have hmeas_y : Measurable y := measurable_pi_iff.mpr fun i ↦ by
    rw [show (fun ω ↦ y ω i) = fun ω ↦ (A.signal μ i + T i + S i) + model.ε ω i from
      funext fun ω ↦ hy ω i]
    exact measurable_const.add (model.hmeas i)
  have hmeas_fd : Measurable (fun ω ↦ firstDiff (y ω)) := measurable_pi_iff.mpr fun i ↦ by
    simp_rw [firstDiff_apply]
    exact ((measurable_pi_apply _).comp hmeas_y).sub ((measurable_pi_apply _).comp hmeas_y)
  have hmeas_iqr : Measurable (fun ω ↦ iqrScaleEstimate (y ω)) := by
    have hqU : Measurable (fun ω ↦ sampleQuantileUpper (firstDiff (y ω)) hm_pos) := by
      simp_rw [sampleQuantileUpper_def]; exact (TauCeti.measurable_orderStatistic _).comp hmeas_fd
    have hqL : Measurable (fun ω ↦ sampleQuantileLower (firstDiff (y ω)) hm_pos) := by
      simp_rw [sampleQuantileLower_def]; exact (TauCeti.measurable_orderStatistic _).comp hmeas_fd
    simp_rw [iqrScaleEstimate_of_one_lt h1n, sampleIQR_def]
    exact measurable_const.mul ((hqU.sub hqL).div_const _)
  have hmeas_good : MeasurableSet {ω | varianceLowerConst * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
      iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀} :=
    (measurableSet_Ici.preimage hmeas_iqr).inter (measurableSet_Iic.preimage hmeas_iqr)
  let Z : Fin m → Ω → ℝ := fun i ω ↦
    (model.ε ω ⟨i.1 + 1, by omega⟩ - model.ε ω ⟨i.1, by omega⟩) / (Real.sqrt 2 * model.σ₀)
  have hZ_meas : ∀ i : Fin m, Measurable (Z i) := fun _ ↦
    ((model.hmeas _).sub (model.hmeas _)).div_const _
  let E_hi : Fin m → Set Ω := fun i ↦ Z i ⁻¹' Set.Ioi 4
  let E_lo : Fin m → Set Ω := fun i ↦ Z i ⁻¹' Set.Iio (-4)
  let c : Fin (2 * M + 1) → ℝ := fun j ↦ ((j.1 : ℝ) - (M : ℝ)) * (2 * δ * model.σ₀)
  let E_grid : Fin (2 * M + 1) → Fin m → Set Ω := fun j i ↦ Z i ⁻¹' Set.Icc
    ((c j - δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀))
    ((c j + 3 * δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀))
  let failSet : ℝ → (Fin m → Set Ω) → Set Ω := fun α E ↦ {ω | α * (m : ℝ) - 2 * (A.K : ℝ) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ jumpSet), (E i).indicator (fun _ ↦ (1 : ℝ)) ω}
  let failHi := failSet (1 / 4) E_hi
  let failLo := failSet (1 / 4) E_lo
  let failGrid : Fin (2 * M + 1) → Set Ω := fun j ↦ failSet (1 / 2) (E_grid j)
  have hcompl_sub :
      {ω | varianceLowerConst * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
          iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀}ᶜ ⊆
        failHi ∪ failLo ∪ ⋃ j : Fin (2 * M + 1), failGrid j := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hω
    let q75 := sampleQuantileUpper (firstDiff (y ω)) hm_pos
    let q25 := sampleQuantileLower (firstDiff (y ω)) hm_pos
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h4sqrt2 : 4 * Real.sqrt 2 < 6 := by
      have : (4 * Real.sqrt 2) ^ 2 < 36 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rcases lt_or_ge (Ctilde * model.σ₀) q75 with hq75_hi | hq75_le
    · refine Or.inl (Or.inl ?_)
      let S := Finset.univ.filter fun i : Fin m ↦ Ctilde * model.σ₀ < firstDiff (y ω) i
      have hS_card : (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
        have hlt_iff : ¬ (q75 ≤ Ctilde * model.σ₀) := not_le.mpr hq75_hi
        rw [show q75 = TauCeti.orderStatistic ⟨3 * m / 4, by omega⟩ (firstDiff (y ω)) from
          sampleQuantileUpper_def _ _, TauCeti.orderStatistic_le_iff] at hlt_iff
        have hle_f : (Finset.univ.filter fun i : Fin m ↦
            firstDiff (y ω) i ≤ Ctilde * model.σ₀).card ≤ 3 * m / 4 := by
          convert Nat.le_of_not_lt hlt_iff
        have hcu := (Finset.card_le_card (show (Finset.univ : Finset (Fin m)) ⊆
            (Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i ≤ Ctilde * model.σ₀) ∪ S from
          fun i _ ↦ by
            simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact le_or_gt _ _)).trans (Finset.card_union_le _ _)
        simp only [Finset.card_univ, Fintype.card_fin] at hcu
        have : (m : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * S.card)
        linarith
      refine le_trans (by linarith) (count_good_sub_jump_le ω jumpSet S hjump_card E_hi
        fun i hi hni ↦ ?_)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hdiff_eq ω i hni] at hi; have hd_le := (abs_le.mp (hd_bound i)).2
      rw [Set.mem_preimage, Set.mem_Ioi, lt_div_iff₀ hden_pos]
      dsimp only [Ctilde] at hi; nlinarith
    · rcases lt_or_ge q25 (-(Ctilde * model.σ₀)) with hq25_lo | hq25_ge
      · refine Or.inl (Or.inr ?_)
        let S := Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i < -(Ctilde * model.σ₀)
        have hS_card : (1 / 4 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
          have hlt := hq25_lo
          rw [show q25 = TauCeti.orderStatistic ⟨m / 4, Nat.div_lt_self hm_pos (by decide)⟩
              (firstDiff (y ω)) from sampleQuantileLower_def _ _,
            TauCeti.orderStatistic_lt_iff] at hlt
          dsimp only [Fin.val_mk] at hlt; change m / 4 < S.card at hlt
          have : (m : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * S.card)
          linarith
        refine le_trans (by linarith) (count_good_sub_jump_le ω jumpSet S hjump_card E_lo
          fun i hi hni ↦ ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hdiff_eq ω i hni] at hi; have hd_ge := (abs_le.mp (hd_bound i)).1
        rw [Set.mem_preimage, Set.mem_Iio, div_lt_iff₀ hden_pos]
        dsimp only [Ctilde] at hi; nlinarith
      · refine Or.inr ?_
        have hq_le : q25 ≤ q75 := by
          dsimp only [q25, q75]
          rw [sampleQuantileLower_def, sampleQuantileUpper_def,
            TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
          exact Tuple.monotone_sort (firstDiff (y ω))
            (Fin.mk_le_mk.mpr (by omega : m / 4 ≤ 3 * m / 4))
        have hgap_lt : q75 - q25 < 2 * δ * model.σ₀ := by
          have hiqr_le : iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀ := by
            rw [iqrScaleEstimate_of_one_lt h1n, sampleIQR_def]
            change (1 / Real.sqrt 2) * ((q75 - q25) / stdNormalIQR) ≤
              varianceUpperConst C₂ * model.σ₀
            have hdiv_le : (1 / Real.sqrt 2) * ((q75 - q25) / stdNormalIQR) ≤
                (1 / Real.sqrt 2) * (2 * Ctilde * model.σ₀ / stdNormalIQR) := by
              gcongr; exacts [stdNormalIQR_pos.le, by linarith]
            have hconst_eq : (1 / Real.sqrt 2) * (2 * Ctilde * model.σ₀ / stdNormalIQR) =
                (Real.sqrt 2 * (2 * C₂ + 6) / stdNormalIQR) * model.σ₀ := by
              dsimp only [Ctilde]; field_simp [hsqrt2.ne']; rw [Real.sq_sqrt (by norm_num)]
            have hle_max : _ ≤ varianceUpperConst C₂ := le_max_left _ _
            nlinarith
          have hlow_lt : iqrScaleEstimate (y ω) < varianceLowerConst * model.σ₀ := by
            by_contra hge; exact absurd (hω (not_lt.mp hge)) (not_lt.mpr hiqr_le)
          rw [iqrScaleEstimate_of_one_lt h1n, sampleIQR_def] at hlow_lt
          change (1 / Real.sqrt 2) * ((q75 - q25) / stdNormalIQR) <
            varianceLowerConst * model.σ₀ at hlow_lt
          have hle_min : varianceLowerConst ≤ _ := min_le_left _ _
          have hlow2 : (1 / Real.sqrt 2) * ((q75 - q25) / stdNormalIQR) <
              (Real.sqrt 2 / (16 * stdNormalIQR)) * model.σ₀ := by nlinarith
          have hconst : (Real.sqrt 2 / (16 * stdNormalIQR)) * model.σ₀ =
              (1 / Real.sqrt 2) * ((2 * δ * model.σ₀) / stdNormalIQR) := by
            dsimp only [δ]; field_simp [stdNormalIQR_pos.ne', hsqrt2.ne']
            rw [Real.sq_sqrt (by norm_num)]
          rw [hconst] at hlow2
          exact (div_lt_div_iff_of_pos_right stdNormalIQR_pos).mp
            (lt_of_mul_lt_mul_left hlow2 (by positivity))
        obtain ⟨j, hj_lo, hj_hi⟩ := exists_grid_cover (C₂ := C₂) (x := q25) hσ₀
          (by dsimp only [Ctilde] at hq25_ge; linarith)
          (by dsimp only [Ctilde] at hq75_le; linarith)
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        let S := Finset.univ.filter fun i : Fin m ↦
          q25 ≤ firstDiff (y ω) i ∧ firstDiff (y ω) i ≤ q75
        have hS_card : (1 / 2 : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by
          have hq75_card : 3 * m / 4 <
              (Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i ≤ q75).card := by
            have h : TauCeti.orderStatistic ⟨3 * m / 4, by omega⟩ (firstDiff (y ω)) ≤ q75 :=
              (sampleQuantileUpper_def _ _).symm.le
            rwa [TauCeti.orderStatistic_le_iff] at h
          have hq25_card :
              (Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i < q25).card ≤ m / 4 := by
            have h : ¬ (TauCeti.orderStatistic ⟨m / 4, Nat.div_lt_self hm_pos (by decide)⟩
                (firstDiff (y ω)) < q25) := by rw [← sampleQuantileLower_def]; exact lt_irrefl _
            rw [TauCeti.orderStatistic_lt_iff] at h
            dsimp only [Fin.val_mk] at h; exact Nat.le_of_not_lt h
          have hsub : (Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i ≤ q75) ⊆
              (Finset.univ.filter fun i : Fin m ↦ firstDiff (y ω) i < q25) ∪ S := fun i hi ↦ by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi ⊢
            exact (lt_or_ge (firstDiff (y ω) i) q25).imp_right fun hge ↦ ⟨hge, hi⟩
          have hcard_union := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have : (m : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * S.card)
          linarith
        refine le_trans (by linarith) (count_good_sub_jump_le ω jumpSet S hjump_card (E_grid j)
          fun i hi hni ↦ ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hdiff_eq ω i hni] at hi
        dsimp only [E_grid, Z, c, M, δ] at hj_lo hj_hi hgap_lt ⊢
        rw [Set.mem_preimage, Set.mem_Icc, div_le_div_iff_of_pos_right hden_pos,
          div_le_div_iff_of_pos_right hden_pos]
        constructor <;> linarith
  have hprob_set : ∀ (i : Fin m) {S : Set ℝ} {p_bound : ℝ}, MeasurableSet S →
      (gaussianReal 0 1).real S ≤ p_bound → P.real (Z i ⁻¹' S) ≤ p_bound := by
    intro i S p_bound hS hbound
    have hlaw := hasLaw_diff_stdGaussian model
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega :
        (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩)
    rw [← map_measureReal_apply_of_aemeasurable hlaw.aemeasurable hS, hlaw.map_eq]; exact hbound
  have hZ_pair : ∀ (S : Fin m → Set ℝ), (∀ i, MeasurableSet (S i)) → ∀ i : Fin m,
      ∃ T : Set (ℝ × ℝ), MeasurableSet T ∧ Z i ⁻¹' S i =
        (fun ω ↦ (model.ε ω ⟨i.1, by omega⟩, model.ε ω ⟨i.1 + 1, by omega⟩)) ⁻¹' T :=
    fun S hS i ↦ ⟨(fun p : ℝ × ℝ ↦ (p.2 - p.1) / (Real.sqrt 2 * model.σ₀)) ⁻¹' S i,
      (hS i).preimage ((measurable_snd.sub measurable_fst).div_const _), rfl⟩
  have hE_grid_prob : ∀ (j : Fin (2 * M + 1)) (i : Fin m), i ∉ jumpSet →
      P.real (E_grid j i) ≤ 1 / 12 := fun j i _ ↦ by
    have hab : (c j - δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀) ≤
        (c j + 3 * δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀) := by
      gcongr; linarith [show 0 ≤ δ * model.σ₀ by positivity]
    have hlen : (c j + 3 * δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀) -
        (c j - δ * model.σ₀ - d i) / (Real.sqrt 2 * model.σ₀) ≤ Real.sqrt 2 / 8 := by
      have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp only [δ]; field_simp [hs2ne, hσ₀.ne']; rw [Real.sq_sqrt (by norm_num)]; linarith
    exact hprob_set i measurableSet_Icc (gaussianReal_zero_one_Icc_bound hab hlen).le
  have hfailHi : P.real failHi ≤ 2 * Real.exp (-((m : ℝ) / 200)) :=
    pair_hoeffding_bound model A.K jumpSet E_hi (fun i ↦ measurableSet_Ioi.preimage (hZ_meas i))
      (hZ_pair _ fun _ ↦ measurableSet_Ioi) (by norm_num)
      (fun i _ ↦ hprob_set i measurableSet_Ioi gaussianReal_zero_one_Ioi_four_lt.le)
      hn fun _ hm' ↦ margin_of_ge le_rfl le_rfl hm'
  have hfailLo : P.real failLo ≤ 2 * Real.exp (-((m : ℝ) / 200)) :=
    pair_hoeffding_bound model A.K jumpSet E_lo (fun i ↦ measurableSet_Iio.preimage (hZ_meas i))
      (hZ_pair _ fun _ ↦ measurableSet_Iio) (by norm_num)
      (fun i _ ↦ hprob_set i measurableSet_Iio gaussianReal_zero_one_Iio_neg_four_lt.le)
      hn fun _ hm' ↦ margin_of_ge le_rfl le_rfl hm'
  have hfailGrid : ∀ j : Fin (2 * M + 1), P.real (failGrid j) ≤ 2 * Real.exp (-((m : ℝ) / 200)) :=
    fun j ↦ pair_hoeffding_bound model A.K jumpSet (E_grid j)
      (fun i ↦ measurableSet_Icc.preimage (hZ_meas i))
      (hZ_pair _ fun _ ↦ measurableSet_Icc) (by norm_num)
      (hE_grid_prob j) hn fun _ hm' ↦ margin_of_ge (by norm_num) (by norm_num) hm'
  have hcompl_le :
      P.real {ω | varianceLowerConst * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
          iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀}ᶜ ≤
        varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) := by
    have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by simp [m, Nat.cast_sub (by omega : 1 ≤ n)]
    calc P.real {ω | varianceLowerConst * model.σ₀ ≤ iqrScaleEstimate (y ω) ∧
            iqrScaleEstimate (y ω) ≤ varianceUpperConst C₂ * model.σ₀}ᶜ
        ≤ P.real (failHi ∪ failLo ∪ ⋃ j : Fin (2 * M + 1), failGrid j) :=
          measureReal_mono hcompl_sub
      _ ≤ (P.real failHi + P.real failLo) + ∑ j : Fin (2 * M + 1), P.real (failGrid j) :=
          (measureReal_union_le _ _).trans
            (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le failGrid))
      _ ≤ (2 * Real.exp (-((m : ℝ) / 200)) + 2 * Real.exp (-((m : ℝ) / 200))) +
            ∑ _j : Fin (2 * M + 1), 2 * Real.exp (-((m : ℝ) / 200)) := by
          gcongr; exact hfailGrid _
      _ = varianceFailFactor C₂ * Real.exp (-((n - 1 : ℝ) / 200)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            varianceFailFactor_def, hm_cast]; dsimp only [M]; push_cast; ring
  rw [probReal_compl_eq_one_sub hmeas_good] at hcompl_le
  exact sub_le_comm.mp hcompl_le

/-- Asymptotic consistency of the IQR variance scale estimator (`Proposition 1`): for any
sequence of models with bounded number of
collective anomalies `A_n.K ≤ K_bound` and `TrendSeasonalBoundAssump` with fixed `C₂`,
`P_n(C₄ σ₀,n ≤ σ̂₀,n ≤ C₅ σ₀,n) → 1` as `n → ∞`. -/
theorem proposition_varianceEstimate {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (T S : ∀ n, Fin n → ℝ) (y : ∀ n, Ω n → Fin n → ℝ)
    (hy : ∀ n ω i, y n ω i = (A n).signal (μ n) i + T n i + S n i + (model n).ε ω i)
    {C₂ : ℝ} (hTS : ∀ᶠ n in Filter.atTop, TrendSeasonalBoundAssump (T n) (S n) (model n).σ₀ C₂)
    (K_bound : ℕ) (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound) :
    Filter.Tendsto
      (fun n ↦ (P n).real {ω |
        varianceLowerConst * (model n).σ₀ ≤ iqrScaleEstimate (y n ω) ∧
        iqrScaleEstimate (y n ω) ≤ varianceUpperConst C₂ * (model n).σ₀})
      Filter.atTop (𝓝 1) := by
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      1 - varianceFailFactor C₂ * Real.exp (-(((n : ℝ) - 1) / 200)) ≤
        (P n).real {ω |
          varianceLowerConst * (model n).σ₀ ≤ iqrScaleEstimate (y n ω) ∧
          iqrScaleEstimate (y n ω) ≤ varianceUpperConst C₂ * (model n).σ₀} := by
    filter_upwards [hTS, hK, Filter.eventually_ge_atTop (40 * K_bound + 41)] with n hnTS hnK hnN
    exact proposition_varianceEstimate_bound (model n) (A n) (μ n) (T n) (S n) (y n)
      (hy n) hnTS (by omega)
  have hle_one : ∀ᶠ n : ℕ in Filter.atTop,
      (P n).real {ω |
        varianceLowerConst * (model n).σ₀ ≤ iqrScaleEstimate (y n ω) ∧
        iqrScaleEstimate (y n ω) ≤ varianceUpperConst C₂ * (model n).σ₀} ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have harg : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / 200) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 200)
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr
        fun n ↦ by ring)
  have hlim_lo : Filter.Tendsto
      (fun n : ℕ ↦ 1 - varianceFailFactor C₂ * Real.exp (-(((n : ℝ) - 1) / 200)))
      Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul (varianceFailFactor C₂))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hbound hle_one

/-- Existential statement matching Proposition 1. -/
theorem proposition_varianceEstimate_exists {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (model : ∀ n, STADNoiseModel (P n) n)
    (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
    (T S : ∀ n, Fin n → ℝ) (y : ∀ n, Ω n → Fin n → ℝ)
    (hy : ∀ n ω i, y n ω i = (A n).signal (μ n) i + T n i + S n i + (model n).ε ω i)
    {C₂ : ℝ} (hTS : ∀ᶠ n in Filter.atTop, TrendSeasonalBoundAssump (T n) (S n) (model n).σ₀ C₂)
    (K_bound : ℕ) (hK : ∀ᶠ n in Filter.atTop, (A n).K ≤ K_bound) :
    ∃ C₄ C₅ : ℝ, 0 < C₄ ∧ C₄ ≤ 1 ∧ 1 ≤ C₅ ∧
      Filter.Tendsto
        (fun n ↦ (P n).real {ω |
          C₄ * (model n).σ₀ ≤ iqrScaleEstimate (y n ω) ∧
          iqrScaleEstimate (y n ω) ≤ C₅ * (model n).σ₀})
        Filter.atTop (𝓝 1) :=
  ⟨varianceLowerConst, varianceUpperConst C₂, varianceLowerConst_pos,
    varianceLowerConst_le_one, one_le_varianceUpperConst C₂,
    proposition_varianceEstimate P model A μ T S y hy hTS K_bound hK⟩

end VarianceEstimate

/-! ### Part 2: Properties of the Lag-Differenced Sequence (`Lemma 1`) -/

section DifferencedSequence

/-- Lag-`D` differencing eliminates any periodic seasonal vector when `P ∣ D`. -/
lemma diffVec_seasonVector {n P D : ℕ} [NeZero P] (hPD : P ∣ D) (θ : Fin P → ℝ) :
    diffVec n D (seasonVector n P θ) = 0 := by
  ext i; rw [diffVec_apply, Pi.zero_apply, seasonVector_apply, seasonVector_apply]
  have hidx : seasonIndex P (i.1 + D + 1) = seasonIndex P (i.1 + 1) := by
    ext; simp only [seasonIndex_val]
    rw [show i.1 + D + 1 = (i.1 + 1) + D by omega, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hPD, add_zero, Nat.mod_mod]
  rw [hidx, sub_self]

/-- Lag-`D` differencing cancels the intercept `β 0` of `trendDesignMatrix n Q *ᵥ β`
and yields `diffDesignMatrix n D Q *ᵥ Fin.tail β`. -/
lemma diffVec_trendDesignMatrix (n D Q : ℕ) (β : Fin (Q + 1) → ℝ) :
    diffVec n D (trendDesignMatrix n Q *ᵥ β) = diffDesignMatrix n D Q *ᵥ Fin.tail β := by
  ext i
  rw [diffVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  have h0 : trendDesignMatrix n Q ⟨i.1 + D, by omega⟩ 0 * β 0 -
      trendDesignMatrix n Q ⟨i.1, by omega⟩ 0 * β 0 = 0 := by simp [trendDesignMatrix_apply]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [trendDesignMatrix_apply, diffDesignMatrix_apply, Fin.val_succ, Fin.tail]
  have hcast : ((i.1 + D : ℕ) : ℝ) + 1 = (i.1 : ℝ) + 1 + (D : ℝ) := by push_cast; ring
  rw [hcast]; ring

/-- Explicit coefficients of `diffDesignMatrix n D Q *ᵥ β_D` as a polynomial of degree
at most `Q - 1` in `(i + 1) / n`. -/
noncomputable def diffTrendPolyCoeffs (n D Q : ℕ) (β_D : Fin Q → ℝ) : Fin Q → ℝ :=
  fun r ↦ ∑ q : Fin Q, if r.1 ≤ q.1 then
    β_D q * (Nat.choose (q.1 + 1) r.1 : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (q.1 + 1 - r.1) else 0

lemma diffTrendPolyCoeffs_def (n D Q : ℕ) (β_D : Fin Q → ℝ) (r : Fin Q) :
    diffTrendPolyCoeffs n D Q β_D r =
      ∑ q : Fin Q, if r.1 ≤ q.1 then
        β_D q * (Nat.choose (q.1 + 1) r.1 : ℝ) * ((D : ℝ) / (n : ℝ)) ^ (q.1 + 1 - r.1)
      else 0 := by rfl

/-- Exact polynomial expansion of `diffDesignMatrix n D Q *ᵥ β_D` in powers of `(i + 1) / n`. -/
lemma diffDesignMatrix_mulVec_eq_poly (n D Q : ℕ) (β_D : Fin Q → ℝ) (i : Fin (n - D)) :
    (diffDesignMatrix n D Q *ᵥ β_D) i =
      ∑ r : Fin Q, diffTrendPolyCoeffs n D Q β_D r * ((i.1 + 1 : ℝ) / (n : ℝ)) ^ r.1 := by
  let x : ℝ := (i.1 + 1 : ℝ) / (n : ℝ); let h : ℝ := (D : ℝ) / (n : ℝ)
  have hbin : ∀ q : Fin Q, diffDesignMatrix n D Q i q =
      ∑ r ∈ Finset.range (q.1 + 1),
        (Nat.choose (q.1 + 1) r : ℝ) * h ^ (q.1 + 1 - r) * x ^ r := fun q ↦ by
    rw [diffDesignMatrix_apply,
      show ((i.1 + 1 + D : ℝ) / (n : ℝ)) = x + h by dsimp only [x, h]; rw [← add_div],
      add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [Matrix.mulVec, dotProduct]
  calc ∑ q : Fin Q, diffDesignMatrix n D Q i q * β_D q
      = ∑ q : Fin Q, ∑ r : Fin Q, if r.1 ≤ q.1 then
          (β_D q * (Nat.choose (q.1 + 1) r.1 : ℝ) * h ^ (q.1 + 1 - r.1)) * x ^ r.1 else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hbin q, Finset.sum_mul, ← Finset.sum_filter]
        refine (Finset.sum_bij (fun r _ ↦ r.1)
          (fun _ hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simpa)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
          (fun r hr ↦ ⟨⟨r, by rw [Finset.mem_range] at hr; omega⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
               rw [Finset.mem_range] at hr; omega, rfl⟩)
          (fun _ _ ↦ by ring)).symm
    _ = ∑ r : Fin Q, ∑ q : Fin Q, if r.1 ≤ q.1 then
          (β_D q * (Nat.choose (q.1 + 1) r.1 : ℝ) * h ^ (q.1 + 1 - r.1)) * x ^ r.1 else 0 :=
        Finset.sum_comm
    _ = ∑ r : Fin Q, diffTrendPolyCoeffs n D Q β_D r * x ^ r.1 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [diffTrendPolyCoeffs_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring

/-- Polynomial-of-degree-`Q - 1` representation of `diffDesignMatrix n D Q *ᵥ β_D` matching
`TrendSetting.hT_poly` (in powers of `(i + 1) / n`). -/
lemma diffDesignMatrix_mulVec_exists_poly (n D Q : ℕ) (β_D : Fin Q → ℝ) :
    ∃ γ : Fin ((Q - 1) + 1) → ℝ, ∀ i : Fin (n - D),
      (diffDesignMatrix n D Q *ᵥ β_D) i =
        ∑ r : Fin ((Q - 1) + 1), γ r * ((i.1 + 1 : ℝ) / (n : ℝ)) ^ r.1 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact ⟨0, fun i ↦ by simp [Matrix.mulVec, dotProduct]⟩
  · have hcast : (Q - 1) + 1 = Q := Nat.sub_add_cancel hQ
    refine ⟨fun r ↦ diffTrendPolyCoeffs n D Q β_D (r.cast hcast), fun i ↦ ?_⟩
    rw [diffDesignMatrix_mulVec_eq_poly]
    exact (Fintype.sum_equiv (finCongr hcast) _ _ fun r ↦ by simp).symm

/-- Polynomial-of-degree-`Q - 1` representation in powers of `(i + 1) / (n - D)` when `D < n`. -/
lemma diffDesignMatrix_mulVec_exists_poly_div_sub (n D Q : ℕ) (hDn : D < n) (β_D : Fin Q → ℝ) :
    ∃ γ : Fin ((Q - 1) + 1) → ℝ, ∀ i : Fin (n - D),
      (diffDesignMatrix n D Q *ᵥ β_D) i =
        ∑ r : Fin ((Q - 1) + 1), γ r * ((i.1 + 1 : ℝ) / ((n - D : ℕ) : ℝ)) ^ r.1 := by
  obtain ⟨γ₀, hγ₀⟩ := diffDesignMatrix_mulVec_exists_poly n D Q β_D
  let scale : ℝ := ((n - D : ℕ) : ℝ) / (n : ℝ)
  refine ⟨fun r ↦ γ₀ r * scale ^ r.1, fun i ↦ ?_⟩
  rw [hγ₀ i]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hm0 : ((n - D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hDn).ne'
  rw [← show scale * ((i.1 + 1 : ℝ) / ((n - D : ℕ) : ℝ)) = (i.1 + 1 : ℝ) / (n : ℝ) by
    dsimp only [scale]; field_simp [hm0], mul_pow]; ring

/-- Under the gap lower bound `D ≤ A.gapStop k - A.gapStart k`, every segment start satisfies
`D ≤ A.start k`. -/
lemma start_ge_lag_of_gap {n D : ℕ} (A : AnomalyPartition n)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) (k : Fin A.K) :
    D ≤ A.start k := by
  have h0 := hgap 0 (Nat.zero_le _)
  have hk_pos : 0 < A.K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  rw [A.gapStart_zero, A.gapStop_lt hk_pos, Nat.sub_zero] at h0
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hkgt
  · rwa [← (Fin.ext hk0.symm : (⟨0, hk_pos⟩ : Fin A.K) = k)]
  · have := A.start_lt_stop_of_lt (k₁ := ⟨0, hk_pos⟩) (k₂ := k) (Fin.mk_lt_mk.mpr hkgt)
    have := A.lt_of ⟨0, hk_pos⟩; omega

/-- Lag-`D` differenced collective anomaly partition on `Fin (n - D)` with `2 * A.K` segments:
index `2 * k` corresponds to `(A.start k - D, A.stop k - D]`, and `2 * k + 1` to
`(A.start k, A.stop k]`. -/
def diffAnomalyPartition {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) :
    AnomalyPartition (n - D) where
  K := 2 * A.K
  start k' :=
    if k'.1 % 2 = 0 then A.start ⟨k'.1 / 2, by omega⟩ - D else A.start ⟨k'.1 / 2, by omega⟩
  stop k' :=
    if k'.1 % 2 = 0 then A.stop ⟨k'.1 / 2, by omega⟩ - D else A.stop ⟨k'.1 / 2, by omega⟩
  lt_of k' := by
    have := A.lt_of ⟨k'.1 / 2, by omega⟩
    have := start_ge_lag_of_gap A hgap ⟨k'.1 / 2, by omega⟩; split_ifs <;> omega
  ordered k' hk' := by
    by_cases hmod : k'.1 % 2 = 0
    · have hfin : (⟨(k'.1 + 1) / 2, by omega⟩ : Fin A.K) = ⟨k'.1 / 2, by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [hmod, ↓reduceIte, show (k'.1 + 1) % 2 ≠ 0 by omega, hfin]
      have := hle ⟨k'.1 / 2, by omega⟩; omega
    · have hk0 : k'.1 / 2 < A.K := by omega
      have hk1 : k'.1 / 2 + 1 < A.K := by omega
      have hfin : (⟨(k'.1 + 1) / 2, by omega⟩ : Fin A.K) = ⟨k'.1 / 2 + 1, hk1⟩ :=
        Fin.ext (by simp; omega)
      simp only [hmod, ↓reduceIte, show (k'.1 + 1) % 2 = 0 by omega, hfin]
      have hgap_k := hgap (k'.1 / 2 + 1) hk1.le
      rw [A.gapStart_succ hk0, A.gapStop_lt hk1] at hgap_k
      have hord := A.ordered ⟨k'.1 / 2, hk0⟩ hk1
      rw [show (⟨(⟨k'.1 / 2, hk0⟩ : Fin A.K).1 + 1, by simp; omega⟩ : Fin A.K) =
        ⟨k'.1 / 2 + 1, hk1⟩ from Fin.ext rfl] at hord; omega
  stop_le k' := by
    have hstop := A.stop_le ⟨k'.1 / 2, by omega⟩
    split_ifs with hmod
    · omega
    · have hgap_last := hgap A.K le_rfl; have hk_pos : 0 < A.K := by omega
      have hK_pred : A.gapStart A.K = A.stop ⟨A.K - 1, by omega⟩ := by
        simpa [Nat.sub_add_cancel hk_pos] using A.gapStart_succ (k := A.K - 1) (by omega)
      rw [A.gapStop_K, hK_pred] at hgap_last
      have hle_last : A.stop ⟨k'.1 / 2, by omega⟩ ≤ A.stop ⟨A.K - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (by omega : k'.1 / 2 ≤ A.K - 1) with heq | hlt
        · rw [(Fin.ext heq : (⟨k'.1 / 2, by omega⟩ : Fin A.K) = ⟨A.K - 1, by omega⟩)]
        · have := A.start_lt_stop_of_lt (k₁ := ⟨k'.1 / 2, by omega⟩)
            (k₂ := ⟨A.K - 1, by omega⟩) (Fin.mk_lt_mk.mpr hlt)
          have := A.lt_of ⟨A.K - 1, by omega⟩; omega
      omega

@[simp, grind =]
lemma diffAnomalyPartition_K {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) :
    (diffAnomalyPartition D A hle hgap).K = 2 * A.K := by rfl

lemma diffAnomalyPartition_start_apply {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k)
    (k' : Fin (diffAnomalyPartition D A hle hgap).K) :
    (diffAnomalyPartition D A hle hgap).start k' =
      let hk : k'.1 / 2 < A.K := by
        have := Nat.lt_of_lt_of_eq k'.isLt (diffAnomalyPartition_K D A hle hgap); omega
      if k'.1 % 2 = 0 then A.start ⟨k'.1 / 2, hk⟩ - D else A.start ⟨k'.1 / 2, hk⟩ := by rfl

lemma diffAnomalyPartition_stop_apply {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k)
    (k' : Fin (diffAnomalyPartition D A hle hgap).K) :
    (diffAnomalyPartition D A hle hgap).stop k' =
      let hk : k'.1 / 2 < A.K := by
        have := Nat.lt_of_lt_of_eq k'.isLt (diffAnomalyPartition_K D A hle hgap); omega
      if k'.1 % 2 = 0 then A.stop ⟨k'.1 / 2, hk⟩ - D else A.stop ⟨k'.1 / 2, hk⟩ := by rfl

lemma diffAnomalyPartition_start_even {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) (k : Fin A.K) :
    (diffAnomalyPartition D A hle hgap).start
        ⟨2 * k.1, Nat.lt_of_lt_of_eq (by omega) (diffAnomalyPartition_K D A hle hgap).symm⟩ =
      A.start k - D := by
  rw [diffAnomalyPartition_start_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (2 * k.1) % 2 = 0) h]
  congr 2; exact Fin.ext (by simp)

lemma diffAnomalyPartition_start_odd {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) (k : Fin A.K) :
    (diffAnomalyPartition D A hle hgap).start
        ⟨2 * k.1 + 1, Nat.lt_of_lt_of_eq (by omega) (diffAnomalyPartition_K D A hle hgap).symm⟩ =
      A.start k := by
  rw [diffAnomalyPartition_start_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : (2 * k.1 + 1) % 2 ≠ 0)]
  congr 1; exact Fin.ext (by simp; omega)

lemma diffAnomalyPartition_stop_even {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) (k : Fin A.K) :
    (diffAnomalyPartition D A hle hgap).stop
        ⟨2 * k.1, Nat.lt_of_lt_of_eq (by omega) (diffAnomalyPartition_K D A hle hgap).symm⟩ =
      A.stop k - D := by
  rw [diffAnomalyPartition_stop_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (2 * k.1) % 2 = 0) h]
  congr 2; exact Fin.ext (by simp)

lemma diffAnomalyPartition_stop_odd {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) (k : Fin A.K) :
    (diffAnomalyPartition D A hle hgap).stop
        ⟨2 * k.1 + 1, Nat.lt_of_lt_of_eq (by omega) (diffAnomalyPartition_K D A hle hgap).symm⟩ =
      A.stop k := by
  rw [diffAnomalyPartition_stop_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : (2 * k.1 + 1) % 2 ≠ 0)]
  congr 1; exact Fin.ext (by simp; omega)

/-- Magnitudes of the `2 * A.K` anomalies after lag-`D` differencing:
`+ μ k` on the shifted interval `2 * k`, and `- μ k` on the original interval `2 * k + 1`. -/
def diffAnomalyMu {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) : Fin (2 * A.K) → ℝ :=
  fun k' ↦ if k'.1 % 2 = 0 then μ ⟨k'.1 / 2, by omega⟩ else -μ ⟨k'.1 / 2, by omega⟩

lemma diffAnomalyMu_def {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (k' : Fin (2 * A.K)) :
    diffAnomalyMu A μ k' =
      if k'.1 % 2 = 0 then μ ⟨k'.1 / 2, by omega⟩ else -μ ⟨k'.1 / 2, by omega⟩ := by rfl

@[simp, grind =]
lemma diffAnomalyMu_even {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (k : Fin A.K) :
    diffAnomalyMu A μ ⟨2 * k.1, by omega⟩ = μ k := by
  have hm : (⟨2 * k.1, by omega⟩ : Fin (2 * A.K)).1 % 2 = 0 := by dsimp only; omega
  rw [diffAnomalyMu_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  exact congrArg μ (Fin.ext (by simp))

@[simp, grind =]
lemma diffAnomalyMu_odd {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (k : Fin A.K) :
    diffAnomalyMu A μ ⟨2 * k.1 + 1, by omega⟩ = -μ k := by
  have hm : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * A.K)).1 % 2 ≠ 0 := by dsimp only; omega
  rw [diffAnomalyMu_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  exact congrArg (fun x ↦ -μ x) (Fin.ext (by simp; omega))

lemma diffAnomalyMu_sq {n : ℕ} (A : AnomalyPartition n) (μ : Fin A.K → ℝ) (k' : Fin (2 * A.K)) :
    diffAnomalyMu A μ k' ^ 2 = μ ⟨k'.1 / 2, by omega⟩ ^ 2 := by
  rw [diffAnomalyMu_def]; split_ifs <;> ring

private def finDoubleEquiv (K : ℕ) : Fin K × Fin 2 ≃ Fin (2 * K) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k' := (⟨k'.1 / 2, by omega⟩, ⟨k'.1 % 2, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by rcases p with ⟨k, b⟩; ext <;> dsimp only <;> omega
  right_inv k' := by ext; dsimp only; omega

/-- Total collective anomaly length doubles under lag-`D` differencing. -/
lemma diffAnomalyPartition_totalLength {n : ℕ} (D : ℕ) (A : AnomalyPartition n)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) :
    (diffAnomalyPartition D A hle hgap).totalLength = 2 * A.totalLength := by
  rw [AnomalyPartition.totalLength_def, AnomalyPartition.totalLength_def, Finset.mul_sum]
  let e := (finDoubleEquiv A.K).trans (finCongr (diffAnomalyPartition_K D A hle hgap)).symm
  rw [← Fintype.sum_equiv e _ (fun k' ↦ (diffAnomalyPartition D A hle hgap).stop k' -
      (diffAnomalyPartition D A hle hgap).start k') (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]
  have hD := start_ge_lag_of_gap A hgap k; have hst := A.lt_of k
  simp only [e, Equiv.trans_apply, finDoubleEquiv, Equiv.coe_fn_mk, finCongr_symm,
    finCongr_apply, Fin.val_zero, add_zero, Fin.val_one]
  change (diffAnomalyPartition D A hle hgap).stop ⟨2 * k.1, _⟩ -
      (diffAnomalyPartition D A hle hgap).start ⟨2 * k.1, _⟩ +
      ((diffAnomalyPartition D A hle hgap).stop ⟨2 * k.1 + 1, _⟩ -
        (diffAnomalyPartition D A hle hgap).start ⟨2 * k.1 + 1, _⟩) = 2 * (A.stop k - A.start k)
  rw [diffAnomalyPartition_stop_even, diffAnomalyPartition_start_even,
    diffAnomalyPartition_stop_odd, diffAnomalyPartition_start_odd]; omega

/-- Exact identity for the lag-`D` differenced collective anomaly signal. -/
lemma diffVec_anomalySignal {n : ℕ} (D : ℕ) (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    (hle : ∀ k : Fin A.K, A.stop k - A.start k ≤ D)
    (hgap : ∀ k : ℕ, k ≤ A.K → D ≤ A.gapStop k - A.gapStart k) :
    diffVec n D (A.signal μ) =
      (diffAnomalyPartition D A hle hgap).signal
        (fun k' ↦ diffAnomalyMu A μ (k'.cast (diffAnomalyPartition_K D A hle hgap))) := by
  ext i
  rw [diffVec_apply, AnomalyPartition.signal_def, AnomalyPartition.signal_def,
    ← Finset.sum_sub_distrib, AnomalyPartition.signal_def]
  let e := (finDoubleEquiv A.K).trans (finCongr (diffAnomalyPartition_K D A hle hgap)).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]
  have hD := start_ge_lag_of_gap A hgap k; have hst := A.lt_of k
  simp only [e, Equiv.trans_apply, finDoubleEquiv, Equiv.coe_fn_mk, finCongr_symm,
    finCongr_apply, Fin.val_zero, add_zero, Fin.val_one]
  change (if A.start k ≤ i.1 + D ∧ i.1 + D < A.stop k then μ k else 0) -
      (if A.start k ≤ i.1 ∧ i.1 < A.stop k then μ k else 0) =
      (if (diffAnomalyPartition D A hle hgap).start ⟨2 * k.1, _⟩ ≤ i.1 ∧
          i.1 < (diffAnomalyPartition D A hle hgap).stop ⟨2 * k.1, _⟩ then
        diffAnomalyMu A μ ⟨2 * k.1, _⟩ else 0) +
      (if (diffAnomalyPartition D A hle hgap).start ⟨2 * k.1 + 1, _⟩ ≤ i.1 ∧
          i.1 < (diffAnomalyPartition D A hle hgap).stop ⟨2 * k.1 + 1, _⟩ then
        diffAnomalyMu A μ ⟨2 * k.1 + 1, _⟩ else 0)
  rw [diffAnomalyPartition_start_even, diffAnomalyPartition_stop_even,
    diffAnomalyPartition_start_odd, diffAnomalyPartition_stop_odd,
    diffAnomalyMu_even, diffAnomalyMu_odd]
  simp only [show (A.start k - D ≤ i.1 ∧ i.1 < A.stop k - D) ↔
    (A.start k ≤ i.1 + D ∧ i.1 + D < A.stop k) by omega]
  split_ifs <;> ring

/-- Segment-length bound `A.stop k - A.start k ≤ D` extracted from `SegmentLengthAssump`. -/
lemma SegmentLengthAssump.stop_sub_start_le_lag {n : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ} {P D : ℕ}
    (hAssump : SegmentLengthAssump A μ σ₀ δ deltaTilde P D) (k : Fin A.K) :
    A.stop k - A.start k ≤ D := by
  have := Finset.le_sup (f := fun j : Fin A.K ↦ A.stop j - A.start j) (Finset.mem_univ k)
  have := hAssump.hlag_lo; omega

/-- Gap-length bound `D ≤ A.gapStop k - A.gapStart k` extracted from `SegmentLengthAssump`. -/
lemma SegmentLengthAssump.lag_le_gap {n : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ} {P D : ℕ}
    (hAssump : SegmentLengthAssump A μ σ₀ δ deltaTilde P D) (k : ℕ) (hk : k ≤ A.K) :
    D ≤ A.gapStop k - A.gapStart k := by have := hAssump.hlag_hi k hk; omega

/-- Transfer of `SegmentLengthAssump` to `SegmentLengthTrendAssump` for the lag-`D` differenced
anomaly partition `diffAnomalyPartition`. -/
theorem segmentLengthTrendAssump_diffAnomalyPartition {n P D : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde : ℝ}
    (hAssump : SegmentLengthAssump A μ σ₀ δ deltaTilde P D) :
    SegmentLengthTrendAssump
      (diffAnomalyPartition D A hAssump.stop_sub_start_le_lag hAssump.lag_le_gap)
      (fun k' ↦ diffAnomalyMu A μ (k'.cast
        (diffAnomalyPartition_K D A hAssump.stop_sub_start_le_lag hAssump.lag_le_gap)))
      σ₀ δ deltaTilde n := by
  let A_D := diffAnomalyPartition D A hAssump.stop_sub_start_le_lag hAssump.lag_le_gap
  have hK : A_D.K = 2 * A.K := diffAnomalyPartition_K _ _ _ _
  let M_len := Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j
  have hstart_ev : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 = 0 →
      A_D.start k' = A.start ⟨k'.1 / 2, hk⟩ - D := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_start_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hstart_od : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 ≠ 0 →
      A_D.start k' = A.start ⟨k'.1 / 2, hk⟩ := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_start_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hstop_ev : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 = 0 →
      A_D.stop k' = A.stop ⟨k'.1 / 2, hk⟩ - D := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_stop_apply, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  have hstop_od : ∀ (k' : Fin A_D.K) (hk : k'.1 / 2 < A.K), k'.1 % 2 ≠ 0 →
      A_D.stop k' = A.stop ⟨k'.1 / 2, hk⟩ := fun k' _ hm ↦ by
    rw [diffAnomalyPartition_stop_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
  have hseglen : ∀ k' : Fin A_D.K,
      A_D.stop k' - A_D.start k' =
        A.stop ⟨k'.1 / 2, by have := Nat.lt_of_lt_of_eq k'.isLt hK; omega⟩ -
        A.start ⟨k'.1 / 2, by have := Nat.lt_of_lt_of_eq k'.isLt hK; omega⟩ := by
    intro k'; have hk_b : k'.1 / 2 < A.K := by have := Nat.lt_of_lt_of_eq k'.isLt hK; omega
    have := start_ge_lag_of_gap A hAssump.lag_le_gap ⟨k'.1 / 2, hk_b⟩
    have := A.lt_of ⟨k'.1 / 2, hk_b⟩
    by_cases hm : k'.1 % 2 = 0
    · rw [hstop_ev k' hk_b hm, hstart_ev k' hk_b hm]; omega
    · rw [hstop_od k' hk_b hm, hstart_od k' hk_b hm]
  have hgap_ge_M : ∀ j : ℕ, j ≤ A_D.K → M_len ≤ A_D.gapStop j - A_D.gapStart j := by
    intro j hj; have hDpos := hAssump.hD_pos
    rcases Nat.eq_zero_or_pos A.K with hK0 | hKpos
    · have : j = 0 := by omega
      have : M_len = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ ↦ Fin.elim0 (hK0 ▸ k))
      omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h0lt : 0 < A_D.K := by omega
        have hf0 : (⟨(⟨0, h0lt⟩ : Fin A_D.K).1 / 2, by simp only [Nat.zero_div]; exact hKpos⟩ :
            Fin A.K) = ⟨0, hKpos⟩ := Fin.ext (by simp)
        rw [A_D.gapStart_zero, A_D.gapStop_lt h0lt, Nat.sub_zero,
          hstart_ev ⟨0, h0lt⟩ (by simp only [Nat.zero_div]; exact hKpos) (by simp), hf0]
        have hhi0 := hAssump.hlag_hi 0 (Nat.zero_le _)
        rw [A.gapStart_zero, A.gapStop_lt hKpos, Nat.sub_zero] at hhi0; omega
      · rcases Nat.lt_or_eq_of_le hj with hj_lt | rfl
        · rw [← Nat.sub_add_cancel hj_pos, A_D.gapStart_succ (by omega : j - 1 < A_D.K),
            Nat.sub_add_cancel hj_pos, A_D.gapStop_lt hj_lt]
          have hdiv_j : j / 2 < A.K := by omega
          by_cases hmod : j % 2 = 0
          · have hdiv_p : (j - 1) / 2 < A.K := by omega
            rw [hstart_ev ⟨j, hj_lt⟩ hdiv_j hmod,
              hstop_od ⟨j - 1, by omega⟩ hdiv_p (by simp; omega)]
            have hhi := hAssump.hlag_hi (j / 2) (by omega)
            have hgs : A.gapStart (j / 2) = A.stop ⟨(j - 1) / 2, hdiv_p⟩ := by
              simpa [show (j - 1) / 2 + 1 = j / 2 by omega] using
                A.gapStart_succ (k := (j - 1) / 2) (by omega)
            rw [hgs, A.gapStop_lt hdiv_j] at hhi; dsimp only at *; omega
          · have hf : (⟨(j - 1) / 2, by omega⟩ : Fin A.K) = ⟨j / 2, hdiv_j⟩ :=
              Fin.ext (by simp; omega)
            rw [hstart_od ⟨j, hj_lt⟩ hdiv_j hmod,
              hstop_ev ⟨j - 1, by omega⟩ (by omega) (by simp; omega), hf]
            have := Finset.le_sup (f := fun k : Fin A.K ↦ A.stop k - A.start k)
              (Finset.mem_univ ⟨j / 2, hdiv_j⟩)
            have := hAssump.hlag_lo
            have := start_ge_lag_of_gap A hAssump.lag_le_gap ⟨j / 2, hdiv_j⟩
            dsimp only at *; omega
        · have hAD_pos : 0 < A_D.K := by omega
          have hgs : A_D.gapStart A_D.K = A_D.stop ⟨A_D.K - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hAD_pos] using A_D.gapStart_succ (k := A_D.K - 1) (by omega)
          have hfp : (⟨(A_D.K - 1) / 2, by omega⟩ : Fin A.K) = ⟨A.K - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [A_D.gapStop_K, hgs, hstop_od ⟨A_D.K - 1, by omega⟩ (by omega) (by simp; omega), hfp]
          have hhi := hAssump.hlag_hi A.K le_rfl; have := A.stop_le ⟨A.K - 1, by omega⟩
          have hgsA : A.gapStart A.K = A.stop ⟨A.K - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hKpos] using A.gapStart_succ (k := A.K - 1) (by omega)
          rw [A.gapStop_K, hgsA] at hhi; omega
  have hgap_dom : ∀ k' : Fin A_D.K,
      A_D.stop k' - A_D.start k' ≤ A_D.gapStop k'.1 - A_D.gapStart k'.1 ∧
      A_D.stop k' - A_D.start k' ≤ A_D.gapStop (k'.1 + 1) - A_D.gapStart (k'.1 + 1) := by
    intro k'; have hk_b : k'.1 / 2 < A.K := by have := Nat.lt_of_lt_of_eq k'.isLt hK; omega
    have hsup : A.stop ⟨k'.1 / 2, hk_b⟩ - A.start ⟨k'.1 / 2, hk_b⟩ ≤ M_len :=
      Finset.le_sup (f := fun j : Fin A.K ↦ A.stop j - A.start j) (Finset.mem_univ _)
    rw [hseglen k']
    exact ⟨hsup.trans (hgap_ge_M k'.1 (by omega)), hsup.trans (hgap_ge_M (k'.1 + 1) (by omega))⟩
  have hlen : ∀ k' : Fin A_D.K,
      (σ₀ ^ 2 / diffAnomalyMu A μ (k'.cast hK) ^ 2) * (Real.log n) ^ (1 + δ + deltaTilde) ≤
        (A_D.stop k' - A_D.start k' : ℝ) := fun k' ↦ by
    have hk' : k'.1 / 2 < A.K := by have := Nat.lt_of_lt_of_eq k'.isLt hK; omega
    rw [diffAnomalyMu_sq A μ (k'.cast hK), ← Nat.cast_sub (A_D.lt_of k').le, hseglen k',
      Nat.cast_sub (A.lt_of ⟨k'.1 / 2, hk'⟩).le]
    exact hAssump.hlen ⟨k'.1 / 2, hk'⟩
  have hμ_ne : ∀ k' : Fin A_D.K, diffAnomalyMu A μ (k'.cast hK) ≠ 0 := fun k' ↦ by
    rw [diffAnomalyMu_def]
    split_ifs <;> [exact hAssump.hμ_ne _; exact neg_ne_zero.mpr (hAssump.hμ_ne _)]
  refine ⟨hAssump.hδ, hAssump.hdeltaTilde, hμ_ne, hlen,
    fun k' ↦ (hlen k').trans ?_, fun k' ↦ (hlen k').trans ?_⟩
  · rw [← Nat.cast_sub (A_D.lt_of k').le, ← Nat.cast_sub (A_D.gapStart_le_gapStop k'.2.le)]
    exact Nat.cast_le.mpr (hgap_dom k').1
  · rw [← Nat.cast_sub (A_D.lt_of k').le,
      ← Nat.cast_sub (A_D.gapStart_le_gapStop (Nat.succ_le_of_lt k'.2))]
    exact Nat.cast_le.mpr (hgap_dom k').2

/-- Transfer of `AnomalyLengthCombinedAssump` to `AnomalyLengthTrendAssump` on `Fin (n - D)`
under the repaired ambient-length hypothesis `(max 2 (Q + 1)) * D ≤ n`. -/
theorem anomalyLengthTrendAssump_diffAnomalyPartition {n P Q D : ℕ} {A : AnomalyPartition n}
    {μ : Fin A.K → ℝ} {σ₀ δ deltaTilde γ : ℝ}
    (hLen : SegmentLengthAssump A μ σ₀ δ deltaTilde P D)
    (hComb : AnomalyLengthCombinedAssump A Q γ)
    (hDn : (max 2 (Q + 1)) * D ≤ n) :
    AnomalyLengthTrendAssump
      (diffAnomalyPartition D A hLen.stop_sub_start_le_lag hLen.lag_le_gap) (Q - 1) γ := by
  refine ⟨hComb.hγ₀, hComb.hγ₁, ?_⟩
  rw [diffAnomalyPartition_totalLength]
  have htot := hComb.htotal; have hγpos : 0 < γ := hComb.hγ₀
  have hn_ge_D : D ≤ n := by
    have : 1 ≤ max 2 (Q + 1) := le_trans (by decide) (le_max_left _ _); nlinarith
  rw [Nat.cast_sub hn_ge_D]
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have h2D_r : 2 * (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by simpa using hDn : 2 * D ≤ n)
    norm_num at htot ⊢; nlinarith
  · have hmax_r : (max (4 * (Q + 1)) 8 : ℝ) = 4 * ((Q : ℝ) + 1) := by
      exact_mod_cast (by omega : max (4 * (Q + 1)) 8 = 4 * (Q + 1))
    have hQD_r : ((Q : ℝ) + 1) * (D : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((Nat.mul_le_mul_right D (le_max_right 2 (Q + 1))).trans hDn)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    rw [hmax_r] at htot; rw [Nat.sub_add_cancel hQ]; push_cast
    have hfrac : (2 : ℝ) * (γ * (n : ℝ) / (4 * ((Q : ℝ) + 1))) ≤
        γ * ((n : ℝ) - (D : ℝ)) / (2 * (Q : ℝ)) := by
      rw [show (2 : ℝ) * (γ * (n : ℝ) / (4 * ((Q : ℝ) + 1))) =
          γ * (n : ℝ) / (2 * ((Q : ℝ) + 1)) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- Covariance matrix `Cov(ε_D)` of the lag-`D` differenced noise vector `ε_D`
(`2 σ₀^2` on the diagonal, `-σ₀^2` at lag `D`, `0` elsewhere). -/
noncomputable def diffCovMatrix (n D : ℕ) (σ₀ : ℝ) : Matrix (Fin (n - D)) (Fin (n - D)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 * σ₀ ^ 2 else if Int.natAbs ((i.1 : ℤ) - j.1) = D then -(σ₀ ^ 2) else 0

lemma diffCovMatrix_def (n D : ℕ) (σ₀ : ℝ) :
    diffCovMatrix n D σ₀ = Matrix.of fun i j ↦
      if i = j then 2 * σ₀ ^ 2
      else if Int.natAbs ((i.1 : ℤ) - j.1) = D then -(σ₀ ^ 2) else 0 := by rfl

@[simp, grind =]
lemma diffCovMatrix_apply (n D : ℕ) (σ₀ : ℝ) (i j : Fin (n - D)) :
    diffCovMatrix n D σ₀ i j =
      if i = j then 2 * σ₀ ^ 2
      else if Int.natAbs ((i.1 : ℤ) - j.1) = D then -(σ₀ ^ 2) else 0 := by rfl

private lemma diffCov_entry_formula {n D : ℕ} (hD : 0 < D) (σ₀ : ℝ) (i j : Fin (n - D)) :
    (if i.1 + D = j.1 + D then σ₀ ^ 2 else 0) - (if i.1 + D = j.1 then σ₀ ^ 2 else 0) -
      (if i.1 = j.1 + D then σ₀ ^ 2 else 0) + (if i.1 = j.1 then σ₀ ^ 2 else 0) =
      diffCovMatrix n D σ₀ i j := by
  rw [diffCovMatrix_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> first | omega | ring
  · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    by_cases hdiff : Int.natAbs ((i.1 : ℤ) - j.1) = D <;> split_ifs <;> first | omega | ring

private noncomputable def diffNoiseMatrix (n D : ℕ) (σ₀ : ℝ) :
    Matrix (Fin (n - D)) (Fin n) ℝ :=
  Matrix.of fun i k ↦ (if k.1 = i.1 + D then σ₀ else 0) - (if k.1 = i.1 then σ₀ else 0)

private lemma diffNoiseMatrix_mul_transpose (n D : ℕ) (hD : 0 < D) (σ₀ : ℝ) :
    diffNoiseMatrix n D σ₀ * (diffNoiseMatrix n D σ₀).transpose = diffCovMatrix n D σ₀ := by
  ext i j; rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, diffNoiseMatrix, Matrix.of_apply]
  have sum_eq : ∀ (a b : ℕ), a < n → b < n →
      (∑ k : Fin n, (if k.1 = a then σ₀ else 0) * (if k.1 = b then σ₀ else 0)) =
        if a = b then σ₀ ^ 2 else 0 := fun a b ha hb ↦ by
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · by_cases h : a = b <;> simp [h, sq]
    · intro k _ hka; have hne : k.1 ≠ a := fun heq ↦ hka (Fin.ext heq); simp [hne]
    · intro ha'; exact absurd (Finset.mem_univ _) ha'
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [sum_eq (i.1 + D) (j.1 + D) (by omega) (by omega),
    sum_eq (i.1 + D) j.1 (by omega) (by omega),
    sum_eq i.1 (j.1 + D) (by omega) (by omega), sum_eq i.1 j.1 (by omega) (by omega),
    ← diffCov_entry_formula hD σ₀ i j]; ring

/-- The differenced covariance matrix `diffCovMatrix n D σ₀` is positive semidefinite for
`0 < D`. -/
lemma posSemidef_diffCovMatrix (n D : ℕ) (hD : 0 < D) (σ₀ : ℝ) :
    (diffCovMatrix n D σ₀).PosSemidef := by
  rw [← diffNoiseMatrix_mul_transpose n D hD σ₀]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosSemidef.one.mul_mul_conjTranspose_same (diffNoiseMatrix n D σ₀)

/-- Each entry of the lag-`D` differenced noise vector `ε_D` has expectation zero. -/
lemma diffVec_noise_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n) (D : ℕ) (i : Fin (n - D)) :
    P[fun ω ↦ diffVec n D (model.ε ω) i] = 0 := by
  have hint : ∀ j : Fin n, Integrable (fun ω ↦ model.ε ω j) P := fun j ↦
    (model.hlaw j).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hzero : ∀ j : Fin n, P[fun ω ↦ model.ε ω j] = 0 := fun j ↦ by
    rw [(model.hlaw j).integral_eq]; exact integral_id_gaussianReal
  simp_rw [diffVec_apply]
  rw [integral_sub (hint ⟨i.1 + D, by omega⟩) (hint ⟨i.1, by omega⟩), hzero, hzero, sub_zero]

/-- Covariance formula for the lag-`D` differenced noise vector `ε_D` (`0 < D`). -/
lemma diffVec_noise_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (model : STADNoiseModel P n) {D : ℕ} (hD : 0 < D)
    (i j : Fin (n - D)) :
    cov[fun ω ↦ diffVec n D (model.ε ω) i, fun ω ↦ diffVec n D (model.ε ω) j; P] =
      diffCovMatrix n D model.σ₀ i j := by
  have hmem : ∀ k : Fin n, MemLp (fun ω ↦ model.ε ω k) 2 P := fun k ↦
    (model.hlaw k).memLp (memLp_id_gaussianReal 2)
  have hcov_pair : ∀ (a b : ℕ) (ha : a < n) (hb : b < n),
      cov[fun ω ↦ model.ε ω ⟨a, ha⟩, fun ω ↦ model.ε ω ⟨b, hb⟩; P] =
        if a = b then model.σ₀ ^ 2 else 0 := fun a b ha hb ↦ by
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        covariance_self (hmem ⟨a, ha⟩).aemeasurable, (model.hlaw ⟨a, ha⟩).variance_eq]
      exact (variance_id_gaussianReal
        (μ := 0) (v := NNReal.mk (model.σ₀ ^ 2) (sq_nonneg _))).trans (by simp)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      exact (model.hindep.indepFun fun h ↦ hab (congrArg Fin.val h)).covariance_eq_zero
        (hmem ⟨a, ha⟩) (hmem ⟨b, hb⟩)
  simp_rw [diffVec_apply]
  rw [covariance_fun_sub_fun_sub (hmem _) (hmem _) (hmem _) (hmem _),
    hcov_pair (i.1 + D) (j.1 + D) (by omega) (by omega),
    hcov_pair (i.1 + D) j.1 (by omega) (by omega),
    hcov_pair i.1 (j.1 + D) (by omega) (by omega),
    hcov_pair i.1 j.1 (by omega) (by omega)]
  exact diffCov_entry_formula hD model.σ₀ i j

/-- Multivariate Gaussian law of the lag-`D` differenced noise vector `ε_D`. -/
theorem hasLaw_diffNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (model : STADNoiseModel P n) {D : ℕ} (hD : 0 < D) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (diffVec n D (model.ε ω)))
      (multivariateGaussian 0 (diffCovMatrix n D model.σ₀)) P := by
  let X : Ω → Fin n → ℝ := fun ω i ↦ model.ε ω i / model.σ₀
  have hX_law : ∀ i : Fin n, HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P :=
    fun i ↦ hasLaw_stdGaussian_of_noise model i
  have hpi_map : P.map (fun ω i ↦ X ω i) = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
    rw [(model.hindep.comp (fun _ x ↦ x / model.σ₀) fun _ ↦ by fun_prop).map_fun_eq_pi_map
      fun i ↦ (hX_law i).aemeasurable]
    exact congrArg Measure.pi (funext fun i ↦ (hX_law i).map_eq)
  have hX_lp_law : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)) P := by
    refine ⟨((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦ (model.hmeas i).div_const _)).aemeasurable, ?_⟩
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      show (Measure.pi fun i : Fin n ↦
        gaussianReal (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n)) i) 1) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 by simp, ← hpi_map,
      Measure.map_map (WithLp.measurable_toLp 2 (Fin n → ℝ))
        (measurable_pi_iff.mpr fun i ↦ (model.hmeas i).div_const _)]; rfl
  let L := diffNoiseMatrix n D model.σ₀
  have hmap_aff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one L 0
  simp only [map_zero, add_zero, Matrix.mul_one] at hmap_aff
  rw [diffNoiseMatrix_mul_transpose n D hD model.σ₀] at hmap_aff
  have hlin : HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin x)
      (multivariateGaussian 0 (diffCovMatrix n D model.σ₀))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨by fun_prop, by simpa only [add_zero] using hmap_aff⟩
  convert hlin.fun_comp hX_lp_law using 1; ext ω i
  change diffVec n D (model.ε ω) i = ∑ k : Fin n, L i k * X ω k
  rw [diffVec_apply, show ∑ k : Fin n, L i k * X ω k =
      (∑ k : Fin n, (if k.1 = i.1 + D then model.σ₀ else 0) * X ω k) -
        (∑ k : Fin n, (if k.1 = i.1 then model.σ₀ else 0) * X ω k) by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [L, diffNoiseMatrix, sub_mul]]
  have s_eval : ∀ (m₀ : ℕ) (hm₀ : m₀ < n),
      ∑ k : Fin n, (if k.1 = m₀ then model.σ₀ else 0) * X ω k = model.ε ω ⟨m₀, hm₀⟩ :=
    fun m₀ hm₀ ↦ by
      rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
      · simp only [↓reduceIte, X, mul_div_cancel₀ _ model.hσ₀.ne']
      · intro k _ hk; have hne : k.1 ≠ m₀ := fun heq ↦ hk (Fin.ext heq); simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [s_eval (i.1 + D) (by omega), s_eval i.1 (by omega)]

/-- Bundled statement of Lemma 1:
lag-`D` differencing eliminates the seasonal component, reduces the trend to a degree-`Q - 1`
polynomial `X_D *ᵥ Fin.tail β`, splits `A` into `2 * A.K` anomalies satisfying Assumptions 5 and 6
(under `(max 2 (Q + 1)) * D ≤ n`), and sends `ε` to a centered multivariate Gaussian with
covariance matrix `diffCovMatrix n D σ₀`. -/
theorem lemma_differencedSequence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n P_per Q D : ℕ} [NeZero P_per]
    (model : STADNoiseModel P n) (A : AnomalyPartition n) (μ : Fin A.K → ℝ)
    (θ : Fin P_per → ℝ) (β : Fin (Q + 1) → ℝ) (y : Ω → Fin n → ℝ)
    (hy : ∀ ω, y ω = A.signal μ + trendDesignMatrix n Q *ᵥ β +
      seasonVector n P_per θ + model.ε ω)
    {δ deltaTilde γ : ℝ}
    (hSeg : SegmentLengthAssump A μ model.σ₀ δ deltaTilde P_per D)
    (hComb : AnomalyLengthCombinedAssump A Q γ)
    (hDn : (max 2 (Q + 1)) * D ≤ n) :
    let A_D := diffAnomalyPartition D A hSeg.stop_sub_start_le_lag hSeg.lag_le_gap
    let μ_D : Fin A_D.K → ℝ := fun k' ↦
      diffAnomalyMu A μ
        (k'.cast (diffAnomalyPartition_K D A hSeg.stop_sub_start_le_lag hSeg.lag_le_gap))
    (∀ ω, diffVec n D (y ω) =
      A_D.signal μ_D + diffDesignMatrix n D Q *ᵥ Fin.tail β + diffVec n D (model.ε ω)) ∧
    (∃ γ_poly : Fin ((Q - 1) + 1) → ℝ, ∀ i : Fin (n - D),
      (diffDesignMatrix n D Q *ᵥ Fin.tail β) i =
        ∑ r : Fin ((Q - 1) + 1), γ_poly r * ((i.1 + 1 : ℝ) / (n : ℝ)) ^ r.1) ∧
    SegmentLengthTrendAssump A_D μ_D model.σ₀ δ deltaTilde n ∧
    AnomalyLengthTrendAssump A_D (Q - 1) γ ∧
    (∀ i : Fin (n - D), P[fun ω ↦ diffVec n D (model.ε ω) i] = 0) ∧
    (∀ i j : Fin (n - D),
      cov[fun ω ↦ diffVec n D (model.ε ω) i, fun ω ↦ diffVec n D (model.ε ω) j; P] =
        diffCovMatrix n D model.σ₀ i j) ∧
    HasLaw (fun ω ↦ WithLp.toLp 2 (diffVec n D (model.ε ω)))
      (multivariateGaussian 0 (diffCovMatrix n D model.σ₀)) P := by
  refine ⟨?_, diffDesignMatrix_mulVec_exists_poly n D Q (Fin.tail β),
    segmentLengthTrendAssump_diffAnomalyPartition hSeg,
    anomalyLengthTrendAssump_diffAnomalyPartition hSeg hComb hDn,
    diffVec_noise_integral_eq_zero model D,
    diffVec_noise_covariance model hSeg.hD_pos, hasLaw_diffNoise model hSeg.hD_pos⟩
  intro ω; ext i
  have hs0 : diffVec n D (seasonVector n P_per θ) i = 0 := by
    rw [diffVec_seasonVector hSeg.hP_dvd]; rfl
  rw [Pi.add_apply, Pi.add_apply,
    ← diffVec_anomalySignal D A μ hSeg.stop_sub_start_le_lag hSeg.lag_le_gap,
    ← diffVec_trendDesignMatrix n D Q β]
  simp only [diffVec_apply] at hs0 ⊢; simp only [hy ω, Pi.add_apply]; linarith

end DifferencedSequence

end Papers.arxiv_2508_21128
