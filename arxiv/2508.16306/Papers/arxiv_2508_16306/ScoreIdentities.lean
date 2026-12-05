module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.ScoreRegularity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Score Moment Time-Derivative Identities (`arXiv:2508.16306v1`)

This module proves the time-derivative identities for `E_{q_t}[‖s_r(t, z)‖^2]` (`Lemma A.11`) and
`E_{q_t}[‖s_r(t, z)‖^m]` for general `m ≥ 2` (`Lemma A.12`), together with the resulting upper
bounds on the cross and norm-squared gradient terms `X_m`, `X'_m` (`Lemma A.13`) and the `m = 4`
specialization for `E_{q_t}[‖(∇ s_r(t, z)) s_r(t, z)‖^2]`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_16306.hasDerivAt_integral_norm_rescaledScore_sq`: `Lemma A.11`,
  `d/dt E_{q_t}[‖s_r(t, z)‖^2] = -2 e^{2t} E_{q_t}[‖∇ s_r(t, z)‖_F^2]`.
* `Papers.arxiv_2508_16306.integrable_norm_rescaledScore_rpow_mul_jacobian_sq`,
  `Papers.arxiv_2508_16306.integrable_norm_rescaledScore_rpow_mul_gradient_norm_sq`:
  integrability of the two right-hand-side terms in `Lemma A.12`.
* `Papers.arxiv_2508_16306.hasDerivAt_integral_norm_rescaledScore_rpow`: `Lemma A.12`,
  exact derivative of `E_{q_t}[‖s_r(t, z)‖^m]` for any `m ≥ 2`.
* `Papers.arxiv_2508_16306.scoreCrossTerm`, `Papers.arxiv_2508_16306.scoreNormSqGradTerm`,
  `Papers.arxiv_2508_16306.scoreCrossTerm_le`,
  `Papers.arxiv_2508_16306.scoreNormSqGradTerm_le`,
  `Papers.arxiv_2508_16306.scoreNormSqGradTerm_four_eq`,
  `Papers.arxiv_2508_16306.integral_norm_jacobian_mul_score_sq_le`: `Lemma A.13` and its `m = 4`
  specialization.

## Source correspondence

* `main.tex`, Lemma A.11 (, lines
  738–762), Lemma A.12 (, lines 770–798), and Lemma A.13
  (, lines 803–816).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff Filter
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Private Algebraic, Continuity, and Differentiation Helpers -/

private theorem continuousOn_finset_sum_local {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] {S : Set α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem continuous_finset_sum_local {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuousOn_univ.mp <|
    continuousOn_finset_sum_local s fun i hi ↦ (hf i hi).continuousOn

private theorem norm_sq_eq_sum_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private theorem frob_norm_sq_eq_sum_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem mul_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x * y| ≤ (a * b) * B ^ (k + l) := by
  rw [abs_mul, pow_add]
  have hm := mul_le_mul hx hy (abs_nonneg _) (mul_nonneg ha (pow_nonneg (by linarith) k))
  linarith [show a * B ^ k * (b * B ^ l) = a * b * (B ^ k * B ^ l) by ring]

private theorem add_pow_bound {B x y a b : ℝ} {k l : ℕ} (hB : 1 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a * B ^ k) (hy : |y| ≤ b * B ^ l) :
    |x + y| ≤ (a + b) * B ^ (max k l) := by
  have hx' := hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left k l)) ha)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right k l)) hb)
  exact (abs_add_le x y).trans (by linarith)

private theorem rpow_le_poly_of_mem_Icc {x ε A B r : ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) (hB : 1 ≤ B) (hx1 : ε ≤ x) (hx2 : x ≤ A * B ^ 2) :
    x ^ r ≤ max (ε ^ r) (A ^ r) * B ^ ⌈2 * max r 0⌉₊ := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
    have hpow : x ^ r ≤ A ^ r * B ^ (2 * r) := by
      have h1 := Real.rpow_le_rpow (le_trans hε.le hx1) hx2 hr
      rw [Real.mul_rpow (by linarith) (sq_nonneg B), ← Real.rpow_two,
        ← Real.rpow_mul (by linarith)] at h1
      exact h1
    have hB_le : B ^ (2 * r) ≤ B ^ ⌈2 * r⌉₊ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB (Nat.le_ceil (2 * r))
    exact hpow.trans (mul_le_mul (le_max_right _ _) hB_le (by positivity)
      (le_trans (by positivity) (le_max_right _ _)))
  · push Not at hr
    rw [max_eq_right hr.le, mul_zero, Nat.ceil_zero, pow_zero, mul_one]
    exact (Real.rpow_le_rpow_of_nonpos hε hx1 hr.le).trans (le_max_left _ _)

private theorem integral_rescaledMarginal_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z, f z ∂rescaledMarginal pData t = ∫ z, rescaledDensity pData t z * f z := by
  have hq_meas : Measurable (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) :=
    ENNReal.measurable_ofReal.comp (contDiff_rescaledDensity pData ht).continuous.measurable
  rw [rescaledMarginal_eq_withDensity pData ht,
    integral_withDensity_eq_integral_toReal_smul hq_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [ENNReal.toReal_ofReal (rescaledDensity_nonneg pData t z)]

private theorem continuousOn_integral_rescaledMarginal_of_dominated {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {a b : ℝ} (ha : 0 < a) {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ s ∈ Icc a b, AEStronglyMeasurable (fun z ↦ f s z) volume)
    (hbdd : ∀ s ∈ Icc a b, ∀ z, ‖rescaledDensity pData s z * f s z‖ ≤ bound z)
    (hbound_int : Integrable bound volume)
    (hcont : ∀ z, ContinuousOn (fun s ↦ f s z) (Icc a b)) :
    ContinuousOn (fun s ↦ ∫ z, f s z ∂rescaledMarginal pData s) (Icc a b) := by
  have hq_time : ∀ z, ContinuousOn (fun s ↦ rescaledDensity pData s z) (Icc a b) := fun z ↦
    (contDiffOn_rescaledDensity pData).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ lt_of_lt_of_le ha hs.1
  refine (continuousOn_of_dominated (s := Icc a b)
    (F := fun s z ↦ rescaledDensity pData s z * f s z) (bound := bound)
    (fun s hs ↦ ((contDiff_rescaledDensity pData
      (lt_of_lt_of_le ha hs.1)).continuous.aestronglyMeasurable).mul (hmeas s hs))
    (fun s hs ↦ Filter.Eventually.of_forall fun z ↦ hbdd s hs z) hbound_int
    (Filter.Eventually.of_forall fun z ↦ (hq_time z).mul (hcont z))).congr
    fun s hs ↦ integral_rescaledMarginal_eq pData (lt_of_lt_of_le ha hs.1) _

private theorem tendsto_integral_rescaledMarginal_of_dominated {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (fun z ↦ f n z) volume)
    (hbound_int : Integrable bound volume)
    (hbdd : ∀ n z, ‖rescaledDensity pData t z * f n z‖ ≤ bound z)
    (hlim : ∀ z, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ ∫ z, f n z ∂rescaledMarginal pData t) atTop
      (𝓝 (∫ z, g z ∂rescaledMarginal pData t)) := by
  rw [show (fun n ↦ ∫ z, f n z ∂rescaledMarginal pData t) =
        fun n ↦ ∫ z, rescaledDensity pData t z * f n z from
      funext fun n ↦ integral_rescaledMarginal_eq pData ht _,
    integral_rescaledMarginal_eq pData ht]
  exact tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (contDiff_rescaledDensity pData ht).continuous.aestronglyMeasurable.mul (hmeas n))
    hbound_int (fun n ↦ Filter.Eventually.of_forall (hbdd n))
    (Filter.Eventually.of_forall fun z ↦ tendsto_const_nhds.mul (hlim z))

private theorem abs_integral_rescaledMarginal_le_of_convGauss {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t w M : ℝ} (ht : 0 < t) (hw : 0 < w) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : ∀ z, ‖rescaledDensity pData t z * f z‖ ≤ M * convGaussPDF pData w z) :
    |∫ z, f z ∂rescaledMarginal pData t| ≤ M := by
  rw [← Real.norm_eq_abs, integral_rescaledMarginal_eq pData ht]
  have h := (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_convGaussPDF pData hw).const_mul M) (Filter.Eventually.of_forall hbdd))
  rwa [integral_const_mul, integral_convGaussPDF pData hw, mul_one] at h

private theorem integrable_volume_of_density_mul_posteriorCube_bound {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hf_bdd : ∀ z,
      ‖f z‖ ≤ C * rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ k) :
    Integrable f volume := by
  obtain ⟨M, _, hM⟩ := rescaledDensity_mul_posterior_pow_le pData ht le_rfl 3 k
  refine ((integrable_convGaussPDF pData
    (mul_pos two_pos (rescaledVariance_pos ht))).const_mul (C * M)).mono' hf_meas
    (Filter.Eventually.of_forall fun z ↦ ?_)
  have hMz : rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ k ≤
      M * convGaussPDF pData (2 * rescaledVariance t) z := by
    simpa [posteriorCubeMoment_def] using hM t ⟨le_rfl, le_rfl⟩ z
  linarith [hf_bdd z, mul_le_mul_of_nonneg_left hMz hC]

private theorem norm_gradient_norm_rescaledScore_sq_eq_sum {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 =
      ∑ i : Fin d, (coordDeriv i (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z) ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gradient_norm_rescaledScore_sq pData ht z, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply_eq, coordDeriv_norm_rescaledScore_sq pData ht i z]

private theorem norm_gradient_norm_rescaledScore_sq_eq_four_mul {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 =
      4 * ‖(rescaledScoreJacobian pData t z).toEuclideanLin (rescaledScore pData t z)‖ ^ 2 := by
  rw [gradient_norm_rescaledScore_sq pData ht z, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), mul_pow]; ring

private theorem norm_gradient_norm_rescaledScore_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 ≤
      4 * ‖rescaledScoreJacobian pData t z‖ ^ 2 * ‖rescaledScore pData t z‖ ^ 2 := by
  rw [norm_gradient_norm_rescaledScore_sq_eq_four_mul pData ht z]
  have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_jacobian_mul_score_le pData t z) 2
  rw [mul_pow] at hle; linarith

private theorem reg_rpow_mul_gradient_norm_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 2) *
      ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 ≤
      4 * ((‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 1) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) := by
  have hRpos : 0 < ‖rescaledScore pData t z‖ ^ 2 + ε := by positivity
  calc
    _ ≤ (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 2) *
          (4 * ‖rescaledScoreJacobian pData t z‖ ^ 2 * ‖rescaledScore pData t z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_gradient_norm_rescaledScore_sq_le pData ht z)
          (by positivity)
    _ ≤ (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 2) *
          (4 * ‖rescaledScoreJacobian pData t z‖ ^ 2 * (‖rescaledScore pData t z‖ ^ 2 + ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    _ = 4 * (((‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 2) *
          (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (1 : ℝ)) *
          ‖rescaledScoreJacobian pData t z‖ ^ 2) := by rw [Real.rpow_one]; ring
    _ = 4 * ((‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 1) *
          ‖rescaledScoreJacobian pData t z‖ ^ 2) := by
        rw [← Real.rpow_add hRpos, show m / 2 - 2 + 1 = m / 2 - 1 by ring]

private theorem coordDeriv_mul {d : ℕ} (i : Fin d) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    coordDeriv i (fun w ↦ f w * g w) z =
      coordDeriv i f z * g z + f z * coordDeriv i g z := by
  rw [coordDeriv_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  ring

private theorem hasFDerivAt_rpow_add_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} {ε r : ℝ} (hε : 0 < ε) (hf_nn : 0 ≤ f z)
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun w ↦ (f w + ε) ^ r)
      ((r * (f z + ε) ^ (r - 1)) • fderiv ℝ f z) z := by
  have hpos : 0 < f z + ε := by linarith
  exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp_hasFDerivAt z
    (hf.hasFDerivAt.add_const ε)

private theorem coordDeriv_rpow_add_const {d : ℕ} (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)} {ε r : ℝ}
    (hε : 0 < ε) (hf_nn : 0 ≤ f z) (hf : DifferentiableAt ℝ f z) :
    coordDeriv i (fun w ↦ (f w + ε) ^ r) z =
      r * (f z + ε) ^ (r - 1) * coordDeriv i f z := by
  rw [coordDeriv_def, (hasFDerivAt_rpow_add_const hε hf_nn hf).fderiv]
  simp [coordDeriv_def]

private theorem contDiff_norm_rescaledScore_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) := by
  have hfn : (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) =
      fun w ↦ ∑ j : Fin d, (rescaledScore pData t w j) ^ 2 :=
    funext fun w ↦ norm_sq_eq_sum_sq (rescaledScore pData t w)
  rw [hfn]
  exact ContDiff.sum fun j _ ↦ (contDiff_rescaledScore_coord pData ht j).pow 2

private theorem continuous_rescaledScoreJacobian {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (rescaledScoreJacobian pData t) := by
  have hdef : rescaledScoreJacobian pData t = fun z ↦
      Matrix.of fun i j ↦ coordDeriv j (fun w ↦ rescaledScore pData t w i) z :=
    funext (rescaledScoreJacobian_def pData t)
  rw [hdef]
  exact continuous_matrix fun i j ↦
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht i) j).continuous

private theorem continuous_norm_gradient_norm_rescaledScore_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun z ↦ ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2) := by
  have heq : (fun z ↦ ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2) =
      fun z ↦ 4 * ‖(rescaledScoreJacobian pData t z).toEuclideanLin
        (rescaledScore pData t z)‖ ^ 2 :=
    funext fun z ↦ norm_gradient_norm_rescaledScore_sq_eq_four_mul pData ht z
  rw [heq]
  exact continuous_const.mul
    ((continuous_rescaledScoreJacobian_mul_rescaledScore pData ht).norm.pow 2)

private theorem continuous_reg_rpow_space {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t ε r : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    Continuous (fun z ↦ (‖rescaledScore pData t z‖ ^ 2 + ε) ^ r) :=
  ((contDiff_norm_rescaledScore_sq pData ht).continuous.add continuous_const).rpow_const fun z ↦
    Or.inl (by dsimp only [Pi.add_apply]; positivity)

private theorem hasDerivAt_reg_rpow_time {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2))
      (m * (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 1) *
        ∑ j : Fin d, rescaledScore pData t z j *
          deriv (fun τ ↦ rescaledScore pData τ z j) t) t := by
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime : DifferentiableAt ℝ (fun τ ↦ rescaledScore pData τ z) t :=
    (((contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds (x := (t, z)) ht)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hsq : ∀ j : Fin d, HasDerivAt (fun τ ↦ (rescaledScore pData τ z j) ^ 2)
      (2 * rescaledScore pData t z j * deriv (fun τ ↦ rescaledScore pData τ z j) t) t := fun j ↦ by
    have hd : HasDerivAt (fun τ ↦ rescaledScore pData τ z j)
        (deriv (fun τ ↦ rescaledScore pData τ z j) t) t :=
      (((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt).comp t htime).hasDerivAt
    simpa [pow_two, two_mul, add_mul, mul_comm, mul_left_comm, mul_assoc] using hd.fun_mul hd
  have hsum : HasDerivAt (fun τ ↦ ‖rescaledScore pData τ z‖ ^ 2 + ε)
      (∑ j : Fin d,
        2 * rescaledScore pData t z j * deriv (fun τ ↦ rescaledScore pData τ z j) t) t := by
    rw [show (fun τ ↦ ‖rescaledScore pData τ z‖ ^ 2 + ε) =
      fun τ ↦ (∑ j : Fin d, (rescaledScore pData τ z j) ^ 2) + ε from
      funext fun τ ↦ by rw [norm_sq_eq_sum_sq]]
    exact (HasDerivAt.fun_sum fun j _ ↦ hsq j).add_const ε
  have hpos : 0 < ‖rescaledScore pData t z‖ ^ 2 + ε := by positivity
  refine ((Real.hasDerivAt_rpow_const (p := m / 2) (Or.inl hpos.ne')).comp t hsum).congr_deriv ?_
  rw [show (∑ j : Fin d,
      2 * rescaledScore pData t z j * deriv (fun τ ↦ rescaledScore pData τ z j) t) =
      2 * ∑ j : Fin d, rescaledScore pData t z j * deriv (fun τ ↦ rescaledScore pData τ z j) t by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  ring

private theorem continuousOn_rescaledScoreJacobian_time {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    (z : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun τ ↦ rescaledScoreJacobian pData τ z) (Ioi 0) := by
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hcomp : ∀ i j : Fin d,
      ContinuousOn (fun τ ↦ rescaledScoreJacobian pData τ z i j) (Ioi 0) := fun i j ↦ by
    let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ rescaledScore pData p.1 p.2 i
    have hf_smooth : ContDiffOn ℝ ∞ f {p | 0 < p.1} :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (contDiffOn_rescaledScore pData))
    let ej : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j 1)
    let inr := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have heval : ContinuousOn (fun τ : ℝ ↦ fderiv ℝ f (τ, z) ej) (Ioi 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp_continuousOn
        ((hf_smooth.fderiv_of_isOpen hopen (m := 1) (by simp)).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ hτ ↦ hτ)
    refine heval.congr fun τ hτ ↦ ?_
    rw [rescaledScoreJacobian_apply, coordDeriv_def]
    have hdiff := (hf_smooth.contDiffAt
      (hopen.mem_nhds (x := (τ, z)) hτ)).differentiableAt (by simp)
    have hcomp_fd : HasFDerivAt (fun w ↦ f (τ, w)) ((fderiv ℝ f (τ, z)).comp inr) z := by
      have h1 : HasFDerivAt f (fderiv ℝ f (τ, z)) ((τ, 0) + inr z) := by
        rw [show ((τ, 0) + inr z : ℝ × EuclideanSpace ℝ (Fin d)) = (τ, z) by ext <;> simp [inr]]
        exact hdiff.hasFDerivAt
      rw [show (fun w ↦ f (τ, w)) = fun w ↦ f ((τ, 0) + inr w) from
        funext fun w ↦ by congr 1; ext <;> simp [inr]]
      exact h1.comp z (inr.hasFDerivAt.const_add (τ, 0))
    change fderiv ℝ (fun w ↦ f (τ, w)) z (EuclideanSpace.single j 1) = fderiv ℝ f (τ, z) ej
    rw [hcomp_fd.fderiv]; rfl
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (hcomp i j)

/-! ### Regularized Time-Derivative Identity -/

private theorem coordDeriv_v_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    let q := rescaledDensity pData t
    let s := rescaledScore pData t
    let R : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ‖s w‖ ^ 2 + ε
    coordDeriv i (fun w ↦ q w * (R w) ^ (m / 2 - 1) * s w j *
        coordDeriv i (fun y ↦ s y j) w) z =
      q z *
        (s z i * (R z) ^ (m / 2 - 1) * s z j * coordDeriv i (fun w ↦ s w j) z +
          ((m / 2 - 1) * (R z) ^ (m / 2 - 2)) * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z *
            s z j * coordDeriv i (fun w ↦ s w j) z +
          (R z) ^ (m / 2 - 1) * coordDeriv i (fun w ↦ s w j) z * coordDeriv i (fun w ↦ s w j) z +
          (R z) ^ (m / 2 - 1) * s z j * coordDeriv i (coordDeriv i (fun w ↦ s w j)) z) := by
  intro q s R
  have hq : DifferentiableAt ℝ q z := (contDiff_rescaledDensity pData ht).differentiable (by simp) z
  have hnsq : DifferentiableAt ℝ (fun w ↦ ‖s w‖ ^ 2) z :=
    (contDiff_norm_rescaledScore_sq pData ht).differentiable (by simp) z
  have hs : DifferentiableAt ℝ (fun w ↦ s w j) z :=
    (contDiff_rescaledScore_coord pData ht j).differentiable (by simp) z
  have hds : DifferentiableAt ℝ (coordDeriv i (fun w ↦ s w j)) z :=
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht j) i).differentiable
      (by simp) z
  have hR : DifferentiableAt ℝ (fun w ↦ (R w) ^ (m / 2 - 1)) z :=
    (hasFDerivAt_rpow_add_const hε (sq_nonneg _) hnsq).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w ↦ q w * (R w) ^ (m / 2 - 1)) z := hq.fun_mul hR
  have h2 : DifferentiableAt ℝ (fun w ↦ q w * (R w) ^ (m / 2 - 1) * s w j) z := h1.fun_mul hs
  rw [coordDeriv_mul i h2 hds, coordDeriv_mul i h1 hs, coordDeriv_mul i hq hR,
    coordDeriv_rescaledDensity pData ht i z,
    coordDeriv_rpow_add_const i hε (sq_nonneg _) hnsq, show m / 2 - 1 - 1 = m / 2 - 2 by ring]
  ring

/-- Pointwise algebraic identity decomposing `∂_t (q_t R_ε^{m/2})` into two divergence terms plus
the negative Frobenius and norm-squared gradient terms. -/
private theorem reg_fpe_pointwise_identity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    let q := rescaledDensity pData t
    let s := rescaledScore pData t
    let R : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ‖s w‖ ^ 2 + ε
    let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i w ↦ coordDeriv i q w * (R w) ^ (m / 2)
    let v : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j w ↦
      q w * (R w) ^ (m / 2 - 1) * s w j * coordDeriv i (fun y ↦ s y j) w
    deriv (fun τ ↦ rescaledDensity pData τ z) t * (R z) ^ (m / 2) +
      q z * deriv (fun τ ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)) t =
      Real.exp (2 * t) *
        ((∑ i : Fin d, coordDeriv i (u i) z) +
          m * (∑ i : Fin d, ∑ j : Fin d, coordDeriv i (v i j) z) -
          m * (q z * ((R z) ^ (m / 2 - 1) * ‖rescaledScoreJacobian pData t z‖ ^ 2)) -
          (m * (m - 2) / 4) *
            (q z * ((R z) ^ (m / 2 - 2) *
              ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2))) := by
  intro q s R u v
  have hnsq_diff : DifferentiableAt ℝ (fun w ↦ ‖s w‖ ^ 2) z :=
    (contDiff_norm_rescaledScore_sq pData ht).differentiable (by simp) z
  have hdq_diff : ∀ i : Fin d, DifferentiableAt ℝ (coordDeriv i q) z := fun i ↦
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledDensity pData ht) i).differentiable
      (by simp) z
  have hR_diff : ∀ r : ℝ, DifferentiableAt ℝ (fun w ↦ (R w) ^ r) z := fun r ↦
    (hasFDerivAt_rpow_add_const hε (sq_nonneg _) hnsq_diff).differentiableAt
  have hsum_sj_ds : ∀ i : Fin d,
      (∑ j : Fin d, s z j * coordDeriv i (fun w ↦ s w j) z) =
        2⁻¹ * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z := fun i ↦ by
    rw [coordDeriv_norm_rescaledScore_sq pData ht i z]
    have heq : (∑ j : Fin d, rescaledScoreJacobian pData t z i j * s z j) =
        ∑ j : Fin d, s z j * coordDeriv i (fun w ↦ s w j) z :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [rescaledScoreJacobian_symm pData ht z i j, rescaledScoreJacobian_apply]; ring
    rw [heq]; ring
  have hu_deriv : (∑ i : Fin d, coordDeriv i (u i) z) =
      scalarLaplacian q z * (R z) ^ (m / 2) +
        (m / 2) * q z * (R z) ^ (m / 2 - 1) *
          ∑ i : Fin d, s z i * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z := by
    have hpt : ∀ i : Fin d, coordDeriv i (u i) z =
        coordDeriv i (coordDeriv i q) z * (R z) ^ (m / 2) +
          (m / 2) * q z * (R z) ^ (m / 2 - 1) *
            (s z i * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z) := fun i ↦ by
      rw [coordDeriv_mul i (hdq_diff i) (hR_diff (m / 2)),
        coordDeriv_rpow_add_const i hε (sq_nonneg _) hnsq_diff,
        coordDeriv_rescaledDensity pData ht i z]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, scalarLaplacian_def]
  have hv_deriv : m * (∑ i : Fin d, ∑ j : Fin d, coordDeriv i (v i j) z) =
      (m / 2) * q z * (R z) ^ (m / 2 - 1) *
        (∑ i : Fin d, s z i * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z) +
      (m * (m - 2) / 4) * q z * (R z) ^ (m / 2 - 2) *
        ‖gradient (fun w ↦ ‖s w‖ ^ 2) z‖ ^ 2 +
      m * q z * (R z) ^ (m / 2 - 1) * ‖rescaledScoreJacobian pData t z‖ ^ 2 +
      m * q z * (R z) ^ (m / 2 - 1) * ∑ j : Fin d, s z j * vecLaplacian s z j := by
    have hpt : ∀ i j : Fin d, coordDeriv i (v i j) z =
        q z * (R z) ^ (m / 2 - 1) * s z i * (s z j * coordDeriv i (fun w ↦ s w j) z) +
        (m / 2 - 1) * q z * (R z) ^ (m / 2 - 2) * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z *
          (s z j * coordDeriv i (fun w ↦ s w j) z) +
        q z * (R z) ^ (m / 2 - 1) * (coordDeriv i (fun w ↦ s w j) z) ^ 2 +
        q z * (R z) ^ (m / 2 - 1) * (s z j * coordDeriv i (coordDeriv i (fun w ↦ s w j)) z) :=
      fun i j ↦ by rw [coordDeriv_v_eq pData hε ht i j z]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hS1 : (∑ i : Fin d, ∑ j : Fin d,
        q z * (R z) ^ (m / 2 - 1) * s z i * (s z j * coordDeriv i (fun w ↦ s w j) z)) =
        2⁻¹ * q z * (R z) ^ (m / 2 - 1) *
          ∑ i : Fin d, s z i * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z := by
      simp_rw [← Finset.mul_sum, hsum_sj_ds]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hS2 : (∑ i : Fin d, ∑ j : Fin d,
        (m / 2 - 1) * q z * (R z) ^ (m / 2 - 2) * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z *
          (s z j * coordDeriv i (fun w ↦ s w j) z)) =
        ((m - 2) / 4) * q z * (R z) ^ (m / 2 - 2) * ‖gradient (fun w ↦ ‖s w‖ ^ 2) z‖ ^ 2 := by
      simp_rw [← Finset.mul_sum, hsum_sj_ds]
      rw [norm_gradient_norm_rescaledScore_sq_eq_sum pData ht z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hS3 : (∑ i : Fin d, ∑ j : Fin d,
        q z * (R z) ^ (m / 2 - 1) * (coordDeriv i (fun w ↦ s w j) z) ^ 2) =
        q z * (R z) ^ (m / 2 - 1) * ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
      rw [frob_norm_sq_eq_sum_sq, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, rescaledScoreJacobian_apply]
      rfl
    have hS4 : (∑ i : Fin d, ∑ j : Fin d,
        q z * (R z) ^ (m / 2 - 1) * (s z j * coordDeriv i (coordDeriv i (fun w ↦ s w j)) z)) =
        q z * (R z) ^ (m / 2 - 1) * ∑ j : Fin d, s z j * vecLaplacian s z j := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, vecLaplacian_apply, scalarLaplacian_def]
    rw [hS1, hS2, hS3, hS4]; ring
  rw [deriv_rescaledDensity_eq_exp_mul_scalarLaplacian pData ht z,
    (hasDerivAt_reg_rpow_time pData hε ht z).deriv]
  have htime_sum : (∑ j : Fin d, s z j * deriv (fun τ ↦ rescaledScore pData τ z j) t) =
      Real.exp (2 * t) * (∑ j : Fin d, s z j * vecLaplacian s z j) +
      Real.exp (2 * t) * (∑ i : Fin d, s z i * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z) := by
    have hpt : ∀ j : Fin d, s z j * deriv (fun τ ↦ rescaledScore pData τ z j) t =
        Real.exp (2 * t) * (s z j * vecLaplacian s z j) +
        Real.exp (2 * t) * (s z j * coordDeriv j (fun w ↦ ‖s w‖ ^ 2) z) := fun j ↦ by
      rw [rescaledScore_fpe_coord pData ht j z]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [htime_sum, hu_deriv, hv_deriv]; ring

/-- Regularized time-derivative identity for `(‖s_r(τ, z)‖^2 + ε)^(m/2)` for `m ≥ 2` and `ε > 0`. -/
private theorem hasDerivAt_integral_reg_rpow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m ε t : ℝ} (hm : 2 ≤ m) (hε : 0 < ε) (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ ∫ z, (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2) ∂rescaledMarginal pData τ)
      (Real.exp (2 * t) *
        (-m * ∫ z, (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 1) *
            ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t -
          (m * (m - 2) / 4) * ∫ z, (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 2) *
            ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2
            ∂rescaledMarginal pData t)) t := by
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hab : a ≤ b := le_trans hat.le htb.le
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  let A : ℝ := C ^ 2 + ε + 1
  have hA1 : 1 ≤ A := by dsimp [A]; nlinarith
  let N₁ : ℕ := ⌈2 * max (m / 2) 0⌉₊
  let N₂ : ℕ := ⌈2 * max (m / 2 - 1) 0⌉₊
  let N₃ : ℕ := ⌈2 * max (m / 2 - 2) 0⌉₊
  let K₁ : ℝ := max (ε ^ (m / 2)) (A ^ (m / 2))
  let K₂ : ℝ := max (ε ^ (m / 2 - 1)) (A ^ (m / 2 - 1))
  let K₃ : ℝ := max (ε ^ (m / 2 - 2)) (A ^ (m / 2 - 2))
  have hK₁0 : 0 ≤ K₁ := le_trans (by positivity) (le_max_left _ _)
  have hK₂0 : 0 ≤ K₂ := le_trans (by positivity) (le_max_left _ _)
  have hK₃0 : 0 ≤ K₃ := le_trans (by positivity) (le_max_left _ _)
  have hR_rpow : ∀ (r τ : ℝ), τ ∈ Icc a b → ∀ z,
      |(‖rescaledScore pData τ z‖ ^ 2 + ε) ^ r| ≤
        max (ε ^ r) (A ^ r) * (posteriorCubeMoment pData τ z) ^ ⌈2 * max r 0⌉₊ := by
    intro r τ hτ z
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha hτ.1
    have hB1 := one_le_posteriorCubeMoment pData hτ_pos z
    have hB2 : 1 ≤ (posteriorCubeMoment pData τ z) ^ 2 := by nlinarith
    have hRpos : 0 < ‖rescaledScore pData τ z‖ ^ 2 + ε := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hRpos r)]
    have hs2 : ‖rescaledScore pData τ z‖ ^ 2 ≤ C ^ 2 * (posteriorCubeMoment pData τ z) ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hC τ hτ z).1 2
      linarith [show (C * posteriorCubeMoment pData τ z) ^ 2 =
        C ^ 2 * (posteriorCubeMoment pData τ z) ^ 2 by ring]
    exact rpow_le_poly_of_mem_Icc hε hA1 hB1 (by linarith [sq_nonneg ‖rescaledScore pData τ z‖])
      (by dsimp [A]; nlinarith)
  let Nmax : ℕ := max (N₁ + 1) (N₂ + 4)
  obtain ⟨M₀, hM₀0, hM₀⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 Nmax
  let M : ℝ := max (K₁ * M₀) ((C * K₁ + m * K₂ * C ^ 2) * M₀)
  have hΦ_meas : ∀ τ ∈ Ioo a b,
      AEStronglyMeasurable (fun z ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)) volume :=
    fun τ hτ ↦ (continuous_reg_rpow_space pData (lt_trans ha hτ.1) hε).aestronglyMeasurable
  have hΦ'_meas : AEStronglyMeasurable
      (fun z ↦ deriv (fun τ ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)) t) volume := by
    have heq : (fun z ↦ deriv (fun τ ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)) t) =
        fun z ↦ m * (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2 - 1) *
          ∑ j : Fin d, rescaledScore pData t z j *
            (Real.exp (2 * t) * vecLaplacian (rescaledScore pData t) z j +
              Real.exp (2 * t) * coordDeriv j (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z) := by
      ext z
      rw [(hasDerivAt_reg_rpow_time pData hε ht z).deriv]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [rescaledScore_fpe_coord pData ht j z]
    rw [heq]
    have hcont_sum : Continuous fun z ↦ ∑ j : Fin d, rescaledScore pData t z j *
        (Real.exp (2 * t) * vecLaplacian (rescaledScore pData t) z j +
          Real.exp (2 * t) * coordDeriv j (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z) :=
      continuous_finset_sum_local Finset.univ fun j _ ↦
        (contDiff_rescaledScore_coord pData ht j).continuous.mul
          ((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
              (continuous_vecLaplacian_rescaledScore pData ht))).add
            (continuous_const.mul (contDiff_coordDeriv_of_contDiff
              (contDiff_norm_rescaledScore_sq pData ht) j).continuous))
    exact ((continuous_const.mul (continuous_reg_rpow_space pData ht hε)).mul
      hcont_sum).aestronglyMeasurable
  have hΦ_diff : ∀ τ ∈ Ioo a b, ∀ z,
      DifferentiableAt ℝ (fun s ↦ (‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2)) τ :=
    fun τ hτ z ↦ (hasDerivAt_reg_rpow_time pData hε (lt_trans ha hτ.1) z).differentiableAt
  have hconv_nn : ∀ z, 0 ≤ convGaussPDF pData (2 * rescaledVariance b) z :=
    convGaussPDF_nonneg pData (mul_pos two_pos (rescaledVariance_pos (lt_trans ht htb)))
  have hΦ_bdd : ∀ z,
      ‖rescaledDensity pData t z * (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2)‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := fun z ↦ by
    have hq0 := rescaledDensity_nonneg pData t z
    have hB1 := one_le_posteriorCubeMoment pData ht z
    have hMz : rescaledDensity pData t z * (posteriorCubeMoment pData t z) ^ Nmax ≤
        M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by
      simpa [posteriorCubeMoment_def] using hM₀ t ⟨hat.le, htb.le⟩ z
    have hR : |(‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2)| ≤
        K₁ * (posteriorCubeMoment pData t z) ^ Nmax :=
      (hR_rpow (m / 2) t ⟨hat.le, htb.le⟩ z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1 (le_trans (Nat.le_succ N₁) (le_max_left _ _))) hK₁0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    have h1 := mul_le_mul_of_nonneg_left hR hq0
    have h2 := mul_le_mul_of_nonneg_left hMz hK₁0
    have h3 := mul_le_mul_of_nonneg_right (le_max_left (K₁ * M₀)
      ((C * K₁ + m * K₂ * C ^ 2) * M₀)) (hconv_nn z)
    linarith
  have hΦ'_bdd : ∀ τ ∈ Ioo a b, ∀ z,
      ‖deriv (fun s ↦ rescaledDensity pData s z) τ *
          (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2) +
        rescaledDensity pData τ z *
          deriv (fun s ↦ (‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2)) τ‖ ≤
        M * convGaussPDF pData (2 * rescaledVariance b) z := by
    intro τ hτ z
    have hτ_icc : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.le⟩
    have hτ_pos : 0 < τ := lt_trans ha hτ.1
    have hq_pos := rescaledDensity_pos pData hτ_pos z
    have hB1 := one_le_posteriorCubeMoment pData hτ_pos z
    obtain ⟨hs, _, _, _, hdt_s, hdt_q⟩ := hC τ hτ_icc z
    have h1 : |deriv (fun s ↦ rescaledDensity pData s z) τ / rescaledDensity pData τ z *
        (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)| ≤
        (C * K₁) * (posteriorCubeMoment pData τ z) ^ (1 + N₁) :=
      mul_pow_bound hB1 hC0 (by simpa using hdt_q) (hR_rpow (m / 2) τ hτ_icc z)
    have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hs_time : DifferentiableAt ℝ (fun s ↦ rescaledScore pData s z) τ :=
      (((contDiffOn_rescaledScore pData).contDiffAt (hopen.mem_nhds (x := (τ, z)) hτ_pos)).comp τ
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hinner : ∑ j : Fin d, rescaledScore pData τ z j *
        deriv (fun s ↦ rescaledScore pData s z j) τ =
        ⟪rescaledScore pData τ z, deriv (fun s ↦ rescaledScore pData s z) τ⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcomp : HasDerivAt (fun s ↦ rescaledScore pData s z j)
          ((deriv (fun s ↦ rescaledScore pData s z) τ) j) τ :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt τ hs_time.hasDerivAt
      rw [hcomp.deriv]; simp [mul_comm]
    have hsum_le : |∑ j : Fin d, rescaledScore pData τ z j *
        deriv (fun s ↦ rescaledScore pData s z j) τ| ≤
        C ^ 2 * (posteriorCubeMoment pData τ z) ^ 4 := by
      rw [hinner, ← Real.norm_eq_abs]
      have hle := (norm_inner_le_norm (𝕜 := ℝ) (rescaledScore pData τ z)
        (deriv (fun s ↦ rescaledScore pData s z) τ)).trans
        (mul_le_mul hs hdt_s (norm_nonneg _) (by positivity))
      linarith [show C * posteriorCubeMoment pData τ z * (C * posteriorCubeMoment pData τ z ^ 3) =
        C ^ 2 * posteriorCubeMoment pData τ z ^ 4 by ring]
    have h2 : |m * (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2 - 1) *
        ∑ j : Fin d, rescaledScore pData τ z j * deriv (fun s ↦ rescaledScore pData s z j) τ| ≤
        (m * K₂ * C ^ 2) * (posteriorCubeMoment pData τ z) ^ (N₂ + 4) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ m)]
      have hmul := mul_pow_bound hB1 hK₂0 (hR_rpow (m / 2 - 1) τ hτ_icc z) hsum_le
      nlinarith [mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ m)]
    have hadd := add_pow_bound hB1 (mul_nonneg hC0 hK₁0) (by positivity) h1 h2
    have hfac : deriv (fun s ↦ rescaledDensity pData s z) τ *
          (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2) +
        rescaledDensity pData τ z *
          deriv (fun s ↦ (‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2)) τ =
        rescaledDensity pData τ z *
          (deriv (fun s ↦ rescaledDensity pData s z) τ / rescaledDensity pData τ z *
            (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2) +
          m * (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2 - 1) *
            ∑ j : Fin d, rescaledScore pData τ z j *
              deriv (fun s ↦ rescaledScore pData s z j) τ) := by
      rw [(hasDerivAt_reg_rpow_time pData hε hτ_pos z).deriv]
      field_simp [hq_pos.ne']
    have hMz : rescaledDensity pData τ z * (posteriorCubeMoment pData τ z) ^ Nmax ≤
        M₀ * convGaussPDF pData (2 * rescaledVariance b) z := by
      simpa [posteriorCubeMoment_def] using hM₀ τ hτ_icc z
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    rw [show max (1 + N₁) (N₂ + 4) = Nmax by dsimp [Nmax]; omega] at hadd
    have hA := mul_le_mul_of_nonneg_left hadd hq_pos.le
    have hB := mul_le_mul_of_nonneg_left hMz (by positivity : 0 ≤ C * K₁ + m * K₂ * C ^ 2)
    have hM_le := mul_le_mul_of_nonneg_right
      (le_max_right (K₁ * M₀) ((C * K₁ + m * K₂ * C ^ 2) * M₀)) (hconv_nn z)
    linarith
  have hleib := hasDerivAt_integral_rescaledDensity_mul pData ha hat htb
    hΦ_meas hΦ'_meas hΦ_diff hΦ_bdd hΦ'_bdd
  let q := rescaledDensity pData t
  let s := rescaledScore pData t
  let R : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ‖s w‖ ^ 2 + ε
  let u : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i w ↦ coordDeriv i q w * (R w) ^ (m / 2)
  let v : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j w ↦
    q w * (R w) ^ (m / 2 - 1) * s w j * coordDeriv i (fun y ↦ s y j) w
  let T₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    q w * ((R w) ^ (m / 2 - 1) * ‖rescaledScoreJacobian pData t w‖ ^ 2)
  let T₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦
    q w * ((R w) ^ (m / 2 - 2) * ‖gradient (fun y ↦ ‖s y‖ ^ 2) w‖ ^ 2)
  have ht_icc : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have hq_diff : Differentiable ℝ q := (contDiff_rescaledDensity pData ht).differentiable (by simp)
  have hnsq_diff : Differentiable ℝ (fun w ↦ ‖s w‖ ^ 2) :=
    (contDiff_norm_rescaledScore_sq pData ht).differentiable (by simp)
  have hs_diff : ∀ j : Fin d, Differentiable ℝ (fun w ↦ s w j) := fun j ↦
    (contDiff_rescaledScore_coord pData ht j).differentiable (by simp)
  have hds_diff : ∀ i j : Fin d, Differentiable ℝ (coordDeriv i (fun w ↦ s w j)) := fun i j ↦
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht j) i).differentiable
      (by simp)
  have hdq_diff : ∀ i : Fin d, Differentiable ℝ (coordDeriv i q) := fun i ↦
    (contDiff_coordDeriv_of_contDiff (contDiff_rescaledDensity pData ht) i).differentiable (by simp)
  have hR_diff : ∀ r : ℝ, Differentiable ℝ (fun w ↦ (R w) ^ r) := fun r w ↦
    (hasFDerivAt_rpow_add_const hε (sq_nonneg _) (hnsq_diff w)).differentiableAt
  have hs_entry_le : ∀ (j : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |s z j| ≤ C * (posteriorCubeMoment pData t z) ^ 1 := fun j z ↦ by
    rw [pow_one]
    exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s z) j : |s z j| ≤ ‖s z‖).trans
      (hC t ht_icc z).1
  have hjac_entry_le : ∀ (i j : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |coordDeriv i (fun w ↦ s w j) z| ≤ C * (posteriorCubeMoment pData t z) ^ 2 := fun i j z ↦ by
    have hsq : |rescaledScoreJacobian pData t z j i| ^ 2 ≤
        ‖rescaledScoreJacobian pData t z‖ ^ 2 := by
      rw [frob_norm_sq_eq_sum_sq, sq_abs]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j))
    rw [← rescaledScoreJacobian_apply]
    have hle : |rescaledScoreJacobian pData t z j i| ≤ ‖rescaledScoreJacobian pData t z‖ := by
      nlinarith [abs_nonneg (rescaledScoreJacobian pData t z j i),
        norm_nonneg (rescaledScoreJacobian pData t z)]
    exact hle.trans (hC t ht_icc z).2.1
  have hcd_nsq_le : ∀ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z| ≤
        (2 * C ^ 2) * (posteriorCubeMoment pData t z) ^ 3 := fun i z ↦ by
    obtain ⟨hs, hjac, _, _, _, _⟩ := hC t ht_icc z
    have hsq : |coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z| ^ 2 ≤
        ‖gradient (fun w ↦ ‖s w‖ ^ 2) z‖ ^ 2 := by
      dsimp [s]; rw [norm_gradient_norm_rescaledScore_sq_eq_sum pData ht z, sq_abs]
      exact Finset.single_le_sum
        (f := fun k : Fin d ↦ coordDeriv k (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hgrad_le : |coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z| ≤
        ‖gradient (fun w ↦ ‖s w‖ ^ 2) z‖ := by
      nlinarith [abs_nonneg (coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z),
        norm_nonneg (gradient (fun w ↦ ‖s w‖ ^ 2) z)]
    refine hgrad_le.trans ?_
    rw [gradient_norm_rescaledScore_sq pData ht z, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hle := (norm_jacobian_mul_score_le pData t z).trans
      (mul_le_mul hjac hs (norm_nonneg _) (by positivity))
    nlinarith [show C * (posteriorCubeMoment pData t z) ^ 2 * (C * posteriorCubeMoment pData t z) =
      C ^ 2 * (posteriorCubeMoment pData t z) ^ 3 by ring]
  have hq2_div_le : ∀ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)),
      |coordDeriv i (coordDeriv i q) z / q z| ≤
        (C + C ^ 2) * (posteriorCubeMoment pData t z) ^ 2 := fun i z ↦ by
    rw [show coordDeriv i (coordDeriv i q) z / q z =
      rescaledScoreJacobian pData t z i i + s z i * s z i by
      rw [rescaledScoreJacobian_eq_coordDeriv_div_sub pData ht i i z]; ring]
    have h1 := hjac_entry_le i i z
    rw [← rescaledScoreJacobian_apply] at h1
    have h2 : |s z i * s z i| ≤ C ^ 2 * (posteriorCubeMoment pData t z) ^ 2 := by
      simpa [sq] using mul_pow_bound (one_le_posteriorCubeMoment pData ht z) hC0
        (hs_entry_le i z) (hs_entry_le i z)
    exact (abs_add_le _ _).trans (by linarith)
  have hu_int : ∀ i : Fin d, Integrable (u i) volume := fun i ↦ by
    refine integrable_volume_of_density_mul_posteriorCube_bound pData ht
      ((hdq_diff i).continuous.mul (hR_diff (m / 2)).continuous).aestronglyMeasurable
      (C := C * K₁) (k := 1 + N₁) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hmul := mul_pow_bound (one_le_posteriorCubeMoment pData ht z) hC0
      (hs_entry_le i z) (hR_rpow (m / 2) t ht_icc z)
    rw [Real.norm_eq_abs, show u i z = q z * (s z i * (R z) ^ (m / 2)) by
        dsimp [u]; rw [coordDeriv_rescaledDensity pData ht i z, mul_assoc],
      abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left hmul hq0]
  have hdu_int : ∀ i : Fin d, Integrable (coordDeriv i (u i)) volume := fun i ↦ by
    have hcont : Continuous (coordDeriv i (u i)) := by
      rw [show coordDeriv i (u i) = fun z ↦
          coordDeriv i (coordDeriv i q) z * (R z) ^ (m / 2) +
            coordDeriv i q z * ((m / 2) * (R z) ^ (m / 2 - 1) *
              coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z) from funext fun z ↦ by
        rw [coordDeriv_mul i (hdq_diff i z) (hR_diff (m / 2) z),
          coordDeriv_rpow_add_const i hε (sq_nonneg _) (hnsq_diff z)]]
      exact ((contDiff_coordDeriv_of_contDiff
          (contDiff_coordDeriv_of_contDiff (contDiff_rescaledDensity pData ht) i) i).continuous.mul
          (hR_diff (m / 2)).continuous).add
        ((hdq_diff i).continuous.mul ((continuous_const.mul (hR_diff (m / 2 - 1)).continuous).mul
          (contDiff_coordDeriv_of_contDiff (contDiff_norm_rescaledScore_sq pData ht) i).continuous))
    refine integrable_volume_of_density_mul_posteriorCube_bound pData ht
      hcont.aestronglyMeasurable (C := (C + C ^ 2) * K₁ + C * (m / 2) * K₂ * (2 * C ^ 2))
      (k := max (2 + N₁) (1 + N₂ + 3)) (by positivity) fun z ↦ ?_
    have hq_pos := rescaledDensity_pos pData ht z
    have hB1 := one_le_posteriorCubeMoment pData ht z
    have hform : coordDeriv i (u i) z = q z *
        (coordDeriv i (coordDeriv i q) z / q z * (R z) ^ (m / 2) +
          s z i * (m / 2) * (R z) ^ (m / 2 - 1) * coordDeriv i (fun w ↦ ‖s w‖ ^ 2) z) := by
      rw [coordDeriv_mul i (hdq_diff i z) (hR_diff (m / 2) z),
        coordDeriv_rpow_add_const i hε (sq_nonneg _) (hnsq_diff z),
        coordDeriv_rescaledDensity pData ht i z]
      dsimp only [q, s, R]; field_simp [hq_pos.ne']
    have hb1 := mul_pow_bound hB1 (by positivity) (hq2_div_le i z) (hR_rpow (m / 2) t ht_icc z)
    have hb2a : |s z i * (m / 2)| ≤ (C * (m / 2)) * (posteriorCubeMoment pData t z) ^ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m / 2)]; nlinarith [hs_entry_le i z]
    have hb2 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 (by positivity) hb2a (hR_rpow (m / 2 - 1) t ht_icc z)) (hcd_nsq_le i z)
    have hadd := add_pow_bound hB1 (by positivity) (by positivity) hb1 hb2
    rw [hform, Real.norm_eq_abs, abs_mul, abs_of_pos hq_pos]
    linarith [mul_le_mul_of_nonneg_left hadd hq_pos.le]
  have hv_int : ∀ i j : Fin d, Integrable (v i j) volume := fun i j ↦ by
    refine integrable_volume_of_density_mul_posteriorCube_bound pData ht
      ((((hq_diff.continuous.mul (hR_diff (m / 2 - 1)).continuous).mul
        (hs_diff j).continuous).mul (hds_diff i j).continuous)).aestronglyMeasurable
      (C := K₂ * C * C) (k := N₂ + 1 + 2) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hB1 := one_le_posteriorCubeMoment pData ht z
    have h2 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 hK₂0 (hR_rpow (m / 2 - 1) t ht_icc z) (hs_entry_le j z))
      (hjac_entry_le i j z)
    rw [Real.norm_eq_abs, show v i j z = q z * ((R z) ^ (m / 2 - 1) * s z j *
        coordDeriv i (fun w ↦ s w j) z) by dsimp [v]; ring, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left h2 hq0]
  have hdv_int : ∀ i j : Fin d, Integrable (coordDeriv i (v i j)) volume := fun i j ↦ by
    have hcont : Continuous (coordDeriv i (v i j)) := by
      rw [show coordDeriv i (v i j) = _ from funext fun z ↦ coordDeriv_v_eq pData hε ht i j z]
      have hcd_nsq := (contDiff_coordDeriv_of_contDiff
        (contDiff_norm_rescaledScore_sq pData ht) i).continuous
      have hcd2_s := (contDiff_coordDeriv_of_contDiff
        (contDiff_coordDeriv_of_contDiff (contDiff_rescaledScore_coord pData ht j) i) i).continuous
      exact hq_diff.continuous.mul
        (((((hs_diff i).continuous.mul (hR_diff (m / 2 - 1)).continuous).mul
            (hs_diff j).continuous).mul (hds_diff i j).continuous).add
          ((((continuous_const.mul (hR_diff (m / 2 - 2)).continuous).mul hcd_nsq).mul
            (hs_diff j).continuous).mul (hds_diff i j).continuous) |>.add
          (((hR_diff (m / 2 - 1)).continuous.mul (hds_diff i j).continuous).mul
            (hds_diff i j).continuous) |>.add
          (((hR_diff (m / 2 - 1)).continuous.mul (hs_diff j).continuous).mul hcd2_s))
    refine integrable_volume_of_density_mul_posteriorCube_bound pData ht
      hcont.aestronglyMeasurable
      (C := C * K₂ * C * C + |m / 2 - 1| * K₃ * (2 * C ^ 2) * C * C + K₂ * C * C + K₂ * C * C)
      (k := max (max (max (1 + N₂ + 1 + 2) (N₃ + 3 + 1 + 2)) (N₂ + 2 + 2)) (N₂ + 1 + 3))
      (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hB1 := one_le_posteriorCubeMoment pData ht z
    have hb1 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 (by positivity)
        (mul_pow_bound hB1 hC0 (hs_entry_le i z) (hR_rpow (m / 2 - 1) t ht_icc z))
        (hs_entry_le j z)) (hjac_entry_le i j z)
    have hm2_r : |(m / 2 - 1) * (R z) ^ (m / 2 - 2)| ≤
        (|m / 2 - 1| * K₃) * (posteriorCubeMoment pData t z) ^ N₃ := by
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hR_rpow (m / 2 - 2) t ht_icc z)
        (abs_nonneg (m / 2 - 1))]
    have hb2 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 (by positivity)
        (mul_pow_bound hB1 (by positivity) hm2_r (hcd_nsq_le i z))
        (hs_entry_le j z)) (hjac_entry_le i j z)
    have hb3 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 hK₂0 (hR_rpow (m / 2 - 1) t ht_icc z) (hjac_entry_le i j z))
      (hjac_entry_le i j z)
    have hb4 := mul_pow_bound hB1 (by positivity)
      (mul_pow_bound hB1 hK₂0 (hR_rpow (m / 2 - 1) t ht_icc z) (hs_entry_le j z))
      ((hC t ht_icc z).2.2.1 j i i)
    have hsum := add_pow_bound hB1 (by positivity) (by positivity)
      (add_pow_bound hB1 (by positivity) (by positivity)
        (add_pow_bound hB1 (by positivity) (by positivity) hb1 hb2) hb3) hb4
    rw [coordDeriv_v_eq pData hε ht i j z, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left hsum hq0]
  have hT₁_int : Integrable T₁ volume := by
    refine integrable_volume_of_density_mul_posteriorCube_bound pData ht
      ((hq_diff.continuous.mul ((hR_diff (m / 2 - 1)).continuous.mul
        ((continuous_rescaledScoreJacobian pData ht).norm.pow 2)))).aestronglyMeasurable
      (C := K₂ * C ^ 2) (k := N₂ + 4) (by positivity) fun z ↦ ?_
    have hq0 := rescaledDensity_nonneg pData t z
    have hjac : |‖rescaledScoreJacobian pData t z‖ ^ 2| ≤
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hC t ht_icc z).2.1 2,
        show (C * (posteriorCubeMoment pData t z) ^ 2) ^ 2 =
          C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 by ring]
    have hm1 := mul_pow_bound (one_le_posteriorCubeMoment pData ht z) hK₂0
      (hR_rpow (m / 2 - 1) t ht_icc z) hjac
    rw [Real.norm_eq_abs, show T₁ z = q z * ((R z) ^ (m / 2 - 1) *
        ‖rescaledScoreJacobian pData t z‖ ^ 2) from rfl, abs_mul, abs_of_nonneg hq0]
    linarith [mul_le_mul_of_nonneg_left hm1 hq0]
  have hT₂_int : Integrable T₂ volume :=
    (hT₁_int.const_mul 4).mono'
      (hq_diff.continuous.mul ((hR_diff (m / 2 - 2)).continuous.mul
        (continuous_norm_gradient_norm_rescaledScore_sq pData ht))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData t z) (by positivity))]
        have h := mul_le_mul_of_nonneg_left
          (reg_rpow_mul_gradient_norm_sq_le pData (m := m) hε ht z)
          (rescaledDensity_nonneg pData t z)
        dsimp [T₁, T₂]; linarith)
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ i : Fin d, coordDeriv i (u i) z
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ m * ∑ i : Fin d, ∑ j : Fin d, coordDeriv i (v i j) z
  have hf₁ : Integrable f₁ volume := integrable_finsetSum Finset.univ fun i _ ↦ hdu_int i
  have hf₂ : Integrable f₂ volume :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hdv_int i j).const_mul m
  have hf12 : Integrable (fun z ↦ f₁ z + f₂ z) volume := hf₁.add hf₂
  have hf123 : Integrable (fun z ↦ f₁ z + f₂ z - m * T₁ z) volume := hf12.sub (hT₁_int.const_mul m)
  have hu_zero : ∫ z, f₁ z = 0 := by
    rw [show ∫ z, f₁ z = ∑ i : Fin d, ∫ z, coordDeriv i (u i) z from
      integral_finsetSum _ fun i _ ↦ hdu_int i]
    exact Finset.sum_eq_zero fun i _ ↦
      integral_coordDeriv_eq_zero i ((hdq_diff i).mul (hR_diff (m / 2))) (hu_int i) (hdu_int i)
  have hv_zero : ∫ z, f₂ z = 0 := by
    rw [show ∫ z, f₂ z = m * ∑ i : Fin d, ∫ z, ∑ j : Fin d, coordDeriv i (v i j) z by
      dsimp [f₂]; rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hdv_int i j]]
    have hzero : (∑ i : Fin d, ∫ z, (∑ j : Fin d, coordDeriv i (v i j) z)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_finsetSum _ fun j _ ↦ hdv_int i j]
        exact Finset.sum_eq_zero fun j _ ↦ integral_coordDeriv_eq_zero i
          (((hq_diff.mul (hR_diff (m / 2 - 1))).mul (hs_diff j)).mul (hds_diff i j))
          (hv_int i j) (hdv_int i j)
    rw [hzero, mul_zero]
  refine hleib.congr_deriv ?_
  rw [show (fun z ↦ deriv (fun τ ↦ rescaledDensity pData τ z) t *
        (‖rescaledScore pData t z‖ ^ 2 + ε) ^ (m / 2) +
      rescaledDensity pData t z *
        deriv (fun τ ↦ (‖rescaledScore pData τ z‖ ^ 2 + ε) ^ (m / 2)) t) =
      fun z ↦ Real.exp (2 * t) * (f₁ z + f₂ z - m * T₁ z - (m * (m - 2) / 4) * T₂ z) from
    funext fun z ↦ reg_fpe_pointwise_identity pData hε ht z]
  rw [integral_const_mul, integral_sub hf123 (hT₂_int.const_mul _),
    integral_sub hf12 (hT₁_int.const_mul m), integral_add hf₁ hf₂, hu_zero, hv_zero,
    integral_const_mul, integral_const_mul, integral_rescaledMarginal_eq pData ht,
    integral_rescaledMarginal_eq pData ht]
  dsimp [T₁, T₂]; ring

/-! ### Lemma A.11 (`m = 2`) -/

/-- **Lemma A.11**: exact time derivative of the second score
moment `d/dt E_{q_t}[‖s_r(t, z)‖^2] = -2 e^{2t} E_{q_t}[‖∇ s_r(t, z)‖_F^2]`. -/
theorem hasDerivAt_integral_norm_rescaledScore_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ)
      (-2 * Real.exp (2 * t) *
        ∫ z, ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t) t := by
  have hreg := hasDerivAt_integral_reg_rpow pData (m := 2) (ε := 1) le_rfl zero_lt_one ht
  have hev : (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ) =ᶠ[𝓝 t]
      fun τ ↦ (∫ z, (‖rescaledScore pData τ z‖ ^ 2 + 1) ^ ((2 : ℝ) / 2)
        ∂rescaledMarginal pData τ) - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with τ hτ
    have hint : Integrable (fun z ↦ ‖rescaledScore pData τ z‖ ^ 2) (rescaledMarginal pData τ) := by
      simpa [Real.rpow_two] using
        integrable_norm_rescaledScore_rpow pData hτ (p := 2) (by positivity)
    rw [show (fun z ↦ (‖rescaledScore pData τ z‖ ^ 2 + 1) ^ ((2 : ℝ) / 2)) =
        fun z ↦ ‖rescaledScore pData τ z‖ ^ 2 + 1 from funext fun _ ↦ by norm_num,
      integral_add hint (integrable_const 1), integral_const, probReal_univ, one_smul]
    ring
  refine ((hreg.sub_const 1).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show ((2 : ℝ) / 2 - 1) = 0 by norm_num, show (2 : ℝ) * (2 - 2) / 4 = 0 by norm_num]
  simp only [Real.rpow_zero, one_mul, zero_mul, sub_zero]; ring

/-! ### Integrability and Lemma A.12 (General `m ≥ 2`) -/

/-- Integrability of `‖s_r(t, z)‖^(m - 2) * ‖∇ s_r(t, z)‖_F^2` under `rescaledMarginal pData t`
for `2 ≤ m` and `0 < t`. -/
theorem integrable_norm_rescaledScore_rpow_mul_jacobian_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ (m - 2) *
      ‖rescaledScoreJacobian pData t z‖ ^ 2) (rescaledMarginal pData t) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ht le_rfl
  refine integrable_rescaledMarginal_of_posteriorCube_bound pData ht
    ((((contDiff_rescaledScore pData ht).continuous.norm.measurable.pow_const (m - 2)).mul
      ((continuous_rescaledScoreJacobian pData ht).norm.pow 2).measurable).aestronglyMeasurable)
    (C := C ^ (m - 2) * C ^ 2) (k := ⌈m - 2⌉₊ + 4) (by positivity) fun z ↦ ?_
  have hB1 := one_le_posteriorCubeMoment pData ht z
  obtain ⟨hs, hjac, _, _, _, _⟩ := hC t ⟨le_rfl, le_rfl⟩ z
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
  have hs_rpow : ‖rescaledScore pData t z‖ ^ (m - 2) ≤
      C ^ (m - 2) * (posteriorCubeMoment pData t z) ^ ⌈m - 2⌉₊ := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hs (by linarith : 0 ≤ m - 2)
    rw [Real.mul_rpow hC0 (by linarith)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB1 (Nat.le_ceil (m - 2))
  have hjac_sq : ‖rescaledScoreJacobian pData t z‖ ^ 2 ≤
      C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) hjac 2,
      show (C * (posteriorCubeMoment pData t z) ^ 2) ^ 2 =
        C ^ 2 * (posteriorCubeMoment pData t z) ^ 4 by ring]
  have hmul := mul_le_mul hs_rpow hjac_sq (sq_nonneg _) (by positivity)
  rw [pow_add]; linarith

private theorem norm_rpow_mul_gradient_norm_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    ‖rescaledScore pData t z‖ ^ (m - 4) *
      ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 ≤
      4 * (‖rescaledScore pData t z‖ ^ (m - 2) * ‖rescaledScoreJacobian pData t z‖ ^ 2) := by
  by_cases hs : rescaledScore pData t z = 0
  · rw [norm_gradient_norm_rescaledScore_sq_eq_four_mul pData ht z, hs, map_zero, norm_zero,
      zero_pow (by norm_num), mul_zero, mul_zero]; positivity
  · have hpos : 0 < ‖rescaledScore pData t z‖ := norm_pos_iff.mpr hs
    calc
      _ ≤ ‖rescaledScore pData t z‖ ^ (m - 4) *
            (4 * ‖rescaledScoreJacobian pData t z‖ ^ 2 * ‖rescaledScore pData t z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_gradient_norm_rescaledScore_sq_le pData ht z)
            (by positivity)
      _ = 4 * ((‖rescaledScore pData t z‖ ^ (m - 4) * ‖rescaledScore pData t z‖ ^ (2 : ℝ)) *
            ‖rescaledScoreJacobian pData t z‖ ^ 2) := by rw [Real.rpow_two]; ring
      _ = 4 * (‖rescaledScore pData t z‖ ^ (m - 2) * ‖rescaledScoreJacobian pData t z‖ ^ 2) := by
          rw [← Real.rpow_add hpos, show m - 4 + 2 = m - 2 by ring]

/-- Integrability of `‖s_r(t, z)‖^(m - 4) * ‖∇ ‖s_r(t, ·)‖^2(z)‖^2` under
`rescaledMarginal pData t` for `2 ≤ m` and `0 < t`. -/
theorem integrable_norm_rescaledScore_rpow_mul_gradient_norm_sq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z ↦ ‖rescaledScore pData t z‖ ^ (m - 4) *
      ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2) (rescaledMarginal pData t) :=
  ((integrable_norm_rescaledScore_rpow_mul_jacobian_sq pData hm ht).const_mul 4).mono'
    ((((contDiff_rescaledScore pData ht).continuous.norm.measurable.pow_const (m - 4)).mul
      (continuous_norm_gradient_norm_rescaledScore_sq pData ht).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      exact norm_rpow_mul_gradient_norm_sq_le pData ht z)

/-- **Lemma A.12**: exact time derivative of
`E_{q_t}[‖s_r(t, z)‖^m]` for any `m ≥ 2` and `t > 0`. -/
theorem hasDerivAt_integral_norm_rescaledScore_rpow {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ m ∂rescaledMarginal pData τ)
      (Real.exp (2 * t) *
        (-m * ∫ z, ‖rescaledScore pData t z‖ ^ (m - 2) *
            ‖rescaledScoreJacobian pData t z‖ ^ 2 ∂rescaledMarginal pData t -
          (m * (m - 2) / 4) * ∫ z, ‖rescaledScore pData t z‖ ^ (m - 4) *
            ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2
            ∂rescaledMarginal pData t)) t := by
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · rw [show (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (2 : ℝ) ∂rescaledMarginal pData τ) =
      fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 2 ∂rescaledMarginal pData τ from
      funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ Real.rpow_two _)]
    refine (hasDerivAt_integral_norm_rescaledScore_sq pData ht).congr_deriv ?_
    simp only [sub_self, Real.rpow_zero, one_mul, mul_zero, zero_div, zero_mul, sub_zero]; ring
  let a : ℝ := t / 2
  let b : ℝ := t + 1
  have ha : 0 < a := by positivity
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hab : a ≤ b := le_trans hat.le htb.le
  have hb : 0 < b := lt_trans ht htb
  let eps : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have heps_tendsto : Tendsto eps atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨C, hC0, hC⟩ := pointwise_bounds_posteriorCubeMoment pData ha hab
  let A : ℝ := C ^ 2 + 2
  have hA1 : 1 ≤ A := by dsimp [A]; nlinarith
  let Nmax : ℕ := max ⌈m⌉₊ (⌈m - 2⌉₊ + 4)
  obtain ⟨M₀, hM₀0, hM₀⟩ := rescaledDensity_mul_posterior_pow_le pData ha hab 3 Nmax
  let w : ℝ := 2 * rescaledVariance b
  have hw : 0 < w := mul_pos two_pos (rescaledVariance_pos hb)
  have hconv_int : Integrable (convGaussPDF pData w) volume := integrable_convGaussPDF pData hw
  have hR_pow : ∀ {r : ℝ}, 0 ≤ r → ∀ s ∈ Icc a b, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ z,
      (‖rescaledScore pData s z‖ ^ 2 + ε) ^ r ≤
        A ^ r * (posteriorCubeMoment pData s z) ^ ⌈2 * r⌉₊ := fun {r} hr s hs ε hε z ↦ by
    have hB1 := one_le_posteriorCubeMoment pData (lt_of_lt_of_le ha hs.1) z
    have hB2 : 1 ≤ (posteriorCubeMoment pData s z) ^ 2 := by nlinarith
    have hsr := pow_le_pow_left₀ (norm_nonneg _) (hC s hs z).1 2
    have h1 := Real.rpow_le_rpow (by linarith [sq_nonneg ‖rescaledScore pData s z‖, hε.1])
      (show ‖rescaledScore pData s z‖ ^ 2 + ε ≤ A * (posteriorCubeMoment pData s z) ^ 2 by
        dsimp [A]; nlinarith [hε.2]) hr
    rw [Real.mul_rpow (by linarith) (sq_nonneg _),
      ← Real.rpow_two (posteriorCubeMoment pData s z), ← Real.rpow_mul (by linarith)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hB1 (Nat.le_ceil (2 * r))
  have hdom_F : ∀ s ∈ Icc a b, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ z,
      rescaledDensity pData s z * (‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2) ≤
        (A ^ (m / 2) * M₀) * convGaussPDF pData w z := fun s hs ε hε z ↦ by
    have hB1 := one_le_posteriorCubeMoment pData (lt_of_lt_of_le ha hs.1) z
    have hpow := hR_pow (r := m / 2) (by linarith) s hs ε hε z
    rw [show (2 : ℝ) * (m / 2) = m by ring] at hpow
    have hpow' : (‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2) ≤
        A ^ (m / 2) * (posteriorCubeMoment pData s z) ^ Nmax :=
      hpow.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1 (le_max_left _ _)) (by positivity))
    have hMz : rescaledDensity pData s z * (posteriorCubeMoment pData s z) ^ Nmax ≤
        M₀ * convGaussPDF pData w z := by simpa [posteriorCubeMoment_def, w] using hM₀ s hs z
    linarith [mul_le_mul_of_nonneg_left hpow' (rescaledDensity_nonneg pData s z),
      mul_le_mul_of_nonneg_left hMz (by positivity : (0 : ℝ) ≤ A ^ (m / 2))]
  let M₁ : ℝ := A ^ (m / 2 - 1) * C ^ 2 * M₀
  have hdom_T1 : ∀ s ∈ Icc a b, ∀ ε ∈ Icc (0 : ℝ) 1, ∀ z,
      rescaledDensity pData s z *
        ((‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2 - 1) *
          ‖rescaledScoreJacobian pData s z‖ ^ 2) ≤
        M₁ * convGaussPDF pData w z := fun s hs ε hε z ↦ by
    have hB1 := one_le_posteriorCubeMoment pData (lt_of_lt_of_le ha hs.1) z
    have hq0 := rescaledDensity_nonneg pData s z
    have hpow := hR_pow (r := m / 2 - 1) (by linarith) s hs ε hε z
    rw [show (2 : ℝ) * (m / 2 - 1) = m - 2 by ring] at hpow
    have hjac : ‖rescaledScoreJacobian pData s z‖ ^ 2 ≤
        C ^ 2 * (posteriorCubeMoment pData s z) ^ 4 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hC s hs z).2.1 2,
        show (C * (posteriorCubeMoment pData s z) ^ 2) ^ 2 =
          C ^ 2 * (posteriorCubeMoment pData s z) ^ 4 by ring]
    have hMz : rescaledDensity pData s z * (posteriorCubeMoment pData s z) ^ Nmax ≤
        M₀ * convGaussPDF pData w z := by simpa [posteriorCubeMoment_def, w] using hM₀ s hs z
    have hmul := mul_le_mul hpow hjac (sq_nonneg _) (by positivity)
    have hAC : 0 ≤ A ^ (m / 2 - 1) * C ^ 2 := by positivity
    have h1 : rescaledDensity pData s z *
        ((‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2 - 1) *
          ‖rescaledScoreJacobian pData s z‖ ^ 2) ≤
        A ^ (m / 2 - 1) * C ^ 2 *
          (rescaledDensity pData s z * (posteriorCubeMoment pData s z) ^ (⌈m - 2⌉₊ + 4)) := by
      have := mul_le_mul_of_nonneg_left hmul hq0; rw [pow_add]; linarith
    have h2 : A ^ (m / 2 - 1) * C ^ 2 *
          (rescaledDensity pData s z * (posteriorCubeMoment pData s z) ^ (⌈m - 2⌉₊ + 4)) ≤
        A ^ (m / 2 - 1) * C ^ 2 *
          (rescaledDensity pData s z * (posteriorCubeMoment pData s z) ^ Nmax) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (le_max_right _ _)) hq0) hAC
    have h3 := mul_le_mul_of_nonneg_left hMz hAC
    dsimp [M₁]; linarith
  have hdom_T2_reg : ∀ s ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z,
      rescaledDensity pData s z *
        ((‖rescaledScore pData s z‖ ^ 2 + ε) ^ (m / 2 - 2) *
          ‖gradient (fun y ↦ ‖rescaledScore pData s y‖ ^ 2) z‖ ^ 2) ≤
        (4 * M₁) * convGaussPDF pData w z := fun s hs ε hε z ↦ by
    linarith [mul_le_mul_of_nonneg_left
        (reg_rpow_mul_gradient_norm_sq_le pData (m := m) hε.1 (lt_of_lt_of_le ha hs.1) z)
        (rescaledDensity_nonneg pData s z),
      mul_le_mul_of_nonneg_left (hdom_T1 s hs ε ⟨hε.1.le, hε.2⟩ z) zero_le_four]
  let F_reg : ℕ → ℝ → ℝ := fun n τ ↦
    ∫ z, (‖rescaledScore pData τ z‖ ^ 2 + eps n) ^ (m / 2) ∂rescaledMarginal pData τ
  let F : ℝ → ℝ := fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ m ∂rescaledMarginal pData τ
  let G₁_reg : ℕ → ℝ → ℝ := fun n s ↦
    ∫ z, (‖rescaledScore pData s z‖ ^ 2 + eps n) ^ (m / 2 - 1) *
      ‖rescaledScoreJacobian pData s z‖ ^ 2 ∂rescaledMarginal pData s
  let G₂_reg : ℕ → ℝ → ℝ := fun n s ↦
    ∫ z, (‖rescaledScore pData s z‖ ^ 2 + eps n) ^ (m / 2 - 2) *
      ‖gradient (fun y ↦ ‖rescaledScore pData s y‖ ^ 2) z‖ ^ 2 ∂rescaledMarginal pData s
  let G₁ : ℝ → ℝ := fun s ↦
    ∫ z, ‖rescaledScore pData s z‖ ^ (m - 2) *
      ‖rescaledScoreJacobian pData s z‖ ^ 2 ∂rescaledMarginal pData s
  let G₂ : ℝ → ℝ := fun s ↦
    ∫ z, ‖rescaledScore pData s z‖ ^ (m - 4) *
      ‖gradient (fun y ↦ ‖rescaledScore pData s y‖ ^ 2) z‖ ^ 2 ∂rescaledMarginal pData s
  let F'_reg : ℕ → ℝ → ℝ := fun n s ↦
    Real.exp (2 * s) * (-m * G₁_reg n s - (m * (m - 2) / 4) * G₂_reg n s)
  let F' : ℝ → ℝ := fun s ↦
    Real.exp (2 * s) * (-m * G₁ s - (m * (m - 2) / 4) * G₂ s)
  have hs_cont_time : ∀ z, ContinuousOn (fun s ↦ rescaledScore pData s z) (Icc a b) := fun z ↦
    (contDiffOn_rescaledScore pData).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ lt_of_lt_of_le ha hs.1
  have hJ_cont_time : ∀ z, ContinuousOn (fun s ↦ rescaledScoreJacobian pData s z) (Icc a b) :=
    fun z ↦ (continuousOn_rescaledScoreJacobian_time pData z).mono fun _ hs ↦ lt_of_lt_of_le ha hs.1
  have hgrad_cont_time : ∀ z, ContinuousOn
      (fun s ↦ ‖gradient (fun y ↦ ‖rescaledScore pData s y‖ ^ 2) z‖ ^ 2) (Icc a b) := fun z ↦ by
    have hcomp : ∀ i : Fin d, ContinuousOn
        (fun s ↦ ((rescaledScoreJacobian pData s z).toEuclideanLin (rescaledScore pData s z)) i)
        (Icc a b) := fun i ↦ by
      simp_rw [toEuclideanLin_apply_eq]
      exact continuousOn_finset_sum_local Finset.univ fun j _ ↦
        (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn (hJ_cont_time z)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn (hs_cont_time z))
    have hjs : ContinuousOn (fun s ↦ 4 * ‖(rescaledScoreJacobian pData s z).toEuclideanLin
        (rescaledScore pData s z)‖ ^ 2) (Icc a b) := by
      simp_rw [norm_sq_eq_sum_sq]
      exact continuousOn_const.mul (continuousOn_finset_sum_local Finset.univ fun i _ ↦
        (hcomp i).pow 2)
    exact hjs.congr fun s hs ↦
      norm_gradient_norm_rescaledScore_sq_eq_four_mul pData (lt_of_lt_of_le ha hs.1) z
  have hreg_rpow_time : ∀ (n : ℕ) (r : ℝ) (z : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun s ↦ (‖rescaledScore pData s z‖ ^ 2 + eps n) ^ r) (Icc a b) :=
    fun n r z ↦ (((hs_cont_time z).norm.pow 2).add continuousOn_const).rpow_const fun s _ ↦
      Or.inl (by
        dsimp only [Pi.add_apply, Pi.pow_apply]
        linarith [sq_nonneg ‖rescaledScore pData s z‖, heps_pos n])
  -- Step 1: Continuity of `F'_reg n` on `[a, b]` (for FTC).
  have hF'_reg_cont : ∀ n : ℕ, ContinuousOn (F'_reg n) (Icc a b) := fun n ↦ by
    have hG1 : ContinuousOn (G₁_reg n) (Icc a b) :=
      continuousOn_integral_rescaledMarginal_of_dominated pData ha
        (fun s hs ↦ ((continuous_reg_rpow_space pData (lt_of_lt_of_le ha hs.1) (heps_pos n)).mul
          ((continuous_rescaledScoreJacobian pData
            (lt_of_lt_of_le ha hs.1)).norm.pow 2)).aestronglyMeasurable)
        (fun s hs z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          exact hdom_T1 s hs (eps n) ⟨(heps_pos n).le, heps_le n⟩ z)
        (hconv_int.const_mul M₁)
        (fun z ↦ (hreg_rpow_time n (m / 2 - 1) z).mul ((hJ_cont_time z).norm.pow 2))
    have hG2 : ContinuousOn (G₂_reg n) (Icc a b) :=
      continuousOn_integral_rescaledMarginal_of_dominated pData ha
        (fun s hs ↦ ((continuous_reg_rpow_space pData (lt_of_lt_of_le ha hs.1) (heps_pos n)).mul
          (continuous_norm_gradient_norm_rescaledScore_sq pData
            (lt_of_lt_of_le ha hs.1))).aestronglyMeasurable)
        (fun s hs z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          exact hdom_T2_reg s hs (eps n) ⟨heps_pos n, heps_le n⟩ z)
        (hconv_int.const_mul (4 * M₁))
        (fun z ↦ (hreg_rpow_time n (m / 2 - 2) z).mul (hgrad_cont_time z))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.mul hG1).sub (continuousOn_const.mul hG2))
  -- Step 2: Pointwise convergence `F_reg n τ → F τ` for `τ ∈ [a, b]`.
  have hF_lim : ∀ τ ∈ Icc a b, Tendsto (fun n ↦ F_reg n τ) atTop (𝓝 (F τ)) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha hτ.1
    refine tendsto_integral_rescaledMarginal_of_dominated pData hτ_pos
      (fun n ↦ (continuous_reg_rpow_space pData hτ_pos (heps_pos n)).aestronglyMeasurable)
      (hconv_int.const_mul (A ^ (m / 2) * M₀))
      (fun n z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData τ z) (by positivity))]
        exact hdom_F τ hτ (eps n) ⟨(heps_pos n).le, heps_le n⟩ z)
      fun z ↦ ?_
    rw [show ‖rescaledScore pData τ z‖ ^ m = (‖rescaledScore pData τ z‖ ^ 2) ^ (m / 2) by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (m / 2) = m by ring]]
    exact (ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith))).tendsto.comp
      (by simpa using tendsto_const_nhds.add heps_tendsto)
  -- Step 3: Pointwise convergence `F'_reg n s → F' s` and uniform bound on `[a, b]`.
  have hF'_lim : ∀ s ∈ Icc a b, Tendsto (fun n ↦ F'_reg n s) atTop (𝓝 (F' s)) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hG1_lim : Tendsto (fun n ↦ G₁_reg n s) atTop (𝓝 (G₁ s)) := by
      refine tendsto_integral_rescaledMarginal_of_dominated pData hs_pos
        (fun n ↦ ((continuous_reg_rpow_space pData hs_pos (heps_pos n)).mul
          ((continuous_rescaledScoreJacobian pData hs_pos).norm.pow 2)).aestronglyMeasurable)
        (hconv_int.const_mul M₁)
        (fun n z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          exact hdom_T1 s hs (eps n) ⟨(heps_pos n).le, heps_le n⟩ z)
        fun z ↦ ?_
      rw [show ‖rescaledScore pData s z‖ ^ (m - 2) = (‖rescaledScore pData s z‖ ^ 2) ^ (m / 2 - 1)
        by rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℝ) * (m / 2 - 1) = m - 2 by ring]]
      exact ((ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith))).tendsto.comp
        (by simpa using tendsto_const_nhds.add heps_tendsto)).mul tendsto_const_nhds
    have hG2_lim : Tendsto (fun n ↦ G₂_reg n s) atTop (𝓝 (G₂ s)) := by
      refine tendsto_integral_rescaledMarginal_of_dominated pData hs_pos
        (fun n ↦ ((continuous_reg_rpow_space pData hs_pos (heps_pos n)).mul
          (continuous_norm_gradient_norm_rescaledScore_sq pData hs_pos)).aestronglyMeasurable)
        (hconv_int.const_mul (4 * M₁))
        (fun n z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          exact hdom_T2_reg s hs (eps n) ⟨heps_pos n, heps_le n⟩ z)
        fun z ↦ ?_
      by_cases hsz : rescaledScore pData s z = 0
      · have hg0 : ‖gradient (fun y ↦ ‖rescaledScore pData s y‖ ^ 2) z‖ ^ 2 = 0 := by
          rw [norm_gradient_norm_rescaledScore_sq_eq_four_mul pData hs_pos z, hsz, map_zero,
            norm_zero, zero_pow (by norm_num), mul_zero]
        simp [hg0]
      · have hpos : 0 < ‖rescaledScore pData s z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsz)
        rw [show ‖rescaledScore pData s z‖ ^ (m - 4) =
          (‖rescaledScore pData s z‖ ^ 2) ^ (m / 2 - 2) by
          rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℝ) * (m / 2 - 2) = m - 4 by ring]]
        exact ((ContinuousAt.rpow_const continuousAt_id (Or.inl hpos.ne')).tendsto.comp
          (by simpa using tendsto_const_nhds.add heps_tendsto)).mul tendsto_const_nhds
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hG1_lim).sub (tendsto_const_nhds.mul hG2_lim))
  have hF'_reg_bdd : ∀ n : ℕ, ∀ s ∈ Icc a b,
      ‖F'_reg n s‖ ≤ Real.exp (2 * b) * (m * M₁ + (m * (m - 2) / 4) * (4 * M₁)) := fun n s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hG1_le : |G₁_reg n s| ≤ M₁ :=
      abs_integral_rescaledMarginal_le_of_convGauss pData hs_pos hw fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
        exact hdom_T1 s hs (eps n) ⟨(heps_pos n).le, heps_le n⟩ z
    have hG2_le : |G₂_reg n s| ≤ 4 * M₁ :=
      abs_integral_rescaledMarginal_le_of_convGauss pData hs_pos hw fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
        exact hdom_T2_reg s hs (eps n) ⟨heps_pos n, heps_le n⟩ z
    have hm2_nn : 0 ≤ m * (m - 2) / 4 := by nlinarith
    rw [Real.norm_eq_abs]; dsimp [F'_reg]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) ?_
      (abs_nonneg _) (Real.exp_pos _).le
    have habs : |-m * G₁_reg n s - m * (m - 2) / 4 * G₂_reg n s| ≤
        m * |G₁_reg n s| + m * (m - 2) / 4 * |G₂_reg n s| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hm2_nn]
    exact habs.trans (add_le_add (mul_le_mul_of_nonneg_left hG1_le (by linarith))
      (mul_le_mul_of_nonneg_left hG2_le hm2_nn))
  -- Step 4: Pass `n → ∞` inside FTC on `[a, τ]` for every `τ ∈ [a, b]`.
  have hFTC : ∀ τ ∈ Icc a b, F τ = F a + ∫ s in a..τ, F' s := fun τ hτ ↦ by
    have hFTC_n : ∀ n : ℕ, ∫ s in a..τ, F'_reg n s = F_reg n τ - F_reg n a := fun n ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ by
          rw [uIcc_of_le hτ.1] at hs
          exact hasDerivAt_integral_reg_rpow pData hm (heps_pos n) (lt_of_lt_of_le ha hs.1))
        ((hF'_reg_cont n).mono (by rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc_right hτ.2)
          |>.intervalIntegrable)
    have hlim_lhs : Tendsto (fun n ↦ ∫ s in a..τ, F'_reg n s) atTop (𝓝 (∫ s in a..τ, F' s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ Real.exp (2 * b) * (m * M₁ + (m * (m - 2) / 4) * (4 * M₁)))
        (Filter.Eventually.of_forall fun n ↦ ((hF'_reg_cont n).mono
          (by rw [uIoc_of_le hτ.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2))
          |>.aestronglyMeasurable measurableSet_uIoc))
        (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hτ.1] at hs; exact hF'_reg_bdd n s ⟨hs.1.le, hs.2.trans hτ.2⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hτ.1] at hs; exact hF'_lim s ⟨hs.1.le, hs.2.trans hτ.2⟩)
    linarith [tendsto_nhds_unique hlim_lhs
      (by simpa only [hFTC_n] using (hF_lim τ hτ).sub (hF_lim a ⟨le_rfl, hab⟩))]
  -- Step 5: Continuity of `F'` on `[a, b]` and conclude `HasDerivAt F (F' t) t`.
  have hF'_cont : ContinuousOn F' (Icc a b) := by
    have hG1_cont : ContinuousOn G₁ (Icc a b) :=
      continuousOn_integral_rescaledMarginal_of_dominated pData ha
        (fun s hs ↦ ((((contDiff_rescaledScore pData
          (lt_of_lt_of_le ha hs.1)).continuous.norm).rpow_const fun _ ↦ Or.inr (by linarith)).mul
          ((continuous_rescaledScoreJacobian pData
            (lt_of_lt_of_le ha hs.1)).norm.pow 2)).aestronglyMeasurable)
        (fun s hs z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          have h := hdom_T1 s hs 0 ⟨le_rfl, zero_le_one⟩ z
          rw [add_zero, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℝ) * (m / 2 - 1) = m - 2 by ring] at h
          exact h)
        (hconv_int.const_mul M₁)
        (fun z ↦ (((hs_cont_time z).norm).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
          ((hJ_cont_time z).norm.pow 2))
    have hG2_cont : ContinuousOn G₂ (Icc a b) :=
      continuousOn_integral_rescaledMarginal_of_dominated pData ha
        (fun s hs ↦ (((contDiff_rescaledScore pData
            (lt_of_lt_of_le ha hs.1)).continuous.norm.measurable.pow_const (m - 4)).mul
          (continuous_norm_gradient_norm_rescaledScore_sq pData
            (lt_of_lt_of_le ha hs.1)).measurable).aestronglyMeasurable)
        (fun s hs z ↦ by
          have hs_pos := lt_of_lt_of_le ha hs.1
          rw [Real.norm_of_nonneg (mul_nonneg (rescaledDensity_nonneg pData s z) (by positivity))]
          have h0 := hdom_T1 s hs 0 ⟨le_rfl, zero_le_one⟩ z
          rw [add_zero, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
            show (2 : ℝ) * (m / 2 - 1) = m - 2 by ring] at h0
          have h1 := mul_le_mul_of_nonneg_left
            (norm_rpow_mul_gradient_norm_sq_le pData (m := m) hs_pos z)
            (rescaledDensity_nonneg pData s z)
          have h2 := mul_le_mul_of_nonneg_left h0 zero_le_four
          linarith)
        (hconv_int.const_mul (4 * M₁))
        (fun z s₀ hs₀ ↦ by
          by_cases hsz : rescaledScore pData s₀ z = 0
          · have hval0 : ‖rescaledScore pData s₀ z‖ ^ (m - 4) *
                ‖gradient (fun y ↦ ‖rescaledScore pData s₀ y‖ ^ 2) z‖ ^ 2 = 0 := by
              rw [norm_gradient_norm_rescaledScore_sq_eq_four_mul pData (lt_of_lt_of_le ha hs₀.1) z,
                hsz, map_zero, norm_zero, zero_pow (by norm_num), mul_zero, mul_zero]
            rw [ContinuousWithinAt, hval0]
            have hupper_lim : Tendsto (fun s ↦ 4 * (‖rescaledScore pData s z‖ ^ (m - 2) *
                ‖rescaledScoreJacobian pData s z‖ ^ 2)) (𝓝[Icc a b] s₀) (𝓝 0) := by
              have hc : ContinuousWithinAt (fun s ↦ 4 * (‖rescaledScore pData s z‖ ^ (m - 2) *
                  ‖rescaledScoreJacobian pData s z‖ ^ 2)) (Icc a b) s₀ :=
                continuousWithinAt_const.mul
                  (((hs_cont_time z s₀ hs₀).norm.rpow_const (Or.inr (by linarith))).mul
                    ((hJ_cont_time z s₀ hs₀).norm.pow 2))
              have h0 : 4 * (‖rescaledScore pData s₀ z‖ ^ (m - 2) *
                  ‖rescaledScoreJacobian pData s₀ z‖ ^ 2) = 0 := by
                rw [hsz, norm_zero, Real.zero_rpow (by linarith), zero_mul, mul_zero]
              simpa [ContinuousWithinAt, h0] using hc
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) ?_
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact norm_rpow_mul_gradient_norm_sq_le pData (m := m) (lt_of_lt_of_le ha hs.1) z
          · exact ((hs_cont_time z s₀ hs₀).norm.rpow_const
              (Or.inl (norm_pos_iff.mpr hsz).ne')).mul (hgrad_cont_time z s₀ hs₀))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.mul hG1_cont).sub (continuousOn_const.mul hG2_cont))
  have hderiv_int : HasDerivAt (fun τ ↦ F a + ∫ s in a..τ, F' s) (F' t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hF'_cont.mono (by rw [uIcc_of_le hat.le]; exact Icc_subset_Icc_right htb.le)
        |>.intervalIntegrable)
      ((hF'_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ⟨hat, htb⟩)
      (hF'_cont.continuousAt (Icc_mem_nhds hat htb))).const_add (F a)
  exact hderiv_int.congr_of_eventuallyEq
    (by filter_upwards [Icc_mem_nhds hat htb] with τ hτ using hFTC τ hτ)

/-! ### Lemma A.13 (`X_m`, `X'_m`) and `m = 4` Specialization -/

/-- The cross moment `X_m(t) = E_{q_t}[‖s_r(t, z)‖^{m - 2} ‖∇ s_r(t, z)‖_F^2]` from Lemma A.13. -/
def scoreCrossTerm {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) : ℝ :=
  ∫ z, ‖rescaledScore pData t z‖ ^ (m - 2) * ‖rescaledScoreJacobian pData t z‖ ^ 2
    ∂rescaledMarginal pData t

/-- Definitional unfolding of `scoreCrossTerm`. -/
theorem scoreCrossTerm_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) :
    scoreCrossTerm pData m t =
      ∫ z, ‖rescaledScore pData t z‖ ^ (m - 2) * ‖rescaledScoreJacobian pData t z‖ ^ 2
        ∂rescaledMarginal pData t := by rfl

/-- The norm-squared gradient moment
`X'_m(t) = E_{q_t}[‖s_r(t, z)‖^{m - 4} ‖∇ ‖s_r(t, z)‖^2‖^2]` from Lemma A.13. -/
def scoreNormSqGradTerm {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) : ℝ :=
  ∫ z, ‖rescaledScore pData t z‖ ^ (m - 4) *
    ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 ∂rescaledMarginal pData t

/-- Definitional unfolding of `scoreNormSqGradTerm`. -/
theorem scoreNormSqGradTerm_def {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) :
    scoreNormSqGradTerm pData m t =
      ∫ z, ‖rescaledScore pData t z‖ ^ (m - 4) *
        ‖gradient (fun w ↦ ‖rescaledScore pData t w‖ ^ 2) z‖ ^ 2 ∂rescaledMarginal pData t := by
  rfl

/-- Nonnegativity of `scoreCrossTerm pData m t`. -/
theorem scoreCrossTerm_nonneg {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) :
    0 ≤ scoreCrossTerm pData m t :=
  scoreCrossTerm_def pData m t ▸ integral_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- Nonnegativity of `scoreNormSqGradTerm pData m t`. -/
theorem scoreNormSqGradTerm_nonneg {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d))) (m t : ℝ) :
    0 ≤ scoreNormSqGradTerm pData m t :=
  scoreNormSqGradTerm_def pData m t ▸
    integral_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)

/-- **Lemma A.13 (first bound)**:
`X_m ≤ -(1 / m) e^{-2t} d/dt E_{q_t}[‖s_r(t, z)‖^m]` for `2 ≤ m` and `0 < t`. -/
theorem scoreCrossTerm_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m : ℝ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    scoreCrossTerm pData m t ≤
      -(1 / m) * Real.exp (-2 * t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ m ∂rescaledMarginal pData τ) t := by
  rw [(hasDerivAt_integral_norm_rescaledScore_rpow pData hm ht).deriv,
    ← scoreCrossTerm_def, ← scoreNormSqGradTerm_def]
  have hX'_nn := scoreNormSqGradTerm_nonneg pData m t
  have hm_ne : m ≠ 0 := by linarith
  have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
  have hident : -(1 / m) * Real.exp (-2 * t) * (Real.exp (2 * t) *
      (-m * scoreCrossTerm pData m t - m * (m - 2) / 4 * scoreNormSqGradTerm pData m t)) =
      scoreCrossTerm pData m t + ((m - 2) / 4) * scoreNormSqGradTerm pData m t := by
    rw [mul_assoc, ← mul_assoc (Real.exp (-2 * t)), hexp, one_mul]; field_simp [hm_ne]; ring
  rw [hident]
  linarith [mul_nonneg (by linarith : 0 ≤ (m - 2) / 4) hX'_nn]

/-- **Lemma A.13 (second bound)**:
`X'_m ≤ -(4 / (m (m - 2))) e^{-2t} d/dt E_{q_t}[‖s_r(t, z)‖^m]` for `2 < m` and `0 < t`. -/
theorem scoreNormSqGradTerm_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {m : ℝ} (hm : 2 < m) {t : ℝ} (ht : 0 < t) :
    scoreNormSqGradTerm pData m t ≤
      -(4 / (m * (m - 2))) * Real.exp (-2 * t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ m ∂rescaledMarginal pData τ) t := by
  rw [(hasDerivAt_integral_norm_rescaledScore_rpow pData hm.le ht).deriv,
    ← scoreCrossTerm_def, ← scoreNormSqGradTerm_def]
  have hX_nn := scoreCrossTerm_nonneg pData m t
  have hm_ne : m ≠ 0 := by linarith
  have hm2_ne : m - 2 ≠ 0 := by linarith
  have hexp : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
  have hident : -(4 / (m * (m - 2))) * Real.exp (-2 * t) * (Real.exp (2 * t) *
      (-m * scoreCrossTerm pData m t - m * (m - 2) / 4 * scoreNormSqGradTerm pData m t)) =
      (4 / (m - 2)) * scoreCrossTerm pData m t + scoreNormSqGradTerm pData m t := by
    rw [mul_assoc, ← mul_assoc (Real.exp (-2 * t)), hexp, one_mul]
    field_simp [hm_ne, hm2_ne]; ring
  rw [hident]
  linarith [show 0 ≤ (4 / (m - 2)) * scoreCrossTerm pData m t by positivity]

/-- Specialization of `scoreNormSqGradTerm` at `m = 4`:
`X'_4(t) = 4 E_{q_t}[‖(∇ s_r(t, z)) s_r(t, z)‖^2]`. -/
theorem scoreNormSqGradTerm_four_eq {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    scoreNormSqGradTerm pData 4 t =
      4 * ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin
        (rescaledScore pData t z)‖ ^ 2 ∂rescaledMarginal pData t := by
  rw [scoreNormSqGradTerm_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul,
    norm_gradient_norm_rescaledScore_sq_eq_four_mul pData ht z]

/-- `m = 4` specialization of Lemma A.13:
`E_{q_t}[‖(∇ s_r(t, z)) s_r(t, z)‖^2] ≤ -(1 / 8) e^{-2t} d/dt E_{q_t}[‖s_r(t, z)‖^4]`. -/
theorem integral_norm_jacobian_mul_score_sq_le {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ∫ z, ‖(rescaledScoreJacobian pData t z).toEuclideanLin
      (rescaledScore pData t z)‖ ^ 2 ∂rescaledMarginal pData t ≤
      -(1 / 8) * Real.exp (-2 * t) *
        deriv (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ) t := by
  have h := scoreNormSqGradTerm_le pData (m := 4) (by norm_num) ht
  rw [scoreNormSqGradTerm_four_eq pData ht,
    show (fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ (4 : ℝ) ∂rescaledMarginal pData τ) =
      fun τ ↦ ∫ z, ‖rescaledScore pData τ z‖ ^ 4 ∂rescaledMarginal pData τ from
      funext fun τ ↦ integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])] at h
  linarith

end Papers.arxiv_2508_16306
