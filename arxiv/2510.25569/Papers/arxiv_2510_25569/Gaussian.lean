module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25569.GeneralBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Binary and Multiclass Gaussian S2D Bounds for Stochastic Majority Votes

This module formalizes Section 4.3 and Appendix B (Lemma 2 and Proposition 9) of Benjamin Leblanc
and Pascal Germain, *"A Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to
Majority Votes"* (`arXiv:2510.25569`, `main.tex:464-546`, proofs in `main.tex:997-1097`).

## Main results

* `gaussian_binary_stochastic_pointwise`, `gaussian_binary_errorCondRisk`,
  `gaussian_binary_correctCondRisk`, `gaussian_binary_factor_two_bound`: Proposition 6
  (`prop:gaussian_binary`, `main.tex:476-486`), holding for any nonzero vote vector `f(x)` and
  specializing to `‖f(x)‖ = √n` for `{-1, 1}`-valued base classifiers.
* `partition_lower_bound_binary_gaussian`: Proposition 7 (`prop:partition_binary_gaussian`,
  `main.tex:489-494`).
* `max_lower_bound_binary_gaussian`: Proposition 8 (`prop:max_binary_gaussian`,
  `main.tex:497-502`).
* `gaussian_linear_projection_law`: Lemma 2 (`lem:gaussian_multi_1`, `main.tex:1055-1061`),
  derived directly from `TauCeti.Probability.map_affine_multivariateGaussian`.
* `gaussian_multi_nonstrict_risk`, `gaussian_multi_strict_risk`, `gaussian_multi_accuracy`:
  repaired Proposition 9 (`prop:gaussian_multi`, `main.tex:508-544`), showing that
  `𝔼_{w ∼ N(p, I)} ℓ(h_w(x), y) = 1 - ∑_i 𝟙{y_i = 1} F_{Z_i}(0)` (equivalently, the stochastic
  accuracy equals `∑_i 𝟙{y_i = 1} F_{Z_i}(0)`), with non-degeneracy for strict-margin `hmax`.
* `gaussian_multi_literal_counterexample`, `gaussian_multi_tie_counterexample`: compiling
  counterexamples documenting the accuracy-vs-risk sign inversion at `main.tex:511, 1070` and the
  zero-column tie boundary at `main.tex:1093`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set Real TauCeti TauCeti.Probability
open scoped ENNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2510_25569

section BinaryGaussian

variable {X : Type*} [MeasurableSpace X]

/-- Euclidean norm of the vote vector `f(x) ∈ ℝ^n`. -/
@[nolint defsWithUnderscore]
noncomputable def voteVec {n : ℕ} (f : Fin n → X → ℝ) (x : X) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => f i x

omit [MeasurableSpace X] in
/-- Coordinate evaluation of `voteVec`. -/
theorem voteVec_apply {n : ℕ} (f : Fin n → X → ℝ) (x : X) (i : Fin n) :
    voteVec f x i = f i x := by
  rfl

omit [MeasurableSpace X] in
/-- For `{-1, 1}`-valued base classifiers, `‖voteVec f x‖ = √n` (`main.tex:487, 1027`). -/
theorem norm_voteVec_eq_sqrt {n : ℕ} {f : Fin n → X → ℝ}
    (hf : ∀ i x, f i x = 1 ∨ f i x = -1) (x : X) :
    ‖voteVec f x‖ = √n := by
  have hsq : ‖voteVec f x‖ ^ 2 = n := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∀ i : Fin n, (voteVec f x i) ^ 2 = 1 := fun i => by
      rcases hf i x with h | h <;> simp [voteVec_apply, h]
    simp [h1]
  rw [← Real.sqrt_sq (norm_nonneg (voteVec f x)), hsq]

/-- One-dimensional Gaussian law of the inner product `w ↦ ⟪v, w⟫` under `N(p, I)`. -/
private theorem hasLaw_inner_multivariateGaussian {n : ℕ} (p v : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun w : EuclideanSpace ℝ (Fin n) => ⟪v, w⟫)
      (gaussianReal ⟪v, p⟫ (‖v‖ ^ 2).toNNReal) (multivariateGaussian p 1) := by
  have hL : (fun w : EuclideanSpace ℝ (Fin n) => ⟪v, w⟫) = ⇑(innerSL ℝ v) := rfl
  refine ⟨(innerSL ℝ v).continuous.measurable.aemeasurable, ?_⟩
  rw [hL, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    rfl
  · congr 1
    rw [← covariance_self (innerSL ℝ v).continuous.measurable.aemeasurable]
    change cov[fun u => ⟪v, u⟫, fun u => ⟪v, u⟫; multivariateGaussian p 1] = ‖v‖ ^ 2
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian Matrix.PosSemidef.one]
    simp only [Matrix.one_mulVec, dotProduct, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq (v i)).symm

omit [MeasurableSpace X] in
/-- **Proposition 6, part 1 (Majority vote — Binary Gaussian S2D, `prop:gaussian_binary`,
`main.tex:479`)**: for any `p ∈ ℝ^n`, `y ∈ {-1, 1}`, and nonzero vote vector `f(x)`,
`𝔼_{w ∼ N(p, I)} ℓ(h_w(x), y) = Φ(y · (p · f(x)) / ‖f(x)‖)`. -/
theorem gaussian_binary_stochastic_pointwise {n : ℕ} (f : Fin n → X → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (z : X × ℝ)
    (hy : z.2 = 1 ∨ z.2 = -1) (hfne : voteVec f z.1 ≠ 0) :
    pointwiseStochasticRisk (binaryGaussianLoss f) (multivariateGaussian p 1) z =
      gaussianPhi (z.2 * binaryVoteScore f p z.1 / ‖voteVec f z.1‖) := by
  set v : EuclideanSpace ℝ (Fin n) := z.2 • voteVec f z.1
  have hnorm_v : ‖v‖ = ‖voteVec f z.1‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    rcases hy with hy | hy <;> simp [hy]
  have hv_pos : 0 < ‖v‖ := by rw [hnorm_v]; exact norm_pos_iff.mpr hfne
  have hvar_ne : (‖v‖ ^ 2).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hv_pos))
  have hinner : ∀ w : EuclideanSpace ℝ (Fin n), ⟪v, w⟫ = z.2 * binaryVoteScore f w z.1 := by
    intro w
    rw [PiLp.inner_apply, binaryVoteScore_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, PiLp.smul_apply, smul_eq_mul, voteVec_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin n) => z.2 * binaryVoteScore f w z.1)
      (gaussianReal (z.2 * binaryVoteScore f p z.1) (‖v‖ ^ 2).toNNReal)
      (multivariateGaussian p 1) := by
    simpa only [hinner] using hasLaw_inner_multivariateGaussian p v
  have hset : (fun w : EuclideanSpace ℝ (Fin n) => binaryGaussianLoss f w z) =
      {w | z.2 * binaryVoteScore f w z.1 ≤ 0}.indicator (fun _ => (1 : ℝ)) := by
    ext w; simp [binaryGaussianLoss_eq_ite, Set.indicator]
  have hmeas_score : Measurable (fun w : EuclideanSpace ℝ (Fin n) =>
      z.2 * binaryVoteScore f w z.1) := by
    have : (fun w : EuclideanSpace ℝ (Fin n) => z.2 * binaryVoteScore f w z.1) =
        fun w => ⟪v, w⟫ := funext fun w => (hinner w).symm
    rw [this]
    exact (innerSL ℝ v).continuous.measurable
  rw [pointwiseStochasticRisk_eq_integral, hset,
    integral_indicator_const _ (measurableSet_le hmeas_score measurable_const),
    smul_eq_mul, mul_one,
    measureReal_le_of_hasLaw_gaussianReal _ hvar_ne hlaw 0, gaussianPhi_eq_erf]
  simp only [zero_sub]
  have hden : √(2 * ‖v‖ ^ 2) = ‖voteVec f z.1‖ * √2 := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hv_pos.le, mul_comm, hnorm_v]
  rw [Real.coe_toNNReal _ (sq_nonneg _), hden, neg_div, TauCeti.Real.erf_neg, ← sub_eq_add_neg,
    div_div]

omit [MeasurableSpace X] in
/-- `errorSet` for `binaryGaussianLoss f` at `p` is `{z | z.2 * (p · f(z.1)) ≤ 0}`. -/
private theorem errorSet_binaryGaussianLoss {n : ℕ} (f : Fin n → X → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    errorSet (binaryGaussianLoss f) p = {z | z.2 * binaryVoteScore f p z.1 ≤ 0} := by
  ext z
  rw [mem_errorSet_iff, Set.mem_ofPred_eq, binaryGaussianLoss_eq_ite]
  split_ifs with h <;> simp [h]

omit [MeasurableSpace X] in
/-- `correctSet` for `binaryGaussianLoss f` at `p` is `{z | 0 < z.2 * (p · f(z.1))}`. -/
private theorem correctSet_binaryGaussianLoss {n : ℕ} (f : Fin n → X → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    correctSet (binaryGaussianLoss f) p = {z | 0 < z.2 * binaryVoteScore f p z.1} := by
  ext z
  rw [mem_correctSet_iff, Set.mem_ofPred_eq, binaryGaussianLoss_eq_ite]
  split_ifs with h
  · simp [not_lt.2 h]
  · simp [lt_of_not_ge h]

/-- Measurability of the binary majority-vote score `(x, y) ↦ p · f(x)` when each `f_i` is
measurable. -/
private theorem measurable_binaryVoteScore_fst {n : ℕ} {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (p : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) := by
  have : (fun z : X × ℝ => binaryVoteScore f p z.1) =
      fun z => ∑ i : Fin n, p i * f i z.1 := by
    ext z; rw [binaryVoteScore_eq_sum]
  rw [this]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul ((hf_meas i).comp measurable_fst)

/-- **Proposition 6, part 2 (Majority vote — Binary Gaussian S2D, `prop:gaussian_binary`,
`main.tex:480`)**:
`c_D^{N(p, I)}(h_p) = 1 - 𝔼[Φ(|p · f(x)| / ‖f(x)‖) | y (p · f(x)) ≤ 0]`. -/
theorem gaussian_binary_errorCondRisk {n : ℕ} {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hfne : ∀ x, voteVec f x ≠ 0)
    (p : EuclideanSpace ℝ (Fin n))
    (D : Measure (X × ℝ)) [IsProbabilityMeasure D]
    (hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1)
    (hpos : D {z | z.2 * binaryVoteScore f p z.1 ≤ 0} ≠ 0) :
    errorCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p =
      1 - ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)
        ∂(D[|{z | z.2 * binaryVoteScore f p z.1 ≤ 0}]) := by
  set E : Set (X × ℝ) := {z | z.2 * binaryVoteScore f p z.1 ≤ 0}
  have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hpos
  have hscore_meas : Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) :=
    measurable_binaryVoteScore_fst hf_meas p
  have hnorm_meas : Measurable (fun z : X × ℝ => ‖voteVec f z.1‖) := by
    have : (fun z : X × ℝ => ‖voteVec f z.1‖) =
        fun z => √(∑ i : Fin n, (f i z.1) ^ 2) := by
      ext z
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [this]
    exact (Finset.measurable_sum _ fun i _ =>
      ((hf_meas i).comp measurable_fst).pow_const 2).sqrt
  have hEm : MeasurableSet E := measurableSet_le (measurable_snd.mul hscore_meas) measurable_const
  have hphi_meas : Measurable (fun z : X × ℝ =>
      gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) :=
    continuous_gaussianPhi.measurable.comp
      ((continuous_abs.measurable.comp hscore_meas).div hnorm_meas)
  have hphi_int : Integrable (fun z : X × ℝ =>
      gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) (D[|E]) :=
    Integrable.of_mem_Icc 0 1 hphi_meas.aemeasurable
      (ae_of_all _ fun z => ⟨(gaussianPhi_mem_Ioo _).1.le, (gaussianPhi_mem_Ioo _).2.le⟩)
  have hcond_y : ∀ᵐ z ∂(D[|E]), z.2 = 1 ∨ z.2 = -1 := ae_cond_of_ae hD_y
  have hcond_E : ∀ᵐ z ∂(D[|E]), z.2 * binaryVoteScore f p z.1 ≤ 0 :=
    ae_cond_of_forall_mem hEm fun z hz => hz
  have hae : (fun z : X × ℝ =>
      pointwiseStochasticRisk (binaryGaussianLoss f) (multivariateGaussian p 1) z) =ᵐ[D[|E]]
      fun z => 1 - gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) := by
    filter_upwards [hcond_y, hcond_E] with z hy hle
    rw [gaussian_binary_stochastic_pointwise f p z hy (hfne z.1)]
    have habs : z.2 * binaryVoteScore f p z.1 = -|binaryVoteScore f p z.1| := by
      have h1 : |z.2 * binaryVoteScore f p z.1| = |binaryVoteScore f p z.1| := by
        rw [abs_mul]
        rcases hy with hy | hy <;> simp [hy]
      rw [← h1, abs_of_nonpos hle, neg_neg]
    rw [habs, neg_div, gaussianPhi_neg]
  rw [errorCondRisk_eq_integral, errorSet_binaryGaussianLoss, integral_congr_ae hae,
    integral_sub (integrable_const 1) hphi_int]
  simp

/-- **Proposition 6, part 3 (Majority vote — Binary Gaussian S2D, `prop:gaussian_binary`,
`main.tex:481`)**:
`b_D^{N(p, I)}(h_p) = 𝔼[Φ(|p · f(x)| / ‖f(x)‖) | y (p · f(x)) > 0]`. -/
theorem gaussian_binary_correctCondRisk {n : ℕ} {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hfne : ∀ x, voteVec f x ≠ 0)
    (p : EuclideanSpace ℝ (Fin n))
    (D : Measure (X × ℝ))
    (hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) :
    correctCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p =
      ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)
        ∂(D[|{z | 0 < z.2 * binaryVoteScore f p z.1}]) := by
  set C : Set (X × ℝ) := {z | 0 < z.2 * binaryVoteScore f p z.1}
  by_cases hC0 : D C = 0
  · rw [correctCondRisk_eq_integral, correctSet_binaryGaussianLoss, ProbabilityTheory.cond,
      Measure.restrict_zero_set hC0]
    simp
  · have hscore_meas : Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) :=
      measurable_binaryVoteScore_fst hf_meas p
    have hCm : MeasurableSet C := measurableSet_lt measurable_const (measurable_snd.mul hscore_meas)
    have hcond_y : ∀ᵐ z ∂(D[|C]), z.2 = 1 ∨ z.2 = -1 := ae_cond_of_ae hD_y
    have hcond_C : ∀ᵐ z ∂(D[|C]), 0 < z.2 * binaryVoteScore f p z.1 :=
      ae_cond_of_forall_mem hCm fun z hz => hz
    have hae : (fun z : X × ℝ =>
        pointwiseStochasticRisk (binaryGaussianLoss f) (multivariateGaussian p 1) z) =ᵐ[D[|C]]
        fun z => gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) := by
      filter_upwards [hcond_y, hcond_C] with z hy hpos
      rw [gaussian_binary_stochastic_pointwise f p z hy (hfne z.1)]
      have habs : z.2 * binaryVoteScore f p z.1 = |binaryVoteScore f p z.1| := by
        have h1 : |z.2 * binaryVoteScore f p z.1| = |binaryVoteScore f p z.1| := by
          rw [abs_mul]
          rcases hy with hy | hy <;> simp [hy]
        rw [← h1, abs_of_pos hpos]
      rw [habs]
    rw [correctCondRisk_eq_integral, correctSet_binaryGaussianLoss, integral_congr_ae hae]

/-- Joint measurability of `binaryGaussianLoss f`. -/
private theorem measurable_binaryGaussianLoss {n : ℕ} {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) :
    Measurable (Function.uncurry (binaryGaussianLoss f)) := by
  have hscore : Measurable fun q : EuclideanSpace ℝ (Fin n) × (X × ℝ) =>
      q.2.2 * binaryVoteScore f q.1 q.2.1 := by
    have : (fun q : EuclideanSpace ℝ (Fin n) × (X × ℝ) => q.2.2 * binaryVoteScore f q.1 q.2.1) =
        fun q => q.2.2 * ∑ i : Fin n, q.1 i * f i q.2.1 := by
      ext q; rw [binaryVoteScore_eq_sum]
    rw [this]
    refine (measurable_snd.comp measurable_snd).mul (Finset.measurable_sum _ fun i _ => ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_fst).mul
      ((hf_meas i).comp (measurable_fst.comp measurable_snd))
  have hind : Function.uncurry (binaryGaussianLoss f) =
      {q : EuclideanSpace ℝ (Fin n) × (X × ℝ) | q.2.2 * binaryVoteScore f q.1 q.2.1 ≤ 0}.indicator
        (fun _ => (1 : ℝ)) := by
    ext ⟨w, z⟩
    simp [Function.uncurry, binaryGaussianLoss_eq_ite, Set.indicator]
  rw [hind]
  exact measurable_const.indicator (measurableSet_le hscore measurable_const)

/-- Factor-2 S2D bound for Binary Gaussian majority votes (`main.tex:486`). -/
theorem gaussian_binary_factor_two_bound {n : ℕ} {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hfne : ∀ x, voteVec f x ≠ 0)
    (p : EuclideanSpace ℝ (Fin n))
    (D : Measure (X × ℝ)) [IsProbabilityMeasure D]
    (hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1) :
    deterministicRisk (binaryGaussianLoss f) D p ≤
      2 * stochasticRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) := by
  have hℓm := measurable_binaryGaussianLoss hf_meas
  have hℓ01 : ∀ w z, binaryGaussianLoss f w z ∈ Icc (0 : ℝ) 1 := fun w z => by
    rw [binaryGaussianLoss_eq_ite]; split_ifs <;> norm_num
  have hbin : ∀ z, binaryGaussianLoss f p z = 0 ∨ binaryGaussianLoss f p z = 1 := fun z => by
    rw [binaryGaussianLoss_eq_ite]; split_ifs <;> simp
  set E : Set (X × ℝ) := {z | z.2 * binaryVoteScore f p z.1 ≤ 0}
  by_cases hE0 : D E = 0
  · have hℓp : Measurable (binaryGaussianLoss f p) :=
      hℓm.comp (measurable_const.prodMk measurable_id)
    have hdet0 : deterministicRisk (binaryGaussianLoss f) D p = 0 := by
      rw [deterministicRisk_eq_measureReal_errorSet hℓp hbin,
        errorSet_binaryGaussianLoss, measureReal_def, hE0, ENNReal.toReal_zero]
    rw [hdet0]
    have hstoch_nn : 0 ≤ stochasticRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) := by
      rw [stochasticRisk_eq_integral]
      exact integral_nonneg fun w => (Cslib.MachineLearning.trueRisk_mem_Icc _ D (hℓ01 w)).1
    linarith
  · have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hE0
    have hb : 0 ≤ correctCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p := by
      rw [gaussian_binary_correctCondRisk hf_meas hfne p D hD_y]
      exact integral_nonneg fun z => (gaussianPhi_mem_Ioo _).1.le
    have hscore_meas : Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) := by
      have : (fun z : X × ℝ => binaryVoteScore f p z.1) =
          fun z => ∑ i : Fin n, p i * f i z.1 := by
        ext z; rw [binaryVoteScore_eq_sum]
      rw [this]
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((hf_meas i).comp measurable_fst)
    have hnorm_meas : Measurable (fun z : X × ℝ => ‖voteVec f z.1‖) := by
      have : (fun z : X × ℝ => ‖voteVec f z.1‖) = fun z => √(∑ i : Fin n, (f i z.1) ^ 2) := by
        ext z; rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; rfl
      rw [this]
      exact (Finset.measurable_sum _ fun i _ =>
        ((hf_meas i).comp measurable_fst).pow_const 2).sqrt
    have hphi_int : Integrable (fun z : X × ℝ =>
        gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) (D[|E]) :=
      Integrable.of_mem_Icc 0 1
        (continuous_gaussianPhi.measurable.comp
          ((continuous_abs.measurable.comp hscore_meas).div hnorm_meas)).aemeasurable
        (ae_of_all _ fun z => ⟨(gaussianPhi_mem_Ioo _).1.le, (gaussianPhi_mem_Ioo _).2.le⟩)
    have hc : (1 / 2 : ℝ) ≤
        errorCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p := by
      rw [gaussian_binary_errorCondRisk hf_meas hfne p D hD_y hE0]
      have hle : ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) ∂(D[|E]) ≤
          1 / 2 := by
        calc ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) ∂(D[|E])
            ≤ ∫ _z, (1 / 2 : ℝ) ∂(D[|E]) :=
              integral_mono hphi_int (integrable_const _) fun z => by
              rw [← gaussianPhi_zero]
              exact antitone_gaussianPhi (div_nonneg (abs_nonneg _) (norm_nonneg _))
          _ = 1 / 2 := by simp
      linarith
    exact deterministicRisk_le_two_mul_stochasticRisk hℓm hℓ01 D (multivariateGaussian p 1) p
      hbin hb hc

/-- **Proposition 7 (Weights partitioning lower bound — Binary Gaussian,
`prop:partition_binary_gaussian`, `main.tex:489-494`)**: for `{-1, 1}`-valued base classifiers
(`n ≥ 1`), an optimal partition `(s, sᶜ)` of `p` with discrepancy `p̄ = partitionDiff p s`, and
positive error probability, `c_D^{N(p, I)}(h_p) ≥ 1 - Φ(p̄ / √n)`. -/
theorem partition_lower_bound_binary_gaussian {n : ℕ} [NeZero n] {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_sign : ∀ i x, f i x = 1 ∨ f i x = -1)
    (p : EuclideanSpace ℝ (Fin n))
    {s : Finset (Fin n)} (hs : IsOptimalPartition (fun i => p i) s)
    (D : Measure (X × ℝ)) [IsProbabilityMeasure D]
    (hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1)
    (hpos : D {z | z.2 * binaryVoteScore f p z.1 ≤ 0} ≠ 0) :
    1 - gaussianPhi (partitionDiff (fun i => p i) s / √n) ≤
      errorCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p := by
  have hn_pos : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have hfne : ∀ x, voteVec f x ≠ 0 := fun x hx => by
    have hnorm := norm_voteVec_eq_sqrt hf_sign x
    rw [hx, norm_zero] at hnorm
    linarith
  set E : Set (X × ℝ) := {z | z.2 * binaryVoteScore f p z.1 ≤ 0}
  have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hpos
  have hscore_meas : Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) :=
    measurable_binaryVoteScore_fst hf_meas p
  have hphi_int : Integrable (fun z : X × ℝ =>
      gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) (D[|E]) := by
    have heq : (fun z : X × ℝ => gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) =
        fun z => gaussianPhi (|binaryVoteScore f p z.1| / √n) := by
      ext z; rw [norm_voteVec_eq_sqrt hf_sign]
    rw [heq]
    exact Integrable.of_mem_Icc 0 1
      (continuous_gaussianPhi.measurable.comp
        ((continuous_abs.measurable.comp hscore_meas).div_const √n)).aemeasurable
      (ae_of_all _ fun z => ⟨(gaussianPhi_mem_Ioo _).1.le, (gaussianPhi_mem_Ioo _).2.le⟩)
  rw [gaussian_binary_errorCondRisk hf_meas hfne p D hD_y hpos]
  have hle : ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) ∂(D[|E]) ≤
      gaussianPhi (partitionDiff (fun i => p i) s / √n) := by
    calc ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) ∂(D[|E])
        ≤ ∫ _z, gaussianPhi (partitionDiff (fun i => p i) s / √n) ∂(D[|E]) := by
          refine integral_mono hphi_int (integrable_const _) fun z => ?_
          rw [norm_voteVec_eq_sqrt hf_sign, binaryVoteScore_eq_sum]
          refine antitone_gaussianPhi (div_le_div_of_nonneg_right ?_ hn_pos.le)
          exact partitionDiff_le_abs_sum_mul_sign hs fun i => hf_sign i z.1
      _ = gaussianPhi (partitionDiff (fun i => p i) s / √n) := by simp
  linarith

/-- **Proposition 8 (Weights maximizing lower bound — Binary Gaussian,
`prop:max_binary_gaussian`, `main.tex:497-502`)**: for `{-1, 1}`-valued base classifiers (`n ≥ 1`)
and positive correct-prediction probability, `b_D^{N(p, I)}(h_p) ≥ Φ(‖p‖₁ / √n)`. -/
theorem max_lower_bound_binary_gaussian {n : ℕ} [NeZero n] {f : Fin n → X → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_sign : ∀ i x, f i x = 1 ∨ f i x = -1)
    (p : EuclideanSpace ℝ (Fin n))
    (D : Measure (X × ℝ)) [IsProbabilityMeasure D]
    (hD_y : ∀ᵐ z ∂D, z.2 = 1 ∨ z.2 = -1)
    (hpos : D {z | 0 < z.2 * binaryVoteScore f p z.1} ≠ 0) :
    gaussianPhi (l1Norm (fun i => p i) / √n) ≤
      correctCondRisk (binaryGaussianLoss f) D (multivariateGaussian p 1) p := by
  have hn_pos : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have hfne : ∀ x, voteVec f x ≠ 0 := fun x hx => by
    have hnorm := norm_voteVec_eq_sqrt hf_sign x
    rw [hx, norm_zero] at hnorm
    linarith
  set C : Set (X × ℝ) := {z | 0 < z.2 * binaryVoteScore f p z.1}
  have : IsProbabilityMeasure (D[|C]) := cond_isProbabilityMeasure hpos
  have hscore_meas : Measurable (fun z : X × ℝ => binaryVoteScore f p z.1) :=
    measurable_binaryVoteScore_fst hf_meas p
  have hphi_int : Integrable (fun z : X × ℝ =>
      gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) (D[|C]) := by
    have heq : (fun z : X × ℝ => gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖)) =
        fun z => gaussianPhi (|binaryVoteScore f p z.1| / √n) := by
      ext z; rw [norm_voteVec_eq_sqrt hf_sign]
    rw [heq]
    exact Integrable.of_mem_Icc 0 1
      (continuous_gaussianPhi.measurable.comp
        ((continuous_abs.measurable.comp hscore_meas).div_const √n)).aemeasurable
      (ae_of_all _ fun z => ⟨(gaussianPhi_mem_Ioo _).1.le, (gaussianPhi_mem_Ioo _).2.le⟩)
  rw [gaussian_binary_correctCondRisk hf_meas hfne p D hD_y]
  calc gaussianPhi (l1Norm (fun i => p i) / √n)
      = ∫ _z, gaussianPhi (l1Norm (fun i => p i) / √n) ∂(D[|C]) := by simp
    _ ≤ ∫ z, gaussianPhi (|binaryVoteScore f p z.1| / ‖voteVec f z.1‖) ∂(D[|C]) := by
        refine integral_mono (integrable_const _) hphi_int fun z => ?_
        rw [norm_voteVec_eq_sqrt hf_sign, binaryVoteScore_eq_sum, l1Norm_eq_sum]
        refine antitone_gaussianPhi (div_le_div_of_nonneg_right ?_ hn_pos.le)
        calc |∑ i : Fin n, p i * f i z.1|
            ≤ ∑ i : Fin n, |p i * f i z.1| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |p i| := Finset.sum_congr rfl fun i _ => by
              rw [abs_mul]; rcases hf_sign i z.1 with h | h <;> simp [h]

end BinaryGaussian

section MulticlassGaussian

/-- **Lemma 2 (`lem:gaussian_multi_1`, `main.tex:1055-1061`)**: if `w ∼ N(μ, I_n)` and
`a_1, …, a_k ∈ ℝ^n`, then `(wᵀ a_1, …, wᵀ a_k) ∼ N(μ̂, Σ̂)` where `μ̂_i = μᵀ a_i` and
`Σ̂_{i, j} = a_iᵀ a_j`. -/
theorem gaussian_linear_projection_law {n k : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    (a : Fin k → EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian μ 1).map
        (fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm fun i => ∑ r : Fin n, w r * a i r) =
      multivariateGaussian
        ((EuclideanSpace.equiv (Fin k) ℝ).symm fun i => ∑ r : Fin n, μ r * a i r)
        (Matrix.of fun i j => ∑ r : Fin n, a i r * a j r) := by
  let L : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i r => a i r
  have hmap := map_affine_multivariateGaussian μ Matrix.PosSemidef.one L 0
  have hfn : (fun w : EuclideanSpace ℝ (Fin n) => L.toEuclideanLin w + 0) =
      fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm fun i => ∑ r : Fin n, w r * a i r := by
    ext w i
    rw [add_zero]
    change ∑ r : Fin n, a i r * w r = ∑ r : Fin n, w r * a i r
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hmean : L.toEuclideanLin μ + 0 =
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun i => ∑ r : Fin n, μ r * a i r := by
    exact congrFun hfn μ
  have hcov : L * (1 : Matrix (Fin n) (Fin n) ℝ) * L.transpose =
      Matrix.of fun i j => ∑ r : Fin n, a i r * a j r := by
    ext i j
    simp [Matrix.mul_apply, L]
  rw [hfn, hmean, hcov] at hmap
  exact hmap

/-- The difference-score vector `w ↦ (w · (f_{:, i.succAbove j}(x) - f_{:, i}(x)))_j` has law
`N(multiGaussianMean f p x i, multiGaussianCov f x i)` under `N(p, I)`. -/
private theorem hasLaw_classDiffScores {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (x : X) (i : Fin (k + 1)) :
    HasLaw
      (fun w : EuclideanSpace ℝ (Fin n) =>
        (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
          classScore f w x (i.succAbove j) - classScore f w x i)
      (multivariateGaussian (multiGaussianMean f p x i) (multiGaussianCov f x i))
      (multivariateGaussian p 1) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) =>
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
        classScore f w x (i.succAbove j) - classScore f w x i) =
      fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
        ∑ r : Fin n, w r * classDiffColumn f x i j r := by
    ext w j
    change classScore f w x (i.succAbove j) - classScore f w x i =
      ∑ r : Fin n, w r * classDiffColumn f x i j r
    simp only [classScore_eq_sum, classDiffColumn_apply,
      classColumn_apply, ← Finset.sum_sub_distrib, mul_sub]
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin n) =>
      (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
        ∑ r : Fin n, w r * classDiffColumn f x i j r) := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun j => Finset.measurable_sum _ fun r _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) r).measurable).mul measurable_const
  refine ⟨hfun ▸ hmeas.aemeasurable, ?_⟩
  rw [hfun]
  have hm : ((EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
      ∑ r : Fin n, p r * classDiffColumn f x i j r) = multiGaussianMean f p x i := by
    ext j; exact (multiGaussianMean_apply f p x i j).symm
  have hc : (Matrix.of fun j l => ∑ r : Fin n,
      classDiffColumn f x i j r * classDiffColumn f x i l r) = multiGaussianCov f x i := by
    ext j l; exact (multiGaussianCov_apply f x i j l).symm
  rw [← hm, ← hc]
  exact gaussian_linear_projection_law p (classDiffColumn f x i)

/-- **Proposition 9 (repaired, non-strict multiclass loss, `prop:gaussian_multi`,
`main.tex:508-544`)**: for `k + 1` classes and any `p ∈ ℝ^n`,
`𝔼_{w ∼ N(p, I)} ℓ_nonstrict(h_w(x), y) = 1 - ∑_i 𝟙{y = i} F_{Z_i}(0)`. -/
theorem gaussian_multi_nonstrict_risk {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (z : X × Fin (k + 1)) :
    pointwiseStochasticRisk (multiclassNonStrictLoss f) (multivariateGaussian p 1) z =
      1 - ∑ i : Fin (k + 1), (if z.2 = i then (1 : ℝ) else 0) *
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) := by
  have hsum : ∑ i : Fin (k + 1), (if z.2 = i then (1 : ℝ) else 0) *
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) =
      multivariateCdfAtZero
        (multivariateGaussian (multiGaussianMean f p z.1 z.2) (multiGaussianCov f z.1 z.2)) := by
    rw [Finset.sum_eq_single z.2]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ z.2) h
  rw [hsum]
  set Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
    fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
      classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2
  have hlaw := hasLaw_classDiffScores f p z.1 z.2
  have hmeas_neg : MeasurableSet {v : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, v j ≤ 0} := by
    have : {v : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, v j ≤ 0} =
        ⋂ j : Fin k, {v : EuclideanSpace ℝ (Fin k) | v j ≤ 0} := by
      ext v; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (PiLp.continuous_apply 2 _ j).measurable measurable_const
  have hZ_meas : Measurable Z := by
    have : Z = fun w => (EuclideanSpace.equiv (Fin k) ℝ).symm fun j =>
        ∑ r : Fin n, w r * classDiffColumn f z.1 z.2 j r := by
      ext w j
      change classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2 =
        ∑ r : Fin n, w r * classDiffColumn f z.1 z.2 j r
      simp only [classScore_eq_sum, classDiffColumn_apply,
        classColumn_apply, ← Finset.sum_sub_distrib, mul_sub]
    rw [this]
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp ?_
    refine Measurable.of_eval fun j => Finset.measurable_sum _ fun r _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) r).measurable).mul measurable_const
  have heq_set : {w : EuclideanSpace ℝ (Fin n) |
      ∀ j : Fin (k + 1), j ≠ z.2 → classScore f w z.1 j ≤ classScore f w z.1 z.2} =
      Z ⁻¹' {v : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, v j ≤ 0} := by
    ext w
    change (∀ j : Fin (k + 1), j ≠ z.2 → classScore f w z.1 j ≤ classScore f w z.1 z.2) ↔
      ∀ j : Fin k, classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2 ≤ 0
    constructor
    · intro h j
      exact sub_nonpos.mpr (h (z.2.succAbove j) (Fin.succAbove_ne z.2 j))
    · intro h c hc
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      exact sub_nonpos.mp (h j)
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    Z ⁻¹' {v : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, v j ≤ 0}
  have hAm : MeasurableSet A := hZ_meas hmeas_neg
  have hloss : (fun w : EuclideanSpace ℝ (Fin n) => multiclassNonStrictLoss f w z) =
      Aᶜ.indicator (fun _ => (1 : ℝ)) := by
    ext w
    rw [multiclassNonStrictLoss_eq_ite, Set.indicator]
    have hmem : w ∈ A ↔ ∀ j : Fin (k + 1), j ≠ z.2 →
        classScore f w z.1 j ≤ classScore f w z.1 z.2 := by
      rw [← heq_set]; rfl
    by_cases h : ∀ j : Fin (k + 1), j ≠ z.2 → classScore f w z.1 j ≤ classScore f w z.1 z.2
    · have hmemc : w ∉ Aᶜ := not_not.mpr (hmem.mpr h)
      rw [ite_eq_left h, ite_eq_right hmemc]
    · have hmemc : w ∈ Aᶜ := mt hmem.mp h
      rw [ite_eq_right h, ite_eq_left hmemc]
  rw [pointwiseStochasticRisk_eq_integral, hloss,
    integral_indicator_const _ hAm.compl, smul_eq_mul, mul_one,
    probReal_compl_eq_one_sub hAm, multivariateCdfAtZero_eq]
  have hreal : (multivariateGaussian p 1).real A =
      (multivariateGaussian (multiGaussianMean f p z.1 z.2) (multiGaussianCov f z.1 z.2)).real
        {v | ∀ j : Fin k, v j ≤ 0} :=
    hlaw.measureReal_eq (p := fun v : EuclideanSpace ℝ (Fin k) => ∀ j : Fin k, v j ≤ 0) hmeas_neg
  rw [hreal]

/-- **Proposition 9 (repaired, strict-margin `hmax` loss under non-degeneracy,
`prop:gaussian_multi`, `main.tex:508-544`)**: whenever every competitor column differs from the
true class column (`∀ j, f_{:, i.succAbove j}(x) ≠ f_{:, i}(x)`), ties have Gaussian probability
`0`, so `𝔼_{w ∼ N(p, I)} ℓ_strict(h_w(x), y) = 1 - ∑_i 𝟙{y = i} F_{Z_i}(0)`. -/
theorem gaussian_multi_strict_risk {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (z : X × Fin (k + 1))
    (hnd : ∀ j : Fin k, classDiffColumn f z.1 z.2 j ≠ 0) :
    pointwiseStochasticRisk (multiclassStrictLoss f) (multivariateGaussian p 1) z =
      1 - ∑ i : Fin (k + 1), (if z.2 = i then (1 : ℝ) else 0) *
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) := by
  rw [← gaussian_multi_nonstrict_risk f p z,
    pointwiseStochasticRisk_eq_integral, pointwiseStochasticRisk_eq_integral]
  refine integral_congr_ae ?_
  have hnull : ∀ j : Fin k,
      ∀ᵐ w ∂(multivariateGaussian p 1),
        classScore f w z.1 (z.2.succAbove j) ≠ classScore f w z.1 z.2 := by
    intro j
    have hinner : ∀ w : EuclideanSpace ℝ (Fin n),
        ⟪classDiffColumn f z.1 z.2 j, w⟫ =
          classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2 := by
      intro w
      rw [PiLp.inner_apply, classScore_eq_sum, classScore_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [classDiffColumn_apply, classColumn_apply, RCLike.inner_apply, conj_trivial]
      ring
    have hlaw := hasLaw_inner_multivariateGaussian p (classDiffColumn f z.1 z.2 j)
    have hne : (‖classDiffColumn f z.1 z.2 j‖ ^ 2).toNNReal ≠ 0 :=
      ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hnd j))))
    have hzero : (multivariateGaussian p 1)
        {w | ⟪classDiffColumn f z.1 z.2 j, w⟫ = 0} = 0 := by
      have hmap : (multivariateGaussian p 1) {w | ⟪classDiffColumn f z.1 z.2 j, w⟫ = 0} =
          gaussianReal ⟪classDiffColumn f z.1 z.2 j, p⟫
            (‖classDiffColumn f z.1 z.2 j‖ ^ 2).toNNReal {0} := by
        rw [← hlaw.map_eq,
          show (fun w : EuclideanSpace ℝ (Fin n) => ⟪classDiffColumn f z.1 z.2 j, w⟫) =
            ⇑(innerSL ℝ (classDiffColumn f z.1 z.2 j)) from rfl,
          Measure.map_apply (innerSL ℝ (classDiffColumn f z.1 z.2 j)).continuous.measurable
            (measurableSet_singleton 0)]
        rfl
      rw [hmap, gaussianReal_of_var_ne_zero _ hne]
      exact withDensity_absolutelyContinuous volume _ Real.volume_singleton
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) hzero
    simp only [Set.mem_ofPred_eq, not_not] at hw ⊢
    rw [hinner, hw, sub_self]
  filter_upwards [ae_all_iff.2 hnull] with w hw
  rw [multiclassStrictLoss_eq_one_sub_hardMax, hardMax_eq_ite, multiclassNonStrictLoss_eq_ite]
  have hiff : (∀ c : Fin (k + 1), c ≠ z.2 → classScore f w z.1 c < classScore f w z.1 z.2) ↔
      (∀ c : Fin (k + 1), c ≠ z.2 → classScore f w z.1 c ≤ classScore f w z.1 z.2) := by
    constructor
    · intro h c hc; exact (h c hc).le
    · intro h c hc
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      exact lt_of_le_of_ne (h _ hc) (hw j)
  by_cases h : ∀ c : Fin (k + 1), c ≠ z.2 → classScore f w z.1 c ≤ classScore f w z.1 z.2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, sub_self]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, sub_zero]

/-- **Proposition 9 (accuracy formulation, `main.tex:511, 1088-1095`)**: under non-degeneracy,
the paper's right-hand side `∑_i 𝟙{y = i} F_{Z_i}(0)` equals the expected hard-max **accuracy**
`𝔼_{w ∼ N(p, I)} hmax_y(scores(w, x))` (`= 1 - 𝔼 ℓ`). -/
theorem gaussian_multi_accuracy {X : Type*} {n k : ℕ} (f : Fin n → X → Fin (k + 1))
    (p : EuclideanSpace ℝ (Fin n)) (z : X × Fin (k + 1))
    (hnd : ∀ j : Fin k, classDiffColumn f z.1 z.2 j ≠ 0) :
    ∫ w, hardMax (classScore f w z.1) z.2 ∂(multivariateGaussian p 1) =
      ∑ i : Fin (k + 1), (if z.2 = i then (1 : ℝ) else 0) *
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) := by
  have hrisk := gaussian_multi_strict_risk f p z hnd
  rw [pointwiseStochasticRisk_eq_integral] at hrisk
  have hfun : (fun w : EuclideanSpace ℝ (Fin n) => multiclassStrictLoss f w z) =
      fun w => 1 - hardMax (classScore f w z.1) z.2 :=
    funext fun w => multiclassStrictLoss_eq_one_sub_hardMax f w z
  have hhm_meas : Measurable (fun w : EuclideanSpace ℝ (Fin n) =>
      hardMax (classScore f w z.1) z.2) := by
    have hscore_m : ∀ c : Fin (k + 1),
        Measurable (fun w : EuclideanSpace ℝ (Fin n) => classScore f w z.1 c) := fun c => by
      have : (fun w : EuclideanSpace ℝ (Fin n) => classScore f w z.1 c) =
          fun w => ∑ r : Fin n, w r * if f r z.1 = c then 1 else 0 := by
        ext w; rw [classScore_eq_sum]
      rw [this]
      exact Finset.measurable_sum _ fun r _ =>
        (PiLp.continuous_apply 2 _ r).measurable.mul measurable_const
    have hset : MeasurableSet {w : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin (k + 1), j ≠ z.2 → classScore f w z.1 j < classScore f w z.1 z.2} := by
      have : {w : EuclideanSpace ℝ (Fin n) |
          ∀ j : Fin (k + 1), j ≠ z.2 → classScore f w z.1 j < classScore f w z.1 z.2} =
          ⋂ j : Fin (k + 1), ⋂ (_ : j ≠ z.2),
            {w | classScore f w z.1 j < classScore f w z.1 z.2} := by
        ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (hscore_m j) (hscore_m z.2)
    have hind : (fun w : EuclideanSpace ℝ (Fin n) => hardMax (classScore f w z.1) z.2) =
        {w | ∀ j : Fin (k + 1), j ≠ z.2 →
          classScore f w z.1 j < classScore f w z.1 z.2}.indicator (fun _ => (1 : ℝ)) := by
      ext w; simp [hardMax_eq_ite, Set.indicator]
    rw [hind]
    exact measurable_const.indicator hset
  have hhm_int : Integrable (fun w : EuclideanSpace ℝ (Fin n) =>
      hardMax (classScore f w z.1) z.2) (multivariateGaussian p 1) :=
    Integrable.of_mem_Icc 0 1 hhm_meas.aemeasurable (ae_of_all _ fun w => by
      rw [hardMax_eq_ite]; split_ifs <;> norm_num)
  rw [hfun, integral_sub (integrable_const 1) hhm_int] at hrisk
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hrisk
  linarith

/-- Counterexample refuting the literal equation of Proposition 9 (`main.tex:511, 1070`):
for `2` classes (`k = 1`), `n = 1` classifier predicting class `0` on true label `y = 0` with
mean weight `p = (1)`, the expected strict loss is `Φ(1) < 1/2`, whereas the printed RHS
`F_{Z_0}(0)` equals `1 - Φ(1) > 1/2`. -/
theorem gaussian_multi_literal_counterexample :
    ∃ (f : Fin 1 → Unit → Fin 2) (p : EuclideanSpace ℝ (Fin 1)) (z : Unit × Fin 2),
      pointwiseStochasticRisk (multiclassStrictLoss f) (multivariateGaussian p 1) z ≠
        ∑ i : Fin 2, (if z.2 = i then (1 : ℝ) else 0) *
          multivariateCdfAtZero
            (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) := by
  let f : Fin 1 → Unit → Fin 2 := fun _ _ => 0
  let p : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => 1)
  let z : Unit × Fin 2 := ((), 0)
  have hnd : ∀ j : Fin 1, classDiffColumn f z.1 z.2 j ≠ 0 := by
    intro j h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [classDiffColumn_apply, classColumn_apply, f, z, Fin.succAbove] at hval
  refine ⟨f, p, z, ?_⟩
  rw [gaussian_multi_strict_risk f p z hnd]
  have hsum : ∑ i : Fin 2, (if z.2 = i then (1 : ℝ) else 0) *
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 i) (multiGaussianCov f z.1 i)) =
      multivariateCdfAtZero
        (multivariateGaussian (multiGaussianMean f p z.1 0) (multiGaussianCov f z.1 0)) := by
    simp [z]
  rw [hsum]
  -- Compute `F_{Z_0}(0) = P(N(-1, 1) ≤ 0) = 1 - Φ(1) > 1/2`.
  have hmean : multiGaussianMean f p z.1 0 =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1) := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [multiGaussianMean_apply, classDiffColumn_apply, classColumn_apply, f, p, z, Fin.succAbove]
  have hcov : multiGaussianCov f z.1 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j l
    have hj : j = 0 := Subsingleton.elim j 0
    have hl : l = 0 := Subsingleton.elim l 0
    subst hj; subst hl
    simp [multiGaussianCov_apply, classDiffColumn_apply, classColumn_apply, f, z, Fin.succAbove]
  rw [hmean, hcov, multivariateCdfAtZero_eq]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => -1))
    (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)) (i := (0 : Fin 1))
  have hlaw : HasLaw (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (gaussianReal (-1) 1)
      (multivariateGaussian ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ => -1) 1) := by
    simpa using hmp.hasLaw
  have hset_eq : {v : EuclideanSpace ℝ (Fin 1) | ∀ j : Fin 1, v j ≤ 0} =
      {v : EuclideanSpace ℝ (Fin 1) | v 0 ≤ 0} := by
    ext v; exact ⟨fun h => h 0, fun h j => by rwa [Subsingleton.elim j 0]⟩
  rw [hset_eq, measureReal_le_of_hasLaw_gaussianReal (-1) one_ne_zero hlaw 0]
  have herf_pos : 0 < TauCeti.Real.erf (1 / √2) :=
    TauCeti.Real.erf_pos (by positivity)
  have hsimp : (0 - (-1 : ℝ)) / √(2 * ((1 : NNReal) : ℝ)) = 1 / √2 := by
    simp
  rw [hsimp]
  intro heq
  linarith

/-- Counterexample showing that the strict-to-nonstrict step (`main.tex:1093`) requires
non-degeneracy when `k ≥ 3`: with `3` classes, `n = 1` classifier predicting class `2`, true
label `y = 0`, and `p = (0)`, columns `0` and `1` are both identically zero, so `hmax_0 = 0`
always (`𝔼[hmax_0] = 0`), whereas `F_{Z_0}(0) = 1/2 ≠ 0`. -/
theorem gaussian_multi_tie_counterexample :
    ∃ (f : Fin 1 → Unit → Fin 3) (p : EuclideanSpace ℝ (Fin 1)) (z : Unit × Fin 3),
      (∫ w, hardMax (classScore f w z.1) z.2 ∂(multivariateGaussian p 1)) ≠
        multivariateCdfAtZero
          (multivariateGaussian (multiGaussianMean f p z.1 z.2) (multiGaussianCov f z.1 z.2)) := by
  let f : Fin 1 → Unit → Fin 3 := fun _ _ => 2
  let p : EuclideanSpace ℝ (Fin 1) := 0
  let z : Unit × Fin 3 := ((), 0)
  refine ⟨f, p, z, ?_⟩
  have hhm0 : ∀ w : EuclideanSpace ℝ (Fin 1), hardMax (classScore f w z.1) z.2 = 0 := by
    intro w
    rw [hardMax_eq_ite]
    refine ite_eq_right fun h => ?_
    have hlt := h 1 (by decide)
    have hs0 : classScore f w z.1 0 = 0 := by simp [classScore_eq_sum, f, z]
    have hs1 : classScore f w z.1 1 = 0 := by simp [classScore_eq_sum, f, z]
    linarith
  simp only [hhm0, integral_zero]
  -- Compute `F_{Z_0}(0) = ℙ(0 ≤ 0 ∧ w_0 ≤ 0) = 1/2` for `w_0 ∼ N(0, 1)`.
  have hlaw := hasLaw_classDiffScores f p z.1 z.2
  have hset_eq : (fun w : EuclideanSpace ℝ (Fin 1) =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun j =>
        classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2) ⁻¹'
        {v : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, v j ≤ 0} =
      {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0} := by
    ext w
    change (∀ j : Fin 2, classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2 ≤ 0) ↔
      w 0 ≤ 0
    constructor
    · intro h
      have h1 := h 1
      have hs2 : classScore f w z.1 (z.2.succAbove 1) = w 0 := by
        simp [classScore_eq_sum, f, z, Fin.succAbove]
      have hs0 : classScore f w z.1 z.2 = 0 := by
        simp [classScore_eq_sum, f, z]
      linarith
    · intro hw j
      fin_cases j
      · change classScore f w z.1 (z.2.succAbove 0) - classScore f w z.1 z.2 ≤ 0
        have hs1 : classScore f w z.1 (z.2.succAbove 0) = 0 := by
          simp [classScore_eq_sum, f, z, Fin.succAbove]
        have hs0 : classScore f w z.1 z.2 = 0 := by
          simp [classScore_eq_sum, f, z]
        linarith
      · change classScore f w z.1 (z.2.succAbove 1) - classScore f w z.1 z.2 ≤ 0
        have hs2 : classScore f w z.1 (z.2.succAbove 1) = w 0 := by
          simp [classScore_eq_sum, f, z, Fin.succAbove]
        have hs0 : classScore f w z.1 z.2 = 0 := by
          simp [classScore_eq_sum, f, z]
        linarith
  have hmeas_neg : MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, v j ≤ 0} := by
    have : {v : EuclideanSpace ℝ (Fin 2) | ∀ j : Fin 2, v j ≤ 0} =
        ⋂ j : Fin 2, {v : EuclideanSpace ℝ (Fin 2) | v j ≤ 0} := by ext v; simp
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).measurable measurable_const
  rw [multivariateCdfAtZero_eq,
    ← hlaw.measureReal_eq (p := fun v : EuclideanSpace ℝ (Fin 2) => ∀ j : Fin 2, v j ≤ 0) hmeas_neg]
  change (0 : ℝ) ≠ (multivariateGaussian p 1).real _
  rw [show {w : EuclideanSpace ℝ (Fin 1) |
      ∀ j : Fin 2, ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun j =>
        classScore f w z.1 (z.2.succAbove j) - classScore f w z.1 z.2) j ≤ 0} =
      {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ 0} from hset_eq]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := p)
    (Matrix.PosSemidef.one (n := Fin 1) (R := ℝ)) (i := (0 : Fin 1))
  have hlaw0 : HasLaw (fun w : EuclideanSpace ℝ (Fin 1) => w 0) (gaussianReal 0 1)
      (multivariateGaussian p 1) := by
    simpa [p] using hmp.hasLaw
  rw [measureReal_le_of_hasLaw_gaussianReal 0 one_ne_zero hlaw0 0]
  norm_num

end MulticlassGaussian

end Papers.arxiv_2510_25569
