module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03983.Defs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Random Linear Combinations, ReLU Moments, and Pre/Post-Activation Expected Norms

This module develops the probabilistic moment and distribution lemmas for linear projections and
ReLU activations under independent Gaussian weights, culminating in the pre-activation and
post-activation expected squared norm formulas of `arXiv:2511.03983v1`.

## Main declarations

- `Papers.«arxiv-2511.03983».indepFun_prod_left_of_indepFun_prod_right`: associativity-style
  independence transfer for triples of random variables.
- `Papers.«arxiv-2511.03983».gaussianPi`: canonical infinite product Gaussian probability measure,
  providing concrete realizations of `IsGaussianEntries` and `IsIIDZeroMeanUnitVar`.
- `Papers.«arxiv-2511.03983».integral_sum_mul_eq_zero`,
  `Papers.«arxiv-2511.03983».memLp_sum_mul_two`,
  `Papers.«arxiv-2511.03983».integral_sum_mul_sq_eq`: zero mean, `L²` membership, and second
  moment of inner products with centered i.i.d. Gaussian weight rows.
- `Papers.«arxiv-2511.03983».hasLaw_sum_mul_const_gaussianReal`: exact Gaussian law of linear
  combinations of i.i.d. centered Gaussians.
- `Papers.«arxiv-2511.03983».identDistrib_neg_sum_mul` and
  `Papers.«arxiv-2511.03983».integral_relu_sq_of_identDistrib_neg`: sign-symmetry of pre-activations
  and the factor-of-`1 / 2` ReLU second-moment identity.
- `Papers.«arxiv-2511.03983».preActivation_expected_norm_sq` and
  `Papers.«arxiv-2511.03983».postActivation_expected_norm_sq`: expected squared Euclidean norms for
  random linear and ReLU-linear layers (`lma:pre_activation` and `lma:post_activation`).
- `Papers.«arxiv-2511.03983».sum_abs_div_sqrt2_le_norm`,
  `Papers.«arxiv-2511.03983».paleyZygmund_sq_half`,
  `Papers.«arxiv-2511.03983».gaussianReal_abs_ge_half`,
  `Papers.«arxiv-2511.03983».gaussianReal_abs_ge_two`,
  `Papers.«arxiv-2511.03983».gaussianReal_abs_le_inv20`,
  `Papers.«arxiv-2511.03983».integral_abs_le_sqrt_integral_sq`,
  `Papers.«arxiv-2511.03983».gaussianEntries_col_expected_norm_ge`, and
  `Papers.«arxiv-2511.03983».expected_norm_linear_comb_gaussianEntries`: moment, tail, and
  rotational-invariance tools for downstream norm-expectation separation arguments.

## Source correspondence

- `submission.tex` (`lma:pre_activation`, `lma:post_activation`),
  `arXiv:2511.03983v1`.

## Formalization notes

- None in this module.
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped NNReal ENNReal

/-! ### Independence, Gaussian Product Measures, and Measurability Utilities -/

section Utils

/-- Re-associate mutual independence of `A` from `(B, C)` and `B` from `C` into independence of
`(A, B)` from `C`. -/
theorem indepFun_prod_left_of_indepFun_prod_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hABC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    IndepFun (fun ω ↦ (A ω, B ω)) C P := by
  have hAB : IndepFun A B P := hABC.comp measurable_id measurable_fst
  have hAB_map : P.map (fun ω ↦ (A ω, B ω)) = (P.map A).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA hB).mp hAB
  have hBC_map : P.map (fun ω ↦ (B ω, C ω)) = (P.map B).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map hB hC).mp hBC
  have hABC_map : P.map (fun ω ↦ (A ω, (B ω, C ω))) =
      (P.map A).prod (P.map (fun ω ↦ (B ω, C ω))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA (hB.prodMk hC)).mp hABC
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA).mpr inferInstance
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB).mpr inferInstance
  have : IsProbabilityMeasure (P.map C) :=
    (Measure.isProbabilityMeasure_map_iff hC).mpr inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB) hC, hAB_map]
  have hmap : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      (P.map (fun ω ↦ (A ω, (B ω, C ω)))).map MeasurableEquiv.prodAssoc.symm := by
    rw [AEMeasurable.map_map_of_aemeasurable
      MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable (hA.prodMk (hB.prodMk hC))]
    rfl
  rw [hmap, hABC_map, hBC_map]
  exact (measurePreserving_prodAssoc (P.map A) (P.map B) (P.map C)).symm.map_eq

/-- Product measure of i.i.d. centered real Gaussians `N(0, v)` indexed by `ι`. -/
noncomputable def gaussianPi (ι : Type*) (v : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ ↦ gaussianReal 0 v)

lemma gaussianPi_def (ι : Type*) (v : ℝ≥0) :
    gaussianPi ι v = Measure.infinitePi (fun _ ↦ gaussianReal 0 v) := by
  rfl

/-- `gaussianPi ι v` is a probability measure. -/
instance isProbabilityMeasure_gaussianPi (ι : Type*) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianPi ι v) := by
  rw [gaussianPi_def]
  infer_instance

/-- The coordinate matrix on `gaussianPi (Fin m × Fin n) v` satisfies `IsGaussianEntries`. -/
theorem isGaussianEntries_gaussianPi (m n : ℕ) (v : ℝ≥0) :
    IsGaussianEntries (gaussianPi (Fin m × Fin n) v) (fun ω i j ↦ ω (i, j)) v := by
  rw [isGaussianEntries_iff, gaussianPi_def]
  refine ⟨?_, fun i j ↦ ?_⟩
  · exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin m × Fin n ↦ gaussianReal 0 v)
  · exact (measurePreserving_eval_infinitePi
      (fun _ : Fin m × Fin n ↦ gaussianReal 0 v) (i, j)).hasLaw

/-- The coordinate vector on `gaussianPi (Fin d) 1` satisfies `IsIIDZeroMeanUnitVar`. -/
theorem isIIDZeroMeanUnitVar_gaussianPi (d : ℕ) :
    IsIIDZeroMeanUnitVar (gaussianPi (Fin d) 1) (fun ω i ↦ ω i) := by
  have hlaw : ∀ i : Fin d, HasLaw (fun ω : Fin d → ℝ ↦ ω i) (gaussianReal 0 1)
      (gaussianPi (Fin d) 1) := fun i ↦ by
    rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1) i).hasLaw
  rw [isIIDZeroMeanUnitVar_iff, isIIDComponents_iff, gaussianPi_def]
  refine ⟨⟨?_, fun i j ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1)
  · exact Measure.identDistrib_eval_infinitePi (ι := Fin d) (gaussianReal 0 1) i j
  · rw [← gaussianPi_def]
    exact (hlaw i).memLp (memLp_id_gaussianReal' 2 (by simp))
  · rw [← gaussianPi_def, (hlaw i).integral_eq, integral_id_gaussianReal]
  · rw [← gaussianPi_def, (hlaw i).variance_eq, variance_id_gaussianReal]
    norm_num

/-- A random vector satisfying `IsIIDComponents` is `AEMeasurable`. -/
theorem aemeasurable_of_isIIDComponents {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {x : Ω → Fin d → ℝ} (hx : IsIIDComponents P x) : AEMeasurable x P :=
  aemeasurable_pi_iff.mpr fun i ↦
    (((isIIDComponents_iff P x).mp hx).2.2 i).aestronglyMeasurable.aemeasurable

/-- A random matrix satisfying `IsGaussianEntries` is `AEMeasurable`. -/
theorem aemeasurable_of_isGaussianEntries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {W : Ω → Fin m → Fin n → ℝ} {v : ℝ≥0} (hW : IsGaussianEntries P W v) :
    AEMeasurable W P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦
    (((isGaussianEntries_iff P W v).mp hW).2 i j).aemeasurable

/-- A real Gaussian random variable belongs to `Lᵖ` for every finite `p`. -/
theorem memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp X p P :=
  hX.memLp (memLp_id_gaussianReal' p hp)

/-- Every entry of an `IsGaussianEntries` random matrix belongs to `Lᵖ` for every finite `p`. -/
theorem memLp_gaussian_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {W : Ω → Fin m → Fin n → ℝ} {v : ℝ≥0} (hW : IsGaussianEntries P W v)
    (i : Fin m) (j : Fin n) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ W ω i j) p P :=
  memLp_of_hasLaw_gaussianReal (((isGaussianEntries_iff P W v).mp hW).2 i j) p hp

end Utils

/-! ### Moments and Laws of Inner Products with Centered Gaussian Rows -/

section LinearGaussian

/-- An inner product of a centered Gaussian vector with an independent `L²` vector has zero
expectation. -/
theorem integral_sum_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W x : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hindep : IndepFun W x P) :
    ∫ ω, (∑ i : Fin d, W ω i * x ω i) ∂P = 0 := by
  have hint : ∀ i : Fin d, Integrable (fun ω ↦ W ω i * x ω i) P := fun i ↦
    (memLp_of_hasLaw_gaussianReal (hW_law i) 2 (by simp)).integrable_mul (hx i)
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hind_i : IndepFun (fun ω ↦ W ω i) (fun ω ↦ x ω i) P :=
    hindep.comp (measurable_pi_apply i) (measurable_pi_apply i)
  rw [hind_i.integral_fun_mul_eq_mul_integral
    (hW_law i).aemeasurable.aestronglyMeasurable (hx i).aestronglyMeasurable]
  rw [(hW_law i).integral_eq, integral_id_gaussianReal, zero_mul]

/-- Each summand `W ω i * x ω i` is in `L²` when `W` has Gaussian entries and is independent of
an `L²` vector `x`. -/
private lemma memLp_mul_two_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W x : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hindep : IndepFun W x P) (i : Fin d) :
    MemLp (fun ω ↦ W ω i * x ω i) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ W ω i * x ω i) P :=
    (hW_law i).aemeasurable.aestronglyMeasurable.mul (hx i).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hind_sq : IndepFun (fun ω ↦ W ω i ^ 2) (fun ω ↦ x ω i ^ 2) P :=
    (hindep.comp (measurable_pi_apply i) (measurable_pi_apply i)).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hW2 : Integrable (fun ω ↦ W ω i ^ 2) P :=
    (memLp_of_hasLaw_gaussianReal (hW_law i) 2 (by simp)).integrable_sq
  have hx2 : Integrable (fun ω ↦ x ω i ^ 2) P := (hx i).integrable_sq
  have hmul : Integrable (fun ω ↦ W ω i ^ 2 * x ω i ^ 2) P := hind_sq.integrable_mul hW2 hx2
  refine hmul.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  ring

/-- An inner product of a centered Gaussian vector with an independent `L²` vector belongs to
`L²`. -/
theorem memLp_sum_mul_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W x : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hindep : IndepFun W x P) :
    MemLp (fun ω ↦ ∑ i : Fin d, W ω i * x ω i) 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦ memLp_mul_two_of_indep hW_law hx hindep i

/-- Expected squared inner product of an i.i.d. `N(0, v)` weight vector with an independent `L²`
vector: `E[(∑ i, W_i x_i)^2] = v * ∑ i, E[x_i^2]`. -/
theorem integral_sum_mul_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W x : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_indep : iIndepFun (fun i ω ↦ W ω i) P)
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hindep : IndepFun W x P) :
    ∫ ω, (∑ i : Fin d, W ω i * x ω i) ^ 2 ∂P = (v : ℝ) * ∑ i : Fin d, ∫ ω, x ω i ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  have hterm : ∀ i : Fin d, MemLp (fun ω ↦ W ω i * x ω i) 2 P :=
    memLp_mul_two_of_indep hW_law hx hindep
  have hint_prod : ∀ i k : Fin d,
      Integrable (fun ω ↦ (W ω i * x ω i) * (W ω k * x ω k)) P :=
    fun i k ↦ (hterm i).integrable_mul (hterm k)
  have hexpand : (fun ω ↦ (∑ i : Fin d, W ω i * x ω i) ^ 2) =
      fun ω ↦ ∑ i : Fin d, ∑ k : Fin d, (W ω i * x ω i) * (W ω k * x ω k) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_prod i k]
  have hcross : ∀ i k : Fin d,
      ∫ ω, (W ω i * x ω i) * (W ω k * x ω k) ∂P =
        if i = k then (v : ℝ) * ∫ ω, x ω i ^ 2 ∂P else 0 := by
    intro i k
    have hind_ik : IndepFun (fun ω ↦ W ω i * W ω k) (fun ω ↦ x ω i * x ω k) P :=
      hindep.comp
        ((measurable_pi_apply i).mul (measurable_pi_apply k))
        ((measurable_pi_apply i).mul (measurable_pi_apply k))
    have hW_meas : AEStronglyMeasurable (fun ω ↦ W ω i * W ω k) P :=
      (hW_law i).aemeasurable.aestronglyMeasurable.mul
        (hW_law k).aemeasurable.aestronglyMeasurable
    have hx_meas : AEStronglyMeasurable (fun ω ↦ x ω i * x ω k) P :=
      (hx i).aestronglyMeasurable.mul (hx k).aestronglyMeasurable
    have hrewrite : (fun ω ↦ (W ω i * x ω i) * (W ω k * x ω k)) =
        fun ω ↦ (W ω i * W ω k) * (x ω i * x ω k) := by
      ext ω; ring
    rw [hrewrite, hind_ik.integral_fun_mul_eq_mul_integral hW_meas hx_meas]
    split_ifs with hik
    · subst hik
      have hW_sq : ∫ ω, W ω i * W ω i ∂P = (v : ℝ) := by
        have hcomp : ∫ ω, (fun t : ℝ ↦ t ^ 2) (W ω i) ∂P =
            ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v :=
          (hW_law i).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
        rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hcomp
        simpa only [sq] using hcomp
      rw [hW_sq]
      simp only [sq]
    · have hWik : IndepFun (fun ω ↦ W ω i) (fun ω ↦ W ω k) P := hW_indep.indepFun hik
      rw [hWik.integral_fun_mul_eq_mul_integral
        (hW_law i).aemeasurable.aestronglyMeasurable
        (hW_law k).aemeasurable.aestronglyMeasurable,
        (hW_law i).integral_eq, integral_id_gaussianReal, zero_mul, zero_mul]
  calc
    ∑ i : Fin d, ∫ ω, ∑ k : Fin d, (W ω i * x ω i) * (W ω k * x ω k) ∂P
        = ∑ i : Fin d, ∑ k : Fin d, ∫ ω, (W ω i * x ω i) * (W ω k * x ω k) ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum _ fun k _ ↦ hint_prod i k
    _ = ∑ i : Fin d, ∑ k : Fin d, if i = k then (v : ℝ) * ∫ ω, x ω i ^ 2 ∂P else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hcross i k
    _ = ∑ i : Fin d, (v : ℝ) * ∫ ω, x ω i ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ by simp
    _ = (v : ℝ) * ∑ i : Fin d, ∫ ω, x ω i ^ 2 ∂P := by rw [← Finset.mul_sum]

private lemma hasLaw_finset_sum_mul_const_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ι → ℝ} {v : ℝ≥0}
    (hW_indep : iIndepFun (fun i ω ↦ W ω i) P)
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (c : ι → ℝ) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, W ω i * c i)
      (gaussianReal 0 (NNReal.mk ((v : ℝ) * ∑ i ∈ s, c i ^ 2) (by positivity))) P := by
  classical
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    have hzero : NNReal.mk ((v : ℝ) * ∑ i ∈ (∅ : Finset ι), c i ^ 2) (by positivity) = 0 := by
      ext
      simp
    rw [hzero, gaussianReal_zero_var]
    simpa only [Finset.sum_empty] using
      hasLaw_dirac_of_ae_eq (P := P) (x := (0 : ℝ)) (Filter.Eventually.of_forall fun _ ↦ rfl)
  | insert a s ha ih =>
    let va : ℝ≥0 := NNReal.mk ((v : ℝ) * c a ^ 2) (by positivity)
    let vs : ℝ≥0 := NNReal.mk ((v : ℝ) * ∑ i ∈ s, c i ^ 2) (by positivity)
    have hX : HasLaw (fun ω ↦ W ω a * c a) (gaussianReal 0 va) P := by
      have hmul := gaussianReal_mul_const (hW_law a) (c a)
      have hmean : c a * 0 = 0 := mul_zero _
      have hvar : NNReal.mk (c a ^ 2) (sq_nonneg (c a)) * v = va := by
        ext
        simp only [NNReal.coe_mul, NNReal.coe_mk, va]
        ring
      simpa only [hmean, hvar] using hmul
    have hind : IndepFun (fun ω ↦ W ω a * c a) (fun ω ↦ ∑ i ∈ s, W ω i * c i) P := by
      have hfin := hW_indep.indepFun_finset₀ {a} s (Finset.disjoint_singleton_left.mpr ha)
        fun i ↦ (hW_law i).aemeasurable
      have hφ : Measurable (fun f : ↥({a} : Finset ι) → ℝ ↦
          f ⟨a, Finset.mem_singleton_self a⟩ * c a) :=
        (measurable_pi_apply _).mul measurable_const
      have hψ : Measurable (fun g : ↥s → ℝ ↦ ∑ i : ↥s, g i * c i.1) :=
        Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).mul measurable_const
      have hcomp := hfin.comp hφ hψ
      have hsum_eq : (fun ω ↦ ∑ i : ↥s, W ω i.1 * c i.1) =
          fun ω ↦ ∑ i ∈ s, W ω i * c i := by
        ext ω
        exact Finset.sum_attach s (fun i ↦ W ω i * c i)
      simpa only [Function.comp_def, hsum_eq] using hcomp
    have hadd : P.map ((fun ω ↦ W ω a * c a) + fun ω ↦ ∑ i ∈ s, W ω i * c i) =
        gaussianReal (0 + 0) (va + vs) :=
      gaussianReal_add_gaussianReal_of_indepFun hind hX ih
    have hsum_fn : (fun ω ↦ ∑ i ∈ insert a s, W ω i * c i) =
        (fun ω ↦ W ω a * c a) + fun ω ↦ ∑ i ∈ s, W ω i * c i := by
      ext ω; exact Finset.sum_insert ha
    have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ insert a s, W ω i * c i) P := by
      rw [hsum_fn]
      exact hX.aemeasurable.add ih.aemeasurable
    have hvar_sum : va + vs =
        NNReal.mk ((v : ℝ) * ∑ i ∈ insert a s, c i ^ 2) (by positivity) := by
      ext
      simp only [NNReal.coe_add, NNReal.coe_mk, va, vs, Finset.sum_insert ha]
      ring
    refine ⟨hmeas, ?_⟩
    rw [hsum_fn, hadd, zero_add, hvar_sum]

/-- A deterministic linear combination of i.i.d. `N(0, v)` random variables has law
`N(0, v * ∑ i, c i ^ 2)`. -/
theorem hasLaw_sum_mul_const_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_indep : iIndepFun (fun i ω ↦ W ω i) P)
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P) (c : Fin d → ℝ) :
    HasLaw (fun ω ↦ ∑ i : Fin d, W ω i * c i)
      (gaussianReal 0 (⟨(v : ℝ) * ∑ i : Fin d, c i ^ 2, by positivity⟩ : ℝ≥0)) P :=
  hasLaw_finset_sum_mul_const_gaussianReal hW_indep hW_law c Finset.univ

/-- The inner product of an i.i.d. centered Gaussian vector with an independent random vector has
a symmetric distribution (`Y` and `-Y` are identically distributed). -/
theorem identDistrib_neg_sum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W x : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hW_indep : iIndepFun (fun i ω ↦ W ω i) P)
    (hW_law : ∀ i, HasLaw (fun ω ↦ W ω i) (gaussianReal 0 v) P)
    (hx : AEMeasurable x P) (hindep : IndepFun W x P) :
    IdentDistrib (fun ω ↦ ∑ i : Fin d, W ω i * x ω i)
      (fun ω ↦ -(∑ i : Fin d, W ω i * x ω i)) P P := by
  have : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  have hpos_law : HasLaw W (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) P :=
    hW_indep.hasLaw_pi hW_law
  have hneg_law : HasLaw (fun ω i ↦ (-1 : ℝ) * W ω i)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) P :=
    hW_indep.hasLaw_pi_mul_gaussianReal_of_abs_eq_one hW_law (η := fun _ : Fin d ↦ -1)
      (fun _ ↦ by norm_num)
  have hW_symm : IdentDistrib W (fun ω i ↦ -W ω i) P P := by
    refine hpos_law.identDistrib ?_
    simpa only [neg_one_mul] using hneg_law
  have hneg_meas : Measurable (fun (w : Fin d → ℝ) i ↦ -w i) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).neg
  have hneg_indep : IndepFun (fun ω i ↦ -W ω i) x P :=
    hindep.comp hneg_meas measurable_id
  have hpair : IdentDistrib (fun ω ↦ (W ω, x ω)) (fun ω ↦ (fun i ↦ -W ω i, x ω)) P P :=
    hW_symm.prodMk (IdentDistrib.refl hx) hindep hneg_indep
  have hdot_meas : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∑ i : Fin d, p.1 i * p.2 i) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd)
  have hcomp := hpair.comp hdot_meas
  have hneg_sum : (fun ω ↦ ∑ i : Fin d, (-W ω i) * x ω i) =
      fun ω ↦ -(∑ i : Fin d, W ω i * x ω i) := by
    ext ω
    simp only [neg_mul, Finset.sum_neg_distrib]
  simpa only [Function.comp_def, hneg_sum] using hcomp

/-- For any symmetric `L²` random variable `Y` (`Y ≃ᵈ -Y`), the expected square of `relu (Y)` is
half the expected square of `Y`. -/
theorem integral_relu_sq_of_identDistrib_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hId : IdentDistrib Y (-Y) P P) (hY : MemLp Y 2 P) :
    ∫ ω, NeuralNetwork.relu (Y ω) ^ 2 ∂P = (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂P := by
  have hpt : ∀ y : ℝ, NeuralNetwork.relu y ^ 2 + NeuralNetwork.relu (-y) ^ 2 = y ^ 2 := by
    intro y
    rw [NeuralNetwork.relu_def, NeuralNetwork.relu_def]
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
      ring
    · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
      ring
  have hrelu_mem : MemLp (fun ω ↦ NeuralNetwork.relu (Y ω)) 2 P := by
    refine hY.of_le (NeuralNetwork.measurable_relu.comp_aemeasurable
      hY.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, NeuralNetwork.relu_def]
    rcases le_total 0 (Y ω) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg _
  have hneg_relu_mem : MemLp (fun ω ↦ NeuralNetwork.relu (-Y ω)) 2 P := by
    refine hY.neg.of_le (NeuralNetwork.measurable_relu.comp_aemeasurable
      hY.neg.aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, NeuralNetwork.relu_def]
    rcases le_total 0 (-Y ω) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      exact le_abs_self _
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg _
  have hint1 : Integrable (fun ω ↦ NeuralNetwork.relu (Y ω) ^ 2) P := hrelu_mem.integrable_sq
  have hint2 : Integrable (fun ω ↦ NeuralNetwork.relu (-Y ω) ^ 2) P := hneg_relu_mem.integrable_sq
  have hid_relu : IdentDistrib (fun ω ↦ NeuralNetwork.relu (Y ω) ^ 2)
      (fun ω ↦ NeuralNetwork.relu (-Y ω) ^ 2) P P :=
    hId.comp (NeuralNetwork.measurable_relu.pow_const 2)
  have heq : ∫ ω, NeuralNetwork.relu (Y ω) ^ 2 ∂P =
      ∫ ω, NeuralNetwork.relu (-Y ω) ^ 2 ∂P :=
    hid_relu.integral_eq
  have hsum : ∫ ω, Y ω ^ 2 ∂P =
      (∫ ω, NeuralNetwork.relu (Y ω) ^ 2 ∂P) +
        (∫ ω, NeuralNetwork.relu (-Y ω) ^ 2 ∂P) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (hpt (Y ω)).symm
  linarith

end LinearGaussian

/-! ### Moment and Probability Bounds for Downstream Norm Separation -/

section Bounds

/-- For `a, b ≥ 0`, `(a + b) / √2 ≤ √(a ^ 2 + b ^ 2)`. -/
theorem sum_abs_div_sqrt2_le_norm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / Real.sqrt 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (div_nonneg (add_nonneg ha hb) (Real.sqrt_nonneg 2))]
  refine Real.sqrt_le_sqrt ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [div_pow, hsq2]
  have hdiff : a ^ 2 + b ^ 2 - (a + b) ^ 2 / 2 = (a - b) ^ 2 / 2 := by ring
  linarith [sq_nonneg (a - b)]

/-- Strict inequality `(a + b) / √2 < √(a ^ 2 + b ^ 2)` for `a, b ≥ 0` with `a ≠ b`. -/
theorem sum_abs_div_sqrt2_lt_norm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    (a + b) / Real.sqrt 2 < Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (div_nonneg (add_nonneg ha hb) (Real.sqrt_nonneg 2))]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [div_pow, hsq2]
  have hpos : 0 < (a - b) ^ 2 / 2 := by positivity [sub_ne_zero.mpr hab]
  have hdiff : a ^ 2 + b ^ 2 - (a + b) ^ 2 / 2 = (a - b) ^ 2 / 2 := by ring
  linarith

/-- Paley-Zygmund inequality at threshold `1 / 2` for `Y ≥ 0` with `E[Y] = 1` and `E[Y^2] ≤ 3`. -/
theorem paleyZygmund_sq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : ∀ ω, 0 ≤ Y ω) (hY_mem : MemLp Y 2 P)
    (hY_int : ∫ ω, Y ω ∂P = 1) (hY_sq : ∫ ω, Y ω ^ 2 ∂P ≤ 3) :
    (1 / 12 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) ≤ Y ω} := by
  let Y' : Ω → ℝ := hY_mem.aestronglyMeasurable.mk Y
  have hYY' : Y =ᵐ[P] Y' := hY_mem.aestronglyMeasurable.ae_eq_mk
  have hY'_meas : Measurable Y' := hY_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hY'_mem : MemLp Y' 2 P := hY_mem.ae_eq hYY'
  have hY'_int1 : Integrable Y' P := hY'_mem.integrable one_le_two
  have hY'_int : ∫ ω, Y' ω ∂P = 1 := (integral_congr_ae hYY').symm.trans hY_int
  have hY'_sq : ∫ ω, Y' ω ^ 2 ∂P ≤ 3 := by
    have hsq_ae : (fun ω ↦ Y ω ^ 2) =ᵐ[P] fun ω ↦ Y' ω ^ 2 :=
      hYY'.mono fun ω hω ↦ by simp only [hω]
    rwa [← integral_congr_ae hsq_ae]
  have hY'_nonneg : 0 ≤ᵐ[P] Y' := hYY'.mono fun ω hω ↦ by rw [← hω]; exact hY_nonneg ω
  let A' : Set Ω := {ω | (1 / 2 : ℝ) ≤ Y' ω}
  have hA'_meas : MeasurableSet A' := measurableSet_le measurable_const hY'_meas
  have hA_eq : P.real {ω | (1 / 2 : ℝ) ≤ Y ω} = P.real A' := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [hYY'] with ω hω
    simp only [A', Set.mem_ofPred_eq, hω]
  rw [hA_eq]
  have hsplit : ∫ ω, Y' ω ∂P = (∫ ω in A', Y' ω ∂P) + ∫ ω in A'ᶜ, Y' ω ∂P :=
    (integral_add_compl hA'_meas hY'_int1).symm
  have hcompl_le : ∫ ω in A'ᶜ, Y' ω ∂P ≤ (1 / 2 : ℝ) := by
    have hle_const : ∫ ω in A'ᶜ, Y' ω ∂P ≤ ∫ _ in A'ᶜ, (1 / 2 : ℝ) ∂P := by
      refine setIntegral_mono_on hY'_int1.integrableOn integrableOn_const hA'_meas.compl ?_
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A'] at hω
      exact hω.le
    have hconst : ∫ _ in A'ᶜ, (1 / 2 : ℝ) ∂P = P.real A'ᶜ * (1 / 2 : ℝ) := by
      simp [smul_eq_mul]
    have hreal_le : P.real A'ᶜ ≤ 1 := by
      have h1 : P.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
      calc
        P.real A'ᶜ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ A'ᶜ) (measure_ne_top P _)
        _ = 1 := h1
    linarith
  have hA'_ge : (1 / 2 : ℝ) ≤ ∫ ω in A', Y' ω ∂P := by linarith
  let indA' : Ω → ℝ := A'.indicator (fun _ ↦ (1 : ℝ))
  have hindA'_meas : Measurable indA' := measurable_const.indicator hA'_meas
  have hindA'_mem : MemLp indA' 2 P := by
    refine MemLp.of_bound hindA'_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [indA', Set.indicator_apply]
    split_ifs <;> norm_num
  have hindA'_nonneg : 0 ≤ᵐ[P] indA' := Filter.Eventually.of_forall fun ω ↦ by
    simp only [indA', Set.indicator_apply]
    split_ifs <;> norm_num
  have hprod_eq : ∫ ω in A', Y' ω ∂P = ∫ ω, indA' ω * Y' ω ∂P := by
    rw [← integral_indicator hA'_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [indA', Set.indicator_apply]
    split_ifs <;> simp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by constructor <;> norm_num : Real.HolderConjugate 2 2)
    hindA'_nonneg hY'_nonneg
    (by simpa using hindA'_mem) (by simpa using hY'_mem)
  have hindA'_sq : ∫ ω, indA' ω ^ (2 : ℝ) ∂P = P.real A' := by
    have hsq_eq : (fun ω ↦ indA' ω ^ (2 : ℝ)) = indA' := by
      ext ω
      simp only [indA', Set.indicator_apply]
      split_ifs <;> norm_num
    rw [hsq_eq, integral_indicator hA'_meas]
    simp [smul_eq_mul]
  have hY'_rpow : ∫ ω, Y' ω ^ (2 : ℝ) ∂P = ∫ ω, Y' ω ^ 2 ∂P := by
    simp only [Real.rpow_two]
  rw [hindA'_sq, hY'_rpow] at hholder
  rw [hprod_eq] at hA'_ge
  have hholder_sq : (∫ ω, indA' ω * Y' ω ∂P) ^ 2 ≤
      P.real A' * ∫ ω, Y' ω ^ 2 ∂P := by
    have hrhs_nonneg : 0 ≤ P.real A' ^ (1 / (2 : ℝ)) * (∫ ω, Y' ω ^ 2 ∂P) ^ (1 / (2 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) _)
    have hsq_le : (∫ ω, indA' ω * Y' ω ∂P) ^ 2 ≤
        (P.real A' ^ (1 / (2 : ℝ)) * (∫ ω, Y' ω ^ 2 ∂P) ^ (1 / (2 : ℝ))) ^ 2 := by
      have hlhs_nonneg : 0 ≤ ∫ ω, indA' ω * Y' ω ∂P := by linarith
      nlinarith
    have hrhs_sq : (P.real A' ^ (1 / (2 : ℝ)) * (∫ ω, Y' ω ^ 2 ∂P) ^ (1 / (2 : ℝ))) ^ 2 =
        P.real A' * ∫ ω, Y' ω ^ 2 ∂P := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul measureReal_nonneg,
        ← Real.rpow_mul (integral_nonneg fun ω ↦ sq_nonneg _)]
      norm_num
    linarith
  have hsq_ge : (1 / 4 : ℝ) ≤ (∫ ω, indA' ω * Y' ω ∂P) ^ 2 := by nlinarith
  have hmul_le : P.real A' * ∫ ω, Y' ω ^ 2 ∂P ≤ P.real A' * 3 :=
    mul_le_mul_of_nonneg_left hY'_sq measureReal_nonneg
  linarith

private lemma inv_sqrt_two_pi_ge : (6 / 17 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h2pi : 2 * Real.pi < (17 / 6 : ℝ) ^ 2 := by
    have := Real.pi_lt_four
    linarith
  have hsqrt : Real.sqrt (2 * Real.pi) < 17 / 6 := Real.sqrt_lt' (by norm_num) |>.mpr h2pi
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  rw [show (6 / 17 : ℝ) = (17 / 6 : ℝ)⁻¹ by norm_num]
  exact (inv_lt_inv₀ (by norm_num) hpos).mpr hsqrt |>.le

private lemma gaussianPDFReal_zero_one_ge_of_sq_le_one {x : ℝ} (hx : x ^ 2 ≤ 1) :
    (60 / 289 : ℝ) ≤ gaussianPDFReal 0 1 x := by
  have hexp_bound : (10 / 17 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hexp1 : Real.exp 1 < (17 / 10 : ℝ) ^ 2 := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp_half_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, show (10 / 17 : ℝ) = (17 / 10 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))).mpr hexp_half_lt |>.le
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_x : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(x ^ 2 / 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1 : (60 / 289 : ℝ) = (6 / 17 : ℝ) * (10 / 17 : ℝ) := by norm_num
  rw [h1]
  exact mul_le_mul inv_sqrt_two_pi_ge (hexp_bound.trans hexp_x) (by norm_num)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma gaussianReal_Icc_ge {a b c : ℝ} (hab : a ≤ b)
    (hc : ∀ x ∈ Set.Icc a b, c ≤ gaussianPDFReal 0 1 x) :
    c * (b - a) ≤ (gaussianReal 0 1).real (Set.Icc a b) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]
  have hfin : volume (Set.Icc a b) < ⊤ := isCompact_Icc.measure_lt_top
  have hle := setIntegral_mono_on (integrableOn_const (hs := hfin.ne))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hc
  have hvol : ∫ _ in Set.Icc a b, c = c * (b - a) := by
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hab)]
    ring
  linarith

/-- Lower tail bound `3 / 16 ≤ P(|G| ≥ 1 / 2)` for a standard Gaussian `G ∼ N(0, 1)`. -/
theorem gaussianReal_abs_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) :
    (3 / 16 : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) ≤ |G ω|} := by
  have hset : MeasurableSet {x : ℝ | (1 / 2 : ℝ) ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [hG.measureReal_eq hset]
  let Ipos : Set ℝ := Set.Icc (1 / 2 : ℝ) 1
  let Ineg : Set ℝ := Set.Icc (-1 : ℝ) (-1 / 2 : ℝ)
  have hdisj : Disjoint Ipos Ineg := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [h1.1, h2.2]
  have hsub : Ipos ∪ Ineg ⊆ {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := by
    rintro x (hx | hx)
    · exact hx.1.trans (le_abs_self x)
    · have : (1 / 2 : ℝ) ≤ -x := by linarith [hx.2]
      exact this.trans (neg_le_abs x)
  have hmono : (gaussianReal 0 1).real (Ipos ∪ Ineg) ≤
      (gaussianReal 0 1).real {x : ℝ | (1 / 2 : ℝ) ≤ |x|} := measureReal_mono hsub
  have hunion : (gaussianReal 0 1).real (Ipos ∪ Ineg) =
      (gaussianReal 0 1).real Ipos + (gaussianReal 0 1).real Ineg :=
    measureReal_union hdisj measurableSet_Icc
  have hpos_int : (30 / 289 : ℝ) ≤ (gaussianReal 0 1).real Ipos := by
    have h := gaussianReal_Icc_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)
      fun x hx ↦ gaussianPDFReal_zero_one_ge_of_sq_le_one (by nlinarith [hx.1, hx.2])
    dsimp only [Ipos]
    linarith
  have hneg_int : (30 / 289 : ℝ) ≤ (gaussianReal 0 1).real Ineg := by
    have h := gaussianReal_Icc_ge (by norm_num : (-1 : ℝ) ≤ -1 / 2)
      fun x hx ↦ gaussianPDFReal_zero_one_ge_of_sq_le_one (by nlinarith [hx.1, hx.2])
    dsimp only [Ineg]
    linarith
  linarith

/-- Lower tail bound `1 / 200 ≤ P(|G| ≥ 2)` for a standard Gaussian `G ∼ N(0, 1)`. -/
theorem gaussianReal_abs_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) :
    (1 / 200 : ℝ) ≤ P.real {ω | 2 ≤ |G ω|} := by
  have hset : MeasurableSet {x : ℝ | (2 : ℝ) ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [hG.measureReal_eq hset]
  let Ipos : Set ℝ := Set.Icc (2 : ℝ) (5 / 2)
  let Ineg : Set ℝ := Set.Icc (-5 / 2 : ℝ) (-2)
  have hdisj : Disjoint Ipos Ineg := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [h1.1, h2.2]
  have hsub : Ipos ∪ Ineg ⊆ {x : ℝ | (2 : ℝ) ≤ |x|} := by
    rintro x (hx | hx)
    · exact hx.1.trans (le_abs_self x)
    · have : (2 : ℝ) ≤ -x := by linarith [hx.2]
      exact this.trans (neg_le_abs x)
  have hmono : (gaussianReal 0 1).real (Ipos ∪ Ineg) ≤
      (gaussianReal 0 1).real {x : ℝ | (2 : ℝ) ≤ |x|} := measureReal_mono hsub
  have hunion : (gaussianReal 0 1).real (Ipos ∪ Ineg) =
      (gaussianReal 0 1).real Ipos + (gaussianReal 0 1).real Ineg :=
    measureReal_union hdisj measurableSet_Icc
  have hexp4 : (1 / 62 : ℝ) ≤ Real.exp (-4 : ℝ) := by
    have hexp1 : Real.exp 1 < 14 / 5 := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp4_lt : Real.exp 4 < 62 := by
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h4]
      have hnonneg : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hpow : Real.exp 1 ^ 4 < (14 / 5 : ℝ) ^ 4 := by gcongr
      linarith
    rw [Real.exp_neg, show (1 / 62 : ℝ) = (62 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 4)).mpr hexp4_lt |>.le
  have hpdf_lower : ∀ x : ℝ, x ^ 2 ≤ 8 → (3 / 527 : ℝ) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp_x : Real.exp (-4 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 : (3 / 527 : ℝ) = (6 / 17 : ℝ) * (1 / 62 : ℝ) := by norm_num
    rw [h1]
    exact mul_le_mul inv_sqrt_two_pi_ge (hexp4.trans hexp_x) (by norm_num)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hpos_int : (3 / 1054 : ℝ) ≤ (gaussianReal 0 1).real Ipos := by
    have h := gaussianReal_Icc_ge (by norm_num : (2 : ℝ) ≤ 5 / 2)
      fun x hx ↦ hpdf_lower x (by nlinarith [hx.1, hx.2])
    dsimp only [Ipos]
    linarith
  have hneg_int : (3 / 1054 : ℝ) ≤ (gaussianReal 0 1).real Ineg := by
    have h := gaussianReal_Icc_ge (by norm_num : (-5 / 2 : ℝ) ≤ -2)
      fun x hx ↦ hpdf_lower x (by nlinarith [hx.1, hx.2])
    dsimp only [Ineg]
    linarith
  linarith

/-- Lower tail bound `1 / 50 ≤ P(|G| ≤ 1 / 20)` for a standard Gaussian `G ∼ N(0, 1)`. -/
theorem gaussianReal_abs_le_inv20 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) P) :
    (1 / 50 : ℝ) ≤ P.real {ω | |G ω| ≤ 1 / 20} := by
  have hset : MeasurableSet {x : ℝ | |x| ≤ (1 / 20 : ℝ)} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hG.measureReal_eq hset]
  let I : Set ℝ := Set.Icc (-1 / 20 : ℝ) (1 / 20)
  have hsub : I ⊆ {x : ℝ | |x| ≤ (1 / 20 : ℝ)} := fun _ hx ↦
    abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hmono : (gaussianReal 0 1).real I ≤ (gaussianReal 0 1).real {x : ℝ | |x| ≤ (1 / 20 : ℝ)} :=
    measureReal_mono hsub
  have hint := gaussianReal_Icc_ge (by norm_num : (-1 / 20 : ℝ) ≤ 1 / 20)
    fun x hx ↦ gaussianPDFReal_zero_one_ge_of_sq_le_one (by nlinarith [hx.1, hx.2])
  dsimp only [I] at hmono
  linarith

/-- Cauchy-Schwarz inequality `E[|Z|] ≤ √(E[Z^2])` on a probability space. -/
theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂P) := by
  have hZ1 : Integrable (fun ω ↦ |Z ω|) P := (hZ.integrable one_le_two).abs
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P := hZ.integrable_sq
  let c : ℝ := ∫ ω, |Z ω| ∂P
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have hsq : 0 ≤ ∫ ω, (|Z ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|Z ω| - c) ^ 2) = fun ω ↦ (Z ω ^ 2 - 2 * c * |Z ω|) + c ^ 2 := by
    ext ω
    rw [sub_sq, sq_abs]
    ring
  have hf_sub : Integrable (fun ω ↦ Z ω ^ 2 - 2 * c * |Z ω|) P :=
    hZ2.sub (hZ1.const_mul (2 * c))
  have hlin : ∫ ω, ((Z ω ^ 2 - 2 * c * |Z ω|) + c ^ 2) ∂P =
      (∫ ω, Z ω ^ 2 ∂P) - 2 * c * c + c ^ 2 := by
    rw [integral_add hf_sub (integrable_const _),
      integral_sub hZ2 (hZ1.const_mul (2 * c)), integral_const_mul, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
    dsimp only [c]
    ring
  rw [hexp, hlin] at hsq
  have hc2 : c ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂P := by linarith
  change c ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂P)
  rw [← Real.sqrt_sq hc_nonneg]
  exact Real.sqrt_le_sqrt hc2

/-- Paley-Zygmund lower bound on the expected Euclidean norm of a vector of i.i.d. centered
Gaussians `N(0, v)`: `(1 / 12) * √(d * v / 2) ≤ E[‖G‖]`. -/
theorem gaussianEntries_col_expected_norm_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {G : Ω → Fin d → ℝ} {v : ℝ≥0}
    (hv : 0 < (v : ℝ)) (hG_indep : iIndepFun (fun k ω ↦ G ω k) P)
    (hG_law : ∀ k, HasLaw (fun ω ↦ G ω k) (gaussianReal 0 v) P) :
    (1 / 12 : ℝ) * Real.sqrt ((d : ℝ) * (v : ℝ) / 2) ≤ ∫ ω, ‖WithLp.toLp 2 (G ω)‖ ∂P := by
  let denom : ℝ := (d : ℝ) * (v : ℝ)
  have hdenom_pos : 0 < denom := mul_pos (Nat.cast_pos.mpr hd) hv
  let Y : Ω → ℝ := fun ω ↦ (∑ k : Fin d, G ω k ^ 2) / denom
  have hG4 : ∀ k : Fin d, MemLp (fun ω ↦ G ω k) 4 P :=
    fun k ↦ memLp_of_hasLaw_gaussianReal (hG_law k) 4 (by simp)
  have hG2_mem : ∀ k : Fin d, MemLp (fun ω ↦ G ω k ^ 2) 2 P := by
    intro k
    have hmeas : AEStronglyMeasurable (fun ω ↦ G ω k ^ 2) P :=
      ((hG_law k).aemeasurable.pow_const 2).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have h4 : Integrable (fun ω ↦ ‖G ω k‖ ^ (4 : ℝ)) P :=
      (hG4 k).integrable_norm_rpow (by norm_num) (by simp)
    refine h4.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.rpow_ofNat, Real.norm_eq_abs, ← sq_abs (G ω k)]
    ring
  have hY_mem : MemLp Y 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ k : Fin d, G ω k ^ 2) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦ hG2_mem k
    have hmul : MemLp (fun ω ↦ denom⁻¹ * ∑ k : Fin d, G ω k ^ 2) 2 P := hsum.const_mul denom⁻¹
    have heq : (fun ω ↦ denom⁻¹ * ∑ k : Fin d, G ω k ^ 2) = Y := by
      ext ω; simp only [Y, div_eq_inv_mul]
    rwa [heq] at hmul
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdenom_pos.le
  have hG_sq : ∀ k : Fin d, ∫ ω, G ω k ^ 2 ∂P = (v : ℝ) := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hcomp
    exact hcomp
  have hG_pow4 : ∀ k : Fin d, ∫ ω, G ω k ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 4) (by fun_prop)
    have htau : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    exact hcomp.trans htau
  have hY_int : ∫ ω, Y ω ∂P = 1 := by
    simp only [Y, integral_div]
    rw [integral_finsetSum _ fun k _ ↦ (hG2_mem k).integrable one_le_two]
    simp only [hG_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, denom]
    exact div_self hdenom_pos.ne'
  have hY_sq : ∫ ω, Y ω ^ 2 ∂P ≤ 3 := by
    have hexp : (fun ω ↦ Y ω ^ 2) =
        fun ω ↦ (∑ k : Fin d, ∑ j : Fin d, G ω k ^ 2 * G ω j ^ 2) / denom ^ 2 := by
      ext ω
      dsimp only [Y]
      rw [div_pow, sq, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    have hterm_int : ∀ k j : Fin d, Integrable (fun ω ↦ G ω k ^ 2 * G ω j ^ 2) P :=
      fun k j ↦ (hG2_mem k).integrable_mul (hG2_mem j)
    rw [hexp, integral_div, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      hterm_int k j]
    have hinner_int : ∀ k : Fin d, ∫ ω, (∑ j : Fin d, G ω k ^ 2 * G ω j ^ 2) ∂P =
        ∑ j : Fin d, ∫ ω, G ω k ^ 2 * G ω j ^ 2 ∂P :=
      fun k ↦ integral_finsetSum _ fun j _ ↦ hterm_int k j
    simp_rw [hinner_int]
    have hterm_val : ∀ k j : Fin d,
        ∫ ω, G ω k ^ 2 * G ω j ^ 2 ∂P = if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2 := by
      intro k j
      split_ifs with hkj
      · subst hkj
        have h4 : (fun ω ↦ G ω k ^ 2 * G ω k ^ 2) = fun ω ↦ G ω k ^ 4 := by
          ext ω; ring
        rw [h4, hG_pow4 k]
      · have hind_sq : IndepFun (fun ω ↦ G ω k ^ 2) (fun ω ↦ G ω j ^ 2) P :=
          (hG_indep.indepFun hkj).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hind_sq.integral_fun_mul_eq_mul_integral
          (hG2_mem k).aestronglyMeasurable (hG2_mem j).aestronglyMeasurable,
          hG_sq k, hG_sq j, sq]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_val k j]
    have hsum_eq : (∑ k : Fin d, ∑ j : Fin d, if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
        ((d : ℝ) ^ 2 + 2 * (d : ℝ)) * (v : ℝ) ^ 2 := by
      have hsplit : ∀ k : Fin d,
          (∑ j : Fin d, if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
            ((d : ℝ) + 2) * (v : ℝ) ^ 2 := by
        intro k
        have hrew : (fun j : Fin d ↦ if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
            fun j : Fin d ↦ (v : ℝ) ^ 2 + if k = j then 2 * (v : ℝ) ^ 2 else 0 := by
          ext j; split_ifs <;> ring
        rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_eq]
    have hden2 : denom ^ 2 = (d : ℝ) ^ 2 * (v : ℝ) ^ 2 := by simp [denom, mul_pow]
    rw [hden2, div_le_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr hd) 2) (pow_pos hv 2))]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [sq_nonneg (v : ℝ)]
  have hpz := paleyZygmund_sq_half hY_nonneg hY_mem hY_int hY_sq
  let A : Set Ω := {ω | (1 / 2 : ℝ) ≤ Y ω}
  have hnorm_mem : MemLp (fun ω ↦ ‖WithLp.toLp 2 (G ω)‖) 2 P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (G ω)‖) P := by
      have hm : AEMeasurable G P := aemeasurable_pi_iff.mpr fun k ↦ (hG_law k).aemeasurable
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable.comp_aemeasurable
        hm).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun ω ↦ ‖WithLp.toLp 2 (G ω)‖ ^ 2) = fun ω ↦ ∑ k : Fin d, G ω k ^ 2 := by
      ext ω
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hsq]
    exact integrable_finsetSum _ fun k _ ↦ (hG2_mem k).integrable one_le_two
  have hnorm_int : Integrable (fun ω ↦ ‖WithLp.toLp 2 (G ω)‖) P := hnorm_mem.integrable one_le_two
  let ε : ℝ := Real.sqrt (denom / 2)
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  have hsub : A ⊆ {ω | ε ≤ ‖WithLp.toLp 2 (G ω)‖} := by
    intro ω hω
    have hle : denom / 2 ≤ ‖WithLp.toLp 2 (G ω)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hY_le : denom * (1 / 2 : ℝ) ≤ denom * Y ω :=
        mul_le_mul_of_nonneg_left hω hdenom_pos.le
      have hsum : denom * Y ω = ∑ k : Fin d, G ω k ^ 2 := by
        simp only [Y]
        exact mul_div_cancel₀ _ hdenom_pos.ne'
      linarith
    calc
      ε = Real.sqrt (denom / 2) := rfl
      _ ≤ Real.sqrt (‖WithLp.toLp 2 (G ω)‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = ‖WithLp.toLp 2 (G ω)‖ := Real.sqrt_sq (norm_nonneg _)
  have hmeas_le : P.real A ≤ P.real {ω | ε ≤ ‖WithLp.toLp 2 (G ω)‖} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_int ε
  have hmul : (1 / 12 : ℝ) * ε ≤ ε * P.real {ω | ε ≤ ‖WithLp.toLp 2 (G ω)‖} := by
    calc
      (1 / 12 : ℝ) * ε ≤ P.real A * ε := mul_le_mul_of_nonneg_right hpz hε_nonneg
      _ = ε * P.real A := mul_comm _ _
      _ ≤ ε * P.real {ω | ε ≤ ‖WithLp.toLp 2 (G ω)‖} := mul_le_mul_of_nonneg_left hmeas_le hε_nonneg
  exact hmul.trans hmarkov

private lemma hasLaw_twoCol_linComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {C : Ω → Fin d → Fin 2 → ℝ} {v : ℝ≥0}
    (hC : IsGaussianEntries P C v) {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1) :
    HasLaw (fun ω k ↦ u * C ω k 0 + w * C ω k 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) P := by
  have hC' := (isGaussianEntries_iff P C v).mp hC
  let μ₀ : Measure ℝ := gaussianReal 0 v
  let ν₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₀
  let rowComb : (Fin 2 → ℝ) → ℝ := fun r ↦ u * r 0 + w * r 1
  have hrow_meas : Measurable rowComb :=
    (measurable_const.mul (measurable_pi_apply 0)).add
      (measurable_const.mul (measurable_pi_apply 1))
  have hrow_mp : MeasurePreserving rowComb ν₂ μ₀ := by
    refine ⟨hrow_meas, ?_⟩
    have hind2 : iIndepFun (fun i (r : Fin 2 → ℝ) ↦ r i) ν₂ :=
      iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀) fun _ ↦ aemeasurable_id
    have hlaw2 : ∀ i : Fin 2, HasLaw (fun r : Fin 2 → ℝ ↦ r i) μ₀ ν₂ :=
      fun i ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).hasLaw
    have hsum := hasLaw_sum_mul_const_gaussianReal hind2 hlaw2 ![u, w]
    have hvar : (⟨(v : ℝ) * ∑ i : Fin 2, (![u, w] i) ^ 2, by positivity⟩ : ℝ≥0) = v := by
      ext
      change (v : ℝ) * ∑ i : Fin 2, (![u, w] i) ^ 2 = (v : ℝ)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [huw, mul_one]
    have hfn : (fun r : Fin 2 → ℝ ↦ ∑ i : Fin 2, r i * ![u, w] i) = rowComb := by
      ext r
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rowComb]
      ring
    rw [hvar, hfn] at hsum
    exact hsum.map_eq
  let e : (Σ _ : Fin d, Fin 2) ≃ Fin d × Fin 2 := Equiv.sigmaEquivProd (Fin d) (Fin 2)
  let mCongr : (∀ _ : Σ _ : Fin d, Fin 2, ℝ) ≃ᵐ (∀ _ : Fin d × Fin 2, ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin 2 ↦ ℝ) e
  have hmp_congr : MeasurePreserving mCongr.symm
      (Measure.pi fun _ : Fin d × Fin 2 ↦ μ₀)
      (Measure.pi fun _ : Σ _ : Fin d, Fin 2 ↦ μ₀) :=
    (measurePreserving_piCongrLeft (fun _ : Fin d × Fin 2 ↦ μ₀) e).symm mCongr
  have hmp_curry : MeasurePreserving
      (MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin 2) ↦ ℝ))
      (Measure.pi fun _ : Σ _ : Fin d, Fin 2 ↦ μ₀)
      (Measure.pi fun _ : Fin d ↦ ν₂) :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin d) (_ : Fin 2) ↦ μ₀)
  have hmp_row : MeasurePreserving (fun (g : Fin d → Fin 2 → ℝ) k ↦ rowComb (g k))
      (Measure.pi fun _ : Fin d ↦ ν₂) (Measure.pi fun _ : Fin d ↦ μ₀) :=
    measurePreserving_pi (fun _ : Fin d ↦ ν₂) (fun _ : Fin d ↦ μ₀) fun _ ↦ hrow_mp
  have hflat : HasLaw (fun ω (p : Fin d × Fin 2) ↦ C ω p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin 2 ↦ μ₀) P :=
    hC'.1.hasLaw_pi fun p ↦ hC'.2 p.1 p.2
  have hcomp := ((hmp_row.comp hmp_curry).comp hmp_congr).hasLaw.comp hflat
  have heq : (fun ω k ↦ u * C ω k 0 + w * C ω k 1) =
      ((fun g k ↦ rowComb (g k)) ∘
        ⇑(MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin 2) ↦ ℝ)) ∘ ⇑mCongr.symm) ∘
        (fun ω (p : Fin d × Fin 2) ↦ C ω p.1 p.2) := by
    ext ω k
    rfl
  rwa [heq]

/-- Rotational invariance of expected Euclidean norm for linear combinations of two independent
`N(0, v I_d)` Gaussian column vectors. -/
theorem gaussianEntries_twoCol_expected_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {C : Ω → Fin d → Fin 2 → ℝ} {v : ℝ≥0}
    (hC : IsGaussianEntries P C v) (a b : ℝ) :
    ∫ ω, ‖WithLp.toLp 2 (fun k ↦ a * C ω k 0 + b * C ω k 1)‖ ∂P =
      Real.sqrt (a ^ 2 + b ^ 2) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
      exact (Real.sqrt_pos.mpr hpos).ne' hr
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp only [ha, hb, zero_mul, add_zero, zero_pow two_ne_zero, Real.sqrt_zero]
    have hzero : (fun _ : Ω ↦ ‖WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ))‖) = fun _ ↦ 0 := by
      ext _
      change ‖(0 : EuclideanSpace ℝ (Fin d))‖ = 0
      exact norm_zero
    rw [hzero, integral_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have huw : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      linarith
    have hlaw_rot := hasLaw_twoCol_linComb hC huw
    have hlaw_base := hasLaw_twoCol_linComb hC (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1)
    have hid : IdentDistrib (fun ω k ↦ (a / r) * C ω k 0 + (b / r) * C ω k 1)
        (fun ω k ↦ C ω k 0) P P := by
      have hbase : (fun ω k ↦ (1 : ℝ) * C ω k 0 + 0 * C ω k 1) = fun ω k ↦ C ω k 0 := by
        ext ω k; ring
      rw [hbase] at hlaw_base
      exact hlaw_rot.identDistrib hlaw_base
    have hcont : Continuous (fun y : Fin d → ℝ ↦ ‖WithLp.toLp 2 y‖) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm
    have hint_eq : ∫ ω, ‖WithLp.toLp 2 (fun k ↦ (a / r) * C ω k 0 + (b / r) * C ω k 1)‖ ∂P =
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P :=
      (hid.comp hcont.measurable).integral_eq
    have hscale : (fun ω ↦ ‖WithLp.toLp 2 (fun k ↦ a * C ω k 0 + b * C ω k 1)‖) =
        fun ω ↦ r * ‖WithLp.toLp 2 (fun k ↦ (a / r) * C ω k 0 + (b / r) * C ω k 1)‖ := by
      ext ω
      have hvec : WithLp.toLp 2 (fun k ↦ a * C ω k 0 + b * C ω k 1) =
          r • WithLp.toLp 2 (fun k ↦ (a / r) * C ω k 0 + (b / r) * C ω k 1) := by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hr_pos.ne']
      rw [hvec, norm_smul, Real.norm_of_nonneg hr_pos.le]
    rw [hscale, integral_const_mul, hint_eq]

private lemma memLp_mul_two_of_memLp_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X G : Ω → ℝ} {v : ℝ≥0} (hX : MemLp X 2 P) (hG : HasLaw G (gaussianReal 0 v) P)
    (hind : IndepFun X G P) : MemLp (fun ω ↦ X ω * G ω) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω * G ω) P :=
    hX.aestronglyMeasurable.mul hG.aemeasurable.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hind_sq : IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ G ω ^ 2) P :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hG2 : Integrable (fun ω ↦ G ω ^ 2) P :=
    (memLp_of_hasLaw_gaussianReal hG 2 (by simp)).integrable_sq
  exact (hind_sq.integrable_mul hX2 hG2).congr (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Pi.mul_apply]; ring)

/-- Expected Euclidean norm of a random linear combination `A * C_{·,0} + B * C_{·,1}` when
`(A, B)` is independent of the `N(0, v I_d)` Gaussian column pair `C`. -/
theorem expected_norm_linear_comb_gaussianEntries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {C : Ω → Fin d → Fin 2 → ℝ} {v : ℝ≥0}
    (hC : IsGaussianEntries P C v) {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (hindep : IndepFun (fun ω ↦ (A ω, B ω)) C P) :
    ∫ ω, ‖WithLp.toLp 2 (fun k ↦ A ω * C ω k 0 + B ω * C ω k 1)‖ ∂P =
      (∫ ω, Real.sqrt (A ω ^ 2 + B ω ^ 2) ∂P) *
        ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
  have hC' := (isGaussianEntries_iff P C v).mp hC
  have hAB_meas : AEMeasurable (fun ω ↦ (A ω, B ω)) P := hA.aemeasurable.prodMk hB.aemeasurable
  have hC_meas : AEMeasurable C P := aemeasurable_of_isGaussianEntries hC
  let F : (ℝ × ℝ) × (Fin d → Fin 2 → ℝ) → ℝ :=
    fun p ↦ ‖WithLp.toLp 2 (fun k ↦ p.1.1 * p.2 k 0 + p.1.2 * p.2 k 1)‖
  have hF_cont : Continuous F := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.comp ?_
    refine continuous_pi fun k ↦ ?_
    exact ((continuous_fst.comp continuous_fst).mul
      ((continuous_apply (A := fun _ : Fin 2 ↦ ℝ) 0).comp
        ((continuous_apply (A := fun _ : Fin d ↦ Fin 2 → ℝ) k).comp continuous_snd))).add
      ((continuous_snd.comp continuous_fst).mul
        ((continuous_apply (A := fun _ : Fin 2 ↦ ℝ) 1).comp
          ((continuous_apply (A := fun _ : Fin d ↦ Fin 2 → ℝ) k).comp continuous_snd)))
  have hF_mem : MemLp (fun ω ↦ F ((A ω, B ω), C ω)) 2 P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ F ((A ω, B ω), C ω)) P :=
      (hF_cont.measurable.comp_aemeasurable (hAB_meas.prodMk hC_meas)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun ω ↦ F ((A ω, B ω), C ω) ^ 2) =
        fun ω ↦ ∑ k : Fin d, (A ω * C ω k 0 + B ω * C ω k 1) ^ 2 := by
      ext ω
      exact EuclideanSpace.real_norm_sq_eq _
    rw [hsq]
    refine integrable_finsetSum _ fun k _ ↦ (MemLp.integrable_sq ?_)
    have hindA : IndepFun A (fun ω ↦ C ω k 0) P :=
      hindep.comp measurable_fst ((measurable_pi_apply 0).comp (measurable_pi_apply k))
    have hindB : IndepFun B (fun ω ↦ C ω k 1) P :=
      hindep.comp measurable_snd ((measurable_pi_apply 1).comp (measurable_pi_apply k))
    exact (memLp_mul_two_of_memLp_gaussian hA (hC'.2 k 0) hindA).add
      (memLp_mul_two_of_memLp_gaussian hB (hC'.2 k 1) hindB)
  have hF_int : Integrable (fun ω ↦ F ((A ω, B ω), C ω)) P := hF_mem.integrable one_le_two
  have hmap_prod : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      (P.map (fun ω ↦ (A ω, B ω))).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map hAB_meas hC_meas).mp hindep
  have hF_int_prod : Integrable F ((P.map (fun ω ↦ (A ω, B ω))).prod (P.map C)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hF_cont.measurable.aestronglyMeasurable
      (hAB_meas.prodMk hC_meas)).mpr hF_int
  have hleft : ∫ ω, F ((A ω, B ω), C ω) ∂P =
      ∫ z, F z ∂((P.map (fun ω ↦ (A ω, B ω))).prod (P.map C)) := by
    rw [← hmap_prod, integral_map (hAB_meas.prodMk hC_meas)
      hF_cont.measurable.aestronglyMeasurable]
  rw [hleft, integral_prod F hF_int_prod]
  have hinner : ∀ ab : ℝ × ℝ,
      (∫ c, F (ab, c) ∂P.map C) =
        Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
    intro ab
    have hcont_c : Continuous (fun c : Fin d → Fin 2 → ℝ ↦ F (ab, c)) :=
      hF_cont.comp (continuous_const.prodMk continuous_id)
    rw [integral_map hC_meas hcont_c.measurable.aestronglyMeasurable]
    exact gaussianEntries_twoCol_expected_norm hC ab.1 ab.2
  simp_rw [hinner, integral_mul_const]
  have hsqrt_cont : Continuous (fun ab : ℝ × ℝ ↦ Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2)) :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
  have hsqrt_eq :
      (∫ ab : ℝ × ℝ, Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2) ∂P.map (fun ω ↦ (A ω, B ω))) =
        ∫ ω, Real.sqrt (A ω ^ 2 + B ω ^ 2) ∂P := by
    rw [integral_map hAB_meas hsqrt_cont.measurable.aestronglyMeasurable]
  rw [hsqrt_eq]

/-- Expected Euclidean norm of `A * C_{·,0}` when `A` is independent of `C`. -/
theorem expected_norm_single_col_gaussianEntries {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {C : Ω → Fin d → Fin 2 → ℝ} {v : ℝ≥0}
    (hC : IsGaussianEntries P C v) {A : Ω → ℝ} (hA : MemLp A 2 P)
    (hindep : IndepFun A C P) :
    ∫ ω, ‖WithLp.toLp 2 (fun k ↦ A ω * C ω k 0)‖ ∂P =
      (∫ ω, |A ω| ∂P) * ∫ ω, ‖WithLp.toLp 2 (fun k ↦ C ω k 0)‖ ∂P := by
  have hAB : IndepFun (fun ω ↦ (A ω, (0 : ℝ))) C P :=
    hindep.comp (measurable_id.prodMk measurable_const) measurable_id
  have h := expected_norm_linear_comb_gaussianEntries hC hA (memLp_const (0 : ℝ)) hAB
  simpa only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq_eq_abs] using h

end Bounds

/-! ### Pre-Activation and Post-Activation Expected Squared Norms (`lma:pre_activation`,
`lma:post_activation`) -/

section Activations

private lemma row_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hW : IsGaussianEntries P W v) (j : Fin d_out) :
    iIndepFun (fun i ω ↦ W ω j i) P :=
  (((isGaussianEntries_iff P W v).mp hW).1).precomp (g := fun i ↦ (j, i))
    (fun _ _ h ↦ (Prod.mk.inj h).2)

private lemma row_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hW : IsGaussianEntries P W v) (j : Fin d_out) (i : Fin d_in) :
    HasLaw (fun ω ↦ W ω j i) (gaussianReal 0 v) P :=
  ((isGaussianEntries_iff P W v).mp hW).2 j i

private lemma row_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {x : Ω → Fin d_in → ℝ} {W : Ω → Fin d_out → Fin d_in → ℝ}
    (hindep : IndepFun W x P) (j : Fin d_out) :
    IndepFun (fun ω i ↦ W ω j i) x P :=
  hindep.comp (measurable_pi_apply j) measurable_id

/-- Pre-activation expected squared norm formula (`lma:pre_activation`) under component-wise `L²`
integrability of `x`, without requiring identical distributions on `x`. -/
theorem preActivation_expected_norm_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {x : Ω → Fin d_in → ℝ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hW : IsGaussianEntries P W v)
    (hindep : IndepFun W x P) :
    ∫ ω, ‖WithLp.toLp 2 (fun j ↦ ∑ i : Fin d_in, W ω j i * x ω i)‖ ^ 2 ∂P =
      (d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P := by
  have hint_y : ∀ j : Fin d_out,
      Integrable (fun ω ↦ (∑ i : Fin d_in, W ω j i * x ω i) ^ 2) P := fun j ↦
    (memLp_sum_mul_two (row_hasLaw hW j) hx (row_indepFun hindep j)).integrable_sq
  have hint_x : ∀ i : Fin d_in, Integrable (fun ω ↦ x ω i ^ 2) P :=
    fun i ↦ (hx i).integrable_sq
  have hnorm_y : (fun ω ↦ ‖WithLp.toLp 2 (fun j ↦ ∑ i : Fin d_in, W ω j i * x ω i)‖ ^ 2) =
      fun ω ↦ ∑ j : Fin d_out, (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  have hnorm_x : (fun ω ↦ ‖WithLp.toLp 2 (x ω)‖ ^ 2) = fun ω ↦ ∑ i : Fin d_in, x ω i ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_y, hnorm_x, integral_finsetSum _ fun j _ ↦ hint_y j,
    integral_finsetSum _ fun i _ ↦ hint_x i]
  have hrow : ∀ j : Fin d_out,
      ∫ ω, (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 ∂P =
        (v : ℝ) * ∑ i : Fin d_in, ∫ ω, x ω i ^ 2 ∂P := fun j ↦
    integral_sum_mul_sq_eq (row_iIndepFun hW j) (row_hasLaw hW j) hx (row_indepFun hindep j)
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Pre-activation expected squared norm (`lma:pre_activation`): if `x` has i.i.d. `L²` components
and `W` is an independent matrix with i.i.d. `N(0, v)` entries, then
`E[‖W x‖²] = d_out * v * E[‖x‖²]`. -/
theorem preActivation_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {x : Ω → Fin d_in → ℝ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hx : IsIIDComponents P x) (hW : IsGaussianEntries P W v) (hindep : IndepFun W x P) :
    ∫ ω, ‖WithLp.toLp 2 (fun j ↦ ∑ i : Fin d_in, W ω j i * x ω i)‖ ^ 2 ∂P =
      (d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P :=
  preActivation_expected_norm_sq_of_memLp (((isIIDComponents_iff P x).mp hx).2.2) hW hindep

/-- Post-activation expected squared norm formula (`lma:post_activation`) under component-wise `L²`
integrability of `x`, without requiring identical distributions on `x`. -/
theorem postActivation_expected_norm_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {x : Ω → Fin d_in → ℝ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hW : IsGaussianEntries P W v)
    (hindep : IndepFun W x P) :
    ∫ ω, ‖WithLp.toLp 2 (fun j ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i))‖ ^ 2 ∂P =
      (1 / 2 : ℝ) * (d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P := by
  have hx_meas : AEMeasurable x P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hx i).aestronglyMeasurable.aemeasurable
  have hy_mem : ∀ j : Fin d_out, MemLp (fun ω ↦ ∑ i : Fin d_in, W ω j i * x ω i) 2 P :=
    fun j ↦ memLp_sum_mul_two (row_hasLaw hW j) hx (row_indepFun hindep j)
  have hrelu_mem : ∀ j : Fin d_out,
      MemLp (fun ω ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i)) 2 P := by
    intro j
    refine (hy_mem j).of_le (NeuralNetwork.measurable_relu.comp_aemeasurable
      (hy_mem j).aemeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, NeuralNetwork.relu_def]
    rcases le_total 0 (∑ i : Fin d_in, W ω j i * x ω i) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
    · rw [max_eq_right h, abs_zero]
      exact abs_nonneg _
  have hnorm_relu : (fun ω ↦ ‖WithLp.toLp 2
      (fun j ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i))‖ ^ 2) =
      fun ω ↦ ∑ j : Fin d_out, NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  have hnorm_y : (fun ω ↦ ‖WithLp.toLp 2 (fun j ↦ ∑ i : Fin d_in, W ω j i * x ω i)‖ ^ 2) =
      fun ω ↦ ∑ j : Fin d_out, (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  have hint_relu : ∀ j : Fin d_out,
      Integrable (fun ω ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i) ^ 2) P :=
    fun j ↦ (hrelu_mem j).integrable_sq
  have hint_y : ∀ j : Fin d_out,
      Integrable (fun ω ↦ (∑ i : Fin d_in, W ω j i * x ω i) ^ 2) P :=
    fun j ↦ (hy_mem j).integrable_sq
  have hhalf : ∀ j : Fin d_out,
      ∫ ω, NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 ∂P =
        (1 / 2 : ℝ) * ∫ ω, (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 ∂P := by
    intro j
    have hid := identDistrib_neg_sum_mul (row_iIndepFun hW j) (row_hasLaw hW j) hx_meas
      (row_indepFun hindep j)
    exact integral_relu_sq_of_identDistrib_neg hid (hy_mem j)
  calc
    ∫ ω, ‖WithLp.toLp 2
        (fun j ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i))‖ ^ 2 ∂P
        = ∑ j : Fin d_out,
            ∫ ω, NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 ∂P := by
          rw [hnorm_relu, integral_finsetSum _ fun j _ ↦ hint_relu j]
    _ = ∑ j : Fin d_out, (1 / 2 : ℝ) * ∫ ω, (∑ i : Fin d_in, W ω j i * x ω i) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ hhalf j
    _ = (1 / 2 : ℝ) * ∫ ω, ‖WithLp.toLp 2 (fun j ↦ ∑ i : Fin d_in, W ω j i * x ω i)‖ ^ 2 ∂P := by
          rw [← Finset.mul_sum, hnorm_y, integral_finsetSum _ fun j _ ↦ hint_y j]
    _ = (1 / 2 : ℝ) * ((d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P) := by
          rw [preActivation_expected_norm_sq_of_memLp hx hW hindep]
    _ = (1 / 2 : ℝ) * (d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P := by ring

/-- Post-activation expected squared norm (`lma:post_activation`): if `x` has i.i.d. `L²` components
and `W` is an independent matrix with i.i.d. `N(0, v)` entries, then
`E[‖relu (W x)‖²] = (1 / 2) * d_out * v * E[‖x‖²]`. -/
theorem postActivation_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d_in d_out : ℕ} {x : Ω → Fin d_in → ℝ} {W : Ω → Fin d_out → Fin d_in → ℝ} {v : ℝ≥0}
    (hx : IsIIDComponents P x) (hW : IsGaussianEntries P W v) (hindep : IndepFun W x P) :
    ∫ ω, ‖WithLp.toLp 2 (fun j ↦ NeuralNetwork.relu (∑ i : Fin d_in, W ω j i * x ω i))‖ ^ 2 ∂P =
      (1 / 2 : ℝ) * (d_out : ℝ) * (v : ℝ) * ∫ ω, ‖WithLp.toLp 2 (x ω)‖ ^ 2 ∂P :=
  postActivation_expected_norm_sq_of_memLp (((isIIDComponents_iff P x).mp hx).2.2) hW hindep

end Activations

end Papers.arxiv_2511_03983
