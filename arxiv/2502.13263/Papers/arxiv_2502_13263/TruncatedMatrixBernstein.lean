module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13263.Models

import Papers.arxiv_2502_13263.Expectation
import Papers.arxiv_2502_13263.ExpectedMatrix
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.MatrixBernstein.Classic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Truncated Matrix Bernstein Engine for Spectral Matrices

This module provides the Gaussian norm concentration bound, polynomial fourth-moment bound,
and unified truncated Matrix Bernstein concentration-and-bias theorem used to prove
Lemma `l: deviation_bound` (Section 3, lines 483–739 of `arXiv:2502.13263v1`).

## Main declarations

- `Papers.arxiv_2502_13263.measureReal_norm_sq_gt_two_mul_stdGaussian_le`:
  Gaussian norm concentration `P(‖a‖ ^ 2 > 2 n) ≤ exp (-c₁ n)`.
- `Papers.arxiv_2502_13263.integral_snd_sq_mul_norm_pow_four_poissonSingleLaw_le`:
  polynomial fourth-moment bound `E[y ^ 2 ‖a‖ ^ 4] ≤ 120 (‖x‖ ^ 2 + 1) ^ 2 n ^ 4`.
- `Papers.arxiv_2502_13263.truncated_spectralMatrix_deviation_bound`:
  unified truncated Matrix Bernstein concentration and bias inequality.

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  - Section 3, Lemma `\label{l: deviation_bound}` (lines 483–739):
    `measureReal_norm_sq_gt_two_mul_stdGaussian_le`,
    `integral_snd_sq_mul_norm_pow_four_poissonSingleLaw_le`,
    `truncated_spectralMatrix_deviation_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_13263

open MeasureTheory ProbabilityTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace

/-! ### Gaussian norm tail and higher-moment bounds -/

section GaussianNormBounds

private lemma l2_opNorm_one {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
    simp at this
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    ext v j
    change (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v j = v j
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  rw [← Matrix.l2_opNorm_toEuclideanCLM, h1, ContinuousLinearMap.norm_id]

theorem measureReal_norm_sq_gt_two_mul_stdGaussian_le {n : ℕ} (hn : 2 ≤ n) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real {a | 2 * (n : ℝ) < ‖a‖ ^ 2} ≤
      Real.exp (-(((Real.sqrt 2 - 1) ^ 2 / 2) * n)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  set c₁ : ℝ := (Real.sqrt 2 - 1) ^ 2 / 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have ht_nonneg : 0 ≤ c₁ * n := mul_nonneg hc₁_pos.le hn_pos.le
  have hone_psd : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    rw [← Matrix.conjTranspose_one, ← Matrix.mul_one (1 : Matrix (Fin n) (Fin n) ℝ)ᴴ]
    exact Matrix.posSemidef_conjTranspose_mul_self 1
  have hsg := hasSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    (S := (1 : Matrix (Fin n) (Fin n) ℝ)) hone_psd
  have hv : 2 * Real.toNNReal ((1 : Matrix (Fin n) (Fin n) ℝ) * 1).trace = 2 * (n : ℝ≥0) := by
    rw [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
    ext
    push_cast
    rw [Real.coe_toNNReal _ hn_pos.le]
  have hc : 2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖₊ = 2 := by
    have hn1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖₊ = 1 := by
      apply NNReal.eq
      change ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1
      exact l2_opNorm_one (by omega)
    rw [hn1, mul_one]
  rw [hv, hc] at hsg
  have htail := hsg.measureReal_gt_quantile_le (s := c₁ * n) ht_nonneg
  have hq_le : Real.sqrt (2 * ((2 * (n : ℝ≥0) : ℝ≥0) : ℝ) * (c₁ * n)) +
      ((2 : ℝ≥0) : ℝ) * (c₁ * n) ≤ n := by
    push_cast
    have hrad : 2 * (2 * (n : ℝ)) * (c₁ * n) = (Real.sqrt 2 * (Real.sqrt 2 - 1) * n) ^ 2 := by
      dsimp only [c₁]
      calc
        2 * (2 * (n : ℝ)) * (((Real.sqrt 2 - 1) ^ 2 / 2) * n)
            = 2 * ((Real.sqrt 2 - 1) * n) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 * ((Real.sqrt 2 - 1) * n) ^ 2 := by
            rw [Real.sq_sqrt zero_le_two]
        _ = (Real.sqrt 2 * (Real.sqrt 2 - 1) * n) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    have h3s2 : 4 < 3 * Real.sqrt 2 := by
      have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
        calc
          (4 : ℝ) ^ 2 = 16 := by norm_num
          _ < 9 * 2 := by norm_num
          _ = 9 * Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt zero_le_two]
          _ = (3 * Real.sqrt 2) ^ 2 := by ring
      nlinarith [Real.sqrt_nonneg 2]
    have hcoeff : Real.sqrt 2 * (Real.sqrt 2 - 1) + 2 * c₁ ≤ 1 := by
      dsimp only [c₁]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith
    calc
      Real.sqrt 2 * (Real.sqrt 2 - 1) * n + 2 * (c₁ * n)
          = (Real.sqrt 2 * (Real.sqrt 2 - 1) + 2 * c₁) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right hcoeff hn_pos.le
      _ = n := one_mul _
  have hsub : {a : EuclideanSpace ℝ (Fin n) | 2 * (n : ℝ) < ‖a‖ ^ 2} ⊆
      {a | Real.sqrt (2 * ((2 * (n : ℝ≥0) : ℝ≥0) : ℝ) * (c₁ * n)) +
        ((2 : ℝ≥0) : ℝ) * (c₁ * n) <
        ⟪a, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin a⟫ -
          (1 : Matrix (Fin n) (Fin n) ℝ).trace} := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, Matrix.trace_one, Fintype.card_fin] at ha ⊢
    linarith
  exact (measureReal_mono hsub).trans htail

private lemma integral_pow_six_gaussianReal :
    ∫ t : ℝ, t ^ 6 ∂gaussianReal 0 1 = 15 := by
  have h : ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) (x - ∫ y : ℝ, id y ∂gaussianReal 0 1) ^ (2 * 3)
      ∂gaussianReal 0 1 =
      ((covarianceBilinDual (gaussianReal 0 1)) (ContinuousLinearMap.id ℝ ℝ))
        (ContinuousLinearMap.id ℝ ℝ) ^ 3 * ↑(2 * 3 - 1).doubleFactorial :=
    ProbabilityTheory.IsGaussian.integral_pow_two_mul_sub_dual
      (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) 3
  have hmean : (gaussianReal 0 1)[id] = 0 := by simp
  have hcov : covarianceBilinDual (gaussianReal 0 1)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 1 := by
    rw [covarianceBilinDual_self_eq_variance]
    · simp
    · exact IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)
  simp only [hmean, sub_zero, ContinuousLinearMap.id_apply, hcov, one_pow, one_mul] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

private lemma integral_pow_eight_gaussianReal :
    ∫ t : ℝ, t ^ 8 ∂gaussianReal 0 1 = 105 := by
  have h : ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) (x - ∫ y : ℝ, id y ∂gaussianReal 0 1) ^ (2 * 4)
      ∂gaussianReal 0 1 =
      ((covarianceBilinDual (gaussianReal 0 1)) (ContinuousLinearMap.id ℝ ℝ))
        (ContinuousLinearMap.id ℝ ℝ) ^ 4 * ↑(2 * 4 - 1).doubleFactorial :=
    ProbabilityTheory.IsGaussian.integral_pow_two_mul_sub_dual
      (gaussianReal 0 1) (ContinuousLinearMap.id ℝ ℝ) 4
  have hmean : (gaussianReal 0 1)[id] = 0 := by simp
  have hcov : covarianceBilinDual (gaussianReal 0 1)
      (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 1 := by
    rw [covarianceBilinDual_self_eq_variance]
    · simp
    · exact IsGaussian.memLp_id (gaussianReal 0 1) 2 (by norm_num)
  simp only [hmean, sub_zero, ContinuousLinearMap.id_apply, hcov, one_pow, one_mul] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

private lemma hasLaw_coord_stdGaussian {n : ℕ} (j : Fin n) :
    HasLaw (fun a : EuclideanSpace ℝ (Fin n) ↦ a j) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ ej
  have hL_apply : ∀ a : EuclideanSpace ℝ (Fin n), L a = a j := fun a ↦ by
    simp [L, ej, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hL_norm : ‖L‖ = 1 := by
    have hinner : ‖innerSL ℝ ej‖ = ‖ej‖ :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))).norm_map ej
    rw [hinner]
    simp [ej]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL_norm, one_pow] at hmap
  have hfun : (⇑L : EuclideanSpace ℝ (Fin n) → ℝ) = fun a ↦ a j := funext hL_apply
  rw [hfun] at hmap
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ a j) := by
    simpa [hfun] using L.continuous
  exact { aemeasurable := hcont.aemeasurable
          map_eq := by simpa using hmap }

private lemma integral_coord_pow_stdGaussian {n : ℕ} (j : Fin n) (k : ℕ) :
    ∫ a : EuclideanSpace ℝ (Fin n), a j ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ t : ℝ, t ^ k ∂gaussianReal 0 1 :=
  (hasLaw_coord_stdGaussian j).integral_comp (f := fun t : ℝ ↦ t ^ k)
    (Measurable.aestronglyMeasurable (by fun_prop))

private lemma integrable_coord_pow_stdGaussian {n : ℕ} (j : Fin n) (k : ℕ) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ a j ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hmem : MemLp (fun a : EuclideanSpace ℝ (Fin n) ↦ a j) k
        (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      (hasLaw_coord_stdGaussian j).hasGaussianLaw.memLp (ENNReal.natCast_ne_top k)
    exact (hmem.integrable_norm_pow hk0).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun a ↦ by simp [norm_pow])

private lemma integrable_sum_fin_stdGaussian {n : ℕ} (s : Finset (Fin n))
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j ∈ s, Integrable (f j) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun a ↦ ∑ j ∈ s, f j a) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have heq : (fun a ↦ ∑ k ∈ insert j s, f k a) = fun a ↦ f j a + ∑ k ∈ s, f k a := by
      ext a; exact Finset.sum_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_fin_stdGaussian {n : ℕ} (s : Finset (Fin n))
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ j ∈ s, Integrable (f j) (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∫ a, (∑ j ∈ s, f j a) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∑ j ∈ s, ∫ a, f j a ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have heq : (fun a ↦ ∑ k ∈ insert j s, f k a) = fun a ↦ f j a + ∑ k ∈ s, f k a := by
      ext a; exact Finset.sum_insert hj
    rw [heq, integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_sum_fin_stdGaussian s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      Finset.sum_insert hj, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma integrable_norm_sq_stdGaussian {n : ℕ} :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have heq : (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 2) = fun a ↦ ∑ j : Fin n, a j ^ 2 := by
    ext a; exact EuclideanSpace.real_norm_sq_eq a
  rw [heq]
  exact integrable_sum_fin_stdGaussian Finset.univ fun j _ ↦ integrable_coord_pow_stdGaussian j 2

private lemma integrable_norm_pow_six_stdGaussian {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 6)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ((integrable_sum_fin_stdGaussian Finset.univ
      fun j _ ↦ integrable_coord_pow_stdGaussian j 6).const_mul ((n : ℝ) ^ 2)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm6 : ‖a‖ ^ 6 = (∑ j : Fin n, a j ^ 2) ^ (2 + 1) := by
    have h2 : ‖a‖ ^ 2 = ∑ j : Fin n, a j ^ 2 := EuclideanSpace.real_norm_sq_eq a
    calc
      ‖a‖ ^ 6 = (‖a‖ ^ 2) ^ 3 := by ring
      _ = (∑ j : Fin n, a j ^ 2) ^ (2 + 1) := by rw [h2]
  have hjensen := pow_sum_div_card_le_sum_pow (s := Finset.univ)
    (f := fun j : Fin n ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _) 2
  simp only [Finset.card_univ, Fintype.card_fin] at hjensen
  have hpow : ∀ j : Fin n, (a j ^ 2) ^ (2 + 1) = a j ^ 6 := fun j ↦ by ring
  simp_rw [hpow] at hjensen
  rw [div_le_iff₀ (by positivity)] at hjensen
  linarith

private lemma integrable_norm_pow_eight_stdGaussian {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖ ^ 8)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  refine ((integrable_sum_fin_stdGaussian Finset.univ
      fun j _ ↦ integrable_coord_pow_stdGaussian j 8).const_mul ((n : ℝ) ^ 3)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hnorm8 : ‖a‖ ^ 8 = (∑ j : Fin n, a j ^ 2) ^ (3 + 1) := by
    have h2 : ‖a‖ ^ 2 = ∑ j : Fin n, a j ^ 2 := EuclideanSpace.real_norm_sq_eq a
    calc
      ‖a‖ ^ 8 = (‖a‖ ^ 2) ^ 4 := by ring
      _ = (∑ j : Fin n, a j ^ 2) ^ (3 + 1) := by rw [h2]
  have hjensen := pow_sum_div_card_le_sum_pow (s := Finset.univ)
    (f := fun j : Fin n ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _) 3
  simp only [Finset.card_univ, Fintype.card_fin] at hjensen
  have hpow : ∀ j : Fin n, (a j ^ 2) ^ (3 + 1) = a j ^ 8 := fun j ↦ by ring
  simp_rw [hpow] at hjensen
  rw [div_le_iff₀ (by positivity)] at hjensen
  linarith

private lemma integral_norm_pow_six_stdGaussian_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 6 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      15 * (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpt : ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 6 ≤ (n : ℝ) ^ 2 * ∑ j : Fin n, a j ^ 6 := by
    intro a
    have hnorm6 : ‖a‖ ^ 6 = (∑ j : Fin n, a j ^ 2) ^ (2 + 1) := by
      have h2 : ‖a‖ ^ 2 = ∑ j : Fin n, a j ^ 2 := EuclideanSpace.real_norm_sq_eq a
      calc
        ‖a‖ ^ 6 = (‖a‖ ^ 2) ^ 3 := by ring
        _ = (∑ j : Fin n, a j ^ 2) ^ (2 + 1) := by rw [h2]
    have hjensen := pow_sum_div_card_le_sum_pow (s := Finset.univ)
      (f := fun j : Fin n ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _) 2
    simp only [Finset.card_univ, Fintype.card_fin] at hjensen
    have hpow : ∀ j : Fin n, (a j ^ 2) ^ (2 + 1) = a j ^ 6 := fun j ↦ by ring
    simp_rw [hpow] at hjensen
    rw [div_le_iff₀ (by positivity)] at hjensen
    linarith
  have hint_rhs : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ) ^ 2 * ∑ j : Fin n, a j ^ 6) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_sum_fin_stdGaussian Finset.univ
      fun j _ ↦ integrable_coord_pow_stdGaussian j 6).const_mul _
  calc
    ∫ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 6 ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ≤ ∫ a : EuclideanSpace ℝ (Fin n), (n : ℝ) ^ 2 * ∑ j : Fin n, a j ^ 6
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
          integral_mono (integrable_norm_pow_six_stdGaussian hn) hint_rhs hpt
    _ = (n : ℝ) ^ 2 * ∑ j : Fin n, ∫ a : EuclideanSpace ℝ (Fin n), a j ^ 6
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
          rw [integral_const_mul,
            integral_sum_fin_stdGaussian Finset.univ
              fun j _ ↦ integrable_coord_pow_stdGaussian j 6]
    _ = (n : ℝ) ^ 2 * ((n : ℝ) * 15) := by
          simp_rw [integral_coord_pow_stdGaussian, integral_pow_six_gaussianReal]
          simp
    _ = 15 * (n : ℝ) ^ 3 := by ring

private lemma integral_norm_pow_eight_stdGaussian_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 8 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      105 * (n : ℝ) ^ 4 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpt : ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 8 ≤ (n : ℝ) ^ 3 * ∑ j : Fin n, a j ^ 8 := by
    intro a
    have hnorm8 : ‖a‖ ^ 8 = (∑ j : Fin n, a j ^ 2) ^ (3 + 1) := by
      have h2 : ‖a‖ ^ 2 = ∑ j : Fin n, a j ^ 2 := EuclideanSpace.real_norm_sq_eq a
      calc
        ‖a‖ ^ 8 = (‖a‖ ^ 2) ^ 4 := by ring
        _ = (∑ j : Fin n, a j ^ 2) ^ (3 + 1) := by rw [h2]
    have hjensen := pow_sum_div_card_le_sum_pow (s := Finset.univ)
      (f := fun j : Fin n ↦ a j ^ 2) (fun _ _ ↦ sq_nonneg _) 3
    simp only [Finset.card_univ, Fintype.card_fin] at hjensen
    have hpow : ∀ j : Fin n, (a j ^ 2) ^ (3 + 1) = a j ^ 8 := fun j ↦ by ring
    simp_rw [hpow] at hjensen
    rw [div_le_iff₀ (by positivity)] at hjensen
    linarith
  have hint_rhs : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦
      (n : ℝ) ^ 3 * ∑ j : Fin n, a j ^ 8) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (integrable_sum_fin_stdGaussian Finset.univ
      fun j _ ↦ integrable_coord_pow_stdGaussian j 8).const_mul _
  calc
    ∫ a : EuclideanSpace ℝ (Fin n), ‖a‖ ^ 8 ∂stdGaussian (EuclideanSpace ℝ (Fin n))
        ≤ ∫ a : EuclideanSpace ℝ (Fin n), (n : ℝ) ^ 3 * ∑ j : Fin n, a j ^ 8
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
          integral_mono (integrable_norm_pow_eight_stdGaussian hn) hint_rhs hpt
    _ = (n : ℝ) ^ 3 * ∑ j : Fin n, ∫ a : EuclideanSpace ℝ (Fin n), a j ^ 8
            ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
          rw [integral_const_mul,
            integral_sum_fin_stdGaussian Finset.univ
              fun j _ ↦ integrable_coord_pow_stdGaussian j 8]
    _ = (n : ℝ) ^ 3 * ((n : ℝ) * 105) := by
          simp_rw [integral_coord_pow_stdGaussian, integral_pow_eight_gaussianReal]
          simp
    _ = 105 * (n : ℝ) ^ 4 := by ring

theorem integral_snd_sq_mul_norm_pow_four_poissonSingleLaw_le {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂poissonSingleLaw n x ≤
      120 * (‖x‖ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 := by
  have hint := poissonSingleLaw_def n x ▸
    integrable_snd_sq_mul_norm_pow_four_poissonSingleLaw x
  rw [poissonSingleLaw_def, Measure.integral_compProd hint]
  have hinner (a : EuclideanSpace ℝ (Fin n)) :
      ∫ y, y ^ 2 * ‖a‖ ^ 4 ∂poissonSingleKernel n x a =
        (⟪a, x⟫ ^ 4 + ⟪a, x⟫ ^ 2) * ‖a‖ ^ 4 := by
    rw [poissonSingleKernel_apply, integral_mul_const,
      TauCeti.Probability.integral_sq_map_cast_poissonMeasure, coe_poissonRate]
    ring
  simp_rw [hinner]
  have hint_lhs : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦
      (⟪a, x⟫ ^ 4 + ⟪a, x⟫ ^ 2) * ‖a‖ ^ 4) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ((Measure.integrable_compProd_iff
      (Measurable.aestronglyMeasurable (by fun_prop))).mp hint).2.congr
      (Filter.Eventually.of_forall fun a ↦ by
        dsimp only
        rw [← hinner a]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  have h8 := integrable_norm_pow_eight_stdGaussian hn
  have h6 := integrable_norm_pow_six_stdGaussian hn
  have hint_dom : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ 4 * ‖a‖ ^ 8 + ‖x‖ ^ 2 * ‖a‖ ^ 6) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (h8.const_mul (‖x‖ ^ 4)).add (h6.const_mul (‖x‖ ^ 2))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn34 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by omega : 3 ≤ 4)
  calc
    ∫ a : EuclideanSpace ℝ (Fin n), (⟪a, x⟫ ^ 4 + ⟪a, x⟫ ^ 2) * ‖a‖ ^ 4
        ∂stdGaussian (EuclideanSpace ℝ (Fin n))
      ≤ ∫ a : EuclideanSpace ℝ (Fin n), (‖x‖ ^ 4 * ‖a‖ ^ 8 + ‖x‖ ^ 2 * ‖a‖ ^ 6)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
        refine integral_mono hint_lhs hint_dom fun a ↦ ?_
        have hcs : |⟪a, x⟫| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
        have hcs2 : ⟪a, x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖a‖ ^ 2 := by
          nlinarith [sq_abs ⟪a, x⟫, abs_nonneg ⟪a, x⟫, norm_nonneg a, norm_nonneg x]
        have hcs4 : ⟪a, x⟫ ^ 4 ≤ ‖x‖ ^ 4 * ‖a‖ ^ 4 := by
          calc
            ⟪a, x⟫ ^ 4 = (⟪a, x⟫ ^ 2) ^ 2 := by ring
            _ ≤ (‖x‖ ^ 2 * ‖a‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs2 2
            _ = ‖x‖ ^ 4 * ‖a‖ ^ 4 := by ring
        calc
          (⟪a, x⟫ ^ 4 + ⟪a, x⟫ ^ 2) * ‖a‖ ^ 4
              ≤ (‖x‖ ^ 4 * ‖a‖ ^ 4 + ‖x‖ ^ 2 * ‖a‖ ^ 2) * ‖a‖ ^ 4 := by gcongr
          _ = ‖x‖ ^ 4 * ‖a‖ ^ 8 + ‖x‖ ^ 2 * ‖a‖ ^ 6 := by ring
    _ = ‖x‖ ^ 4 * (∫ a, ‖a‖ ^ 8 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
          ‖x‖ ^ 2 * (∫ a, ‖a‖ ^ 6 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) := by
        rw [integral_add (h8.const_mul _) (h6.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ ‖x‖ ^ 4 * (105 * (n : ℝ) ^ 4) + ‖x‖ ^ 2 * (15 * (n : ℝ) ^ 3) := by
        gcongr
        · exact integral_norm_pow_eight_stdGaussian_le hn
        · exact integral_norm_pow_six_stdGaussian_le hn
    _ ≤ ‖x‖ ^ 4 * (105 * (n : ℝ) ^ 4) + ‖x‖ ^ 2 * (15 * (n : ℝ) ^ 4) := by gcongr
    _ ≤ 120 * (‖x‖ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 := by
        have h1 : 105 * ‖x‖ ^ 4 + 15 * ‖x‖ ^ 2 ≤ 120 * (‖x‖ ^ 2 + 1) ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ ^ 2), sq_nonneg ‖x‖]
        calc
          ‖x‖ ^ 4 * (105 * (n : ℝ) ^ 4) + ‖x‖ ^ 2 * (15 * (n : ℝ) ^ 4)
              = (105 * ‖x‖ ^ 4 + 15 * ‖x‖ ^ 2) * (n : ℝ) ^ 4 := by ring
          _ ≤ (120 * (‖x‖ ^ 2 + 1) ^ 2) * (n : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 120 * (‖x‖ ^ 2 + 1) ^ 2 * (n : ℝ) ^ 4 := by ring

end GaussianNormBounds

/-! ### Rank-one matrix operator-norm, symmetry, and Loewner order helpers -/

section RankOneMatrixHelpers

theorem l2_opNorm_vecMulVec_self_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec u.ofLp u.ofLp‖ ≤ ‖u‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
  have happ : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec u.ofLp u.ofLp) v = ⟪u, v⟫ • u := by
    ext j
    change (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v j = (⟪u, v⟫ • u) j
    rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [happ, norm_smul, Real.norm_eq_abs]
  calc
    |⟪u, v⟫| * ‖u‖ ≤ (‖u‖ * ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u v) (norm_nonneg u)
    _ = ‖u‖ ^ 2 * ‖v‖ := by ring

private lemma vecMulVec_self_isSymm {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).IsSymm := by
  ext j k
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma vecMulVec_self_posSemidef {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (vecMulVec_self_isSymm u), fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
  have hsq : ∑ j : Fin n, ∑ k : Fin n, v j * (u j * u k * v k) = (∑ j : Fin n, u j * v j) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsq]
  exact sq_nonneg _

private lemma vecMulVec_self_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec u.ofLp u.ofLp) ^ 2 = ‖u‖ ^ 2 • Matrix.vecMulVec u.ofLp u.ofLp := by
  ext j k
  simp only [sq, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ l : Fin n, u.ofLp j * u.ofLp l * (u.ofLp l * u.ofLp k) =
      u.ofLp l ^ 2 * (u.ofLp j * u.ofLp k) := fun l ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq u]
  ring

private lemma isSymm_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hF : ∀ ω, (F ω).IsSymm) :
    (∫ ω, F ω ∂P).IsSymm := by
  by_cases hint : Integrable F P
  · let entryCLM (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ext j k
    simp only [Matrix.transpose_apply]
    have hjk : (∫ ω, F ω ∂P) j k = ∫ ω, F ω j k ∂P := ((entryCLM j k).integral_comp_comm hint).symm
    have hkj : (∫ ω, F ω ∂P) k j = ∫ ω, F ω k j ∂P := ((entryCLM k j).integral_comp_comm hint).symm
    rw [hjk, hkj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact ((hF ω).apply k j).symm
  · rw [integral_undef hint]
    exact Matrix.isSymm_zero

private lemma posSemidef_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hint : Integrable F P)
    (hF : ∀ ω, (F ω).PosSemidef) :
    (∫ ω, F ω ∂P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_integral fun ω ↦ Matrix.isHermitian_iff_isSymm.mp (hF ω).1), fun v ↦ ?_⟩
  let qCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hcomm : star v ⬝ᵥ (∫ ω, F ω ∂P) *ᵥ v = ∫ ω, star v ⬝ᵥ F ω *ᵥ v ∂P :=
    ((qCLM.integral_comp_comm hint).symm)
  rw [hcomm]
  refine integral_nonneg fun ω ↦ ?_
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF ω)).2 v

private lemma integral_sq_sub_mean_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {B : ℝ}
    (hW_meas : AEStronglyMeasurable W P) (hW_symm : ∀ ω, (W ω).IsSymm)
    (hW_bdd : ∀ ω, ‖W ω‖ ≤ B) :
    ∫ ω, (W ω - ∫ ω', W ω' ∂P) ^ 2 ∂P ≤ ∫ ω, (W ω) ^ 2 ∂P := by
  have huniv_ne : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : P Set.univ = 1 := measure_univ
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀, _⟩ := huniv_ne
  set μ : Matrix (Fin n) (Fin n) ℝ := ∫ ω', W ω' ∂P
  have hB_nn : 0 ≤ B := (norm_nonneg (W ω₀)).trans (hW_bdd ω₀)
  have hW_int : Integrable W P := Integrable.of_bound hW_meas B (Filter.Eventually.of_forall hW_bdd)
  have hW2_int : Integrable (fun ω ↦ (W ω) ^ 2) P :=
    Integrable.of_bound ((hW_meas.mul hW_meas).congr (Filter.Eventually.of_forall fun ω ↦
      (sq (W ω)).symm)) (B ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [sq]
        have hb : ‖W ω‖ ≤ B := hW_bdd ω
        exact (norm_mul_le _ _).trans
          ((mul_le_mul (a := ‖W ω‖) (b := B) (c := ‖W ω‖) (d := B)
            hb hb (norm_nonneg _) hB_nn).trans_eq (sq B).symm))
  have hWμ_int : Integrable (fun ω ↦ W ω * μ) P := hW_int.mul_const μ
  have hμW_int : Integrable (fun ω ↦ μ * W ω) P := hW_int.const_mul μ
  have hμ2_int : Integrable (fun _ : Ω ↦ μ ^ 2) P := integrable_const (μ ^ 2)
  have hexp : ∀ ω, (W ω - μ) ^ 2 = ((W ω) ^ 2 - W ω * μ) - (μ * W ω - μ ^ 2) := by
    intro ω
    ext j k
    simp only [sq, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib, sub_mul, mul_sub]
    ring
  have hsub1 : ∫ ω, ((W ω) ^ 2 - W ω * μ - (μ * W ω - μ ^ 2)) ∂P =
      (∫ ω, ((W ω) ^ 2 - W ω * μ) ∂P) - ∫ ω, (μ * W ω - μ ^ 2) ∂P :=
    integral_sub (hW2_int.sub hWμ_int) (hμW_int.sub hμ2_int)
  have hsub2 : ∫ ω, ((W ω) ^ 2 - W ω * μ) ∂P = (∫ ω, (W ω) ^ 2 ∂P) - ∫ ω, W ω * μ ∂P :=
    integral_sub hW2_int hWμ_int
  have hsub3 : ∫ ω, (μ * W ω - μ ^ 2) ∂P = (∫ ω, μ * W ω ∂P) - ∫ _ : Ω, μ ^ 2 ∂P :=
    integral_sub hμW_int hμ2_int
  let mulR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M * μ
        map_add' := fun A B ↦ add_mul A B μ
        map_smul' := fun c A ↦ smul_mul_assoc c A μ }
  let mulL : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ μ * M
        map_add' := fun A B ↦ mul_add μ A B
        map_smul' := fun c A ↦ mul_smul_comm c μ A }
  have hmulR : ∫ ω, W ω * μ ∂P = μ * μ := mulR.integral_comp_comm hW_int
  have hmulL : ∫ ω, μ * W ω ∂P = μ * μ := mulL.integral_comp_comm hW_int
  have hint_eq : ∫ ω, (W ω - μ) ^ 2 ∂P = (∫ ω, (W ω) ^ 2 ∂P) - μ ^ 2 := by
    simp_rw [hexp]
    rw [hsub1, hsub2, hsub3, hmulR, hmulL, integral_const, probReal_univ, one_smul]
    ext j k
    simp only [Matrix.sub_apply, sq]
    ring
  rw [Matrix.le_iff, hint_eq, sub_sub_cancel]
  have hsym : μ.IsSymm := isSymm_integral hW_symm
  have hsq_eq : μ ^ 2 = μᴴ * μ := by
    rw [sq, Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
  rw [hsq_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self μ

private lemma integrable_vecMulVec_stdGaussian {n : ℕ} :
    Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ Matrix.vecMulVec a.ofLp a.ofLp)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine integrable_norm_sq_stdGaussian.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with a
  exact l2_opNorm_vecMulVec_self_le a

private lemma integral_inner_sq_unit_stdGaussian {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∫ a : EuclideanSpace ℝ (Fin n), ⟪a, u⟫ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ u
  have hL_apply : ∀ a : EuclideanSpace ℝ (Fin n), L a = ⟪a, u⟫ := fun a ↦ by
    simp [L, innerSL_apply_apply, real_inner_comm]
  have hL_norm : ‖L‖ = 1 := by
    have hinner : ‖innerSL ℝ u‖ = ‖u‖ :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))).norm_map u
    rw [hinner, hu]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL_norm, one_pow] at hmap
  have hfun : (⇑L : EuclideanSpace ℝ (Fin n) → ℝ) = fun a ↦ ⟪a, u⟫ := funext hL_apply
  rw [hfun] at hmap
  have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, u⟫) := by
    simpa [hfun] using L.continuous
  have hlaw : HasLaw (fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, u⟫) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    { aemeasurable := hcont.aemeasurable
      map_eq := by simpa using hmap }
  rw [← Function.comp_def (fun t : ℝ ↦ t ^ 2) (fun a ↦ ⟪a, u⟫),
    hlaw.integral_comp (Measurable.aestronglyMeasurable (by fun_prop)),
    TauCeti.Probability.integral_sq_gaussianReal 0 1]
  simp

private lemma integral_vecMulVec_stdGaussian {n : ℕ} :
    ∫ a : EuclideanSpace ℝ (Fin n), Matrix.vecMulVec a.ofLp a.ofLp
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let entryCLM (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ext j k
  have hentry : (∫ a : EuclideanSpace ℝ (Fin n), Matrix.vecMulVec a.ofLp a.ofLp
      ∂stdGaussian (EuclideanSpace ℝ (Fin n))) j k =
      ∫ a : EuclideanSpace ℝ (Fin n), a j * a k
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    ((entryCLM j k).integral_comp_comm integrable_vecMulVec_stdGaussian).symm
  rw [hentry, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk
    simp_rw [← sq, ite_true]
    rw [integral_coord_pow_stdGaussian j 2, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
    let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
    let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    have horth : ⟪ej, ek⟫ = 0 := by
      simp [ej, ek, EuclideanSpace.inner_single_right, hjk]
    have hnorm_sum : ‖ej + ek‖ = Real.sqrt 2 := by
      have hsq : ‖ej + ek‖ ^ 2 = 2 := by
        rw [norm_add_sq_real, horth]
        simp [ej, ek]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (ej + ek)), hsq]
    let u : EuclideanSpace ℝ (Fin n) := (Real.sqrt 2)⁻¹ • (ej + ek)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), hnorm_sum,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hsum_int : ∫ a : EuclideanSpace ℝ (Fin n), (a j + a k) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 2 := by
      have hrew : (fun a : EuclideanSpace ℝ (Fin n) ↦ (a j + a k) ^ 2) =
          fun a ↦ 2 * ⟪a, u⟫ ^ 2 := by
        ext a
        have h1 : ⟪a, u⟫ = (Real.sqrt 2)⁻¹ * (a j + a k) := by
          simp [u, ej, ek, inner_smul_right, inner_add_right, EuclideanSpace.inner_single_right]
          ring
        rw [h1, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [hrew, integral_const_mul, integral_inner_sq_unit_stdGaussian hu, mul_one]
    have hj_sq : ∫ a : EuclideanSpace ℝ (Fin n), a j ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [integral_coord_pow_stdGaussian j 2, TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    have hk_sq : ∫ a : EuclideanSpace ℝ (Fin n), a k ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [integral_coord_pow_stdGaussian k 2, TauCeti.Probability.integral_sq_gaussianReal 0 1]
      simp
    have hjk_int : Integrable (fun a : EuclideanSpace ℝ (Fin n) ↦ a j * a k)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      refine ((integrable_coord_pow_stdGaussian j 2).add
        (integrable_coord_pow_stdGaussian k 2)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with a
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      nlinarith [sq_abs (a j), sq_abs (a k), sq_nonneg (|a j| - |a k|), abs_mul (a j) (a k)]
    have hadd1 : ∫ a : EuclideanSpace ℝ (Fin n), (a j ^ 2 + a k ^ 2 + 2 * (a j * a k))
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (∫ a, (a j ^ 2 + a k ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
          ∫ a, 2 * (a j * a k) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_add
        ((integrable_coord_pow_stdGaussian j 2).add (integrable_coord_pow_stdGaussian k 2))
        (hjk_int.const_mul 2)
    have hadd2 : ∫ a : EuclideanSpace ℝ (Fin n), (a j ^ 2 + a k ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (∫ a, a j ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n))) +
          ∫ a, a k ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
      integral_add (integrable_coord_pow_stdGaussian j 2) (integrable_coord_pow_stdGaussian k 2)
    have hexp_sq : ∀ a : EuclideanSpace ℝ (Fin n),
        (a j + a k) ^ 2 = a j ^ 2 + a k ^ 2 + 2 * (a j * a k) := fun a ↦ by ring
    simp_rw [hexp_sq] at hsum_int
    rw [hadd1, hadd2, integral_const_mul, hj_sq, hk_sq] at hsum_int
    linarith

end RankOneMatrixHelpers

/-! ### Unified truncated Matrix Bernstein concentration and bias bound -/

section TruncatedMatrixBernstein

/-- High-probability bounded-sample event `{(a, y) : ‖a‖ ^ 2 ≤ 2 n ∧ 0 ≤ y ∧ y ≤ B}` used in the
truncated matrix Bernstein decomposition for `Y`. -/
def truncGoodSet (n : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | ‖p.1‖ ^ 2 ≤ 2 * (n : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B}

theorem truncGoodSet_def (n : ℕ) (B : ℝ) :
    truncGoodSet n B = {p | ‖p.1‖ ^ 2 ≤ 2 * (n : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B} := by
  rfl

@[simp]
theorem mem_truncGoodSet_iff (n : ℕ) (B : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    p ∈ truncGoodSet n B ↔ ‖p.1‖ ^ 2 ≤ 2 * (n : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B := by
  rfl

theorem measurableSet_truncGoodSet (n : ℕ) (B : ℝ) :
    MeasurableSet (truncGoodSet n B) := by
  have heq : truncGoodSet n B =
      {p : EuclideanSpace ℝ (Fin n) × ℝ | ‖p.1‖ ^ 2 ≤ 2 * (n : ℝ)} ∩
        ({p | 0 ≤ p.2} ∩ {p | p.2 ≤ B}) := by
    ext p; simp [truncGoodSet]
  rw [heq]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))

private def truncOuterMat {n : ℕ} (B : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  have := Classical.propDecidable (p ∈ truncGoodSet n B)
  if p ∈ truncGoodSet n B then p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp else 0

private lemma measurable_truncOuterMat {n : ℕ} (B : ℝ) :
    Measurable (truncOuterMat (n := n) B) := by
  classical
  have heq : truncOuterMat (n := n) B =
      fun p ↦ if p ∈ truncGoodSet n B then p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp else 0 := by
    funext p
    by_cases hp : p ∈ truncGoodSet n B <;> simp [truncOuterMat, hp]
  rw [heq]
  exact Measurable.ite (measurableSet_truncGoodSet n B) (by fun_prop) measurable_const

private lemma isSymm_truncOuterMat {n : ℕ} (B : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (truncOuterMat B p).IsSymm := by
  dsimp only [truncOuterMat]
  split_ifs
  · exact (vecMulVec_self_isSymm p.1).smul p.2
  · exact Matrix.isSymm_zero

private lemma l2_opNorm_truncOuterMat_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := by
  dsimp only [truncOuterMat]
  split_ifs with hp
  · rcases hp with ⟨ha, hy0, hyB⟩
    rw [norm_smul, Real.norm_of_nonneg hy0]
    calc
      p.2 * ‖Matrix.vecMulVec p.1.ofLp p.1.ofLp‖ ≤ B * ‖p.1‖ ^ 2 :=
        mul_le_mul hyB (l2_opNorm_vecMulVec_self_le p.1) (norm_nonneg _) hB
      _ ≤ B * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left ha hB
      _ = 2 * B * (n : ℝ) := by ring
  · rw [norm_zero]
    positivity

private lemma truncOuterMat_sq_le {n : ℕ} (B : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (truncOuterMat B p) ^ 2 ≤
      (2 * B ^ 2 * (n : ℝ)) • Matrix.vecMulVec p.1.ofLp p.1.ofLp := by
  rw [Matrix.le_iff]
  dsimp only [truncOuterMat]
  split_ifs with hp
  · rcases hp with ⟨ha, hy0, hyB⟩
    have hsq : (p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ^ 2 =
        (p.2 ^ 2 * ‖p.1‖ ^ 2) • Matrix.vecMulVec p.1.ofLp p.1.ofLp := by
      rw [smul_pow, vecMulVec_self_sq, smul_smul]
    rw [hsq, ← sub_smul]
    have hy2 : p.2 ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hy0 hyB 2
    have hcoeff : 0 ≤ 2 * B ^ 2 * (n : ℝ) - p.2 ^ 2 * ‖p.1‖ ^ 2 := by
      nlinarith [sq_nonneg p.2, sq_nonneg ‖p.1‖]
    exact (vecMulVec_self_posSemidef p.1).smul hcoeff
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact (vecMulVec_self_posSemidef p.1).smul (by positivity)

private lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {g₁ g₂ : α → ℝ}
    (hg₁_int : Integrable (fun x ↦ g₁ x ^ 2) ν)
    (hg₂_int : Integrable (fun x ↦ g₂ x ^ 2) ν)
    (hg₁₂_int : Integrable (fun x ↦ g₁ x * g₂ x) ν) :
    ∫ x, g₁ x * g₂ x ∂ν ≤
      Real.sqrt (∫ x, g₁ x ^ 2 ∂ν) * Real.sqrt (∫ x, g₂ x ^ 2 ∂ν) := by
  set A : ℝ := ∫ x, g₁ x ^ 2 ∂ν
  set B : ℝ := ∫ x, g₂ x ^ 2 ∂ν
  set I : ℝ := ∫ x, g₁ x * g₂ x ∂ν
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (g₁ x)
  have hB : 0 ≤ B := integral_nonneg fun x ↦ sq_nonneg (g₂ x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * g₁ x - g₂ x) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : ∀ x, (t * g₁ x - g₂ x) ^ 2 =
        (t ^ 2 * g₁ x ^ 2 - 2 * t * (g₁ x * g₂ x)) + g₂ x ^ 2 := fun x ↦ by ring
    have hadd : ∫ x, ((t ^ 2 * g₁ x ^ 2 - 2 * t * (g₁ x * g₂ x)) + g₂ x ^ 2) ∂ν =
        (∫ x, (t ^ 2 * g₁ x ^ 2 - 2 * t * (g₁ x * g₂ x)) ∂ν) + ∫ x, g₂ x ^ 2 ∂ν :=
      integral_add ((hg₁_int.const_mul _).sub (hg₁₂_int.const_mul _)) hg₂_int
    have hsub : ∫ x, (t ^ 2 * g₁ x ^ 2 - 2 * t * (g₁ x * g₂ x)) ∂ν =
        (∫ x, t ^ 2 * g₁ x ^ 2 ∂ν) - ∫ x, 2 * t * (g₁ x * g₂ x) ∂ν :=
      integral_sub (hg₁_int.const_mul _) (hg₁₂_int.const_mul _)
    simp_rw [hexp] at h0
    rw [hadd, hsub, integral_const_mul, integral_const_mul] at h0
    linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · rw [← hA0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hq := hquad ((B + 1) / (2 * I))
    rw [← hA0, mul_zero, zero_sub] at hq
    have hcancel : 2 * ((B + 1) / (2 * I)) * I = B + 1 := by field_simp
    linarith
  · rcases hB.eq_or_lt with hB0 | hBpos
    · rw [← hB0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have hq := hquad (I / A)
      rw [← hB0, add_zero] at hq
      have hcancel : (I / A) ^ 2 * A - 2 * (I / A) * I = -(I ^ 2 / A) := by field_simp; ring
      have hpos_sq : 0 < I ^ 2 / A := div_pos (sq_pos_of_pos hlt) hApos
      linarith
    · set t : ℝ := Real.sqrt B / Real.sqrt A
      have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have hq := hquad t
      have ht2 : t ^ 2 * A + B = 2 * t * (Real.sqrt A * Real.sqrt B) := by
        have htsq : t ^ 2 = B / A := by
          dsimp only [t]
          rw [div_pow, Real.sq_sqrt hB, Real.sq_sqrt hA]
        rw [htsq]
        dsimp only [t]
        field_simp
        rw [Real.sq_sqrt hB]
        ring
      have hle2 : 2 * t * I ≤ 2 * t * (Real.sqrt A * Real.sqrt B) := by linarith
      exact le_of_mul_le_mul_left hle2 (by positivity)

private lemma truncated_bias_norm_le {n : ℕ} {B M₂ : ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    (h2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ^ 2 * ‖p.1‖ ^ 4) ν)
    (h2_le : ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂ν ≤ M₂) :
    ‖(∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν) - (∫ p, truncOuterMat B p ∂ν)‖ ≤
      Real.sqrt (ν.real (truncGoodSet n B)ᶜ) * Real.sqrt M₂ := by
  let U : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp
  have hU_meas : AEStronglyMeasurable U ν := Measurable.aestronglyMeasurable (by fun_prop)
  have hU_int : Integrable U ν := by
    refine ((integrable_const (1 : ℝ)).add h2).mono' hU_meas ?_
    filter_upwards with p
    have hnorm : ‖U p‖ ≤ |p.2| * ‖p.1‖ ^ 2 := by
      dsimp only [U]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le p.1) (abs_nonneg _)
    have hamgm : |p.2| * ‖p.1‖ ^ 2 ≤ 1 + p.2 ^ 2 * ‖p.1‖ ^ 4 := by
      have hsq : (|p.2| * ‖p.1‖ ^ 2) ^ 2 = p.2 ^ 2 * ‖p.1‖ ^ 4 := by
        rw [mul_pow, sq_abs]; ring
      nlinarith [sq_nonneg (|p.2| * ‖p.1‖ ^ 2 - 1)]
    exact hnorm.trans hamgm
  have hW_int : Integrable (truncOuterMat B) ν := by
    refine hU_int.norm.mono' (measurable_truncOuterMat B).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [truncOuterMat]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hind_eq : (fun p ↦ U p - truncOuterMat B p) = (truncGoodSet n B)ᶜ.indicator U := by
    classical
    funext p
    by_cases hp : p ∈ truncGoodSet n B
    · simp only [U, truncOuterMat, hp, ↓reduceIte,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp), sub_self]
    · simp only [U, truncOuterMat, hp, ↓reduceIte,
        Set.indicator_of_mem (Set.mem_compl hp), sub_zero]
  have hmeas_gc : MeasurableSet (truncGoodSet n B)ᶜ := (measurableSet_truncGoodSet n B).compl
  let g₁ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := (truncGoodSet n B)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  let g₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ‖U p‖
  have hg₁_sq_eq : (fun p ↦ g₁ p ^ 2) = g₁ := by
    ext p
    dsimp only [g₁, Set.indicator]
    split_ifs <;> norm_num
  have hg₁_int : Integrable g₁ ν := (integrable_const (1 : ℝ)).indicator hmeas_gc
  have hg₁_sq_int : Integrable (fun p ↦ g₁ p ^ 2) ν := by rw [hg₁_sq_eq]; exact hg₁_int
  have hg₂_sq_le : ∀ p, g₂ p ^ 2 ≤ p.2 ^ 2 * ‖p.1‖ ^ 4 := fun p ↦ by
    have hnorm : g₂ p ≤ |p.2| * ‖p.1‖ ^ 2 := by
      dsimp only [g₂, U]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_vecMulVec_self_le p.1) (abs_nonneg _)
    calc
      g₂ p ^ 2 ≤ (|p.2| * ‖p.1‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = p.2 ^ 2 * ‖p.1‖ ^ 4 := by rw [mul_pow, sq_abs]; ring
  have hg₂_sq_int : Integrable (fun p ↦ g₂ p ^ 2) ν :=
    h2.mono' (hU_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hg₂_sq_le p)
  have hprod_eq : (fun p ↦ ‖(truncGoodSet n B)ᶜ.indicator U p‖) = fun p ↦ g₁ p * g₂ p := by
    ext p
    dsimp only [g₁, g₂, Set.indicator]
    split_ifs <;> simp
  have hg₁₂_int : Integrable (fun p ↦ g₁ p * g₂ p) ν := by
    rw [← hprod_eq]
    exact (hU_int.indicator hmeas_gc).norm
  have hg₁_sq : ∫ p, g₁ p ^ 2 ∂ν = ν.real (truncGoodSet n B)ᶜ := by
    rw [hg₁_sq_eq, integral_indicator hmeas_gc, integral_const]
    simp [Measure.real_def]
  have hg₂_sq_bound : ∫ p, g₂ p ^ 2 ∂ν ≤ M₂ :=
    (integral_mono hg₂_sq_int h2 hg₂_sq_le).trans h2_le
  calc
    ‖(∫ p, U p ∂ν) - (∫ p, truncOuterMat B p ∂ν)‖
        = ‖∫ p, (U p - truncOuterMat B p) ∂ν‖ := by rw [← integral_sub hU_int hW_int]
    _ = ‖∫ p, (truncGoodSet n B)ᶜ.indicator U p ∂ν‖ := by rw [hind_eq]
    _ ≤ ∫ p, ‖(truncGoodSet n B)ᶜ.indicator U p‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ p, g₁ p * g₂ p ∂ν := by simp_rw [hprod_eq]
    _ ≤ Real.sqrt (∫ p, g₁ p ^ 2 ∂ν) * Real.sqrt (∫ p, g₂ p ^ 2 ∂ν) :=
          integral_mul_le_sqrt_mul_sqrt hg₁_sq_int hg₂_sq_int hg₁₂_int
    _ ≤ Real.sqrt (ν.real (truncGoodSet n B)ᶜ) * Real.sqrt M₂ := by
          rw [hg₁_sq]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₂_sq_bound) (Real.sqrt_nonneg _)

private lemma truncated_pair_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (Measure.pi fun _ : Fin m ↦ ν) P)
    (i : Fin m) :
    HasLaw (fun ω ↦ (a i ω, y i ω)) ν P :=
  (measurePreserving_eval (fun _ : Fin m ↦ ν) i).hasLaw.comp hlaw

private lemma truncated_centered_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (Measure.pi fun _ : Fin m ↦ ν) P)
    (B : ℝ) (μ_W : Matrix (Fin n) (Fin n) ℝ) :
    iIndepFun (fun (i : Fin m) (ω : Ω) ↦
      (m : ℝ)⁻¹ • (truncOuterMat B (a i ω, y i ω) - μ_W)) P := by
  have : IsProbabilityMeasure P := HasLaw.isProbabilityMeasure hlaw
  have hind_pairs : iIndepFun (fun (i : Fin m) (ω : Ω) ↦ (a i ω, y i ω)) P :=
    (iIndepFun_iff_hasLaw_pi_pi (truncated_pair_hasLaw hlaw)).mpr hlaw
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ (m : ℝ)⁻¹ • (truncOuterMat B p - μ_W)
  have hφ_meas : Measurable φ :=
    ((measurable_truncOuterMat B).sub measurable_const).const_smul (m : ℝ)⁻¹
  exact hind_pairs.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)

private lemma truncated_sq_integral_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    (hν_fst : ν.fst = stdGaussian (EuclideanSpace ℝ (Fin n))) :
    ∫ p, (truncOuterMat B p) ^ 2 ∂ν ≤
      (2 * B ^ 2 * (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hW_meas : Measurable (truncOuterMat (n := n) B) := measurable_truncOuterMat B
  have hW_bdd : ∀ p, ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := l2_opNorm_truncOuterMat_le hB
  have hfst_law : HasLaw Prod.fst (stdGaussian (EuclideanSpace ℝ (Fin n))) ν :=
    { aemeasurable := measurable_fst.aemeasurable, map_eq := hν_fst }
  have hV_one : ∫ p, Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Function.comp_def (fun a : EuclideanSpace ℝ (Fin n) ↦
      Matrix.vecMulVec a.ofLp a.ofLp) Prod.fst,
      hfst_law.integral_comp integrable_vecMulVec_stdGaussian.aestronglyMeasurable,
      integral_vecMulVec_stdGaussian]
  rw [← hV_one, ← integral_smul, Matrix.le_iff]
  have hW2_int : Integrable (fun p ↦ (truncOuterMat B p) ^ 2) ν :=
    Integrable.of_bound ((hW_meas.aestronglyMeasurable.mul hW_meas.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ (sq (truncOuterMat B p)).symm))
      ((2 * B * (n : ℝ)) ^ 2)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [sq]
        have hb : ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := hW_bdd p
        exact (norm_mul_le _ _).trans
          ((mul_le_mul (a := ‖truncOuterMat B p‖) (b := 2 * B * (n : ℝ))
            (c := ‖truncOuterMat B p‖) (d := 2 * B * (n : ℝ))
            hb hb (norm_nonneg _) (by positivity)).trans_eq (sq (2 * B * (n : ℝ))).symm))
  have hR_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (2 * B ^ 2 * (n : ℝ)) • Matrix.vecMulVec p.1.ofLp p.1.ofLp) ν :=
    (hfst_law.integrable_comp integrable_vecMulVec_stdGaussian).smul (2 * B ^ 2 * (n : ℝ))
  rw [← integral_sub hR_int hW2_int]
  refine posSemidef_integral (hR_int.sub hW2_int) fun p ↦ ?_
  exact Matrix.le_iff.mp (truncOuterMat_sq_le B p)

private lemma truncated_centered_sq_integrable {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    (μ_W : Matrix (Fin n) (Fin n) ℝ) (hμW_norm : ‖μ_W‖ ≤ 2 * B * (n : ℝ)) :
    Integrable (fun p ↦ (truncOuterMat B p - μ_W) ^ 2) ν := by
  have hW_meas : Measurable (truncOuterMat (n := n) B) := measurable_truncOuterMat B
  have hW_bdd : ∀ p, ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := l2_opNorm_truncOuterMat_le hB
  have hdiff_aesm : AEStronglyMeasurable (fun p ↦ truncOuterMat B p - μ_W) ν :=
    (hW_meas.sub measurable_const).aestronglyMeasurable
  refine Integrable.of_bound
    ((hdiff_aesm.mul hdiff_aesm).congr
      (Filter.Eventually.of_forall fun p ↦ (sq (truncOuterMat B p - μ_W)).symm))
    ((4 * B * (n : ℝ)) ^ 2)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [sq]
  have hsub_n : ‖truncOuterMat B p - μ_W‖ ≤ 4 * B * (n : ℝ) := by
    calc
      ‖truncOuterMat B p - μ_W‖ ≤ ‖truncOuterMat B p‖ + ‖μ_W‖ := norm_sub_le _ _
      _ ≤ 2 * B * (n : ℝ) + 2 * B * (n : ℝ) := add_le_add (hW_bdd p) hμW_norm
      _ = 4 * B * (n : ℝ) := by ring
  exact (norm_mul_le _ _).trans
    ((mul_le_mul (a := ‖truncOuterMat B p - μ_W‖) (b := 4 * B * (n : ℝ))
      (c := ‖truncOuterMat B p - μ_W‖) (d := 4 * B * (n : ℝ))
      hsub_n hsub_n (norm_nonneg _) (by positivity)).trans_eq (sq (4 * B * (n : ℝ))).symm)

private lemma truncated_variance_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hm : 1 ≤ m)
    {B : ℝ} (hB : 0 ≤ B)
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    (hν_fst : ν.fst = stdGaussian (EuclideanSpace ℝ (Fin n)))
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (Measure.pi fun _ : Fin m ↦ ν) P) :
    ∑ i ∈ Finset.univ, ∫ ω,
        ((m : ℝ)⁻¹ • (truncOuterMat B (a i ω, y i ω) - ∫ p, truncOuterMat B p ∂ν)) ^ 2 ∂P ≤
      (2 * B ^ 2 * (n : ℝ) / m) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  let μ_W : Matrix (Fin n) (Fin n) ℝ := ∫ p, truncOuterMat B p ∂ν
  have hW_meas : Measurable (truncOuterMat (n := n) B) := measurable_truncOuterMat B
  have hW_bdd : ∀ p, ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := l2_opNorm_truncOuterMat_le hB
  have hW_int : Integrable (truncOuterMat B) ν :=
    Integrable.of_bound hW_meas.aestronglyMeasurable (2 * B * (n : ℝ))
      (Filter.Eventually.of_forall hW_bdd)
  have hμW_norm : ‖μ_W‖ ≤ 2 * B * (n : ℝ) := by
    calc
      ‖μ_W‖ ≤ ∫ p, ‖truncOuterMat B p‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, 2 * B * (n : ℝ) ∂ν :=
            integral_mono hW_int.norm (integrable_const _) hW_bdd
      _ = 2 * B * (n : ℝ) := by simp
  have hZ_sq_int : Integrable (fun p ↦ (truncOuterMat B p - μ_W) ^ 2) ν :=
    truncated_centered_sq_integrable hB μ_W hμW_norm
  have hZ_i_le (i : Fin m) : ∫ ω,
      ((m : ℝ)⁻¹ • (truncOuterMat B (a i ω, y i ω) - μ_W)) ^ 2 ∂P ≤
      ((m : ℝ)⁻¹ ^ 2 * (2 * B ^ 2 * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hsmul_sq : ∀ p, ((m : ℝ)⁻¹ • (truncOuterMat B p - μ_W)) ^ 2 =
        (m : ℝ)⁻¹ ^ 2 • (truncOuterMat B p - μ_W) ^ 2 := fun p ↦
      smul_pow (m : ℝ)⁻¹ (truncOuterMat B p - μ_W) 2
    simp_rw [hsmul_sq]
    change ∫ ω, ((fun p ↦ (m : ℝ)⁻¹ ^ 2 • (truncOuterMat B p - μ_W) ^ 2) ∘
      fun ω ↦ (a i ω, y i ω)) ω ∂P ≤ _
    rw [(truncated_pair_hasLaw hlaw i).integral_comp
        (f := fun p ↦ (m : ℝ)⁻¹ ^ 2 • (truncOuterMat B p - μ_W) ^ 2)
        (hZ_sq_int.smul ((m : ℝ)⁻¹ ^ 2)).aestronglyMeasurable,
      integral_smul]
    refine (smul_le_smul_of_nonneg_left
      ((integral_sq_sub_mean_le_integral_sq hW_meas.aestronglyMeasurable
        (isSymm_truncOuterMat B) hW_bdd).trans (truncated_sq_integral_le hB hν_fst))
      (sq_nonneg _)).trans_eq ?_
    rw [smul_smul]
  calc
    ∑ i ∈ Finset.univ, ∫ ω, ((m : ℝ)⁻¹ • (truncOuterMat B (a i ω, y i ω) - μ_W)) ^ 2 ∂P
        ≤ ∑ _ ∈ Finset.univ,
            ((m : ℝ)⁻¹ ^ 2 * (2 * B ^ 2 * (n : ℝ))) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hZ_i_le i
    _ = (2 * B ^ 2 * (n : ℝ) / m) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          congr 1
          field_simp

theorem truncated_spectralMatrix_deviation_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    {B M₂ R t : ℝ} (hB : 0 ≤ B) (_hM₂ : 0 ≤ M₂) (ht : 0 < t)
    {ν : Measure (EuclideanSpace ℝ (Fin n) × ℝ)} [IsProbabilityMeasure ν]
    (hν_fst : ν.fst = stdGaussian (EuclideanSpace ℝ (Fin n)))
    {a : Fin m → Ω → EuclideanSpace ℝ (Fin n)} {y : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ (a i ω, y i ω)) (Measure.pi fun _ : Fin m ↦ ν) P)
    (h2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 ^ 2 * ‖p.1‖ ^ 4) ν)
    (h2_le : ∫ p : EuclideanSpace ℝ (Fin n) × ℝ, p.2 ^ 2 * ‖p.1‖ ^ 4 ∂ν ≤ M₂)
    (htR : t ≤ R / 2)
    (hbiasR : Real.sqrt (ν.real (truncGoodSet n B)ᶜ) * Real.sqrt M₂ ≤ R / 2) :
    P.real {ω | R < ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν‖} ≤
      (m : ℝ) * ν.real (truncGoodSet n B)ᶜ +
        2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) /
          (2 * B ^ 2 * (n : ℝ) / m + (4 * B * (n : ℝ) / m) * t / 3)) := by
  classical
  have hm_pos : (0 : ℝ) < m := by positivity
  let μ_W : Matrix (Fin n) (Fin n) ℝ := ∫ p, truncOuterMat B p ∂ν
  have hW_meas : Measurable (truncOuterMat (n := n) B) := measurable_truncOuterMat B
  have hW_bdd : ∀ p, ‖truncOuterMat B p‖ ≤ 2 * B * (n : ℝ) := l2_opNorm_truncOuterMat_le hB
  have hW_int : Integrable (truncOuterMat B) ν :=
    Integrable.of_bound hW_meas.aestronglyMeasurable (2 * B * (n : ℝ))
      (Filter.Eventually.of_forall hW_bdd)
  have hμW_norm : ‖μ_W‖ ≤ 2 * B * (n : ℝ) := by
    calc
      ‖μ_W‖ ≤ ∫ p, ‖truncOuterMat B p‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, 2 * B * (n : ℝ) ∂ν :=
            integral_mono hW_int.norm (integrable_const _) hW_bdd
      _ = 2 * B * (n : ℝ) := by simp
  let Z : Fin m → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun i ω ↦ (m : ℝ)⁻¹ • (truncOuterMat B (a i ω, y i ω) - μ_W)
  have hZ_meas : ∀ i : Fin m, AEMeasurable (Z i) P := by
    intro i
    have hφ : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (m : ℝ)⁻¹ • (truncOuterMat B p - μ_W)) :=
      (hW_meas.sub measurable_const).const_smul (m : ℝ)⁻¹
    exact hφ.comp_aemeasurable (truncated_pair_hasLaw hlaw i).aemeasurable
  have hZ_symm : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂P, (Z i ω).IsSymm := fun i _ ↦
    Filter.Eventually.of_forall fun ω ↦
      ((isSymm_truncOuterMat B _).sub (isSymm_integral (isSymm_truncOuterMat B))).smul _
  have hZ_mean : ∀ i ∈ Finset.univ, ∫ ω, Z i ω ∂P = 0 := by
    intro i _
    change ∫ ω, ((fun p ↦ (m : ℝ)⁻¹ • (truncOuterMat B p - μ_W)) ∘
      fun ω ↦ (a i ω, y i ω)) ω ∂P = 0
    rw [(truncated_pair_hasLaw hlaw i).integral_comp
        (f := fun p ↦ (m : ℝ)⁻¹ • (truncOuterMat B p - μ_W))
        ((hW_int.sub (integrable_const μ_W)).smul (m : ℝ)⁻¹).aestronglyMeasurable,
      integral_smul, integral_sub hW_int (integrable_const μ_W),
      integral_const, probReal_univ, one_smul]
    simp [μ_W]
  have hZ_bdd : ∀ i ∈ Finset.univ, ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ 4 * B * (n : ℝ) / m := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [Z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (m : ℝ)⁻¹ * ‖truncOuterMat B (a i ω, y i ω) - μ_W‖
          ≤ (m : ℝ)⁻¹ * (‖truncOuterMat B (a i ω, y i ω)‖ + ‖μ_W‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ * (2 * B * (n : ℝ) + 2 * B * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (hW_bdd _) hμW_norm) (by positivity)
      _ = 4 * B * (n : ℝ) / m := by ring
  let V : Matrix (Fin n) (Fin n) ℝ :=
    (2 * B ^ 2 * (n : ℝ) / m) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hV_norm : ‖V‖ = 2 * B ^ 2 * (n : ℝ) / m := by
    dsimp only [V]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), l2_opNorm_one (by omega), mul_one]
  have hbern := Matrix.matrix_bernstein_norm_of_pos
    (truncated_centered_iIndepFun hlaw B μ_W) hZ_meas
    (by positivity : 0 ≤ 4 * B * (n : ℝ) / m) hZ_symm hZ_mean hZ_bdd
    (truncated_variance_sum_le hm hB hν_fst hlaw) ht
  rw [hV_norm, Fintype.card_fin] at hbern
  have hsumZ_eq : ∀ ω, ∑ i : Fin m, Z i ω =
      ((m : ℝ)⁻¹ • ∑ i : Fin m, truncOuterMat B (a i ω, y i ω)) - μ_W := by
    intro ω
    dsimp only [Z]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hm_pos.ne', one_smul]
  have hbad_sub : {ω | R < ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
      ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν‖} ⊆
      (⋃ i : Fin m, {ω | (a i ω, y i ω) ∈ (truncGoodSet n B)ᶜ}) ∪
        {ω | t ≤ ‖∑ i : Fin m, Z i ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
    by_cases hgood : ∀ i : Fin m, (a i ω, y i ω) ∈ truncGoodSet n B
    · right
      have hY_eq : spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) =
          (m : ℝ)⁻¹ • ∑ i : Fin m, truncOuterMat B (a i ω, y i ω) := by
        rw [spectralMatrix_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [truncOuterMat]
        exact (ite_eq_left_iff.mpr fun hng ↦ absurd (hgood i) hng).symm
      have hbias := truncated_bias_norm_le (B := B) h2 h2_le
      have htri : ‖spectralMatrix (fun i ↦ a i ω) (fun i ↦ y i ω) -
          ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν‖ ≤
          ‖∑ i : Fin m, Z i ω‖ +
            ‖(∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν) - μ_W‖ := by
        rw [hsumZ_eq ω, hY_eq]
        have hdecomp : ((m : ℝ)⁻¹ • ∑ i : Fin m, truncOuterMat B (a i ω, y i ω)) -
            ∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν =
            (((m : ℝ)⁻¹ • ∑ i : Fin m, truncOuterMat B (a i ω, y i ω)) - μ_W) -
              ((∫ p, p.2 • Matrix.vecMulVec p.1.ofLp p.1.ofLp ∂ν) - μ_W) := by abel
        rw [hdecomp]
        exact norm_sub_le _ _
      linarith
    · left
      push Not at hgood
      exact hgood
  have hunion_bad : P.real (⋃ i : Fin m, {ω | (a i ω, y i ω) ∈ (truncGoodSet n B)ᶜ}) ≤
      (m : ℝ) * ν.real (truncGoodSet n B)ᶜ := by
    calc
      P.real (⋃ i : Fin m, {ω | (a i ω, y i ω) ∈ (truncGoodSet n B)ᶜ})
          ≤ ∑ i : Fin m, P.real {ω | (a i ω, y i ω) ∈ (truncGoodSet n B)ᶜ} :=
            measureReal_iUnion_fintype_le _
      _ = ∑ _ : Fin m, ν.real (truncGoodSet n B)ᶜ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpre : {ω | (a i ω, y i ω) ∈ (truncGoodSet n B)ᶜ} =
                (fun ω ↦ (a i ω, y i ω)) ⁻¹' (truncGoodSet n B)ᶜ := rfl
            rw [hpre, Measure.real_def,
              ← Measure.map_apply_of_aemeasurable (truncated_pair_hasLaw hlaw i).aemeasurable
                (measurableSet_truncGoodSet n B).compl,
              (truncated_pair_hasLaw hlaw i).map_eq, ← Measure.real_def]
      _ = (m : ℝ) * ν.real (truncGoodSet n B)ᶜ := by simp
  exact ((measureReal_mono hbad_sub).trans (measureReal_union_le _ _)).trans
    (add_le_add hunion_bad hbern)

end TruncatedMatrixBernstein

end Papers.arxiv_2502_13263
