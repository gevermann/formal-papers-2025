module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Multivariate Polynomial Stein's Identity and Gaussian Higher-Order Moments

This module proves multivariate polynomial Stein's identity for `multivariateGaussian μ S`
(`S.PosSemidef`) and derives exact single-Gaussian moment identities up to order six together with
the elementwise-norm `ESeminormedAddCommMonoid` instance on `Matrix`.

## Main declarations

* `integral_eval_mul_mvPolynomial_multivariateGaussian`: multivariate polynomial Stein's identity
  for `multivariateGaussian μ S` (`S.PosSemidef`).
* `integral_mul_eval_multivariateGaussian`, `integral_norm_sq_multivariateGaussian`,
  `integral_mul_three_multivariateGaussian`, `integral_norm_sq_mul_eval_multivariateGaussian`,
  `integral_mul_four_multivariateGaussian`, `integral_norm_sq_mul_mul_multivariateGaussian`,
  `integral_norm_pow_four_multivariateGaussian`, `integral_norm_sq_mul_three_multivariateGaussian`,
  `integral_norm_pow_four_mul_eval_multivariateGaussian`,
  `integral_norm_pow_four_mul_mul_multivariateGaussian`: closed-form Gaussian moments and
  quadratic-weighted moments up to order six.

## Source correspondence

Supports Section 8.1 of Una Radojičić, Klaus Nordhausen,
and Joni Virta, *Unsupervised linear discrimination using skewness*, `arXiv:2508.02412v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators ENNReal Matrix.Norms.Elementwise MatrixOrder NNReal RealInnerProductSpace

/-- Elementwise-norm `ESeminormedAddCommMonoid` instance on `Matrix`. -/
@[instance_reducible]
scoped instance instESeminormedAddCommMonoidMatrix {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddCommMonoid (Matrix m n α) :=
  @SeminormedAddCommGroup.toESeminormedAddCommMonoid (Matrix m n α) Matrix.seminormedAddCommGroup

/-! ### 1. Multivariate Polynomial Stein's Identity -/

private lemma integral_sub_odd_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - m) ^ (2 * k + 1) ∂(gaussianReal m v) = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal m v k

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin p)` is integrable under
`multivariateGaussian μ S`. -/
theorem integrable_eval_mvPolynomial_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) (P : MvPolynomial (Fin p) ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp P)
      (multivariateGaussian μ S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
      have hrew : (fun y : EuclideanSpace ℝ (Fin p) ↦
            MvPolynomial.eval y.ofLp (MvPolynomial.monomial d c)) =
          fun y ↦ c * ∏ i : Fin p, (y i - 0) ^ d i := by
        ext y; rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset d
          (Finset.subset_univ d.support) _ (fun i _ ↦ pow_zero (y i))]; simp
      rw [hrew]
      exact (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian μ 0 S
        (fun i ↦ d i)).const_mul c
  | add P₁ P₂ h₁ h₂ => exact (h₁.add h₂).congr (.of_forall fun y ↦ by simp [MvPolynomial.eval_add])

/-- Helper transferring integrability from a multivariate polynomial identity. -/
theorem integrable_of_eval_mvPolynomial_eq {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (P : MvPolynomial (Fin p) ℝ)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ∀ y, MvPolynomial.eval y.ofLp P = g y) :
    Integrable g (multivariateGaussian μ S) :=
  (integrable_eval_mvPolynomial_multivariateGaussian μ S P).congr (.of_forall hg)

private lemma integrable_eval_mvPolynomial_pi {p : ℕ} (Q : MvPolynomial (Fin p) ℝ) :
    Integrable (fun z : Fin p → ℝ ↦ MvPolynomial.eval z Q)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  have hmap : multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
        (1 : Matrix (Fin p) (Fin p) ℝ) =
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
    simpa using TauCeti.Probability.multivariateGaussian_one_eq_map_pi
      (0 : EuclideanSpace ℝ (Fin p))
  have hint := integrable_eval_mvPolynomial_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p)) (1 : Matrix (Fin p) (Fin p) ℝ) Q
  rw [hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable (by fun_prop)).mp hint

private lemma integral_mul_pow_gaussianReal_std (n : ℕ) :
    ∫ t : ℝ, t * t ^ n ∂(gaussianReal 0 1) =
      (n : ℝ) * ∫ t : ℝ, t ^ (n - 1) ∂(gaussianReal 0 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hlhs : ∫ t : ℝ, t * t ^ (m + m) ∂(gaussianReal 0 1) = 0 := by
      have hrew : (fun t : ℝ ↦ t * t ^ (m + m)) = fun t ↦ (t - 0) ^ (2 * m + 1) := by
        ext t; rw [sub_zero, two_mul, pow_succ']
      rw [hrew]; exact integral_sub_odd_gaussianReal 0 1 m
    rw [hlhs]
    cases m with
    | zero => simp
    | succ k =>
        have hsub : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
        have hrhs : ∫ t : ℝ, t ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
          simpa using integral_sub_odd_gaussianReal 0 1 k
        rw [hsub, hrhs, mul_zero]
  · have hlhs : ∫ t : ℝ, t * t ^ (2 * m + 1) ∂(gaussianReal 0 1) =
        ((Nat.doubleFactorial (2 * (m + 1) - 1)) : ℝ) := by
      have hrew : (fun t : ℝ ↦ t * t ^ (2 * m + 1)) = fun t ↦ (t - 0) ^ (2 * (m + 1)) := by
        ext t; ring
      rw [hrew]
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 (m + 1)
    have hrhs : ∫ t : ℝ, t ^ (2 * m) ∂(gaussianReal 0 1) =
        ((Nat.doubleFactorial (2 * m - 1)) : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    rw [hlhs, show 2 * m + 1 - 1 = 2 * m by omega, hrhs]
    cases m with
    | zero => norm_num [Nat.doubleFactorial]
    | succ k =>
        have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
        have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1, h2, Nat.doubleFactorial_add_two]; push_cast; ring

private lemma integral_coord_mul_mvPolynomial_pi {p : ℕ} (a : Fin p)
    (Q : MvPolynomial (Fin p) ℝ) :
    ∫ z : Fin p → ℝ, z a * MvPolynomial.eval z Q
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
      ∫ z : Fin p → ℝ, MvPolynomial.eval z (MvPolynomial.pderiv a Q)
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
  let μ_pi : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
      have hlhs_rew : (fun z : Fin p → ℝ ↦
            z a * MvPolynomial.eval z (MvPolynomial.monomial d c)) =
          fun z ↦ c * ∏ b : Fin p, (if b = a then z b * z b ^ d b else z b ^ d b) := by
        ext z; rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset d
          (Finset.subset_univ d.support) _ (fun i _ ↦ pow_zero (z i))]
        calc z a * (c * ∏ b : Fin p, z b ^ d b)
            = c * (z a * ((z a ^ d a) * ∏ b ∈ Finset.univ.erase a, z b ^ d b)) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ z b ^ d b) (Finset.mem_univ a)]; ring
          _ = c * ∏ b : Fin p, (if b = a then z b * z b ^ d b else z b ^ d b) := by
              congr 1; rw [← Finset.mul_prod_erase Finset.univ
                (fun b : Fin p ↦ if b = a then z b * z b ^ d b else z b ^ d b) (Finset.mem_univ a)]
              have hprod : (∏ b ∈ Finset.univ.erase a, z b ^ d b) =
                  ∏ b ∈ Finset.univ.erase a, (if b = a then z b * z b ^ d b else z b ^ d b) := by
                refine Finset.prod_congr rfl fun b hb ↦ ?_
                have hne : b ≠ a := Finset.ne_of_mem_erase hb
                simp [hne]
              simp [hprod]; ring
      have hrhs_rew : (fun z : Fin p → ℝ ↦
            MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.monomial d c))) =
          fun z ↦ c * ∏ b : Fin p, (if b = a then (d a : ℝ) * z b ^ (d a - 1) else z b ^ d b) := by
        ext z; rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
          Finsupp.prod_of_support_subset (d - Finsupp.single a 1)
            (Finset.subset_univ _) _ (fun i _ ↦ pow_zero (z i))]
        have hda : (d - Finsupp.single a 1 : Fin p →₀ ℕ) a = d a - 1 := by simp
        have hdb (b : Fin p) (hb : b ∈ Finset.univ.erase a) :
            (d - Finsupp.single a 1 : Fin p →₀ ℕ) b = d b := by
          have hne : b ≠ a := Finset.ne_of_mem_erase hb; simp [hne]
        calc (c * (d a : ℝ)) * ∏ b : Fin p, z b ^ ((d - Finsupp.single a 1 : Fin p →₀ ℕ) b)
            = c * ((d a : ℝ) * (z a ^ (d a - 1) *
                ∏ b ∈ Finset.univ.erase a, z b ^ ((d - Finsupp.single a 1 : Fin p →₀ ℕ) b))) := by
              rw [← Finset.mul_prod_erase Finset.univ
                (fun b ↦ z b ^ ((d - Finsupp.single a 1 : Fin p →₀ ℕ) b)) (Finset.mem_univ a),
                hda]; ring
          _ = c * ∏ b : Fin p, (if b = a then (d a : ℝ) * z b ^ (d a - 1) else z b ^ d b) := by
              congr 1; rw [← Finset.mul_prod_erase Finset.univ
                (fun b ↦ if b = a then (d a : ℝ) * z b ^ (d a - 1) else z b ^ d b)
                (Finset.mem_univ a)]
              simp only [↓reduceIte, mul_assoc]; congr 2
              refine Finset.prod_congr rfl fun b hb ↦ ?_
              simp [Finset.ne_of_mem_erase hb, hdb b hb]
      change ∫ z : Fin p → ℝ, z a * MvPolynomial.eval z (MvPolynomial.monomial d c) ∂μ_pi =
        ∫ z : Fin p → ℝ, MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.monomial d c))
          ∂μ_pi
      rw [hlhs_rew, hrhs_rew, integral_const_mul, integral_const_mul,
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun b x ↦ if b = a then x * x ^ d b else x ^ d b),
        MeasureTheory.integral_fintype_prod_eq_prod
          (f := fun b x ↦ if b = a then (d a : ℝ) * x ^ (d a - 1) else x ^ d b)]
      congr 1; refine Finset.prod_congr rfl fun b _ ↦ ?_
      by_cases hba : b = a
      · subst hba; simp only [↓reduceIte, integral_const_mul]
        exact integral_mul_pow_gaussianReal_std (d b)
      · simp [hba]
  | add Q₁ Q₂ h₁ h₂ =>
      have hi₁ : Integrable (fun z : Fin p → ℝ ↦ z a * MvPolynomial.eval z Q₁) μ_pi :=
        (integrable_eval_mvPolynomial_pi (MvPolynomial.X a * Q₁)).congr (.of_forall fun z ↦ by simp)
      have hi₂ : Integrable (fun z : Fin p → ℝ ↦ z a * MvPolynomial.eval z Q₂) μ_pi :=
        (integrable_eval_mvPolynomial_pi (MvPolynomial.X a * Q₂)).congr (.of_forall fun z ↦ by simp)
      have hl : (fun z : Fin p → ℝ ↦ z a * MvPolynomial.eval z (Q₁ + Q₂)) =
          fun z ↦ z a * MvPolynomial.eval z Q₁ + z a * MvPolynomial.eval z Q₂ := by
        ext z; simp [mul_add]
      have hr : (fun z : Fin p → ℝ ↦ MvPolynomial.eval z (MvPolynomial.pderiv a (Q₁ + Q₂))) =
          fun z ↦ MvPolynomial.eval z (MvPolynomial.pderiv a Q₁) +
            MvPolynomial.eval z (MvPolynomial.pderiv a Q₂) := by ext z; simp [map_add]
      rw [hl, hr, integral_add hi₁ hi₂,
        integral_add (integrable_eval_mvPolynomial_pi _) (integrable_eval_mvPolynomial_pi _),
        h₁, h₂]

private lemma map_pi_stdGaussian_eq_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1).map
        (fun z : Fin p → ℝ ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 z)) =
      multivariateGaussian μ S := by
  have h1 : multivariateGaussian μ S =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).map (fun y ↦ μ + y) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) hS (1 : Matrix (Fin p) (Fin p) ℝ) μ
    simpa [add_comm] using h.symm
  rw [h1, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Multivariate Polynomial Stein's Identity**: for any `μ : EuclideanSpace ℝ (Fin p)`,
positive-semidefinite `S : Matrix (Fin p) (Fin p) ℝ`, coordinate `j : Fin p`, and polynomial
`P : MvPolynomial (Fin p) ℝ`,
$\mathbb{E}[y_j P(y)] = \mu_j \mathbb{E}[P(y)] + \sum_{s=1}^p S_{j s} \mathbb{E}[\partial_s P(y)]$
under `multivariateGaussian μ S`. -/
theorem integral_eval_mul_mvPolynomial_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (j : Fin p) (P : MvPolynomial (Fin p) ℝ) :
    ∫ y, y j * MvPolynomial.eval y.ofLp P ∂(multivariateGaussian μ S) =
      μ j * ∫ y, MvPolynomial.eval y.ofLp P ∂(multivariateGaussian μ S) +
        ∑ s : Fin p, S j s *
          ∫ y, MvPolynomial.eval y.ofLp (MvPolynomial.pderiv s P) ∂(multivariateGaussian μ S) := by
  let μ_pi : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  let R : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS)
  let T : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) R (WithLp.toLp 2 z)
  have hT_cont : Continuous T := (continuous_const).add
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.comp (PiLp.continuous_toLp 2 _))
  let φ : Fin p → MvPolynomial (Fin p) ℝ :=
    fun k ↦ MvPolynomial.C (μ k) + ∑ a : Fin p, MvPolynomial.C (R k a) * MvPolynomial.X a
  have hT_coord (z : Fin p → ℝ) (k : Fin p) : (T z) k = MvPolynomial.eval z (φ k) := by
    simp [T, φ, Matrix.mulVec, dotProduct]
  have hpderiv_φ (a s : Fin p) (z : Fin p → ℝ) :
      MvPolynomial.eval z (MvPolynomial.pderiv a (φ s)) = R s a := by
    simp only [φ, map_add, MvPolynomial.pderiv_C, zero_add, map_sum, Derivation.leibniz,
      smul_eq_mul, mul_zero, add_zero, MvPolynomial.pderiv_X, Pi.single_apply,
      MvPolynomial.eval_mul, MvPolynomial.eval_C]
    rw [Fintype.sum_eq_single a (fun b hb ↦ by simp [hb])]; simp
  let Q : MvPolynomial (Fin p) ℝ := MvPolynomial.aeval φ P
  have heval_Q (z : Fin p → ℝ) : MvPolynomial.eval (T z).ofLp P = MvPolynomial.eval z Q := by
    change MvPolynomial.eval (T z).ofLp P = MvPolynomial.aeval z (MvPolynomial.bind₁ φ P)
    rw [MvPolynomial.aeval_bind₁]
    exact congrArg (fun f ↦ MvPolynomial.aeval f P) (funext fun k ↦ hT_coord z k)
  have hmeas_eval (P' : MvPolynomial (Fin p) ℝ) :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp P')
        (μ_pi.map T) := by
    have h := (integrable_eval_mvPolynomial_multivariateGaussian μ S P').aestronglyMeasurable
    rwa [← map_pi_stdGaussian_eq_multivariateGaussian μ hS] at h
  have hmeas_lhs :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ y j * MvPolynomial.eval y.ofLp P)
        (μ_pi.map T) := (hmeas_eval (MvPolynomial.X j * P)).congr (.of_forall fun y ↦ by simp)
  rw [← map_pi_stdGaussian_eq_multivariateGaussian μ hS,
    integral_map hT_cont.measurable.aemeasurable hmeas_lhs,
    integral_map hT_cont.measurable.aemeasurable (hmeas_eval P)]
  have hlhs : (fun z : Fin p → ℝ ↦ T z j * MvPolynomial.eval (T z).ofLp P) =
      fun z ↦ μ j * MvPolynomial.eval z Q +
        ∑ a : Fin p, R j a * (z a * MvPolynomial.eval z Q) := by
    ext z; rw [heval_Q z, hT_coord z j]
    simp only [φ, MvPolynomial.eval_add, MvPolynomial.eval_C, MvPolynomial.eval_sum,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, add_mul, Finset.sum_mul, mul_assoc]
  have hint_Q := integrable_eval_mvPolynomial_pi Q
  have hint_za (a : Fin p) : Integrable (fun z : Fin p → ℝ ↦ z a * MvPolynomial.eval z Q) μ_pi :=
    (integrable_eval_mvPolynomial_pi (MvPolynomial.X a * Q)).congr (.of_forall fun z ↦ by simp)
  rw [hlhs, integral_add (hint_Q.const_mul (μ j))
    (integrable_finsetSum _ fun a _ ↦ (hint_za a).const_mul (R j a)), integral_const_mul,
    integral_finsetSum _ fun a _ ↦ (hint_za a).const_mul (R j a)]
  congr 1
  · exact congrArg (μ j * ·) (integral_congr_ae (.of_forall fun z ↦ (heval_Q z).symm))
  · simp_rw [integral_const_mul]
    have hcoord (a : Fin p) : (∫ z : Fin p → ℝ, z a * MvPolynomial.eval z Q ∂μ_pi) =
        ∫ z : Fin p → ℝ, MvPolynomial.eval z (MvPolynomial.pderiv a Q) ∂μ_pi :=
      integral_coord_mul_mvPolynomial_pi a Q
    simp_rw [hcoord]
    have hpd (a : Fin p) :
        (∫ z : Fin p → ℝ, MvPolynomial.eval z (MvPolynomial.pderiv a Q) ∂μ_pi) =
          ∑ s : Fin p, R s a *
            ∫ z : Fin p → ℝ, MvPolynomial.eval (T z).ofLp (MvPolynomial.pderiv s P) ∂μ_pi := by
      have hrew_a : (fun z : Fin p → ℝ ↦ MvPolynomial.eval z (MvPolynomial.pderiv a Q)) =
          fun z ↦ ∑ s : Fin p, R s a * MvPolynomial.eval (T z).ofLp (MvPolynomial.pderiv s P) := by
        ext z
        change (MvPolynomial.eval z) (MvPolynomial.pderiv a (MvPolynomial.aeval φ P)) = _
        rw [MvPolynomial.pderiv_aeval, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.eval_mul]
        have hcomp : MvPolynomial.eval z (MvPolynomial.aeval φ (MvPolynomial.pderiv s P)) =
            MvPolynomial.eval (T z).ofLp (MvPolynomial.pderiv s P) := by
          change MvPolynomial.aeval z (MvPolynomial.bind₁ φ (MvPolynomial.pderiv s P)) = _
          rw [MvPolynomial.aeval_bind₁]
          exact congrArg (fun f ↦ MvPolynomial.aeval f (MvPolynomial.pderiv s P))
            (funext fun k ↦ (hT_coord z k).symm)
        rw [hpderiv_φ a s z, hcomp, mul_comm]
      rw [hrew_a, integral_finsetSum _ fun s _ ↦ ?_]
      · exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
      · have hs : (fun z : Fin p → ℝ ↦ MvPolynomial.eval (T z).ofLp (MvPolynomial.pderiv s P)) =
            fun z ↦ MvPolynomial.eval z (MvPolynomial.aeval φ (MvPolynomial.pderiv s P)) := by
          ext z; change _ = MvPolynomial.aeval z (MvPolynomial.bind₁ φ (MvPolynomial.pderiv s P))
          rw [MvPolynomial.aeval_bind₁]
          exact congrArg (fun f ↦ MvPolynomial.aeval f (MvPolynomial.pderiv s P))
            (funext fun k ↦ hT_coord z k)
        exact ((integrable_eval_mvPolynomial_pi _).congr (.of_forall fun z ↦
          (congrFun hs z).symm)).const_mul (R s a)
    simp_rw [hpd, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hRS : ∑ a : Fin p, R j a * R s a = S j s := by
      calc ∑ a : Fin p, R j a * R s a
          = ∑ a : Fin p, R j a * R a s := Finset.sum_congr rfl fun a _ ↦ by rw [hR_symm.apply s a]
        _ = (R * R) j s := by rw [Matrix.mul_apply]
        _ = S j s := by rw [hR_sq]
    rw [← hRS, Finset.sum_mul,
      ← (integral_map hT_cont.measurable.aemeasurable (hmeas_eval (MvPolynomial.pderiv s P)))]
    exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm

/-! ### 2. Single-Gaussian Higher-Order Moments -/

/-- Multivariate polynomial $P(\mathbf{y}) = \|\mathbf{y}\|^2 = \sum_{r=1}^p y_r^2$. -/
noncomputable def normSqMvPoly (p : ℕ) : MvPolynomial (Fin p) ℝ :=
  ∑ r : Fin p, MvPolynomial.X r ^ 2

@[simp] theorem eval_normSqMvPoly {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    MvPolynomial.eval y.ofLp (normSqMvPoly p) = ‖y‖ ^ 2 := by
  rw [normSqMvPoly, MvPolynomial.eval_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem pderiv_normSqMvPoly {p : ℕ} (s : Fin p) :
    MvPolynomial.pderiv s (normSqMvPoly p) = 2 * MvPolynomial.X s := by
  rw [normSqMvPoly, map_sum]
  have hterm (r : Fin p) : MvPolynomial.pderiv s (MvPolynomial.X r ^ 2 : MvPolynomial (Fin p) ℝ) =
      if r = s then 2 * MvPolynomial.X s else 0 := by
    rw [sq, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs with h
    · subst h; simp [two_mul]
    · simp
  simp_rw [hterm]; simp

theorem norm_sq_eq_dotProduct {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    ‖v‖ ^ 2 = ∑ r : Fin p, v r * v r := by
  rw [← eval_normSqMvPoly, normSqMvPoly, MvPolynomial.eval_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [sq]

/-- Second moment $\mathrm{E}[y_i y_j] = S_{ij} + \mu_i \mu_j$ under `multivariateGaussian μ S`. -/
theorem integral_mul_eval_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j : Fin p) : ∫ y, y i * y j ∂(multivariateGaussian μ S) = S i j + μ i * μ j := by
  have h := integral_eval_mul_mvPolynomial_multivariateGaussian μ hS i (MvPolynomial.X j)
  simp only [MvPolynomial.eval_X, TauCeti.Probability.integral_eval_multivariateGaussian] at h
  rw [h]; have hsum : (∑ s : Fin p, S i s * ∫ y, MvPolynomial.eval y.ofLp
        (MvPolynomial.pderiv s (MvPolynomial.X j)) ∂(multivariateGaussian μ S)) = S i j := by
    simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
    rw [Fintype.sum_eq_single j (fun s hs ↦ by simp [Ne.symm hs])]; simp
  rw [hsum, add_comm]

/-- Squared-norm moment $\mathrm{E}[\|\mathbf{y}\|^2] = \mathrm{tr}(S) + \|\boldsymbol{\mu}\|^2$. -/
theorem integral_norm_sq_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ y, ‖y‖ ^ 2 ∂(multivariateGaussian μ S) = S.trace + ‖μ‖ ^ 2 := by
  have hrew : (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2) = fun y ↦ ∑ r : Fin p, y r * y r := by
    ext y; exact norm_sq_eq_dotProduct y
  rw [hrew]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_of_eval_mvPolynomial_eq μ S (MvPolynomial.X r * MvPolynomial.X r)
      fun y ↦ by simp]
  simp_rw [integral_mul_eval_multivariateGaussian μ hS]
  have htr1 : ∑ r : Fin p, (S r r + μ r * μ r) = S.trace + ∑ r : Fin p, μ r * μ r :=
    Finset.sum_add_distrib
  rw [htr1, ← norm_sq_eq_dotProduct μ]

/-- Third moment $\mathrm{E}[y_i y_j y_k]$ under `multivariateGaussian μ S`. -/
theorem integral_mul_three_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j k : Fin p) : ∫ y, y i * (y j * y k) ∂(multivariateGaussian μ S) =
      S j k * μ i + S i j * μ k + S i k * μ j + μ i * μ j * μ k := by
  have h := integral_eval_mul_mvPolynomial_multivariateGaussian μ hS i
    (MvPolynomial.X j * MvPolynomial.X k)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X,
    integral_mul_eval_multivariateGaussian μ hS] at h
  rw [h]
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (MvPolynomial.X j * MvPolynomial.X k))
          ∂(multivariateGaussian μ S)) =
        (if j = s then 1 else 0) * μ k + (if k = s then 1 else 0) * μ j := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (MvPolynomial.X j * MvPolynomial.X k))) =
        fun y ↦ (if j = s then (1 : ℝ) else 0) * y k + (if k = s then (1 : ℝ) else 0) * y j := by
      ext y; rw [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      simp only [Pi.single_apply, smul_eq_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      by_cases hjs : j = s <;> by_cases hks : k = s <;> simp [hjs, hks]
    rw [hrew, integral_add
        (integrable_of_eval_mvPolynomial_eq μ S
          (MvPolynomial.C (if j = s then 1 else 0) * MvPolynomial.X k)
          fun y ↦ by by_cases hjs : j = s <;> simp [hjs])
        (integrable_of_eval_mvPolynomial_eq μ S
          (MvPolynomial.C (if k = s then 1 else 0) * MvPolynomial.X j)
          fun y ↦ by by_cases hks : k = s <;> simp [hks]),
      integral_const_mul, integral_const_mul,
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
  simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ s : Fin p, S i s * ((if j = s then (1 : ℝ) else 0) * μ k)) = S i j * μ k := by
    rw [Fintype.sum_eq_single j (fun s hs ↦ by simp [Ne.symm hs])]; simp
  have hs2 : (∑ s : Fin p, S i s * ((if k = s then (1 : ℝ) else 0) * μ j)) = S i k * μ j := by
    rw [Fintype.sum_eq_single k (fun s hs ↦ by simp [Ne.symm hs])]; simp
  rw [hs1, hs2]; ring

/-- Third moment $\mathrm{E}[\|\mathbf{y}\|^2 y_j]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_sq_mul_eval_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (j : Fin p) : ∫ y, ‖y‖ ^ 2 * y j ∂(multivariateGaussian μ S) =
      S.trace * μ j + 2 * (S *ᵥ μ.ofLp) j + ‖μ‖ ^ 2 * μ j := by
  have h := integral_eval_mul_mvPolynomial_multivariateGaussian μ hS j (normSqMvPoly p)
  have hlhs : (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2 * y j) =
      fun y ↦ y j * MvPolynomial.eval y.ofLp (normSqMvPoly p) := by
    ext y; rw [eval_normSqMvPoly, mul_comm]
  rw [hlhs, h]
  simp_rw [eval_normSqMvPoly, pderiv_normSqMvPoly, MvPolynomial.eval_mul,
    MvPolynomial.eval_ofNat, MvPolynomial.eval_X, integral_const_mul,
    TauCeti.Probability.integral_eval_multivariateGaussian,
    integral_norm_sq_multivariateGaussian μ hS]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have h2 : (∑ s : Fin p, S j s * (2 * μ s)) = ∑ s : Fin p, 2 * (S j s * μ s) :=
    Finset.sum_congr rfl fun s _ ↦ by ring
  rw [h2]; ring

/-- Fourth moment $\mathrm{E}[y_i y_j y_k y_l]$ under `multivariateGaussian μ S`. -/
theorem integral_mul_four_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j k l : Fin p) : ∫ y, (y i * y j) * (y k * y l) ∂(multivariateGaussian μ S) =
      S i j * S k l + S i k * S j l + S i l * S j k +
        S i j * μ k * μ l + S i k * μ j * μ l + S i l * μ j * μ k +
        S j k * μ i * μ l + S j l * μ i * μ k + S k l * μ i * μ j +
        μ i * μ j * μ k * μ l := by
  have hrew : (fun y : EuclideanSpace ℝ (Fin p) ↦ (y i * y j) * (y k * y l)) =
      fun y ↦ y i * MvPolynomial.eval y.ofLp
        (MvPolynomial.X j * (MvPolynomial.X k * MvPolynomial.X l)) := by ext y; simp [mul_assoc]
  rw [hrew, integral_eval_mul_mvPolynomial_multivariateGaussian μ hS i]
  have hev3 : (∫ y, MvPolynomial.eval y.ofLp
        (MvPolynomial.X j * (MvPolynomial.X k * MvPolynomial.X l))
        ∂(multivariateGaussian μ S)) =
      S k l * μ j + S j k * μ l + S j l * μ k + μ j * μ k * μ l := by
    simpa [MvPolynomial.eval_mul] using integral_mul_three_multivariateGaussian μ hS j k l
  rw [hev3]
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (MvPolynomial.X j * (MvPolynomial.X k * MvPolynomial.X l)))
          ∂(multivariateGaussian μ S)) =
        (if j = s then 1 else 0) * (S k l + μ k * μ l) +
          (if k = s then 1 else 0) * (S j l + μ j * μ l) +
          (if l = s then 1 else 0) * (S j k + μ j * μ k) := by
    have hi (a b : Fin p) (c : ℝ) :
        Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ c * (y a * y b))
          (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S
        (MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b)) fun y ↦ by simp
    have hrew_s : (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (MvPolynomial.X j * (MvPolynomial.X k * MvPolynomial.X l)))) =
        fun y ↦ ((if j = s then (1 : ℝ) else 0) * (y k * y l) +
            (if k = s then 1 else 0) * (y j * y l)) +
          (if l = s then 1 else 0) * (y j * y k) := by
      ext y; simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
        MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X]
      by_cases hjs : j = s <;> by_cases hks : k = s <;> by_cases hls : l = s <;>
        simp [hjs, hks, hls] <;> ring
    rw [hrew_s]
    have hadd1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        ((if j = s then (1 : ℝ) else 0) * (y k * y l) +
          (if k = s then 1 else 0) * (y j * y l))) (multivariateGaussian μ S) :=
      (hi k l _).add (hi j l _)
    change ∫ y, (((if j = s then (1 : ℝ) else 0) * (y k * y l) +
          (if k = s then 1 else 0) * (y j * y l)) +
        (if l = s then 1 else 0) * (y j * y k)) ∂(multivariateGaussian μ S) = _
    rw [integral_add hadd1 (hi j k _), integral_add (hi k l _) (hi j l _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_mul_eval_multivariateGaussian μ hS, integral_mul_eval_multivariateGaussian μ hS,
      integral_mul_eval_multivariateGaussian μ hS]
  simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hs1 : (∑ s : Fin p, S i s * ((if j = s then (1 : ℝ) else 0) * (S k l + μ k * μ l))) =
      S i j * (S k l + μ k * μ l) := by
    rw [Fintype.sum_eq_single j (fun s hs ↦ by simp [Ne.symm hs])]; simp
  have hs2 : (∑ s : Fin p, S i s * ((if k = s then (1 : ℝ) else 0) * (S j l + μ j * μ l))) =
      S i k * (S j l + μ j * μ l) := by
    rw [Fintype.sum_eq_single k (fun s hs ↦ by simp [Ne.symm hs])]; simp
  have hs3 : (∑ s : Fin p, S i s * ((if l = s then (1 : ℝ) else 0) * (S j k + μ j * μ k))) =
      S i l * (S j k + μ j * μ k) := by
    rw [Fintype.sum_eq_single l (fun s hs ↦ by simp [Ne.symm hs])]; simp
  simp only [mul_add, Finset.sum_add_distrib] at hs1 hs2 hs3 ⊢
  rw [hs1, hs2, hs3]; ring

/-- Fourth moment $\mathrm{E}[y_i \|\mathbf{y}\|^2 y_j]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_sq_mul_mul_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j : Fin p) : ∫ y, y i * (‖y‖ ^ 2 * y j) ∂(multivariateGaussian μ S) =
      (S.trace • S + (2 : ℝ) • S ^ 2 +
        (2 : ℝ) • (Matrix.vecMulVec μ.ofLp μ.ofLp * S) +
        (2 : ℝ) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
        ‖μ‖ ^ 2 • S + S.trace • Matrix.vecMulVec μ.ofLp μ.ofLp +
        ‖μ‖ ^ 2 • Matrix.vecMulVec μ.ofLp μ.ofLp) i j := by
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hlhs : (fun y : EuclideanSpace ℝ (Fin p) ↦ y i * (‖y‖ ^ 2 * y j)) =
      fun y ↦ y j * MvPolynomial.eval y.ofLp (normSqMvPoly p * MvPolynomial.X i) := by
    ext y; rw [MvPolynomial.eval_mul, eval_normSqMvPoly, MvPolynomial.eval_X]; ring
  rw [hlhs, integral_eval_mul_mvPolynomial_multivariateGaussian μ hS j]
  have hev3 : (∫ y, MvPolynomial.eval y.ofLp (normSqMvPoly p * MvPolynomial.X i)
        ∂(multivariateGaussian μ S)) =
      S.trace * μ i + 2 * (S *ᵥ μ.ofLp) i + ‖μ‖ ^ 2 * μ i := by
    simpa [MvPolynomial.eval_mul, eval_normSqMvPoly] using
      integral_norm_sq_mul_eval_multivariateGaussian μ hS i
  rw [hev3]
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp (MvPolynomial.pderiv s (normSqMvPoly p * MvPolynomial.X i))
          ∂(multivariateGaussian μ S)) =
        2 * (S s i + μ s * μ i) + (if i = s then 1 else 0) * (S.trace + ‖μ‖ ^ 2) := by
    have hrew_s : (fun y : EuclideanSpace ℝ (Fin p) ↦
          MvPolynomial.eval y.ofLp (MvPolynomial.pderiv s (normSqMvPoly p * MvPolynomial.X i))) =
        fun y ↦ 2 * (y s * y i) + (if i = s then (1 : ℝ) else 0) * ‖y‖ ^ 2 := by
      ext y; simp only [Derivation.leibniz, pderiv_normSqMvPoly, MvPolynomial.pderiv_X,
        Pi.single_apply, smul_eq_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_ofNat, MvPolynomial.eval_X, eval_normSqMvPoly]
      by_cases his : i = s <;> simp [his] <;> ring
    rw [hrew_s, integral_add
        (integrable_of_eval_mvPolynomial_eq μ S (2 * (MvPolynomial.X s * MvPolynomial.X i))
          fun y ↦ by simp)
        (integrable_of_eval_mvPolynomial_eq μ S
          (MvPolynomial.C (if i = s then 1 else 0) * normSqMvPoly p)
          fun y ↦ by by_cases his : i = s <;> simp [his]),
      integral_const_mul, integral_const_mul,
      integral_mul_eval_multivariateGaussian μ hS, integral_norm_sq_multivariateGaussian μ hS]
  simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hs2 : (∑ s : Fin p, S j s * ((if i = s then (1 : ℝ) else 0) * (S.trace + ‖μ‖ ^ 2))) =
      S i j * (S.trace + ‖μ‖ ^ 2) := by
    rw [Fintype.sum_eq_single i (fun s hs ↦ by simp [Ne.symm hs])]; simp [hsymm.apply j i]
  have hs1 : (∑ s : Fin p, S j s * (2 * (S s i + μ s * μ i))) =
      2 * (S ^ 2) i j + 2 * (μ i * (S *ᵥ μ.ofLp) j) := by
    have hS2 : (S ^ 2) i j = ∑ s : Fin p, S j s * S s i := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply i s, hsymm.apply s j, mul_comm]
    rw [hS2]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsum_eq : ∑ x : Fin p, S j x * (2 * (S x i + μ x * μ i)) =
        ∑ x : Fin p, (2 * (S j x * S x i) + 2 * (μ i * (S j x * μ x))) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum_eq, Finset.sum_add_distrib]
  have hmv1 : (Matrix.vecMulVec μ.ofLp μ.ofLp * S) i j = μ i * (S *ᵥ μ.ofLp) j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply s j]; ring
  have hmv2 : (S * Matrix.vecMulVec μ.ofLp μ.ofLp) i j = (S *ᵥ μ.ofLp) i * μ j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib] at hs1 hs2 ⊢
  rw [hs1, hs2]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hmv1, hmv2, smul_eq_mul]
  ring

/-- Fourth moment $\mathrm{E}[\|\mathbf{y}\|^4]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_pow_four_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S) =
      2 * (S ^ 2).trace + S.trace ^ 2 + 2 * S.trace * ‖μ‖ ^ 2 +
        4 * (μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp)) + ‖μ‖ ^ 4 := by
  have hrew : (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 4) =
      fun y ↦ ∑ i : Fin p, y i * (‖y‖ ^ 2 * y i) := by
    ext y; calc ‖y‖ ^ 4 = ‖y‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ = ‖y‖ ^ 2 * ∑ i : Fin p, y i * y i := by rw [norm_sq_eq_dotProduct]
      _ = ∑ i : Fin p, y i * (‖y‖ ^ 2 * y i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  rw [integral_finsetSum _ fun i _ ↦ integrable_of_eval_mvPolynomial_eq μ S
      (MvPolynomial.X i * (normSqMvPoly p * MvPolynomial.X i)) fun y ↦ by simp]
  simp_rw [integral_norm_sq_mul_mul_multivariateGaussian μ hS]
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have htr_mv1 : (∑ i : Fin p, (Matrix.vecMulVec μ.ofLp μ.ofLp * S) i i) =
      μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hsymm.apply s i]; ring
  have htr_mv2 : (∑ i : Fin p, (S * Matrix.vecMulVec μ.ofLp μ.ofLp) i i) =
      μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [htr_mv1, htr_mv2, ← norm_sq_eq_dotProduct μ]
  change S.trace * S.trace + 2 * (S ^ 2).trace + 2 * (μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp)) +
      2 * (μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp)) + ‖μ‖ ^ 2 * S.trace + S.trace * ‖μ‖ ^ 2 +
      ‖μ‖ ^ 2 * ‖μ‖ ^ 2 = _
  ring

/-- Fifth moment $\mathrm{E}[y_k y_l \|\mathbf{y}\|^2 y_j]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_sq_mul_three_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (k l j : Fin p) : ∫ y, (y k * y l) * (‖y‖ ^ 2 * y j) ∂(multivariateGaussian μ S) =
      μ j * (∫ y, y k * (‖y‖ ^ 2 * y l) ∂(multivariateGaussian μ S)) +
        2 * (S k l * (S *ᵥ μ.ofLp) j + (S ^ 2) k j * μ l + (S ^ 2) l j * μ k +
          μ k * μ l * (S *ᵥ μ.ofLp) j) +
        S j k * (S.trace * μ l + 2 * (S *ᵥ μ.ofLp) l + ‖μ‖ ^ 2 * μ l) +
        S j l * (S.trace * μ k + 2 * (S *ᵥ μ.ofLp) k + ‖μ‖ ^ 2 * μ k) := by
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hlhs : (fun y : EuclideanSpace ℝ (Fin p) ↦ (y k * y l) * (‖y‖ ^ 2 * y j)) =
      fun y ↦ y j * MvPolynomial.eval y.ofLp
        (normSqMvPoly p * (MvPolynomial.X k * MvPolynomial.X l)) := by
    ext y; simp [eval_normSqMvPoly]; ring
  rw [hlhs, integral_eval_mul_mvPolynomial_multivariateGaussian μ hS j]
  have hev4 : (∫ y, MvPolynomial.eval y.ofLp
        (normSqMvPoly p * (MvPolynomial.X k * MvPolynomial.X l))
        ∂(multivariateGaussian μ S)) =
      ∫ y, y k * (‖y‖ ^ 2 * y l) ∂(multivariateGaussian μ S) :=
    integral_congr_ae (.of_forall fun y ↦ by simp [eval_normSqMvPoly]; ring)
  rw [hev4]
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (normSqMvPoly p * (MvPolynomial.X k * MvPolynomial.X l)))
          ∂(multivariateGaussian μ S)) =
        2 * (S k l * μ s + S s k * μ l + S s l * μ k + μ s * μ k * μ l) +
          (if k = s then 1 else 0) * (S.trace * μ l + 2 * (S *ᵥ μ.ofLp) l + ‖μ‖ ^ 2 * μ l) +
          (if l = s then 1 else 0) * (S.trace * μ k + 2 * (S *ᵥ μ.ofLp) k + ‖μ‖ ^ 2 * μ k) := by
    have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ 2 * (y s * (y k * y l)))
        (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S
        (2 * (MvPolynomial.X s * (MvPolynomial.X k * MvPolynomial.X l))) fun y ↦ by simp
    have hi2 (r : Fin p) (c : ℝ) :
        Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ c * (‖y‖ ^ 2 * y r))
          (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S
        (MvPolynomial.C c * (normSqMvPoly p * MvPolynomial.X r))
        fun y ↦ by simp [eval_normSqMvPoly]
    have hrew_s : (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (normSqMvPoly p * (MvPolynomial.X k * MvPolynomial.X l)))) =
        fun y ↦ (2 * (y s * (y k * y l)) + (if k = s then (1 : ℝ) else 0) * (‖y‖ ^ 2 * y l)) +
          (if l = s then 1 else 0) * (‖y‖ ^ 2 * y k) := by
      ext y; simp only [Derivation.leibniz, pderiv_normSqMvPoly, MvPolynomial.pderiv_X,
        Pi.single_apply, smul_eq_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_ofNat, MvPolynomial.eval_X, eval_normSqMvPoly]
      by_cases hks : k = s <;> by_cases hls : l = s <;> simp [hks, hls] <;> ring
    rw [hrew_s]
    have hadd1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        (2 * (y s * (y k * y l)) + (if k = s then (1 : ℝ) else 0) * (‖y‖ ^ 2 * y l)))
        (multivariateGaussian μ S) :=
      hi1.add (hi2 l _)
    change ∫ y, ((2 * (y s * (y k * y l)) + (if k = s then (1 : ℝ) else 0) * (‖y‖ ^ 2 * y l)) +
        (if l = s then 1 else 0) * (‖y‖ ^ 2 * y k)) ∂(multivariateGaussian μ S) = _
    rw [integral_add hadd1 (hi2 k _), integral_add hi1 (hi2 l _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_mul_three_multivariateGaussian μ hS s k l,
      integral_norm_sq_mul_eval_multivariateGaussian μ hS l,
      integral_norm_sq_mul_eval_multivariateGaussian μ hS k]
  simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hs2 : (∑ s : Fin p, S j s * ((if k = s then (1 : ℝ) else 0) *
      (S.trace * μ l + 2 * (S *ᵥ μ.ofLp) l + ‖μ‖ ^ 2 * μ l))) =
      S j k * (S.trace * μ l + 2 * (S *ᵥ μ.ofLp) l + ‖μ‖ ^ 2 * μ l) := by
    rw [Fintype.sum_eq_single k (fun s hs ↦ by simp [Ne.symm hs])]; simp
  have hs3 : (∑ s : Fin p, S j s * ((if l = s then (1 : ℝ) else 0) *
      (S.trace * μ k + 2 * (S *ᵥ μ.ofLp) k + ‖μ‖ ^ 2 * μ k))) =
      S j l * (S.trace * μ k + 2 * (S *ᵥ μ.ofLp) k + ‖μ‖ ^ 2 * μ k) := by
    rw [Fintype.sum_eq_single l (fun s hs ↦ by simp [Ne.symm hs])]; simp
  have hs1 : (∑ s : Fin p, S j s *
      (2 * (S k l * μ s + S s k * μ l + S s l * μ k + μ s * μ k * μ l))) =
      2 * (S k l * (S *ᵥ μ.ofLp) j + (S ^ 2) k j * μ l + (S ^ 2) l j * μ k +
        μ k * μ l * (S *ᵥ μ.ofLp) j) := by
    have hS2k : (S ^ 2) k j = ∑ s : Fin p, S j s * S s k := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply k s, hsymm.apply s j, mul_comm]
    have hS2l : (S ^ 2) l j = ∑ s : Fin p, S j s * S s l := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply l s, hsymm.apply s j, mul_comm]
    rw [hS2k, hS2l]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hsum_eq : ∑ x : Fin p,
        S j x * (2 * (S k l * μ x + S x k * μ l + S x l * μ k + μ x * μ k * μ l)) =
        ∑ x : Fin p, (2 * S k l * (S j x * μ x) + 2 * μ l * (S j x * S x k) +
          2 * μ k * (S j x * S x l) + 2 * μ k * μ l * (S j x * μ x)) :=
      Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]; ring
  simp only [mul_add, Finset.sum_add_distrib] at hs1 hs2 hs3 ⊢
  rw [hs1, hs2, hs3]; ring

/-- Fifth moment $\mathrm{E}[\|\mathbf{y}\|^4 y_i]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_pow_four_mul_eval_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i : Fin p) : ∫ y, ‖y‖ ^ 4 * y i ∂(multivariateGaussian μ S) =
      (∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S)) * μ i +
        4 * S.trace * (S *ᵥ μ.ofLp) i + 8 * (S ^ 2 *ᵥ μ.ofLp) i +
        4 * ‖μ‖ ^ 2 * (S *ᵥ μ.ofLp) i := by
  have hlhs : (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 4 * y i) =
      fun y ↦ y i * MvPolynomial.eval y.ofLp (normSqMvPoly p ^ 2) := by
    ext y; rw [MvPolynomial.eval_pow, eval_normSqMvPoly]; ring
  rw [hlhs, integral_eval_mul_mvPolynomial_multivariateGaussian μ hS i]
  have hev4 : (∫ y, MvPolynomial.eval y.ofLp (normSqMvPoly p ^ 2) ∂(multivariateGaussian μ S)) =
      ∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S) :=
    integral_congr_ae (.of_forall fun y ↦ by simp [eval_normSqMvPoly]; ring)
  rw [hev4]
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp (MvPolynomial.pderiv s (normSqMvPoly p ^ 2))
          ∂(multivariateGaussian μ S)) =
        4 * (S.trace * μ s + 2 * (S *ᵥ μ.ofLp) s + ‖μ‖ ^ 2 * μ s) := by
    have hpoly : MvPolynomial.pderiv s (normSqMvPoly p ^ 2) =
        4 * (normSqMvPoly p * MvPolynomial.X s) := by
      rw [sq, Derivation.leibniz, pderiv_normSqMvPoly, smul_eq_mul]
      calc normSqMvPoly p * (2 * MvPolynomial.X s) + normSqMvPoly p * (2 * MvPolynomial.X s)
          = (2 + 2) * (normSqMvPoly p * MvPolynomial.X s) := by ring
        _ = 4 * (normSqMvPoly p * MvPolynomial.X s) := by norm_num
    rw [hpoly]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_ofNat, eval_normSqMvPoly,
      MvPolynomial.eval_X, integral_const_mul,
      integral_norm_sq_mul_eval_multivariateGaussian μ hS s]
  simp_rw [hpd]
  have hS2 : (S ^ 2 *ᵥ μ.ofLp) i = ∑ s : Fin p, S i s * (S *ᵥ μ.ofLp) s := by
    rw [sq, ← Matrix.mulVec_mulVec]; rfl
  rw [hS2]; simp only [Matrix.mulVec, dotProduct]
  have hsum : (∑ s : Fin p, S i s * (4 * (S.trace * μ s + 2 * (∑ x, S s x * μ x) +
        ‖μ‖ ^ 2 * μ s))) =
      ∑ s : Fin p, (4 * S.trace * (S i s * μ s) + 8 * (S i s * ∑ x, S s x * μ x) +
        4 * ‖μ‖ ^ 2 * (S i s * μ s)) := Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]; ring

/-- Sixth moment $\mathrm{E}[\|\mathbf{y}\|^4 y_i y_j]$ under `multivariateGaussian μ S`. -/
theorem integral_norm_pow_four_mul_mul_multivariateGaussian {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (i j : Fin p) : ∫ y, (‖y‖ ^ 2 * y i) * (‖y‖ ^ 2 * y j) ∂(multivariateGaussian μ S) =
      ((4 * S.trace) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
        (8 : ℝ) • (S ^ 2 * Matrix.vecMulVec μ.ofLp μ.ofLp) +
        (4 * ‖μ‖ ^ 2) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
        (4 : ℝ) •
          ((S.trace • S + (2 : ℝ) • S ^ 2 +
              (2 : ℝ) • (Matrix.vecMulVec μ.ofLp μ.ofLp * S) +
              S.trace • Matrix.vecMulVec μ.ofLp μ.ofLp +
              (2 : ℝ) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
              ‖μ‖ ^ 2 • Matrix.vecMulVec μ.ofLp μ.ofLp +
              ‖μ‖ ^ 2 • S) * S) +
        (2 * (S ^ 2).trace + S.trace ^ 2 + 2 * S.trace * ‖μ‖ ^ 2 +
            4 * (μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp)) + ‖μ‖ ^ 4) •
          (S + Matrix.vecMulVec μ.ofLp μ.ofLp)) i j := by
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hlhs : (fun y : EuclideanSpace ℝ (Fin p) ↦ (‖y‖ ^ 2 * y i) * (‖y‖ ^ 2 * y j)) =
      fun y ↦ y j * MvPolynomial.eval y.ofLp (normSqMvPoly p ^ 2 * MvPolynomial.X i) := by
    ext y; rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, eval_normSqMvPoly, MvPolynomial.eval_X]
    ring
  rw [hlhs, integral_eval_mul_mvPolynomial_multivariateGaussian μ hS j]
  have hev5 : (∫ y, MvPolynomial.eval y.ofLp (normSqMvPoly p ^ 2 * MvPolynomial.X i)
        ∂(multivariateGaussian μ S)) =
      (∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S)) * μ i +
        4 * S.trace * (S *ᵥ μ.ofLp) i + 8 * (S ^ 2 *ᵥ μ.ofLp) i +
        4 * ‖μ‖ ^ 2 * (S *ᵥ μ.ofLp) i := by
    rw [← integral_norm_pow_four_mul_eval_multivariateGaussian μ hS i]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_pow, eval_normSqMvPoly,
        MvPolynomial.eval_X]; ring)
  rw [hev5]
  let M4 : Matrix (Fin p) (Fin p) ℝ :=
    S.trace • S + (2 : ℝ) • S ^ 2 + (2 : ℝ) • (Matrix.vecMulVec μ.ofLp μ.ofLp * S) +
      S.trace • Matrix.vecMulVec μ.ofLp μ.ofLp + (2 : ℝ) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
      ‖μ‖ ^ 2 • Matrix.vecMulVec μ.ofLp μ.ofLp + ‖μ‖ ^ 2 • S
  have hM4 (r s : Fin p) : ∫ y, y r * (‖y‖ ^ 2 * y s) ∂(multivariateGaussian μ S) = M4 r s := by
    rw [integral_norm_sq_mul_mul_multivariateGaussian μ hS r s]
    dsimp only [M4]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hpd (s : Fin p) :
      (∫ y, MvPolynomial.eval y.ofLp (MvPolynomial.pderiv s (normSqMvPoly p ^ 2 * MvPolynomial.X i))
          ∂(multivariateGaussian μ S)) =
        4 * M4 i s + (if i = s then 1 else 0) * ∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S) := by
    have hi1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ 4 * (y i * (‖y‖ ^ 2 * y s)))
        (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S
        (4 * (MvPolynomial.X i * (normSqMvPoly p * MvPolynomial.X s)))
        fun y ↦ by simp [eval_normSqMvPoly]
    have hi2 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        (if i = s then (1 : ℝ) else 0) * ‖y‖ ^ 4) (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S
        (MvPolynomial.C (if i = s then 1 else 0) * normSqMvPoly p ^ 2)
        fun y ↦ by by_cases his : i = s <;> simp [his]
                   ring
    have hrew_s : (fun y : EuclideanSpace ℝ (Fin p) ↦ MvPolynomial.eval y.ofLp
          (MvPolynomial.pderiv s (normSqMvPoly p ^ 2 * MvPolynomial.X i))) =
        fun y ↦ 4 * (y i * (‖y‖ ^ 2 * y s)) + (if i = s then (1 : ℝ) else 0) * ‖y‖ ^ 4 := by
      ext y
      simp only [Derivation.leibniz, sq, pderiv_normSqMvPoly, MvPolynomial.pderiv_X,
        Pi.single_apply, smul_eq_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul,
        MvPolynomial.eval_ofNat, MvPolynomial.eval_X, eval_normSqMvPoly]
      by_cases his : i = s <;> simp [his] <;> ring
    rw [hrew_s, integral_add hi1 hi2, integral_const_mul, integral_const_mul, hM4 i s]
  simp_rw [hpd, mul_add, Finset.sum_add_distrib]
  have hs2 : (∑ s : Fin p, S j s *
      ((if i = s then (1 : ℝ) else 0) * ∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S))) =
      S i j * ∫ y, ‖y‖ ^ 4 ∂(multivariateGaussian μ S) := by
    rw [Fintype.sum_eq_single i (fun s hs ↦ by simp [Ne.symm hs])]; simp [hsymm.apply j i]
  have hs1 : (∑ s : Fin p, S j s * (4 * M4 i s)) = 4 * (M4 * S) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply j s]; ring
  have hSmv : (S * Matrix.vecMulVec μ.ofLp μ.ofLp) i j = (S *ᵥ μ.ofLp) i * μ j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hS2mv : (S ^ 2 * Matrix.vecMulVec μ.ofLp μ.ofLp) i j = (S ^ 2 *ᵥ μ.ofLp) i * μ j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hs1, hs2, integral_norm_pow_four_multivariateGaussian μ hS]
  change _ = ((4 * S.trace) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) +
    (8 : ℝ) • (S ^ 2 * Matrix.vecMulVec μ.ofLp μ.ofLp) +
    (4 * ‖μ‖ ^ 2) • (S * Matrix.vecMulVec μ.ofLp μ.ofLp) + (4 : ℝ) • (M4 * S) +
    (2 * (S ^ 2).trace + S.trace ^ 2 + 2 * S.trace * ‖μ‖ ^ 2 +
        4 * (μ.ofLp ⬝ᵥ (S *ᵥ μ.ofLp)) + ‖μ‖ ^ 4) •
      (S + Matrix.vecMulVec μ.ofLp μ.ofLp)) i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hSmv, hS2mv,
    smul_eq_mul]
  ring

end Papers.arxiv_2508_02412
