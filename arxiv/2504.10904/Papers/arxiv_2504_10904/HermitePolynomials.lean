module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Yao, Mingnan Zhao, "A Pseudorandom
   Generator for Functions of Low-Degree Polynomial Threshold Functions", arXiv:2504.10904,
   https://arxiv.org/abs/2504.10904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10904.Defs
public import CslibFrontier.Foundations.Probability.Gaussian.Hermite
public import CslibFrontier.Foundations.Probability.Gaussian.HermiteExpansion
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hermite Expansions, Shifted Polynomials, and Perturbation Bounds

Formalizes the Hermite expansion and low-degree polynomial perturbation preliminaries of
`arXiv:2504.10904`:

* Gaussian integrability and `L^p` membership of multivariate polynomials
  (`integrable_eval_stdGaussPi`, `memLp_eval_stdGaussPi`).
* Semantic API for `smoothedPoly`: evaluation as Gaussian expectation (`eval_smoothedPoly`),
  degree bound (`totalDegree_smoothedPoly_le`), commutation with partial derivatives
  (`mvPolyPDeriv_smoothedPoly`), and identification with `gaussianNoiseOp`.
* Exact finite Hermite expansion of multivariate polynomials (`eval_eq_sum_hermiteCoeff`) and
  Parseval identity (`gaussL2Norm_sq_eq_sum_hermiteCoeff_sq`).
* **Lemma 2.5** (`lem_expanding`, Lemma 16 of [KM22], `preliminary.tex:89-96`): Hermite expansion of
  `y ↦ p(x + √λ y)` in terms of partial derivatives of `φ(x) = 𝔼_y[p(x + √λ y)]`.
* **Lemma 2.8** (`lem_close`, Lemma 22 of [Kan11b], `preliminary.tex:121-126`): Lipschitz-type
  perturbation bound `|p(x) - p(x')| ≤ δ · n^(d/2) · (12 B)^d` for `‖p‖₂ = 1`, `‖x‖_∞ ≤ B`,
  `‖x - x'‖_∞ ≤ δ < 1`.
-/

public section

open MeasureTheory ProbabilityTheory MvPolynomial Polynomial Finset Real
open scoped BigOperators ENNReal NNReal Nat

namespace Papers.arxiv_2504_10904

/-! ### 1. Gaussian Integrability of Multivariate Polynomials -/

theorem integrable_abs_pow_gaussianReal (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) (gaussianReal 0 1) := by
  have hdom : Integrable (fun t : ℝ ↦ (1 : ℝ) + t ^ (2 * k)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).add (TauCeti.integrable_pow_gaussianReal 0 1 (2 * k))
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) k)]
  by_cases ht : |t| ≤ 1
  · calc |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      _ ≤ 1 + t ^ (2 * k) := le_add_of_nonneg_right (by rw [pow_mul]; positivity)
  · have h1 : 1 ≤ |t| := le_of_not_ge ht
    have hpow : |t| ^ k ≤ |t| ^ (2 * k) := pow_le_pow_right₀ h1 (by omega)
    have hsq : |t| ^ (2 * k) = t ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
    linarith

theorem integrable_prod_pow_stdGaussPi {n : ℕ} (s : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (x i) ^ (s i)) (stdGaussPi n) := by
  rw [stdGaussPi_eq_pi]
  exact MeasureTheory.Integrable.fintype_prod
    (f := fun (i : Fin n) (t : ℝ) ↦ t ^ (s i))
    (fun i ↦ TauCeti.integrable_pow_gaussianReal 0 1 (s i))

theorem integral_prod_pow_stdGaussPi {n : ℕ} (s : Fin n → ℕ) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (x i) ^ (s i)) ∂stdGaussPi n =
      ∏ i : Fin n, ∫ t : ℝ, t ^ (s i) ∂gaussianReal 0 1 := by
  rw [stdGaussPi_eq_pi]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (t : ℝ) ↦ t ^ (s i))

theorem integrable_eval_stdGaussPi {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) (stdGaussPi n) := by
  have h : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ s ∈ p.support, p.coeff s * ∏ i : Fin n, (x i) ^ (s i) := by
    ext x
    rw [MvPolynomial.eval_eq']
  rw [h]
  refine MeasureTheory.integrable_finsetSum p.support fun s _ ↦ ?_
  exact (integrable_prod_pow_stdGaussPi fun i ↦ s i).const_mul (p.coeff s)

theorem integrable_abs_eval_pow_stdGaussPi {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ ↦ |MvPolynomial.eval x p| ^ k) (stdGaussPi n) := by
  have hdom : Integrable (fun x : Fin n → ℝ ↦ (1 : ℝ) + MvPolynomial.eval x (p ^ (2 * k)))
      (stdGaussPi n) :=
    (integrable_const (1 : ℝ)).add (integrable_eval_stdGaussPi (p ^ (2 * k)))
  refine hdom.mono' ((MvPolynomial.continuous_eval p).abs.pow k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) k), map_pow]
  by_cases hx : |MvPolynomial.eval x p| ≤ 1
  · calc |MvPolynomial.eval x p| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
      _ ≤ 1 + (MvPolynomial.eval x p) ^ (2 * k) :=
          le_add_of_nonneg_right (by rw [pow_mul]; positivity)
  · have h1 : 1 ≤ |MvPolynomial.eval x p| := le_of_not_ge hx
    have hpow : |MvPolynomial.eval x p| ^ k ≤ |MvPolynomial.eval x p| ^ (2 * k) :=
      pow_le_pow_right₀ h1 (by omega)
    have hsq : |MvPolynomial.eval x p| ^ (2 * k) = (MvPolynomial.eval x p) ^ (2 * k) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    linarith

theorem memLp_eval_stdGaussPi {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) q (stdGaussPi n) := by
  by_cases hq0 : q = 0
  · subst hq0
    exact memLp_zero_iff_aestronglyMeasurable.mpr
      (MvPolynomial.continuous_eval p).aestronglyMeasurable
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q ≤ (k : ℝ≥0∞) := by
      refine ⟨Nat.ceil q.toReal + 1, ?_⟩
      have h2 : q.toReal ≤ ((Nat.ceil q.toReal + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil q.toReal]
      calc q = ENNReal.ofReal q.toReal := (ENNReal.ofReal_toReal hq).symm
        _ ≤ ENNReal.ofReal ((Nat.ceil q.toReal + 1 : ℕ) : ℝ) := ENNReal.ofReal_le_ofReal h2
        _ = ((Nat.ceil q.toReal + 1 : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
    have hmem_k : MemLp (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) (k : ℝ≥0∞) (stdGaussPi n) := by
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.cast_zero]
        exact memLp_zero_iff_aestronglyMeasurable.mpr
          (MvPolynomial.continuous_eval p).aestronglyMeasurable
      · rw [memLp_iff]
        rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast hk0)
          (ENNReal.natCast_ne_top k) (MvPolynomial.continuous_eval p).aestronglyMeasurable]
        have hint := (integrable_abs_eval_pow_stdGaussPi p k).hasFiniteIntegral
        rw [HasFiniteIntegral] at hint
        refine lt_of_eq_of_lt ?_ hint
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.toReal_natCast, Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal (by positivity), ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (abs_nonneg _)]
    exact hmem_k.mono_exponent hk

/-! ### 2. Semantic API for `smoothedPoly` and `polyShift` -/

theorem totalDegree_polyShift_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (lam : ℝ) :
    (polyShift p x lam).totalDegree ≤ p.totalDegree := by
  rw [polyShift_eq_aeval]
  have hdeg : ∀ i : Fin n,
      (MvPolynomial.C (x i) + MvPolynomial.C (Real.sqrt lam) * MvPolynomial.X i :
        MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, ((MvPolynomial.C (x i) + MvPolynomial.C (Real.sqrt lam) *
          MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ s i).totalDegree
      ≤ ∑ i : Fin n, s i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (s i) (hdeg i))
    _ = s.sum fun _ e ↦ e := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

theorem eval_smoothedPoly {n : ℕ} (lam : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (smoothedPoly lam p) =
      ∫ y : Fin n → ℝ, MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p ∂stdGaussPi n := by
  have hexp : ∀ y : Fin n → ℝ,
      MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p =
        ∑ s ∈ p.support, p.coeff s * ∏ i : Fin n,
          ∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r * (x i) ^ (s i - r)) * (y i) ^ r := by
    intro y
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm (x i) (Real.sqrt lam * y i), add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow]; ring
  simp_rw [hexp]
  rw [MeasureTheory.integral_finsetSum]
  · rw [smoothedPoly_eq_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_pow,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hprod := MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (f := fun (i : Fin n) (t : ℝ) ↦
        ∑ r ∈ Finset.range (s i + 1),
          ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r * (x i) ^ (s i - r)) * t ^ r)
    change _ = ∫ y : Fin n → ℝ, ∏ i : Fin n, _ ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    rw [hprod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul]; ring
    · intro r _
      exact (TauCeti.integrable_pow_gaussianReal 0 1 r).const_mul _
  · intro s _
    refine Integrable.const_mul ?_ (p.coeff s)
    rw [stdGaussPi_eq_pi]
    refine MeasureTheory.Integrable.fintype_prod
      (f := fun (i : Fin n) (t : ℝ) ↦
        ∑ r ∈ Finset.range (s i + 1),
          ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r * (x i) ^ (s i - r)) * t ^ r)
      fun i ↦ ?_
    exact MeasureTheory.integrable_finsetSum _ fun r _ ↦
      (TauCeti.integrable_pow_gaussianReal 0 1 r).const_mul _

theorem eval_smoothedPoly_eq_gaussianNoiseOp {n : ℕ} {lam : ℝ} (h1 : lam < 1)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (smoothedPoly lam p) =
      gaussianNoiseOp (Real.sqrt (1 - lam)) (fun z ↦ MvPolynomial.eval z p)
        (fun i ↦ x i / Real.sqrt (1 - lam)) := by
  rw [eval_smoothedPoly, gaussianNoiseOp]
  simp_rw [stdGaussPi_eq_pi]
  have hpos : 0 < 1 - lam := sub_pos.mpr h1
  have hsq : Real.sqrt (1 - lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1sub : 1 - (Real.sqrt (1 - lam)) ^ 2 = lam := by
    rw [Real.sq_sqrt hpos.le]; ring
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hvec : (fun i : Fin n ↦ x i + Real.sqrt lam * y i) =
      fun i : Fin n ↦
        Real.sqrt (1 - lam) * (x i / Real.sqrt (1 - lam)) +
          Real.sqrt (1 - Real.sqrt (1 - lam) ^ 2) * y i := by
    funext i
    rw [h1sub, mul_div_cancel₀ _ hsq]
  rw [hvec]

theorem totalDegree_smoothedPoly_le {n : ℕ} (lam : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (smoothedPoly lam p).totalDegree ≤ p.totalDegree := by
  rw [smoothedPoly_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin n, (∑ r ∈ Finset.range (s i + 1),
          MvPolynomial.C ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
            (∫ t : ℝ, t ^ r ∂gaussianReal 0 1)) * (MvPolynomial.X i) ^ (s i - r)).totalDegree
      ≤ ∑ i : Fin n, s i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr ↦ ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp only [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        simp only [MvPolynomial.totalDegree_X, mul_one]
        omega
    _ = s.sum fun _ e ↦ e := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

private theorem smoothedPoly_add {n : ℕ} (lam : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    smoothedPoly lam (p + q) = smoothedPoly lam p + smoothedPoly lam q := by
  apply MvPolynomial.funext
  intro x
  rw [map_add, eval_smoothedPoly, eval_smoothedPoly, eval_smoothedPoly]
  simp_rw [map_add]
  have hp : Integrable (fun y ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p)
      (stdGaussPi n) := by
    simpa only [← eval_polyShift] using integrable_eval_stdGaussPi (polyShift p x lam)
  have hq : Integrable (fun y ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) q)
      (stdGaussPi n) := by
    simpa only [← eval_polyShift] using integrable_eval_stdGaussPi (polyShift q x lam)
  exact integral_add hp hq

private theorem smoothedPoly_smul {n : ℕ} (lam : ℝ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    smoothedPoly lam (c • p) = c • smoothedPoly lam p := by
  apply MvPolynomial.funext
  intro x
  conv_rhs => rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [eval_smoothedPoly, eval_smoothedPoly, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private theorem pderiv_smoothedPoly {n : ℕ} (lam : ℝ) (j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv j (smoothedPoly lam p) = smoothedPoly lam (MvPolynomial.pderiv j p) := by
  apply MvPolynomial.funext
  intro x
  -- Compare via univariate derivative of `t ↦ eval (update x j t) (smoothedPoly lam p)`.
  have hLHS : MvPolynomial.eval x (MvPolynomial.pderiv j (smoothedPoly lam p)) =
      deriv (fun t ↦ MvPolynomial.eval (Function.update x j t) (smoothedPoly lam p)) (x j) := by
    -- Direct coordinate derivative of a multivariate polynomial
    have hd : ∀ q : MvPolynomial (Fin n) ℝ,
        HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update x j t) q)
          (MvPolynomial.eval x (MvPolynomial.pderiv j q)) (x j) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simpa using hasDerivAt_const (x j) a
      | add q₁ q₂ h₁ h₂ => simpa only [map_add] using h₁.fun_add h₂
      | mul_X q i hq =>
        by_cases hij : i = j
        · subst hij
          simpa only [map_mul, MvPolynomial.eval_X, Function.update_self, pderiv_mul, pderiv_X_self,
            map_add, map_one, Function.update_eq_self, mul_one] using
            hq.fun_mul (hasDerivAt_id' (x i))
        · simpa only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hij, pderiv_mul,
            pderiv_X_of_ne hij, map_add, map_zero, mul_zero, add_zero] using
            hq.fun_mul (hasDerivAt_const (x j) (x i))
    exact (hd (smoothedPoly lam p)).deriv.symm
  rw [hLHS, eval_smoothedPoly]
  -- Expand the integral as a finite sum of polynomials in `t` so differentiation commutes.
  have hfun : (fun t ↦ MvPolynomial.eval (Function.update x j t) (smoothedPoly lam p)) =
      fun t ↦ ∑ s ∈ p.support, p.coeff s *
        (∏ i ∈ Finset.univ.erase j,
          ∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
              (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * (x i) ^ (s i - r)) *
        (∑ r ∈ Finset.range (s j + 1),
          ((Nat.choose (s j) r : ℝ) * (Real.sqrt lam) ^ r *
            (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * t ^ (s j - r)) := by
    ext t
    rw [smoothedPoly_eq_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_pow,
      MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have herase : ∏ i ∈ Finset.univ.erase j,
        (∑ r ∈ Finset.range (s i + 1),
          ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
            (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * (Function.update x j t i) ^ (s i - r)) =
        ∏ i ∈ Finset.univ.erase j,
          (∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
              (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * (x i) ^ (s i - r)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
    rw [herase, Function.update_self]; ring
  rw [hfun]
  have hderiv : HasDerivAt
      (fun t ↦ ∑ s ∈ p.support, p.coeff s *
        (∏ i ∈ Finset.univ.erase j,
          ∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
              (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * (x i) ^ (s i - r)) *
        (∑ r ∈ Finset.range (s j + 1),
          ((Nat.choose (s j) r : ℝ) * (Real.sqrt lam) ^ r *
            (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * t ^ (s j - r)))
      (∑ s ∈ p.support, p.coeff s *
        (∏ i ∈ Finset.univ.erase j,
          ∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r *
              (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * (x i) ^ (s i - r)) *
        (∑ r ∈ Finset.range (s j + 1),
          ((Nat.choose (s j) r : ℝ) * (Real.sqrt lam) ^ r *
            (∫ u : ℝ, u ^ r ∂gaussianReal 0 1)) * ((s j - r : ℕ) * (x j) ^ (s j - r - 1))))
      (x j) := by
    refine HasDerivAt.fun_sum fun s _ ↦ ?_
    refine HasDerivAt.const_mul _ ?_
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    exact (hasDerivAt_pow (s j - r) (x j)).const_mul _
  rw [hderiv.deriv]
  -- Now compare termwise with `∫ y, eval (x + √λ y) (pderiv j p)`.
  have hrhs_fn : ∀ y : Fin n → ℝ,
      MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) (MvPolynomial.pderiv j p) =
        ∑ s ∈ p.support, p.coeff s *
          (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
          ((s j : ℝ) * (x j + Real.sqrt lam * y j) ^ (s j - 1)) := by
    intro y
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, MvPolynomial.pderiv_monomial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    by_cases hsj : s j = 0
    · simp [hsj]
    · have hprod : (s - Finsupp.single j 1).prod (fun i e ↦ (x i + Real.sqrt lam * y i) ^ e) =
          (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
            (x j + Real.sqrt lam * y j) ^ (s j - 1) := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]
        · simp [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [hprod]; ring
  simp_rw [hrhs_fn]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    have hfactor : ∫ y : Fin n → ℝ,
        (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
          ((s j : ℝ) * (x j + Real.sqrt lam * y j) ^ (s j - 1)) ∂stdGaussPi n =
        (∏ i ∈ Finset.univ.erase j,
          ∫ u : ℝ, (x i + Real.sqrt lam * u) ^ (s i) ∂gaussianReal 0 1) *
        (∫ u : ℝ, (s j : ℝ) * (x j + Real.sqrt lam * u) ^ (s j - 1) ∂gaussianReal 0 1) := by
      let f : Fin n → ℝ → ℝ := fun i u ↦
        if i = j then (s j : ℝ) * (x j + Real.sqrt lam * u) ^ (s j - 1)
        else (x i + Real.sqrt lam * u) ^ (s i)
      have heq : ∀ y : Fin n → ℝ,
          (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
            ((s j : ℝ) * (x j + Real.sqrt lam * y j) ^ (s j - 1)) = ∏ i : Fin n, f i (y i) := by
        intro y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        · simp [f]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [f, Finset.ne_of_mem_erase hi]
      simp_rw [heq]
      rw [stdGaussPi_eq_pi]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (f := f),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [f, Finset.ne_of_mem_erase hi]
      · simp [f]
    rw [hfactor]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hexp : ∀ u : ℝ, (x i + Real.sqrt lam * u) ^ (s i) =
          ∑ r ∈ Finset.range (s i + 1),
            ((Nat.choose (s i) r : ℝ) * (Real.sqrt lam) ^ r * (x i) ^ (s i - r)) * u ^ r := by
        intro u
        rw [add_comm (x i), add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow]; ring
      simp_rw [hexp]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul]; ring
      · intro r _; exact (TauCeti.integrable_pow_gaussianReal 0 1 r).const_mul _
    · by_cases hsj : s j = 0
      · simp [hsj]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hsj
        rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hexp : ∀ u : ℝ, ((m + 1 : ℕ) : ℝ) * (x j + Real.sqrt lam * u) ^ m =
            ∑ r ∈ Finset.range (m + 1),
              (((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) * (Real.sqrt lam) ^ r *
                (x j) ^ (m - r)) * u ^ r := by
          intro u
          rw [add_comm (x j), add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow]; ring
        simp_rw [hexp]
        rw [MeasureTheory.integral_finsetSum]
        · rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [integral_const_mul]
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : m + 1 - r - 1 = m - r := by omega
          have hchoose : (m + 1 - r) * Nat.choose (m + 1) r = (m + 1) * Nat.choose m r := by
            have h1 := Nat.choose_mul_factorial_mul_factorial hrm
            have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m + 1)
            have hfac_sub : (m + 1 - r)! = (m + 1 - r) * (m - r)! := by
              rw [show m + 1 - r = (m - r) + 1 by omega, Nat.factorial_succ]
            have hpos : 0 < r ! * (m - r)! :=
              Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (m - r))
            refine Nat.eq_of_mul_eq_mul_right hpos ?_
            calc (m + 1 - r) * (m + 1).choose r * (r ! * (m - r)!)
                = (m + 1).choose r * r ! * ((m + 1 - r) * (m - r)!) := by ring
              _ = (m + 1).choose r * r ! * (m + 1 - r)! := by rw [hfac_sub]
              _ = (m + 1)! := h2
              _ = (m + 1) * m ! := Nat.factorial_succ m
              _ = (m + 1) * (m.choose r * r ! * (m - r)!) := by rw [h1]
              _ = (m + 1) * m.choose r * (r ! * (m - r)!) := by ring
          rw [hsub]
          have hchooseR : ((m + 1 - r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) := by exact_mod_cast hchoose
          have hlhs : ((Nat.choose (m + 1) r : ℝ) *
                ((Real.sqrt lam) ^ r * ((∫ u : ℝ, u ^ r ∂gaussianReal 0 1) *
                  ((m + 1 - r : ℕ) * (x j) ^ (m - r))))) =
              ((m + 1 - r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                ((Real.sqrt lam) ^ r * (∫ u : ℝ, u ^ r ∂gaussianReal 0 1) *
                  (x j) ^ (m - r)) := by
            ring
          rw [hlhs, hchooseR]
          ring
        · intro r _; exact (TauCeti.integrable_pow_gaussianReal 0 1 r).const_mul _
  · intro s _
    have hf : Integrable (fun y : Fin n → ℝ ↦
        (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
          ((s j : ℝ) * (x j + Real.sqrt lam * y j) ^ (s j - 1))) (stdGaussPi n) := by
      let f : Fin n → ℝ → ℝ := fun i u ↦
        if i = j then (s j : ℝ) * (x j + Real.sqrt lam * u) ^ (s j - 1)
        else (x i + Real.sqrt lam * u) ^ (s i)
      have heq : (fun y : Fin n → ℝ ↦
          (∏ i ∈ Finset.univ.erase j, (x i + Real.sqrt lam * y i) ^ (s i)) *
            ((s j : ℝ) * (x j + Real.sqrt lam * y j) ^ (s j - 1))) =
          fun y ↦ ∏ i : Fin n, f i (y i) := by
        ext y
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        · simp [f]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [f, Finset.ne_of_mem_erase hi]
      rw [heq]
      rw [stdGaussPi_eq_pi]
      refine MeasureTheory.Integrable.fintype_prod fun i ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [f, ↓reduceIte]
        have hpoly : (fun u : ℝ ↦ (s i : ℝ) * (x i + Real.sqrt lam * u) ^ (s i - 1)) =
            fun u ↦ (Polynomial.C (s i : ℝ) *
              (Polynomial.C (x i) + Polynomial.C (Real.sqrt lam) * Polynomial.X) ^
                (s i - 1)).eval u := by
          ext u; simp
        rw [hpoly]
        exact (TauCeti.memLp_two_eval_gaussianReal 0 1 _).integrable one_le_two
      · simp only [f, hij, ↓reduceIte]
        have hpoly : (fun u : ℝ ↦ (x i + Real.sqrt lam * u) ^ (s i)) =
            fun u ↦ ((Polynomial.C (x i) +
              Polynomial.C (Real.sqrt lam) * Polynomial.X) ^ (s i)).eval u := by
          ext u; simp
        rw [hpoly]
        exact (TauCeti.memLp_two_eval_gaussianReal 0 1 _).integrable one_le_two
    simpa [mul_assoc] using hf.const_mul (p.coeff s)

theorem mvPolyPDeriv_smoothedPoly {n : ℕ} (lam : ℝ) (α : Fin n → ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvPolyPDeriv α (smoothedPoly lam p) = smoothedPoly lam (mvPolyPDeriv α p) := by
  rw [mvPolyPDeriv_eq_foldl, mvPolyPDeriv_eq_foldl]
  have h : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (smoothedPoly lam q) =
        smoothedPoly lam (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) q) := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons a l ih =>
      intro q
      simp only [List.foldl_cons]
      have hiter : ∀ k (r : MvPolynomial (Fin n) ℝ),
          (MvPolynomial.pderiv a)^[k] (smoothedPoly lam r) =
            smoothedPoly lam ((MvPolynomial.pderiv a)^[k] r) := by
        intro k
        induction k with
        | zero => intro r; rfl
        | succ k ihk =>
          intro r
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk, pderiv_smoothedPoly]
      rw [hiter, ih]
  exact h (List.finRange n) p

/-! ### 3. Multivariate Hermite Expansion and Lemma 2.5 (`lem:expanding`) -/

private theorem exists_univariate_hermite_decomp (q : ℝ[X]) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      q.eval x = ∑ k ∈ Finset.range (q.natDegree + 1), c k * normalizedHermite k x := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    by_cases hq0 : q = 0
    · subst hq0
      refine ⟨fun _ ↦ 0, fun x ↦ by simp⟩
    · let a := q.leadingCoeff * Real.sqrt (d ! : ℝ)
      let H_d : ℝ[X] := (Polynomial.hermite d).map (algebraMap ℤ ℝ)
      have hHd_deg : H_d.natDegree = d := by
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
          Polynomial.natDegree_hermite]
      have hHd_monic : H_d.Monic := (Polynomial.hermite_monic d).map _
      let r : ℝ[X] := q - Polynomial.C q.leadingCoeff * H_d
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨fun k ↦ if k = 0 then q.coeff 0 else 0, fun x ↦ ?_⟩
        rw [Finset.sum_range_one]
        simp only [↓reduceIte, normalizedHermite_zero, mul_one]
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        rw [Polynomial.eval_C]
      · have hr_lt : r.natDegree < d := by
          have hdeg_le : r.natDegree ≤ d := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hd) ?_)
            refine (Polynomial.natDegree_mul_le).trans ?_
            simp [hHd_deg]
          have hcoeff_d : r.coeff d = 0 := by
            simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            have h1 : q.coeff d = q.leadingCoeff := by rw [← hd]; rfl
            have h2 : H_d.coeff d = 1 := by rw [← hHd_deg]; exact hHd_monic.leadingCoeff
            rw [h1, h2, mul_one, sub_self]
          by_contra hge
          have hdeq : r.natDegree = d := le_antisymm hdeg_le (not_lt.mp hge)
          have hr0 : r ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hdeq; exact hd0 hdeq.symm
          exact Polynomial.leadingCoeff_ne_zero.mpr hr0
            (by rw [Polynomial.leadingCoeff, hdeq, hcoeff_d])
        obtain ⟨c', hc'⟩ := ih r.natDegree hr_lt r rfl
        refine ⟨fun k ↦ if k = d then a else if k ≤ r.natDegree then c' k else 0, fun x ↦ ?_⟩
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        have hsum_prev : ∑ k ∈ Finset.range d,
            (if k = d then a else if k ≤ r.natDegree then c' k else 0) * normalizedHermite k x =
            r.eval x := by
          rw [hc' x]
          have hsub : Finset.range (r.natDegree + 1) ⊆ Finset.range d :=
            Finset.range_mono (Nat.succ_le_of_lt hr_lt)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkle : k ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hne : k ≠ d := by omega
            simp [hne, hkle]
          · intro k hk hnot
            have hne : k ≠ d := ne_of_lt (Finset.mem_range.mp hk)
            have hgt : ¬ (k ≤ r.natDegree) := by
              intro hle; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
            simp [hne, hgt]
        rw [hsum_prev]
        have hHd_eval : a * normalizedHermite d x = q.leadingCoeff * H_d.eval x := by
          rw [normalizedHermite_def, ← Polynomial.eval_map_algebraMap]
          have hpos : Real.sqrt (d ! : ℝ) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d))
          dsimp only [a, H_d]
          field_simp [hpos]
        rw [hHd_eval]
        simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        ring

theorem eval_eq_sum_hermiteCoeff {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (y : Fin n → ℝ) :
    MvPolynomial.eval y p =
      ∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * multiHermite α y := by
  -- First show `eval · p` is a finite linear combination of `multiHermite α`
  -- with `|α| ≤ p.totalDegree`.
  have hex : ∃ c : (Fin n → ℕ) → ℝ, ∀ z : Fin n → ℝ,
      MvPolynomial.eval z p = ∑ α ∈ multiIndicesLe n p.totalDegree, c α * multiHermite α z := by
    have hmon : ∀ s : Fin n →₀ ℕ, s ∈ p.support →
        ∃ c_s : (Fin n → ℕ) → ℝ, ∀ z : Fin n → ℝ,
          (∏ i : Fin n, (z i) ^ (s i)) =
            ∑ α ∈ multiIndicesLe n p.totalDegree, c_s α * multiHermite α z := by
      intro s hs
      have h1d : ∀ i : Fin n, ∃ c_i : ℕ → ℝ, ∀ t : ℝ,
          t ^ (s i) = ∑ k ∈ Finset.range (s i + 1), c_i k * normalizedHermite k t := by
        intro i
        obtain ⟨ci, hci⟩ := exists_univariate_hermite_decomp (Polynomial.X ^ (s i) : ℝ[X])
        refine ⟨ci, fun t ↦ ?_⟩
        simpa [Polynomial.natDegree_X_pow] using hci t
      choose c_i hc_i using h1d
      let S : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n ↦ Finset.range (s i + 1)
      have hSsub : S ⊆ multiIndicesLe n p.totalDegree := by
        intro α hα
        rw [mem_multiIndicesLe]
        have hle : ∀ i : Fin n, α i ≤ s i := fun i ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hα) i))
        calc multiNorm α = ∑ i : Fin n, α i := rfl
          _ ≤ ∑ i : Fin n, s i := Finset.sum_le_sum fun i _ ↦ hle i
          _ = s.sum fun _ e ↦ e := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
      refine ⟨fun α ↦ if α ∈ S then ∏ i : Fin n, c_i i (α i) else 0, fun z ↦ ?_⟩
      have hexp : (∏ i : Fin n, (z i) ^ (s i)) =
          ∑ α ∈ S, (∏ i : Fin n, c_i i (α i)) * multiHermite α z := by
        have h1 : (∏ i : Fin n, (z i) ^ (s i)) =
            ∏ i : Fin n, ∑ k ∈ Finset.range (s i + 1), c_i i k * normalizedHermite k (z i) :=
          Finset.prod_congr rfl fun i _ ↦ hc_i i (z i)
        rw [h1, Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [multiHermite_def, Finset.prod_mul_distrib]
      rw [hexp, ← Finset.sum_subset hSsub]
      · refine Finset.sum_congr rfl fun α hα ↦ by simp [hα]
      · intro α _ hnot; simp [hnot]
    choose c_s hc_s using hmon
    refine ⟨fun α ↦ ∑ s ∈ p.support.attach, p.coeff s.1 * c_s s.1 s.2 α, fun z ↦ ?_⟩
    rw [MvPolynomial.eval_eq']
    have h1 : ∑ s ∈ p.support, p.coeff s * ∏ i : Fin n, (z i) ^ (s i) =
        ∑ s ∈ p.support.attach, p.coeff s.1 *
          ∑ α ∈ multiIndicesLe n p.totalDegree, c_s s.1 s.2 α * multiHermite α z := by
      rw [← Finset.sum_attach p.support]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hc_s s.1 s.2 z]
    rw [h1]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rcases hex with ⟨c, hc⟩
  rw [hc y]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  congr 1
  have hfun : (fun z ↦ MvPolynomial.eval z p) =
      fun z ↦ ∑ α ∈ multiIndicesLe n p.totalDegree, c α * multiHermite α z := funext hc
  rw [hfun, hermiteCoeff_sum_mul_multiHermite]
  simp [hβ]

theorem hermiteCoeff_eq_zero_of_totalDegree_lt {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {β : Fin n → ℕ} (hβ : p.totalDegree < multiNorm β) :
    hermiteCoeff (fun z ↦ MvPolynomial.eval z p) β = 0 := by
  have hfun : (fun z ↦ MvPolynomial.eval z p) =
      fun z ↦ ∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun w ↦ MvPolynomial.eval w p) α * multiHermite α z :=
    funext (eval_eq_sum_hermiteCoeff p)
  rw [hfun, hermiteCoeff_sum_mul_multiHermite]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have hne : α ≠ β := by
    intro h; subst h
    have := mem_multiIndicesLe.mp hα
    omega
  simp [hne]

theorem gaussL2Norm_sq_eq_sum_hermiteCoeff_sq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    gaussL2Norm p ^ 2 =
      ∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α ^ 2 := by
  rw [gaussL2Norm_sq]
  have hfun : ∀ z : Fin n → ℝ, (MvPolynomial.eval z p) ^ 2 =
      ∑ α ∈ multiIndicesLe n p.totalDegree, ∑ β ∈ multiIndicesLe n p.totalDegree,
        (hermiteCoeff (fun w ↦ MvPolynomial.eval w p) α *
          hermiteCoeff (fun w ↦ MvPolynomial.eval w p) β) *
        (multiHermite α z * multiHermite β z) := by
    intro z
    rw [eval_eq_sum_hermiteCoeff p z, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  simp_rw [hfun]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [MeasureTheory.integral_finsetSum]
    · simp_rw [integral_const_mul]
      have horth : ∀ β, ∫ z, multiHermite α z * multiHermite β z ∂stdGaussPi n =
          if α = β then 1 else 0 := fun β ↦ integral_multiHermite_mul_multiHermite α β
      simp_rw [horth]
      simp [hα, sq]
    · intro β _
      exact (integrable_multiHermite_mul α β).const_mul _
  · intro α _
    refine MeasureTheory.integrable_finsetSum _ fun β _ ↦ ?_
    exact (integrable_multiHermite_mul α β).const_mul _

private theorem integral_eval_mul_multiHermite_eq_pderiv {n : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (α : Fin n → ℕ) :
    ∫ y : Fin n → ℝ, MvPolynomial.eval y q * multiHermite α y ∂stdGaussPi n =
      (∫ y : Fin n → ℝ, MvPolynomial.eval y (mvPolyPDeriv α q) ∂stdGaussPi n) /
        Real.sqrt (multiFactorial α : ℝ) := by
  -- Prove monomial-by-monomial by linearity!
  have hmon : ∀ s : Fin n →₀ ℕ,
      ∫ y : Fin n → ℝ, (∏ i : Fin n, (y i) ^ (s i)) * multiHermite α y ∂stdGaussPi n =
        (∫ y : Fin n → ℝ, MvPolynomial.eval y (mvPolyPDeriv α (MvPolynomial.monomial s (1 : ℝ)))
          ∂stdGaussPi n) / Real.sqrt (multiFactorial α : ℝ) := by
    intro s
    -- Factor LHS as product of 1D integrals using `integral_eval_mul_aeval_hermite`!
    have hlhs : ∫ y : Fin n → ℝ, (∏ i : Fin n, (y i) ^ (s i)) * multiHermite α y ∂stdGaussPi n =
        ∏ i : Fin n,
          (∫ t : ℝ, (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval t ∂gaussianReal 0 1) /
            Real.sqrt ((α i)! : ℝ) := by
      have hfn : (fun y : Fin n → ℝ ↦ (∏ i : Fin n, (y i) ^ (s i)) * multiHermite α y) =
          fun y ↦ ∏ i : Fin n, (y i) ^ (s i) * normalizedHermite (α i) (y i) := by
        ext y; rw [multiHermite_def, ← Finset.prod_mul_distrib]
      rw [hfn]
      rw [stdGaussPi_eq_pi]
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin n) (t : ℝ) ↦ t ^ (s i) * normalizedHermite (α i) t)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp_rw [normalizedHermite_def, mul_div_assoc', integral_div]
      congr 1
      simpa using integral_eval_mul_aeval_hermite (Polynomial.X ^ (s i) : ℝ[X]) (α i)
    -- Compute `mvPolyPDeriv α (monomial s 1)` explicitly as a product of 1D iterated derivatives!
    have hpd_eval : ∀ y : Fin n → ℝ,
        MvPolynomial.eval y (mvPolyPDeriv α (MvPolynomial.monomial s (1 : ℝ))) =
          ∏ i : Fin n, (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval (y i) := by
      intro y
      have hfold : ∀ (l : List (Fin n)) (hl : l.Nodup),
          MvPolynomial.eval y
            (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc)
              (MvPolynomial.monomial s (1 : ℝ))) =
          (∏ i ∈ l.toFinset, (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval (y i)) *
            (∏ i ∈ Finset.univ \ l.toFinset, (y i) ^ (s i)) := by
        -- Easier: directly compute `(pderiv i)^[k] (monomial s c)`!
        intro l hl
        have hiter_mon : ∀ (i : Fin n) (k : ℕ) (m : Fin n →₀ ℕ) (c : ℝ),
            (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial m c) =
              MvPolynomial.monomial (m - Finsupp.single i k)
                (c * ((m i).descFactorial k : ℝ)) := by
          intro i k
          induction k with
          | zero => intro m c; simp
          | succ k ihk =>
            intro m c
            rw [Function.iterate_succ_apply', ihk, MvPolynomial.pderiv_monomial]
            have hsub : m - Finsupp.single i k - Finsupp.single i 1 =
                m - Finsupp.single i (k + 1) := by
              ext j
              by_cases hj : j = i
              · subst hj; simp [Finsupp.tsub_apply]; omega
              · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]
            rw [hsub]
            congr 1
            have hmi : (m - Finsupp.single i k) i = m i - k := by
              simp [Finsupp.tsub_apply]
            rw [hmi, Nat.descFactorial_succ]
            push_cast; ring
        have hderiv_X_pow : ∀ (e k : ℕ) (t : ℝ),
            (derivative^[k] (Polynomial.X ^ e : ℝ[X])).eval t =
              (e.descFactorial k : ℝ) * t ^ (e - k) := by
          intro e k
          induction k generalizing e with
          | zero => intro t; simp
          | succ k ihk =>
            intro t
            rw [Function.iterate_succ_apply, Polynomial.derivative_X_pow]
            cases e with
            | zero =>
              simp only [Nat.cast_zero, map_zero, zero_mul, Nat.descFactorial_succ, Nat.zero_sub]
              have h0 : ∀ r, derivative^[r] (0 : ℝ[X]) = 0 := by
                intro r; induction r with
                | zero => rfl
                | succ r ihr => rw [Function.iterate_succ_apply', ihr, map_zero]
              rw [h0, Polynomial.eval_zero]
            | succ e =>
              have hcmul : ∀ r (c : ℝ) (P : ℝ[X]),
                  derivative^[r] (Polynomial.C c * P) = Polynomial.C c * derivative^[r] P := by
                intro r c P; induction r with
                | zero => rfl
                | succ r ihr =>
                  rw [Function.iterate_succ_apply', ihr, Polynomial.derivative_C_mul,
                    Function.iterate_succ_apply']
              rw [hcmul, Polynomial.eval_mul, Polynomial.eval_C, Nat.add_sub_cancel, ihk e t,
                Nat.succ_descFactorial_succ]
              have hsub : e + 1 - (k + 1) = e - k := by omega
              rw [hsub]; push_cast; ring
        have hfold_mon : ∀ (l' : List (Fin n)) (m : Fin n →₀ ℕ) (c : ℝ),
            l'.Nodup →
            l'.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (MvPolynomial.monomial m c) =
              MvPolynomial.monomial (m - ∑ i ∈ l'.toFinset, Finsupp.single i (α i))
                (c * ∏ i ∈ l'.toFinset, ((m i).descFactorial (α i) : ℝ)) := by
          intro l'
          induction l' with
          | nil => intro m c _; simp
          | cons a l' ihl =>
            intro m c hnd
            simp only [List.nodup_cons] at hnd
            simp only [List.foldl_cons, List.toFinset_cons]
            rw [hiter_mon, ihl _ _ hnd.2]
            have hnot : a ∉ l'.toFinset := by simpa using hnd.1
            rw [Finset.sum_insert hnot, Finset.prod_insert hnot]
            have hexp : m - Finsupp.single a (α a) - ∑ i ∈ l'.toFinset, Finsupp.single i (α i) =
                m - (Finsupp.single a (α a) + ∑ i ∈ l'.toFinset, Finsupp.single i (α i)) := by
              ext j
              simp only [Finsupp.tsub_apply, Finsupp.add_apply]
              omega
            rw [hexp]
            congr 1
            have hprod_eq : ∏ i ∈ l'.toFinset,
                (((m - Finsupp.single a (α a)) i).descFactorial (α i) : ℝ) =
                ∏ i ∈ l'.toFinset, ((m i).descFactorial (α i) : ℝ) := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              have hne : i ≠ a := fun h ↦ hnot (h ▸ hi)
              simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]
            rw [hprod_eq]; ring
        rw [hfold_mon l s 1 hl, MvPolynomial.eval_monomial, one_mul]
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hsplit : ∏ i : Fin n, (y i) ^ ((s - ∑ j ∈ l.toFinset, Finsupp.single j (α j)) i) =
            (∏ i ∈ l.toFinset, (y i) ^ (s i - α i)) *
            (∏ i ∈ Finset.univ \ l.toFinset, (y i) ^ (s i)) := by
          rw [← Finset.prod_mul_prod_compl l.toFinset]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hsum : (∑ j ∈ l.toFinset, Finsupp.single j (α j)) i = α i := by
              change Finsupp.applyAddHom i (∑ j ∈ l.toFinset, Finsupp.single j (α j)) = α i
              rw [map_sum, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
              · intro hni; exact absurd hi hni
            simp [Finsupp.tsub_apply, hsum]
          · rw [Finset.compl_eq_univ_sdiff]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hni : i ∉ l.toFinset := (Finset.mem_sdiff.mp hi).2
            have hsum : (∑ j ∈ l.toFinset, Finsupp.single j (α j)) i = 0 := by
              change Finsupp.applyAddHom i (∑ j ∈ l.toFinset, Finsupp.single j (α j)) = 0
              rw [map_sum]
              exact Finset.sum_eq_zero fun j hj ↦ by
                have hne : j ≠ i := fun h ↦ hni (h ▸ hj)
                simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
            simp [Finsupp.tsub_apply, hsum]
        rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hderiv_X_pow]
      rw [mvPolyPDeriv_eq_foldl]
      have h := hfold (List.finRange n) (List.nodup_finRange n)
      have hfin : (List.finRange n).toFinset = Finset.univ := by
        ext i; simp
      rw [hfin, Finset.sdiff_self, Finset.prod_empty, mul_one] at h
      exact h
    simp_rw [hpd_eval]
    have hrhs_prod : ∫ y : Fin n → ℝ,
        (∏ i : Fin n, (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval (y i)) ∂stdGaussPi n =
        ∏ i : Fin n,
          ∫ t : ℝ, (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval t ∂gaussianReal 0 1 := by
      rw [stdGaussPi_eq_pi]
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : Fin n) (t : ℝ) ↦ (derivative^[α i] (Polynomial.X ^ (s i) : ℝ[X])).eval t)
    rw [hlhs, hrhs_prod, Finset.prod_div_distrib]
    congr 1
    rw [multiFactorial_eq_prod]
    rw [Nat.cast_prod, Real.sqrt_prod _ (fun i _ ↦ Nat.cast_nonneg _)]
  -- Extend from monomials to arbitrary `q` by linearity:
  have hq_sum : q = ∑ s ∈ q.support, q.coeff s • MvPolynomial.monomial s (1 : ℝ) := by
    conv_lhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hq_sum]
  conv_rhs => rw [hq_sum]
  have hpd_sum : mvPolyPDeriv α (∑ s ∈ q.support, q.coeff s • MvPolynomial.monomial s (1 : ℝ)) =
      ∑ s ∈ q.support, q.coeff s • mvPolyPDeriv α (MvPolynomial.monomial s (1 : ℝ)) := by
    induction q.support using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : mvPolyPDeriv α (0 : MvPolynomial (Fin n) ℝ) = 0 := by
        have := mvPolyPDeriv_smul α (0 : ℝ) 0
        simpa using this
      exact h0
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, mvPolyPDeriv_add, mvPolyPDeriv_smul, ih]
  rw [hpd_sum]
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum, MeasureTheory.integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul, mul_div_assoc]
    congr 1
    have hmon_eval : ∀ y : Fin n → ℝ,
        MvPolynomial.eval y (MvPolynomial.monomial s (1 : ℝ)) = ∏ i : Fin n, (y i) ^ (s i) := by
      intro y
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp_rw [hmon_eval]
    exact hmon s
  · intro s _
    exact (integrable_eval_stdGaussPi _).const_mul _
  · intro s _
    have h1 : Integrable (fun y ↦ MvPolynomial.eval y (MvPolynomial.monomial s (1 : ℝ)) *
        multiHermite α y) (stdGaussPi n) :=
      (memLp_eval_stdGaussPi _ (q := 2) (by norm_num)).integrable_mul (memLp_multiHermite α)
    simpa [mul_assoc] using h1.const_mul (q.coeff s)

private theorem pderiv_polyShift {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) :
    MvPolynomial.pderiv j (polyShift p x lam) =
      Real.sqrt lam • polyShift (MvPolynomial.pderiv j p) x lam := by
  apply MvPolynomial.funext
  intro y
  have hcoord : ∀ (r : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ),
      HasDerivAt (fun s ↦ MvPolynomial.eval (Function.update z j s) r)
        (MvPolynomial.eval z (MvPolynomial.pderiv j r)) (z j) := by
    intro r z
    induction r using MvPolynomial.induction_on with
    | C a => simpa using hasDerivAt_const (z j) a
    | add r₁ r₂ h₁ h₂ => simpa only [map_add] using h₁.fun_add h₂
    | mul_X r i hr =>
      by_cases hij : i = j
      · subst hij
        simpa only [map_mul, MvPolynomial.eval_X, Function.update_self, pderiv_mul, pderiv_X_self,
          map_add, map_one, Function.update_eq_self, mul_one] using
          hr.fun_mul (hasDerivAt_id' (z i))
      · simpa only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hij, pderiv_mul,
          pderiv_X_of_ne hij, map_add, map_zero, mul_zero, add_zero] using
          hr.fun_mul (hasDerivAt_const (z j) (z i))
  have hd : HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update y j t) (polyShift p x lam))
      (MvPolynomial.eval y (MvPolynomial.pderiv j (polyShift p x lam))) (y j) :=
    hcoord (polyShift p x lam) y
  have hd2 : HasDerivAt (fun t ↦ MvPolynomial.eval (Function.update y j t) (polyShift p x lam))
      (Real.sqrt lam * MvPolynomial.eval y (polyShift (MvPolynomial.pderiv j p) x lam)) (y j) := by
    have hrew : (fun t ↦ MvPolynomial.eval (Function.update y j t) (polyShift p x lam)) =
        fun t ↦ MvPolynomial.eval
          (Function.update (fun i ↦ x i + Real.sqrt lam * y i) j (x j + Real.sqrt lam * t)) p := by
      ext t
      rw [eval_polyShift]
      congr 2; funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    rw [hrew]
    have hlin : HasDerivAt (fun t : ℝ ↦ x j + Real.sqrt lam * t) (Real.sqrt lam) (y j) := by
      simpa using ((hasDerivAt_id (y j)).const_mul (Real.sqrt lam)).const_add (x j)
    have hcomp := (hcoord p (fun i ↦ x i + Real.sqrt lam * y i)).comp (y j) hlin
    rw [eval_polyShift, mul_comm]
    exact hcomp
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  exact hd.unique hd2

theorem mvPolyPDeriv_polyShift {n : ℕ} (α : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (lam : ℝ) :
    mvPolyPDeriv α (polyShift p x lam) =
      (Real.sqrt lam) ^ (multiNorm α) • polyShift (mvPolyPDeriv α p) x lam := by
  rw [mvPolyPDeriv_eq_foldl, mvPolyPDeriv_eq_foldl, multiNorm_eq_sum]
  have h : ∀ (l : List (Fin n)) (q : MvPolynomial (Fin n) ℝ),
      l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (polyShift q x lam) =
        (Real.sqrt lam) ^ ((l.map α).sum) •
          polyShift (l.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) q) x lam := by
    intro l
    induction l with
    | nil => intro q; simp
    | cons a l ih =>
      intro q
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, pow_add]
      have hiter : ∀ k (r : MvPolynomial (Fin n) ℝ),
          (MvPolynomial.pderiv a)^[k] (polyShift r x lam) =
            (Real.sqrt lam) ^ k • polyShift ((MvPolynomial.pderiv a)^[k] r) x lam := by
        intro k
        induction k with
        | zero => intro r; simp
        | succ k ihk =>
          intro r
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
            (MvPolynomial.pderiv a).map_smul, pderiv_polyShift, smul_smul, pow_succ]
      rw [hiter]
      have hfold_smul : ∀ (l' : List (Fin n)) (c : ℝ) (r : MvPolynomial (Fin n) ℝ),
          l'.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) (c • r) =
            c • l'.foldl (fun acc i ↦ (MvPolynomial.pderiv i)^[α i] acc) r := by
        intro l' c
        induction l' with
        | nil => intro r; rfl
        | cons b l' ihl =>
          intro r
          simp only [List.foldl_cons]
          have hs : ∀ m (w : MvPolynomial (Fin n) ℝ),
              (MvPolynomial.pderiv b)^[m] (c • w) = c • (MvPolynomial.pderiv b)^[m] w := by
            intro m; induction m with
            | zero => intro w; rfl
            | succ m ihm =>
              intro w
              rw [Function.iterate_succ_apply', ihm, (MvPolynomial.pderiv b).map_smul,
                Function.iterate_succ_apply']
          rw [hs, ihl]
      rw [hfold_smul, ih, smul_smul]
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    simp [Fin.sum_univ_def]
  rw [← hsum]
  exact h (List.finRange n) p

theorem hermiteCoeff_polyShift {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (α : Fin n → ℕ) :
    hermiteCoeff (fun y ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p) α =
      MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p)) /
        Real.sqrt (multiFactorial α : ℝ) * lam ^ ((multiNorm α : ℝ) / 2) := by
  have hfun : (fun y ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p) =
      fun y ↦ MvPolynomial.eval y (polyShift p x lam) := by
    ext y; exact (eval_polyShift p x y lam).symm
  rw [hfun, hermiteCoeff_def]
  change (∫ y, MvPolynomial.eval y (polyShift p x lam) * multiHermite α y ∂stdGaussPi n) = _
  rw [integral_eval_mul_multiHermite_eq_pderiv, mvPolyPDeriv_polyShift]
  simp_rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_polyShift]
  rw [integral_const_mul, ← eval_smoothedPoly, ← mvPolyPDeriv_smoothedPoly]
  have hpow : (Real.sqrt lam) ^ (multiNorm α) = lam ^ ((multiNorm α : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam]
    congr 1; ring
  rw [hpow]; ring

/-- **Lemma 2.5** (`lem:expanding`, Lemma 16 of [KM22], `preliminary.tex:89-96`):
for any multivariate polynomial `p` of degree `≤ d` and `λ ≥ 0`,
`p(x + √λ y) = ∑_{|α| ≤ d} (∂^α φ(x) / √(α!)) · λ^(|α|/2) · h_α(y)`,
where `φ = smoothedPoly lam p` satisfies `φ(x) = 𝔼_{y ~ 𝒩(0,1)^n}[p(x + √λ y)]`. -/
theorem lem_expanding {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    (x y : Fin n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * y i) p =
      ∑ α ∈ multiIndicesLe n d,
        (MvPolynomial.eval x (mvPolyPDeriv α (smoothedPoly lam p)) /
          Real.sqrt (multiFactorial α : ℝ)) *
          lam ^ ((multiNorm α : ℝ) / 2) * multiHermite α y := by
  rw [← eval_polyShift, eval_eq_sum_hermiteCoeff (polyShift p x lam) y]
  have hdeg : (polyShift p x lam).totalDegree ≤ d :=
    (totalDegree_polyShift_le p x lam).trans hp
  have hsub : multiIndicesLe n (polyShift p x lam).totalDegree ⊆ multiIndicesLe n d := by
    intro α hα
    rw [mem_multiIndicesLe] at hα ⊢
    exact hα.trans hdeg
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hfun : (fun z ↦ MvPolynomial.eval z (polyShift p x lam)) =
        fun z ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * z i) p := by
      ext z; exact eval_polyShift p x z lam
    rw [hfun, hermiteCoeff_polyShift p x hlam α]
  · intro α _ hnot
    have hgt : (polyShift p x lam).totalDegree < multiNorm α := by
      by_contra hle
      exact hnot (mem_multiIndicesLe.mpr (not_lt.mp hle))
    rw [← hermiteCoeff_polyShift p x hlam α]
    have hfun : (fun z ↦ MvPolynomial.eval (fun i ↦ x i + Real.sqrt lam * z i) p) =
        fun z ↦ MvPolynomial.eval z (polyShift p x lam) := by
      ext z; exact (eval_polyShift p x z lam).symm
    rw [hfun, hermiteCoeff_eq_zero_of_totalDegree_lt _ hgt, zero_mul]

/-! ### 4. Lemma 2.8 (`lem:close`, Lemma 22 in [Kan11b], `preliminary.tex:121-126`) -/

private theorem doubleFactorial_sq_le_factorial (r : ℕ) :
    ((2 * r - 1)‼) ^ 2 ≤ (2 * r)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => norm_num [Nat.doubleFactorial, Nat.factorial]
    | succ r =>
      have h1 : 2 * (r + 1 + 1) - 1 = (2 * (r + 1) - 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
      have h2 : (2 * (r + 1 + 1))! =
          (2 * (r + 1) + 2) * (2 * (r + 1) + 1) * (2 * (r + 1))! := by
        have : 2 * (r + 1 + 1) = (2 * (r + 1) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      rw [h2, mul_pow]
      have h3 : (2 * (r + 1) - 1 + 2) ^ 2 ≤ (2 * (r + 1) + 2) * (2 * (r + 1) + 1) := by
        have : 2 * (r + 1) - 1 + 2 = 2 * (r + 1) + 1 := by omega
        rw [this]; nlinarith
      calc (2 * (r + 1) - 1 + 2) ^ 2 * ((2 * (r + 1) - 1)‼) ^ 2
          ≤ ((2 * (r + 1) + 2) * (2 * (r + 1) + 1)) * (2 * (r + 1))! := Nat.mul_le_mul h3 ih
        _ = (2 * (r + 1) + 2) * (2 * (r + 1) + 1) * (2 * (r + 1))! := by ring

theorem abs_normalizedHermite_le (m : ℕ) (t : ℝ) :
    |normalizedHermite m t| ≤ (1 + |t|) ^ m := by
  have hsqrt_pos : 0 < Real.sqrt (m ! : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m)
  rw [normalizedHermite_def, abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_eq_sum_range' (n := m + 1) (by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      Polynomial.natDegree_hermite]; omega)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ k ∈ Finset.range (m + 1),
      |((Polynomial.hermite m).map (algebraMap ℤ ℝ)).coeff k * t ^ k| ≤
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * |t| ^ k * Real.sqrt (m ! : ℝ) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_map, eq_intCast, abs_mul, abs_pow, Polynomial.coeff_hermite]
    split_ifs with hev
    · push_cast
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, Nat.abs_cast]
      have hdf : (((m - k - 1)‼ : ℕ) : ℝ) ≤ Real.sqrt (m ! : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have hmk_ev : Even (m - k) := by
          obtain ⟨a, ha⟩ := hev
          refine ⟨a - k, ?_⟩; omega
        obtain ⟨r, hr⟩ := hmk_ev
        have hr2 : m - k = 2 * r := by omega
        have hsq : ((2 * r - 1)‼) ^ 2 ≤ m ! :=
          (doubleFactorial_sq_le_factorial r).trans (Nat.factorial_le (by omega))
        rw [hr2]
        exact_mod_cast hsq
      calc (((m - k - 1)‼ : ℕ) : ℝ) * (Nat.choose m k : ℝ) * |t| ^ k
          ≤ Real.sqrt (m ! : ℝ) * (Nat.choose m k : ℝ) * |t| ^ k := by gcongr
        _ = (Nat.choose m k : ℝ) * |t| ^ k * Real.sqrt (m ! : ℝ) := by ring
    · simp only [Int.cast_zero, abs_zero, zero_mul]
      positivity
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  have hbin : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * |t| ^ k = (1 + |t|) ^ m := by
    rw [add_comm 1 |t|, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hbin]

private theorem hasDerivAt_normalizedHermite (m : ℕ) (t : ℝ) :
    HasDerivAt (normalizedHermite m)
      (if m = 0 then 0 else Real.sqrt (m : ℝ) * normalizedHermite (m - 1) t) t := by
  cases m with
  | zero =>
    simp only [↓reduceIte]
    have hfun : normalizedHermite 0 = fun _ ↦ 1 := funext normalizedHermite_zero
    rw [hfun]
    exact hasDerivAt_const t 1
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    have hfun : normalizedHermite (m + 1) =
        fun x ↦ ((Polynomial.hermite (m + 1)).map (algebraMap ℤ ℝ)).eval x /
          Real.sqrt ((m + 1)! : ℝ) := by
      ext x; rw [normalizedHermite_def, ← Polynomial.eval_map_algebraMap]
    rw [hfun]
    have hd := (Polynomial.hasDerivAt ((Polynomial.hermite (m + 1)).map (algebraMap ℤ ℝ)) t)
      |>.div_const (Real.sqrt ((m + 1)! : ℝ))
    convert hd using 1
    rw [Polynomial.derivative_map, Polynomial.derivative_hermite_succ]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one,
      normalizedHermite_def, ← Polynomial.eval_map_algebraMap, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    have hm1 : Real.sqrt ((m : ℝ) + 1) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hmf : Real.sqrt (m ! : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos m))
    have hsq : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    field_simp [hm1, hmf]
    rw [hsq]

private theorem abs_multiHermite_sub_le {n : ℕ} (α : Fin n → ℕ) {B δ : ℝ}
    (hB : 1 < B) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x x' : Fin n → ℝ}
    (hx : ∀ i, |x i| ≤ B) (hxx' : ∀ i, |x i - x' i| ≤ δ) :
    |multiHermite α x - multiHermite α x'| ≤
      δ * (multiNorm α : ℝ) * (3 * B) ^ (multiNorm α) := by
  let γ : ℝ → Fin n → ℝ := fun t i ↦ x' i + t * (x i - x' i)
  let h : ℝ → ℝ := fun t ↦ multiHermite α (γ t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h
        (∑ i : Fin n,
          (if α i = 0 then 0 else Real.sqrt (α i : ℝ) * normalizedHermite (α i - 1) (γ t i)) *
            (x i - x' i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (γ t j)) t := by
    intro t _
    have hfun : h = fun s ↦ ∏ i : Fin n, normalizedHermite (α i) (γ s i) := by
      ext s; simp [h, multiHermite_def]
    rw [hfun]
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i s ↦ normalizedHermite (α i) (γ s i)) (x := t) fun i _ ↦ by
        have hlin : HasDerivAt (fun s ↦ γ s i) (x i - x' i) t := by
          simpa [γ] using ((hasDerivAt_id t).mul_const (x i - x' i)).const_add (x' i)
        exact (hasDerivAt_normalizedHermite (α i) (γ t i)).comp t hlin
    convert hprod using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul]; ring
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ i : Fin n,
          (if α i = 0 then 0 else Real.sqrt (α i : ℝ) * normalizedHermite (α i - 1) (γ t i)) *
            (x i - x' i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (γ t j)‖ ≤
        δ * (multiNorm α : ℝ) * (3 * B) ^ (multiNorm α) := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hγ_bd : ∀ j : Fin n, 1 + |γ t j| ≤ 3 * B := by
      intro j
      have hdiff : |γ t j - x j| ≤ δ := by
        have heq : γ t j - x j = -(1 - t) * (x j - x' j) := by simp [γ]; ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans (hxx' j)
      have htri : |γ t j| ≤ |x j| + |γ t j - x j| := by
        have := abs_add_le (x j) (γ t j - x j)
        simpa [add_sub_cancel] using this
      linarith [hx j]
    have hterm : ∀ i : Fin n,
        |(if α i = 0 then 0 else Real.sqrt (α i : ℝ) * normalizedHermite (α i - 1) (γ t i)) *
            (x i - x' i) *
            ∏ j ∈ Finset.univ.erase i, normalizedHermite (α j) (γ t j)| ≤
          δ * (α i : ℝ) * (3 * B) ^ (multiNorm α) := by
      intro i
      by_cases h0 : α i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, abs_mul, Finset.abs_prod, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsqrt : Real.sqrt (α i : ℝ) ≤ (α i : ℝ) := by
          have h1 : (1 : ℝ) ≤ (α i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          rw [Real.sqrt_le_iff]
          exact ⟨by positivity, by nlinarith⟩
        have h1 := (abs_normalizedHermite_le (α i - 1) (γ t i)).trans
          (pow_le_pow_left₀ (by positivity) (hγ_bd i) _)
        have h2 : ∏ j ∈ Finset.univ.erase i, |normalizedHermite (α j) (γ t j)| ≤
            ∏ j ∈ Finset.univ.erase i, (3 * B) ^ (α j) := by
          gcongr with j _
          exact (abs_normalizedHermite_le (α j) (γ t j)).trans
            (pow_le_pow_left₀ (by positivity) (hγ_bd j) _)
        rw [Finset.prod_pow_eq_pow_sum] at h2
        have h3B1 : (1 : ℝ) ≤ 3 * B := by linarith
        have hexp : (α i - 1) + ∑ j ∈ Finset.univ.erase i, α j ≤ multiNorm α := by
          rw [multiNorm_eq_sum]
          rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
          omega
        calc Real.sqrt (α i : ℝ) * |normalizedHermite (α i - 1) (γ t i)| * |x i - x' i| *
              ∏ j ∈ Finset.univ.erase i, |normalizedHermite (α j) (γ t j)|
            ≤ (α i : ℝ) * (3 * B) ^ (α i - 1) * δ * (3 * B) ^ (∑ j ∈ Finset.univ.erase i, α j) := by
              gcongr
              exact hxx' i
          _ = δ * (α i : ℝ) * (3 * B) ^ ((α i - 1) + ∑ j ∈ Finset.univ.erase i, α j) := by
              rw [pow_add]; ring
          _ ≤ δ * (α i : ℝ) * (3 * B) ^ (multiNorm α) := by
              gcongr
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp [multiNorm_eq_sum]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : h 1 = multiHermite α x := by simp [h, γ]
  have h0 : h 0 = multiHermite α x' := by simp [h, γ]
  rw [h1, h0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

theorem card_multiIndicesLe_le (n d : ℕ) (hn : 1 ≤ n) :
    ((multiIndicesLe n d).card : ℝ) ≤ (4 * (n : ℝ)) ^ d := by
  -- Bijection / injection into `Finset.powersetCard d (Fin (n + d))` has card `(n + d).choose d`.
  -- Simpler inductive bound on `card (multiIndicesLe n d) ≤ (n + d).choose d ≤ (4 * n) ^ d`!
  have hbinom : (multiIndicesLe n d).card ≤ (n + d).choose d := by
    clear hn
    induction n generalizing d with
    | zero =>
      have hcard : (multiIndicesLe 0 d).card = 1 := by
        have h : multiIndicesLe 0 d = {Fin.elim0} := by
          ext α
          simp only [mem_multiIndicesLe, mem_singleton, multiNorm_eq_sum, Finset.univ_eq_empty,
            Finset.sum_empty, Nat.zero_le, true_iff]
          ext i; exact Fin.elim0 i
        rw [h, Finset.card_singleton]
      simp [hcard]
    | succ n ih =>
      -- Partition `multiIndicesLe (n + 1) d` by `α 0 = k ∈ 0..d`:
      have hpart : (multiIndicesLe (n + 1) d).card =
          ∑ k ∈ Finset.range (d + 1), (multiIndicesLe n (d - k)).card := by
        have hbi : (multiIndicesLe (n + 1) d).card =
            (Finset.sigma (Finset.range (d + 1)) fun k ↦ multiIndicesLe n (d - k)).card := by
          refine Finset.card_bij (fun α _ ↦ ⟨α 0, Fin.tail α⟩) ?_ ?_ ?_
          · intro α hα
            rw [mem_multiIndicesLe, multiNorm_eq_sum, Fin.sum_univ_succ] at hα
            rw [Finset.mem_sigma, Finset.mem_range, mem_multiIndicesLe, multiNorm_eq_sum]
            dsimp only
            simp only [Fin.tail]
            exact ⟨by omega, by omega⟩
          · intro α₁ _ α₂ _ heq
            simp only [Sigma.mk.inj_iff] at heq
            rcases heq with ⟨h0, htail⟩
            have htail' : Fin.tail α₁ = Fin.tail α₂ := eq_of_heq htail
            ext i
            refine Fin.cases h0 (fun j ↦ congr_fun htail' j) i
          · intro ⟨k, β⟩ hmem
            rw [Finset.mem_sigma, Finset.mem_range, mem_multiIndicesLe] at hmem
            dsimp only at hmem
            refine ⟨Fin.cons k β, ?_, ?_⟩
            · rw [mem_multiIndicesLe, multiNorm_eq_sum, Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have := hmem.2; rw [multiNorm_eq_sum] at this; omega
            · ext <;> simp
        rw [hbi, Finset.card_sigma]
      rw [hpart]
      calc ∑ k ∈ Finset.range (d + 1), (multiIndicesLe n (d - k)).card
          ≤ ∑ k ∈ Finset.range (d + 1), (n + (d - k)).choose (d - k) :=
            Finset.sum_le_sum fun k _ ↦ ih (d - k)
        _ = ∑ j ∈ Finset.range (d + 1), (n + j).choose j := by
            have hrev := Finset.sum_range_reflect (fun j ↦ (n + j).choose j) (d + 1)
            simpa [Nat.succ_sub_succ] using hrev
        _ = (n + 1 + d).choose d := by
            clear ih hpart
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [Finset.sum_range_succ, ihd]
              have h1 : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
              have h2 : n + (d + 1) = n + 1 + d := by omega
              rw [h1, Nat.choose_succ_succ, h2, Nat.add_comm]
  have hcast : ((multiIndicesLe n d).card : ℝ) ≤ ((n + d).choose d : ℝ) := by
    exact_mod_cast hbinom
  refine hcast.trans ?_
  by_cases hdn : d ≤ n
  · have hle : (n + d).choose d ≤ (n + d) ^ d := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
    have h2 : (n + d) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
    have h3 : ((2 * n) ^ d : ℝ) ≤ (4 * (n : ℝ)) ^ d := by
      gcongr; linarith
    exact (by exact_mod_cast hle.trans h2 : ((n + d).choose d : ℝ) ≤ ((2 * n) ^ d : ℝ)).trans h3
  · have hlt : n < d := not_le.mp hdn
    have h2pow : (n + d).choose d ≤ 2 ^ (n + d) := Nat.choose_le_two_pow (n + d) d
    have h4pow : 2 ^ (n + d) ≤ 4 ^ d := by
      calc 2 ^ (n + d) ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (2 ^ 2) ^ d := by rw [pow_mul]
        _ = 4 ^ d := by norm_num
    have h4n : (4 : ℝ) ^ d ≤ (4 * (n : ℝ)) ^ d := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      gcongr; linarith
    exact (by exact_mod_cast h2pow.trans h4pow : ((n + d).choose d : ℝ) ≤ (4 : ℝ) ^ d).trans h4n

/-- **Lemma 2.8** (`lem:close`, Lemma 22 of [Kan11b], `preliminary.tex:121-126`):
for any degree-`≤ d` polynomial `p : ℝ^n → ℝ` (`n ≥ 1`) with `‖p‖₂ = 1`, `B > 1`, `‖x‖_∞ ≤ B`,
and `‖x - x'‖_∞ ≤ δ < 1`,
`|p(x) - p(x')| ≤ δ · n^(d/2) · (12 B)^d`. -/
theorem lem_close {n d : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d)
    (hnorm : gaussL2Norm p = 1) {B δ : ℝ} (hB : 1 < B) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {x x' : Fin n → ℝ} (hx : ∀ i, |x i| ≤ B) (hxx' : ∀ i, |x i - x' i| ≤ δ) :
    |MvPolynomial.eval x p - MvPolynomial.eval x' p| ≤
      δ * (n : ℝ) ^ ((d : ℝ) / 2) * (12 * B) ^ d := by
  rw [eval_eq_sum_hermiteCoeff p x, eval_eq_sum_hermiteCoeff p x', ← Finset.sum_sub_distrib]
  have hsub : ∀ α, hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * multiHermite α x -
      hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * multiHermite α x' =
      hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * (multiHermite α x - multiHermite α x') :=
    fun α ↦ (mul_sub _ _ _).symm
  simp_rw [hsub]
  -- Cauchy–Schwarz on `multiIndicesLe n p.totalDegree`
  have hcs : |∑ α ∈ multiIndicesLe n p.totalDegree,
      hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α * (multiHermite α x - multiHermite α x')| ≤
      Real.sqrt (∑ α ∈ multiIndicesLe n p.totalDegree,
        hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α ^ 2) *
      Real.sqrt (∑ α ∈ multiIndicesLe n p.totalDegree,
        (multiHermite α x - multiHermite α x') ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (multiIndicesLe n p.totalDegree)
      (fun α ↦ hermiteCoeff (fun z ↦ MvPolynomial.eval z p) α)
      (fun α ↦ multiHermite α x - multiHermite α x')
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact h1
  refine hcs.trans ?_
  rw [← gaussL2Norm_sq_eq_sum_hermiteCoeff_sq, hnorm, one_pow, Real.sqrt_one, one_mul]
  have hterm : ∀ α ∈ multiIndicesLe n p.totalDegree,
      (multiHermite α x - multiHermite α x') ^ 2 ≤
        (δ * (d : ℝ) * (3 * B) ^ d) ^ 2 := by
    intro α hα
    have hαd : multiNorm α ≤ d := (mem_multiIndicesLe.mp hα).trans hp
    have habs := abs_multiHermite_sub_le α hB hδ0 hδ1 hx hxx'
    have hle : δ * (multiNorm α : ℝ) * (3 * B) ^ (multiNorm α) ≤ δ * (d : ℝ) * (3 * B) ^ d := by
      have h3B1 : (1 : ℝ) ≤ 3 * B := by linarith
      gcongr
    have hcomb := habs.trans hle
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcomb 2
  have hsum_le : ∑ α ∈ multiIndicesLe n p.totalDegree, (multiHermite α x - multiHermite α x') ^ 2 ≤
      ((multiIndicesLe n d).card : ℝ) * (δ * (d : ℝ) * (3 * B) ^ d) ^ 2 := by
    calc ∑ α ∈ multiIndicesLe n p.totalDegree, (multiHermite α x - multiHermite α x') ^ 2
        ≤ ∑ _α ∈ multiIndicesLe n p.totalDegree, (δ * (d : ℝ) * (3 * B) ^ d) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((multiIndicesLe n p.totalDegree).card : ℝ) * (δ * (d : ℝ) * (3 * B) ^ d) ^ 2 := by
          simp
      _ ≤ ((multiIndicesLe n d).card : ℝ) * (δ * (d : ℝ) * (3 * B) ^ d) ^ 2 := by
          have hsub : multiIndicesLe n p.totalDegree ⊆ multiIndicesLe n d := fun α hα ↦
            mem_multiIndicesLe.mpr ((mem_multiIndicesLe.mp hα).trans hp)
          have hcard_le : (multiIndicesLe n p.totalDegree).card ≤ (multiIndicesLe n d).card :=
            Finset.card_le_card hsub
          gcongr
  have hcard := card_multiIndicesLe_le n d hn
  have hsqrt : Real.sqrt (∑ α ∈ multiIndicesLe n p.totalDegree,
      (multiHermite α x - multiHermite α x') ^ 2) ≤
      Real.sqrt ((4 * (n : ℝ)) ^ d) * (δ * (d : ℝ) * (3 * B) ^ d) := by
    refine (Real.sqrt_le_sqrt
      (hsum_le.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine hsqrt.trans ?_
  have hsqrt4n : Real.sqrt ((4 * (n : ℝ)) ^ d) = (2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (4 : ℝ) d, ← Real.rpow_natCast (n : ℝ) d,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul (Nat.cast_nonneg n)]
    have h4 : (4 : ℝ) ^ ((d : ℝ) * (1 / 2)) = (2 : ℝ) ^ d := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (2 : ℝ) * ((d : ℝ) * (1 / 2)) = (d : ℝ) by ring, Real.rpow_natCast]
    rw [h4]
    congr 2; ring
  rw [hsqrt4n]
  have hd2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := d))
  calc (2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / 2) * (δ * (d : ℝ) * (3 * B) ^ d)
      ≤ (2 : ℝ) ^ d * (n : ℝ) ^ ((d : ℝ) / 2) * (δ * (2 : ℝ) ^ d * (3 * B) ^ d) := by
        gcongr
    _ = δ * (n : ℝ) ^ ((d : ℝ) / 2) * (12 * B) ^ d := by
        rw [show (12 * B : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d * (3 * B) ^ d by
          rw [← mul_pow, ← mul_pow]; congr 1; ring]
        ring

end Papers.arxiv_2504_10904
