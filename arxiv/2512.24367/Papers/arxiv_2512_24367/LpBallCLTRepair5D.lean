module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.LpBallCLT
public import Papers.arxiv_2512_24367.Preliminaries

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Limiting Variance and Five-Dimensional Delta Method Setup

Five-dimensional delta-method setup for Theorem `Thm:CLTforlpballs` (`20261026_distance.tex`,
`arXiv:2512.24367v2`, Section 1.1, lines 182–195, and Section 4.1, lines 818–915):

1. Limiting central-limit variance `cltVarianceCorrected` (definitionally `cltVariance` from
   `Defs.lean`), positivity `cltVarianceCorrected_pos` for $1 \le p$, and evaluation
   `cltVarianceCorrected_at_two` ($\sigma_2^2 = 1/2$).
2. Five-dimensional multivariate CLT and scalar delta method (`clt_lpDeltaFn5_aux`) retaining both
   radial norms $\|G^{(n+1)}\|_p$ and $\|G'^{(n+1)}\|_p$ jointly with the coordinate inner-product
   moments.

## Main declarations

- `Papers.arxiv_2512_24367.cltVarianceCorrected`,
  `Papers.arxiv_2512_24367.cltVarianceCorrected_def`,
  `Papers.arxiv_2512_24367.cltVarianceCorrected_pos`,
  `Papers.arxiv_2512_24367.cltVarianceCorrected_at_two`.
- `Papers.arxiv_2512_24367.lpCltMeanVec5`,
  `Papers.arxiv_2512_24367.lpQuadRaw5`,
  `Papers.arxiv_2512_24367.lpDeltaFn5`,
  `Papers.arxiv_2512_24367.lpDeltaFn5_at_mean`,
  `Papers.arxiv_2512_24367.clt_lpDeltaFn5_aux`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.1, Theorem `Thm:CLTforlpballs` (lines 182–195) and Section 4.1 (lines 818–915):
    `cltVarianceCorrected`, `cltVarianceCorrected_pos`, `cltVarianceCorrected_at_two`,
    `clt_lpDeltaFn5_aux`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-! ### 1. Limiting Asymptotic Variance $\sigma_p^2$ -/

/-- Limiting central-limit variance
$\sigma_p^2 = \frac{p^{2/p}(M_p(4) + (1 - 4/p) M_p(2)^2)}{4 M_p(2)}$ (`EqCLTVariance`),
definitionally equal to `cltVariance p`. -/
abbrev cltVarianceCorrected (p : ℝ) : ℝ := cltVariance p

/-- Definitional expansion of `cltVarianceCorrected`. -/
theorem cltVarianceCorrected_def (p : ℝ) :
    cltVarianceCorrected p =
      (p ^ (2 / p) * (momentRatio p 4 + (1 - 4 / p) * (momentRatio p 2) ^ 2)) /
        (4 * momentRatio p 2) :=
  cltVariance_def p

/-- Positivity of the limiting central-limit variance `cltVarianceCorrected` for all
$1 \le p$. -/
theorem cltVarianceCorrected_pos {p : ℝ} (hp : 1 ≤ p) : 0 < cltVarianceCorrected p :=
  cltVariance_pos hp

/-- At $p = 2$, the limiting central-limit variance `cltVarianceCorrected 2` equals $1/2$,
matching Hammersley's Euclidean hypersphere CLT. -/
theorem cltVarianceCorrected_at_two : cltVarianceCorrected 2 = 1 / 2 :=
  cltVariance_at_two

/-! ### 2. Five-Dimensional Gaussian Statistics and Delta Method (`clt_lpDeltaFn5_aux`) -/

/-- Expectation vector of `lpPairVec5 p` under two independent $p$-generalized Gaussians. -/
def lpCltMeanVec5 (p : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i : Fin 5 ↦
    match i with
    | 0 => p ^ (2 / p) * momentRatio p 2 | 1 => p ^ (2 / p) * momentRatio p 2
    | 2 => 0 | 3 => 1 | 4 => 1)

private def lpCltCovMatrix5 (p : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let a := p ^ (2 / p) * momentRatio p 2
  let b := p ^ (4 / p) * (momentRatio p 4 - momentRatio p 2 ^ 2)
  Matrix.of fun i j : Fin 5 ↦
    match i.1, j.1 with
    | 0, 0 => b | 0, 3 => 2 * a
    | 1, 1 => b | 1, 4 => 2 * a
    | 2, 2 => a ^ 2
    | 3, 0 => 2 * a | 3, 3 => p
    | 4, 1 => 2 * a | 4, 4 => p
    | _, _ => 0

/-- Integrability of `x ^ k` under `genGaussianMeasure p` for $1 \le p$. -/
theorem integrable_pow_genGaussian5 {p : ℝ} (hp : 1 ≤ p) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (genGaussianMeasure p) := by
  refine (integrable_abs_rpow_genGaussian hp (Nat.cast_nonneg k)).mono'
    (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.rpow_natCast]

/-- First moment of `genGaussianMeasure p` vanishes by symmetry. -/
theorem integral_pow_one_genGaussian5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, x ∂genGaussianMeasure p = 0 := by
  simpa using integral_odd_mul_abs_rpow_genGaussian hp le_rfl

/-- Second moment of `genGaussianMeasure p`. -/
theorem integral_pow_two_genGaussian5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, x ^ 2 ∂genGaussianMeasure p = p ^ (2 / p) * momentRatio p 2 := by
  have heq : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ |x| ^ (2 : ℝ) := by
    ext x; rw [Real.rpow_two, sq_abs]
  rw [heq]; exact integral_abs_rpow_genGaussian hp (by norm_num)

private lemma integral_rpow_p_genGaussian5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, |x| ^ p ∂genGaussianMeasure p = 1 := by
  have hp0 : 0 < p := by linarith
  rw [integral_abs_rpow_genGaussian hp hp0.le, momentRatio_self hp,
    div_self hp0.ne', Real.rpow_one, mul_one_div_cancel hp0.ne']

private lemma integral_rpow_p_add_two_genGaussian5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, |x| ^ (p + 2) ∂genGaussianMeasure p = 3 * (p ^ (2 / p) * momentRatio p 2) := by
  have hp0 : 0 < p := by linarith
  have hp_add : p ^ ((p + 2) / p) = p * p ^ (2 / p) := by
    have hdiv : (p + 2) / p = 1 + 2 / p := by field_simp [hp0.ne']
    rw [hdiv, Real.rpow_add hp0, Real.rpow_one]
  rw [integral_abs_rpow_genGaussian hp (by linarith), momentRatio_add_two hp, hp_add]
  field_simp [hp0.ne']

private lemma integral_rpow_two_mul_p_genGaussian5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ x : ℝ, |x| ^ (2 * p) ∂genGaussianMeasure p = p + 1 := by
  have hp0 : 0 < p := by linarith
  rw [integral_abs_rpow_genGaussian hp (by linarith), momentRatio_two_mul hp,
    mul_div_cancel_right₀ _ hp0.ne', Real.rpow_two]
  field_simp [hp0.ne']

private lemma memLp_lpPairVec5 {p : ℝ} (hp : 1 ≤ p) :
    MemLp (lpPairVec5 p) 2 ((genGaussianMeasure p).prod (genGaussianMeasure p)) := by
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  have hmeas : AEStronglyMeasurable (lpPairVec5 p) ν :=
    (measurable_lpPairVec5 p).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have heq : (fun q : ℝ × ℝ ↦ ‖lpPairVec5 p q‖ ^ 2) = fun q : ℝ × ℝ ↦
      ((|q.1| ^ (4 : ℝ) * (1 : ℝ) + (1 : ℝ) * |q.2| ^ (4 : ℝ)) + q.1 ^ 2 * q.2 ^ 2) +
        (|q.1| ^ (2 * p) * (1 : ℝ) + (1 : ℝ) * |q.2| ^ (2 * p)) := by
    ext q
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    change ‖(lpPairVec5 p q) 0‖ ^ 2 + ‖(lpPairVec5 p q) 1‖ ^ 2 + ‖(lpPairVec5 p q) 2‖ ^ 2 +
        ‖(lpPairVec5 p q) 3‖ ^ 2 + ‖(lpPairVec5 p q) 4‖ ^ 2 = _
    rw [lpPairVec5_0, lpPairVec5_1, lpPairVec5_2, lpPairVec5_3, lpPairVec5_4]
    simp only [Real.norm_eq_abs, sq_abs]
    have h4 (x : ℝ) : (x ^ 2) ^ 2 = |x| ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℕ) + (2 : ℕ) by norm_num,
        Real.rpow_add' (abs_nonneg x) (by norm_num), Real.rpow_natCast, sq_abs]; ring
    have h2p (x : ℝ) : (|x| ^ p) ^ 2 = |x| ^ (2 * p) := by
      rw [mul_comm, Real.rpow_mul (abs_nonneg x), Real.rpow_two]
    rw [h4 q.1, h4 q.2, h2p q.1, h2p q.2]; ring
  rw [heq]
  have h_a : Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (4 : ℝ) * (1 : ℝ)) ν :=
    (integrable_abs_rpow_genGaussian hp (α := 4) (by norm_num)).mul_prod (integrable_const 1)
  have h_b : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * |q.2| ^ (4 : ℝ)) ν :=
    (integrable_const 1).mul_prod (integrable_abs_rpow_genGaussian hp (α := 4) (by norm_num))
  have h_c : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * q.2 ^ 2) ν :=
    (integrable_pow_genGaussian5 hp 2).mul_prod (integrable_pow_genGaussian5 hp 2)
  have h_d : Integrable (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * p) * (1 : ℝ)) ν :=
    (integrable_abs_rpow_genGaussian hp (α := 2 * p) (by positivity)).mul_prod (integrable_const 1)
  have h_e : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * |q.2| ^ (2 * p)) ν :=
    (integrable_const 1).mul_prod (integrable_abs_rpow_genGaussian hp (α := 2 * p) (by positivity))
  exact ((h_a.add h_b).add h_c).add (h_d.add h_e)

private lemma lpPairVec5_ofLp (p : ℝ) (q : ℝ × ℝ) (i : Fin 5) :
    (lpPairVec5 p q).ofLp i =
      match i with
      | 0 => |q.1| ^ 2 | 1 => |q.2| ^ 2 | 2 => q.1 * q.2 | 3 => |q.1| ^ p | 4 => |q.2| ^ p := by
  fin_cases i
  · exact lpPairVec5_0 p q
  · exact lpPairVec5_1 p q
  · exact lpPairVec5_2 p q
  · exact lpPairVec5_3 p q
  · exact lpPairVec5_4 p q

private lemma mean_map_lpPairVec5 {p : ℝ} (hp : 1 ≤ p) :
    ∫ q, lpPairVec5 p q ∂((genGaussianMeasure p).prod (genGaussianMeasure p)) =
      lpCltMeanVec5 p := by
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  refine @WithLp.ofLp_injective 2 (Fin 5 → ℝ) _ _ ?_
  ext i
  have hproj : (∫ q, lpPairVec5 p q ∂ν).ofLp i = ∫ q, (lpPairVec5 p q).ofLp i ∂ν :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      ((memLp_lpPairVec5 hp).integrable one_le_two)).symm
  rw [hproj]
  dsimp only [ν]
  simp_rw [lpPairVec5_ofLp]
  fin_cases i <;> dsimp only [lpCltMeanVec5, WithLp.ofLp_toLp]
  · rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ 2) = fun q ↦ |q.1| ^ 2 * (1 : ℝ) from
        funext fun _ ↦ (mul_one _).symm,
      integral_prod_mul (fun x : ℝ ↦ |x| ^ 2) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one,
      show (fun x : ℝ ↦ |x| ^ 2) = fun x ↦ x ^ 2 from funext sq_abs,
      integral_pow_two_genGaussian5 hp]
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ 2) = fun q ↦ (1 : ℝ) * |q.2| ^ 2 from
        funext fun _ ↦ (one_mul _).symm,
      integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ 2),
      integral_const, probReal_univ, one_smul, one_mul,
      show (fun y : ℝ ↦ |y| ^ 2) = fun y ↦ y ^ 2 from funext sq_abs,
      integral_pow_two_genGaussian5 hp]
  · rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), integral_pow_one_genGaussian5 hp,
      zero_mul]
  · rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ p) = fun q ↦ |q.1| ^ p * (1 : ℝ) from
        funext fun _ ↦ (mul_one _).symm,
      integral_prod_mul (fun x : ℝ ↦ |x| ^ p) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one, integral_rpow_p_genGaussian5 hp]
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ p) = fun q ↦ (1 : ℝ) * |q.2| ^ p from
        funext fun _ ↦ (one_mul _).symm,
      integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ p),
      integral_const, probReal_univ, one_smul, one_mul, integral_rpow_p_genGaussian5 hp]

private lemma covMatrix_map_lpPairVec5 {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.covMatrix
      (((genGaussianMeasure p).prod (genGaussianMeasure p)).map (lpPairVec5 p)) =
      lpCltCovMatrix5 p := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  have hLp := memLp_lpPairVec5 hp
  have hLpI (i : Fin 5) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hLp
  have hmean_i (i : Fin 5) :
      ∫ q, (lpPairVec5 p q).ofLp i ∂ν = (lpCltMeanVec5 p).ofLp i := by
    have hproj : (∫ q, lpPairVec5 p q ∂ν).ofLp i = ∫ q, (lpPairVec5 p q).ofLp i ∂ν :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hLp.integrable one_le_two)).symm
    rw [← hproj, mean_map_lpPairVec5 hp]
  have hp_4 : (p ^ (2 / p)) ^ 2 = p ^ (4 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; push_cast; ring_nf
  have h_4 (x : ℝ) : |x| ^ 2 * |x| ^ 2 = |x| ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℕ) + (2 : ℕ) by norm_num,
      Real.rpow_add' (abs_nonneg x) (by norm_num), Real.rpow_natCast]
  have h_p2 (x : ℝ) : |x| ^ 2 * |x| ^ p = |x| ^ (p + 2) := by
    rw [add_comm, Real.rpow_add' (abs_nonneg x) (by linarith), Real.rpow_two]
  have h_2p (x : ℝ) : |x| ^ p * |x| ^ p = |x| ^ (2 * p) := by
    rw [two_mul, Real.rpow_add' (abs_nonneg x) (by linarith)]
  have hm1 : ∫ x : ℝ, x ∂genGaussianMeasure p = 0 := integral_pow_one_genGaussian5 hp
  have hm2 : ∫ x : ℝ, x ^ 2 ∂genGaussianMeasure p = p ^ (2 / p) * momentRatio p 2 :=
    integral_pow_two_genGaussian5 hp
  have hm_abs2 : ∫ x : ℝ, |x| ^ 2 ∂genGaussianMeasure p = p ^ (2 / p) * momentRatio p 2 := by
    simpa [sq_abs] using hm2
  have hm_p : ∫ x : ℝ, |x| ^ p ∂genGaussianMeasure p = 1 := integral_rpow_p_genGaussian5 hp
  have hm_4 : ∫ x : ℝ, |x| ^ (4 : ℝ) ∂genGaussianMeasure p = p ^ (4 / p) * momentRatio p 4 :=
    integral_abs_rpow_genGaussian hp (by norm_num)
  have hm_p2 : ∫ x : ℝ, |x| ^ (p + 2) ∂genGaussianMeasure p =
      3 * (p ^ (2 / p) * momentRatio p 2) := integral_rpow_p_add_two_genGaussian5 hp
  have hm_2p : ∫ x : ℝ, |x| ^ (2 * p) ∂genGaussianMeasure p = p + 1 :=
    integral_rpow_two_mul_p_genGaussian5 hp
  have hm_x2 : ∫ x : ℝ, x * |x| ^ (2 : ℝ) ∂genGaussianMeasure p = 0 :=
    integral_odd_mul_abs_rpow_genGaussian hp (by norm_num)
  have hm_xp : ∫ x : ℝ, x * |x| ^ p ∂genGaussianMeasure p = 0 :=
    integral_odd_mul_abs_rpow_genGaussian hp hp0.le
  have h1c : ∫ _ : ℝ, (1 : ℝ) ∂genGaussianMeasure p = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have ip := @integral_prod_mul ℝ ℝ _ _ (genGaussianMeasure p) (genGaussianMeasure p) _ _ ℝ _
  ext i j
  rw [covMatrix_map_apply hLp i j]
  change cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ lpPairVec5 p,
    ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ lpPairVec5 p; ν] = _
  rw [covariance_eq_sub (hLpI i) (hLpI j)]
  change (∫ q, (lpPairVec5 p q).ofLp i * (lpPairVec5 p q).ofLp j ∂ν) -
    (∫ q, (lpPairVec5 p q).ofLp i ∂ν) * (∫ q, (lpPairVec5 p q).ofLp j ∂ν) = _
  rw [hmean_i i, hmean_i j]
  dsimp only [ν]
  have hp_4_mul :
      p ^ (2 / p) * momentRatio p 2 * (p ^ (2 / p) * momentRatio p 2) =
        p ^ (4 / p) * momentRatio p 2 ^ 2 := by
    rw [← sq, mul_pow, hp_4]
  simp_rw [lpPairVec5_ofLp]
  fin_cases i <;> fin_cases j <;>
    dsimp only [lpCltMeanVec5, lpCltCovMatrix5, Matrix.of_apply, WithLp.ofLp_toLp] <;>
    simp only []
  · simp_rw [h_4]
    rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ (4 : ℝ)) = fun q ↦ |q.1| ^ (4 : ℝ) * (1 : ℝ) from
        funext fun _ ↦ (mul_one _).symm,
      ip (fun x : ℝ ↦ |x| ^ (4 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)), h1c, mul_one, hm_4,
      hp_4_mul]; ring
  · simp_rw [sq_abs]; rw [ip (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2), hm2]; ring
  · have hq : (fun q : ℝ × ℝ ↦ |q.1| ^ 2 * (q.1 * q.2)) =
        fun q ↦ (q.1 * |q.1| ^ (2 : ℝ)) * q.2 := funext fun q ↦ by rw [Real.rpow_two]; ring
    rw [hq, ip (fun x : ℝ ↦ x * |x| ^ (2 : ℝ)) (fun y : ℝ ↦ y), hm_x2, zero_mul]; ring
  · simp_rw [h_p2]
    rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ (p + 2)) = fun q ↦ |q.1| ^ (p + 2) * (1 : ℝ) from
        funext fun _ ↦ (mul_one _).symm,
      ip (fun x : ℝ ↦ |x| ^ (p + 2)) (fun _ : ℝ ↦ (1 : ℝ)), h1c, mul_one, hm_p2]; ring
  · rw [ip (fun x : ℝ ↦ |x| ^ 2) (fun y : ℝ ↦ |y| ^ p), hm_abs2, hm_p]; ring
  · simp_rw [sq_abs]
    rw [show (fun q : ℝ × ℝ ↦ q.2 ^ 2 * q.1 ^ 2) = fun q ↦ q.1 ^ 2 * q.2 ^ 2 from
        funext fun q ↦ mul_comm _ _,
      ip (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2), hm2]; ring
  · simp_rw [h_4]
    rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ (4 : ℝ)) = fun q ↦ (1 : ℝ) * |q.2| ^ (4 : ℝ) from
        funext fun _ ↦ (one_mul _).symm,
      ip (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ (4 : ℝ)), h1c, one_mul, hm_4,
      hp_4_mul]; ring
  · have hq : (fun q : ℝ × ℝ ↦ |q.2| ^ 2 * (q.1 * q.2)) =
        fun q ↦ q.1 * (q.2 * |q.2| ^ (2 : ℝ)) := funext fun q ↦ by rw [Real.rpow_two]; ring
    rw [hq, ip (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * |y| ^ (2 : ℝ)), hm1, zero_mul]; ring
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ 2 * |q.1| ^ p) = fun q ↦ |q.1| ^ p * |q.2| ^ 2 from
        funext fun q ↦ mul_comm _ _,
      ip (fun x : ℝ ↦ |x| ^ p) (fun y : ℝ ↦ |y| ^ 2), hm_p, hm_abs2]; ring
  · simp_rw [h_p2]
    rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ (p + 2)) = fun q ↦ (1 : ℝ) * |q.2| ^ (p + 2) from
        funext fun _ ↦ (one_mul _).symm,
      ip (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ (p + 2)), h1c, one_mul, hm_p2]; ring
  · have hq : (fun q : ℝ × ℝ ↦ q.1 * q.2 * |q.1| ^ 2) =
        fun q ↦ (q.1 * |q.1| ^ (2 : ℝ)) * q.2 := funext fun q ↦ by rw [Real.rpow_two]; ring
    rw [hq, ip (fun x : ℝ ↦ x * |x| ^ (2 : ℝ)) (fun y : ℝ ↦ y), hm_x2, zero_mul]; ring
  · have hq : (fun q : ℝ × ℝ ↦ q.1 * q.2 * |q.2| ^ 2) =
        fun q ↦ q.1 * (q.2 * |q.2| ^ (2 : ℝ)) := funext fun q ↦ by rw [Real.rpow_two]; ring
    rw [hq, ip (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * |y| ^ (2 : ℝ)), hm1, zero_mul]; ring
  · have hq : (fun q : ℝ × ℝ ↦ q.1 * q.2 * (q.1 * q.2)) = fun q ↦ q.1 ^ 2 * q.2 ^ 2 :=
      funext fun _ ↦ by ring
    rw [hq, ip (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2), hm2]; ring
  · have hq : (fun q : ℝ × ℝ ↦ q.1 * q.2 * |q.1| ^ p) = fun q ↦ (q.1 * |q.1| ^ p) * q.2 :=
      funext fun _ ↦ by ring
    rw [hq, ip (fun x : ℝ ↦ x * |x| ^ p) (fun y : ℝ ↦ y), hm_xp, zero_mul]; ring
  · have hq : (fun q : ℝ × ℝ ↦ q.1 * q.2 * |q.2| ^ p) = fun q ↦ q.1 * (q.2 * |q.2| ^ p) :=
      funext fun _ ↦ by ring
    rw [hq, ip (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * |y| ^ p), hm1, zero_mul]; ring
  · rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ p * |q.1| ^ 2) = fun q ↦ |q.1| ^ (p + 2) * (1 : ℝ) from
        funext fun q ↦ by rw [mul_comm, h_p2, mul_one],
      ip (fun x : ℝ ↦ |x| ^ (p + 2)) (fun _ : ℝ ↦ (1 : ℝ)), h1c, mul_one, hm_p2]; ring
  · rw [ip (fun x : ℝ ↦ |x| ^ p) (fun y : ℝ ↦ |y| ^ 2), hm_p, hm_abs2]; ring
  · have hq : (fun q : ℝ × ℝ ↦ |q.1| ^ p * (q.1 * q.2)) = fun q ↦ (q.1 * |q.1| ^ p) * q.2 :=
      funext fun _ ↦ by ring
    rw [hq, ip (fun x : ℝ ↦ x * |x| ^ p) (fun y : ℝ ↦ y), hm_xp, zero_mul]; ring
  · simp_rw [h_2p]
    rw [show (fun q : ℝ × ℝ ↦ |q.1| ^ (2 * p)) = fun q ↦ |q.1| ^ (2 * p) * (1 : ℝ) from
        funext fun _ ↦ (mul_one _).symm,
      ip (fun x : ℝ ↦ |x| ^ (2 * p)) (fun _ : ℝ ↦ (1 : ℝ)), h1c, mul_one, hm_2p]; ring
  · rw [ip (fun x : ℝ ↦ |x| ^ p) (fun y : ℝ ↦ |y| ^ p), hm_p]; ring
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ p * |q.1| ^ 2) = fun q ↦ |q.1| ^ 2 * |q.2| ^ p from
        funext fun q ↦ mul_comm _ _,
      ip (fun x : ℝ ↦ |x| ^ 2) (fun y : ℝ ↦ |y| ^ p), hm_abs2, hm_p]; ring
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ p * |q.2| ^ 2) = fun q ↦ (1 : ℝ) * |q.2| ^ (p + 2) from
        funext fun q ↦ by rw [mul_comm, h_p2, one_mul],
      ip (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ (p + 2)), h1c, one_mul, hm_p2]; ring
  · have hq : (fun q : ℝ × ℝ ↦ |q.2| ^ p * (q.1 * q.2)) = fun q ↦ q.1 * (q.2 * |q.2| ^ p) :=
      funext fun _ ↦ by ring
    rw [hq, ip (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * |y| ^ p), hm1, zero_mul]; ring
  · rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ p * |q.1| ^ p) = fun q ↦ |q.1| ^ p * |q.2| ^ p from
        funext fun q ↦ mul_comm _ _,
      ip (fun x : ℝ ↦ |x| ^ p) (fun y : ℝ ↦ |y| ^ p), hm_p]; ring
  · simp_rw [h_2p]
    rw [show (fun q : ℝ × ℝ ↦ |q.2| ^ (2 * p)) = fun q ↦ (1 : ℝ) * |q.2| ^ (2 * p) from
        funext fun _ ↦ (one_mul _).symm,
      ip (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ |y| ^ (2 * p)), h1c, one_mul, hm_2p]; ring

/-- Quadratic form of the normalized squared distance in the 5D delta-method coordinates. -/
def lpQuadRaw5 (p : ℝ) (v : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  v 0 * (v 3) ^ (-(2 / p)) + v 1 * (v 4) ^ (-(2 / p)) -
    2 * v 2 * (v 3) ^ (-(1 / p)) * (v 4) ^ (-(1 / p))

/-- Definitional expansion of `lpQuadRaw5`. -/
theorem lpQuadRaw5_def (p : ℝ) (v : EuclideanSpace ℝ (Fin 5)) :
    lpQuadRaw5 p v =
      v 0 * (v 3) ^ (-(2 / p)) + v 1 * (v 4) ^ (-(2 / p)) -
        2 * v 2 * (v 3) ^ (-(1 / p)) * (v 4) ^ (-(1 / p)) := by
  unfold lpQuadRaw5; rfl

/-- Regularized 5D delta-method map agreeing with normalized distance near `lpCltMeanVec5 p`. -/
def lpDeltaFn5 (p : ℝ) (v : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  let a := p ^ (2 / p) * momentRatio p 2
  Real.sqrt (max (v 0 * (max (v 3) (1 / 2)) ^ (-(2 / p)) +
    v 1 * (max (v 4) (1 / 2)) ^ (-(2 / p)) -
    2 * v 2 * (max (v 3) (1 / 2)) ^ (-(1 / p)) * (max (v 4) (1 / 2)) ^ (-(1 / p))) a)

/-- Definitional expansion of `lpDeltaFn5`. -/
theorem lpDeltaFn5_def (p : ℝ) (v : EuclideanSpace ℝ (Fin 5)) :
    lpDeltaFn5 p v =
      Real.sqrt (max (v 0 * (max (v 3) (1 / 2)) ^ (-(2 / p)) +
        v 1 * (max (v 4) (1 / 2)) ^ (-(2 / p)) -
        2 * v 2 * (max (v 3) (1 / 2)) ^ (-(1 / p)) * (max (v 4) (1 / 2)) ^ (-(1 / p)))
        (p ^ (2 / p) * momentRatio p 2)) := by
  unfold lpDeltaFn5; rfl

private def lpDeltaGrad5 (p : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  let a := p ^ (2 / p) * momentRatio p 2
  let c := 1 / (2 * Real.sqrt (2 * a))
  WithLp.toLp 2 (fun i : Fin 5 ↦
    match i with
    | 0 => c | 1 => c | 2 => -2 * c | 3 => -(2 * a / p) * c | 4 => -(2 * a / p) * c)

private lemma lpQuadRaw5_at_mean {p : ℝ} :
    lpQuadRaw5 p (lpCltMeanVec5 p) = 2 * (p ^ (2 / p) * momentRatio p 2) := by
  dsimp only [lpQuadRaw5, lpCltMeanVec5, WithLp.ofLp_toLp]
  simp only [Real.one_rpow, mul_one, mul_zero, sub_zero]; ring

/-- Value of `lpDeltaFn5 p` at the mean vector `lpCltMeanVec5 p` equals `cltMean p`. -/
theorem lpDeltaFn5_at_mean {p : ℝ} (hp : 1 ≤ p) :
    lpDeltaFn5 p (lpCltMeanVec5 p) = cltMean p := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  let a := p ^ (2 / p) * momentRatio p 2
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos hp0 _) hm2
  dsimp only [lpDeltaFn5]
  change Real.sqrt (max ((lpCltMeanVec5 p).ofLp 0 * (max ((lpCltMeanVec5 p).ofLp 3) (1 / 2)) ^
    (-(2 / p)) + (lpCltMeanVec5 p).ofLp 1 * (max ((lpCltMeanVec5 p).ofLp 4) (1 / 2)) ^ (-(2 / p)) -
    2 * (lpCltMeanVec5 p).ofLp 2 * (max ((lpCltMeanVec5 p).ofLp 3) (1 / 2)) ^ (-(1 / p)) *
      (max ((lpCltMeanVec5 p).ofLp 4) (1 / 2)) ^ (-(1 / p))) a) = _
  dsimp only [lpCltMeanVec5, WithLp.ofLp_toLp]
  rw [max_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  simp only [Real.one_rpow, mul_one, mul_zero, sub_zero]
  have h2a : p ^ (2 / p) * momentRatio p 2 + p ^ (2 / p) * momentRatio p 2 = 2 * a := by
    dsimp only [a]; ring
  rw [h2a, max_eq_left (by linarith : a ≤ 2 * a)]
  dsimp only [a]
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_mul (Real.rpow_nonneg hp0.le _),
    Real.sqrt_eq_rpow (p ^ (2 / p)), ← Real.rpow_mul hp0.le, cltMean_def, momentRatio_def]
  have hexp : (2 / p) * (1 / 2) = 1 / p := by ring
  have harg : (2 + 1) / p = 3 / p := by ring
  rw [hexp, harg]; ring

private lemma hasFDerivAt_lpDeltaFn5 {p : ℝ} (hp : 1 ≤ p) :
    HasFDerivAt (lpDeltaFn5 p) (innerSL ℝ (lpDeltaGrad5 p)) (lpCltMeanVec5 p) := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  let a := p ^ (2 / p) * momentRatio p 2
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos hp0 _) hm2
  let μ := lpCltMeanVec5 p
  let L (i : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hpow (i : Fin 5) (hi : μ i = 1) (r : ℝ) :
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 5) ↦ (v i) ^ r) (r • L i) μ := by
    have hd := Real.hasDerivAt_rpow_const (p := r) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    simp only [Real.one_rpow, mul_one] at hd; rw [← hi] at hd
    exact hd.comp_hasFDerivAt μ (L i).hasFDerivAt
  have ht0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0 * (v 3) ^ (-(2 / p)))
      (a • ((-(2 / p)) • L 3) + (1 : ℝ) • L 0) μ := by
    convert (L 0).hasFDerivAt.mul (hpow 3 rfl (-(2 / p))) using 1
    · ext v; simp only [Pi.mul_apply, PiLp.proj_apply, L]
    · ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
        Real.one_rpow, μ, lpCltMeanVec5, WithLp.ofLp_toLp, a, L]
  have ht1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1 * (v 4) ^ (-(2 / p)))
      (a • ((-(2 / p)) • L 4) + (1 : ℝ) • L 1) μ := by
    convert (L 1).hasFDerivAt.mul (hpow 4 rfl (-(2 / p))) using 1
    · ext v; simp only [Pi.mul_apply, PiLp.proj_apply, L]
    · ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
        Real.one_rpow, μ, lpCltMeanVec5, WithLp.ofLp_toLp, a, L]
  have ht2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 5) ↦
      2 * v 2 * (v 3) ^ (-(1 / p)) * (v 4) ^ (-(1 / p))) ((2 : ℝ) • L 2) μ := by
    have hmul := ((L 2).hasFDerivAt (x := μ)).const_mul (2 : ℝ)
    have hp34 := (hpow 3 rfl (-(1 / p))).mul (hpow 4 rfl (-(1 / p)))
    convert hmul.mul hp34 using 1
    · ext v; simp only [Pi.mul_apply, PiLp.proj_apply, L]; ring
    · ext v
      simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, μ,
        lpCltMeanVec5, WithLp.ofLp_toLp, Real.one_rpow, mul_zero, zero_mul, zero_add, one_mul, L]
  have hQ : HasFDerivAt (lpQuadRaw5 p)
      ((a • ((-(2 / p)) • L 3) + (1 : ℝ) • L 0) +
        (a • ((-(2 / p)) • L 4) + (1 : ℝ) • L 1) - (2 : ℝ) • L 2) μ :=
    (ht0.add ht1).sub ht2
  have hQμ : lpQuadRaw5 p μ = 2 * a := lpQuadRaw5_at_mean
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hQμ]; positivity)).comp_hasFDerivAt μ hQ
  rw [hQμ] at hsqrt
  have hlin_eq :
      (1 / (2 * Real.sqrt (2 * a))) •
        ((a • ((-(2 / p)) • L 3) + (1 : ℝ) • L 0) +
          (a • ((-(2 / p)) • L 4) + (1 : ℝ) • L 1) - (2 : ℝ) • L 2) =
      innerSL ℝ (lpDeltaGrad5 p) := by
    ext v
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, PiLp.proj_apply,
      innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_five, RCLike.inner_apply,
      conj_trivial, L]
    dsimp only [lpDeltaGrad5, WithLp.ofLp_toLp, a]; ring
  rw [hlin_eq] at hsqrt
  refine hsqrt.congr_of_eventuallyEq ?_
  have h3_ev : ∀ᶠ v : EuclideanSpace ℝ (Fin 5) in 𝓝 μ, 1 / 2 < v 3 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 3).continuousAt.tendsto.eventually
      (lt_mem_nhds (by change (1 / 2 : ℝ) < 1; norm_num))
  have h4_ev : ∀ᶠ v : EuclideanSpace ℝ (Fin 5) in 𝓝 μ, 1 / 2 < v 4 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) 4).continuousAt.tendsto.eventually
      (lt_mem_nhds (by change (1 / 2 : ℝ) < 1; norm_num))
  have hQ_ev : ∀ᶠ v : EuclideanSpace ℝ (Fin 5) in 𝓝 μ, a < lpQuadRaw5 p v :=
    hQ.continuousAt.tendsto.eventually (lt_mem_nhds (by rw [hQμ]; linarith))
  filter_upwards [h3_ev, h4_ev, hQ_ev] with v hv3 hv4 hvQ
  dsimp only [lpDeltaFn5, Function.comp_def]
  rw [max_eq_left hv3.le, max_eq_left hv4.le]
  change Real.sqrt (max (lpQuadRaw5 p v) a) = Real.sqrt (lpQuadRaw5 p v)
  rw [max_eq_left hvQ.le]

private lemma lpDeltaGrad5_quad_form {p : ℝ} (hp : 1 ≤ p) :
    (lpDeltaGrad5 p).ofLp ⬝ᵥ (lpCltCovMatrix5 p).mulVec (lpDeltaGrad5 p).ofLp =
      cltVarianceCorrected p := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  let a := p ^ (2 / p) * momentRatio p 2
  let b := p ^ (4 / p) * (momentRatio p 4 - momentRatio p 2 ^ 2)
  let c := 1 / (2 * Real.sqrt (2 * a))
  have ha : 0 < a := mul_pos (Real.rpow_pos_of_pos hp0 _) hm2
  have ha_sq : a ^ 2 = p ^ (4 / p) * (momentRatio p 2) ^ 2 := by
    dsimp only [a]; rw [mul_pow, ← Real.rpow_natCast (p ^ (2 / p)) 2, ← Real.rpow_mul hp0.le]
    congr 2; push_cast; ring
  have hc_sq : c ^ 2 = 1 / (8 * a) := by
    dsimp only [c]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsn : Real.sqrt (2 * (p ^ (2 / p) * momentRatio p 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos two_pos ha)).ne'
  have hdot :
      (lpDeltaGrad5 p).ofLp ⬝ᵥ (lpCltCovMatrix5 p).mulVec (lpDeltaGrad5 p).ofLp =
        c ^ 2 * (2 * b + 4 * a ^ 2 - 8 * a ^ 2 / p) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five]
    dsimp only [lpDeltaGrad5, lpCltCovMatrix5, Matrix.of_apply, WithLp.ofLp_toLp]
    simp only [show (0 : Fin 5).1 = 0 from rfl, show (1 : Fin 5).1 = 1 from rfl,
      show (2 : Fin 5).1 = 2 from rfl, show (3 : Fin 5).1 = 3 from rfl,
      show (4 : Fin 5).1 = 4 from rfl]
    dsimp only [a, b, c]
    field_simp [hp0.ne', hsn]; ring
  rw [hdot, hc_sq]
  dsimp only [b]; rw [ha_sq, cltVarianceCorrected_def]; dsimp only [a]
  have hp4_div : p ^ (4 / p) / p ^ (2 / p) = p ^ (2 / p) := by
    rw [← Real.rpow_sub hp0]; congr 1; ring
  calc
    1 / (8 * (p ^ (2 / p) * momentRatio p 2)) *
        (2 * (p ^ (4 / p) * (momentRatio p 4 - momentRatio p 2 ^ 2)) +
          4 * (p ^ (4 / p) * momentRatio p 2 ^ 2) -
          8 * (p ^ (4 / p) * momentRatio p 2 ^ 2) / p)
        = (p ^ (4 / p) / p ^ (2 / p)) *
            (momentRatio p 4 + (1 - 4 / p) * momentRatio p 2 ^ 2) / (4 * momentRatio p 2) := by
          field_simp [hp0.ne', hm2.ne', (Real.rpow_pos_of_pos hp0 (2 / p)).ne']; ring
    _ = _ := by rw [hp4_div]

/-- Five-dimensional Gaussian CLT and delta method for `lpDeltaFn5 p` evaluated at the sample
mean of i.i.d. `lpPairVec5 p` observations under `genGaussianPairSeqMeasure p`. -/
theorem clt_lpDeltaFn5_aux {p : ℝ} (hp : 1 ≤ p) (v : ℝ≥0)
    (hv : (v : ℝ) = cltVarianceCorrected p) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ : ℕ ↦ ℕ → ℝ × ℝ) _ _ _ _ _
      (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦
        Real.sqrt (n + 1 : ℝ) *
          (lpDeltaFn5 p (((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω k)) -
            lpDeltaFn5 p (lpCltMeanVec5 p)))
      atTop (id : ℝ → ℝ) (fun _ : ℕ ↦ genGaussianPairSeqMeasure p)
      (fun _ ↦ isProbabilityMeasure_genGaussianPairSeqMeasure hp)
      (gaussianReal 0 v) (instIsProbabilityMeasureGaussianReal 0 v) := by
  let P := genGaussianPairSeqMeasure p
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  have : IsProbabilityMeasure P := isProbabilityMeasure_genGaussianPairSeqMeasure hp
  have : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  let Z : ℕ → (ℕ → ℝ × ℝ) → EuclideanSpace ℝ (Fin 5) := fun k ω ↦ lpPairVec5 p (ω k)
  have hZ_meas : Measurable (lpPairVec5 p) := measurable_lpPairVec5 p
  have hindep : iIndepFun Z P := by
    rw [show P = Measure.infinitePi (fun _ : ℕ ↦ ν) from genGaussianPairSeqMeasure_def p]
    exact iIndepFun_infinitePi (fun _ ↦ hZ_meas)
  have heval (k : ℕ) : P.map (fun ω : ℕ → ℝ × ℝ ↦ ω k) = ν := by
    rw [show P = Measure.infinitePi (fun _ : ℕ ↦ ν) from genGaussianPairSeqMeasure_def p]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  have hident (k : ℕ) : IdentDistrib (Z k) (Z 0) P P := by
    refine ⟨(hZ_meas.comp (measurable_pi_apply k)).aemeasurable,
      (hZ_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hmap (j : ℕ) : P.map (Z j) = ν.map (lpPairVec5 p) := by
      change P.map (lpPairVec5 p ∘ fun ω ↦ ω j) = _
      rw [← Measure.map_map hZ_meas (measurable_pi_apply j), heval j]
    rw [hmap k, hmap 0]
  have hLp : MemLp (Z 0) 2 P := by
    have hcomp : Z 0 = lpPairVec5 p ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := rfl
    rw [hcomp]
    refine (memLp_map_measure_iff ?_ (measurable_pi_apply 0).aemeasurable).mp ?_
    · rw [heval 0]; exact (memLp_lpPairVec5 hp).aestronglyMeasurable
    · rw [heval 0]; exact memLp_lpPairVec5 hp
  have hmean : ∫ ω, Z 0 ω ∂P = lpCltMeanVec5 p := by
    have hmap_int : ∫ y, lpPairVec5 p y ∂(P.map (fun ω : ℕ → ℝ × ℝ ↦ ω 0)) =
        ∫ ω, lpPairVec5 p (ω 0) ∂P :=
      integral_map (measurable_pi_apply 0).aemeasurable
        (heval 0 ▸ (memLp_lpPairVec5 hp).aestronglyMeasurable)
    change ∫ ω, lpPairVec5 p (ω 0) ∂P = lpCltMeanVec5 p
    rw [← hmap_int, heval 0]; exact mean_map_lpPairVec5 hp
  have hcov : TauCeti.covMatrix (P.map (Z 0)) = lpCltCovMatrix5 p := by
    have hmap : P.map (Z 0) = ν.map (lpPairVec5 p) := by
      change P.map (lpPairVec5 p ∘ fun ω ↦ ω 0) = _
      rw [← Measure.map_map hZ_meas (measurable_pi_apply 0), heval 0]
    rw [hmap, covMatrix_map_lpPairVec5 hp]
  have hS : (lpCltCovMatrix5 p).PosSemidef := hcov ▸ posSemidef_covMatrix_map hLp
  have h5d := (tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (lpCltCovMatrix5 p)) (Z := id)
    hindep hident hLp (hcov ▸ HasLaw.id)).comp_tendsto (tendsto_add_atTop_nat 1)
  have h5d_scaled :
      TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦
          Real.sqrt (n + 1 : ℝ) •
            (((n + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1), Z k ω) - lpCltMeanVec5 p))
        atTop (id : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
        (fun _ : ℕ ↦ P) (multivariateGaussian 0 (lpCltCovMatrix5 p)) := by
    refine h5d.congr' (fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    · have hsum_m : Measurable (fun ω : ℕ → ℝ × ℝ ↦ ∑ k ∈ Finset.range (n + 1), Z k ω) :=
        Finset.measurable_sum (Finset.range (n + 1)) fun k _ ↦
          hZ_meas.comp (measurable_pi_apply k)
      exact (measurable_const_smul _).comp_aemeasurable
        (((measurable_const_smul _).comp hsum_m).sub_const _).aemeasurable
    · dsimp only [Function.comp_def]
      rw [Nat.cast_add, Nat.cast_one, hmean]
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hs : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      have hsq : Real.sqrt (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹) = (Real.sqrt (n + 1 : ℝ))⁻¹ := by
        calc
          Real.sqrt (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹)
              = (Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ)) *
                  ((n + 1 : ℝ)⁻¹) * (Real.sqrt (n + 1 : ℝ))⁻¹ := by field_simp [hs]
          _ = (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹) * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
                rw [Real.mul_self_sqrt hn0.le]
          _ = (Real.sqrt (n + 1 : ℝ))⁻¹ := by field_simp [hn0.ne', hs]
      have h1 : (Real.sqrt (n + 1 : ℝ))⁻¹ * (n + 1 : ℝ) = Real.sqrt (n + 1 : ℝ) := by
        rw [← hsq]; field_simp [hs, hn0.ne']
      rw [smul_sub, smul_sub, smul_smul, smul_smul, hsq, h1]
  have hdelta_meas : Measurable (lpDeltaFn5 p) := by
    have hc (i : Fin 5) : Measurable (fun v : EuclideanSpace ℝ (Fin 5) ↦ v i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i).measurable
    have hm3 : Measurable (fun v : EuclideanSpace ℝ (Fin 5) ↦ max (v 3) (1 / 2 : ℝ)) :=
      (hc 3).max measurable_const
    have hm4 : Measurable (fun v : EuclideanSpace ℝ (Fin 5) ↦ max (v 4) (1 / 2 : ℝ)) :=
      (hc 4).max measurable_const
    exact (((((hc 0).mul (hm3.pow_const _)).add ((hc 1).mul (hm4.pow_const _))).sub
      (((measurable_const.mul (hc 2)).mul (hm3.pow_const _)).mul
        (hm4.pow_const _))).max measurable_const).sqrt
  have hv_eq :
      (⟨(lpDeltaGrad5 p).ofLp ⬝ᵥ (lpCltCovMatrix5 p).mulVec (lpDeltaGrad5 p).ofLp,
        hS.dotProduct_mulVec_nonneg (lpDeltaGrad5 p).ofLp⟩ : ℝ≥0) = v :=
    NNReal.coe_injective ((lpDeltaGrad5_quad_form hp).trans hv.symm)
  exact scalar_delta_method hS h5d_scaled HasLaw.id hdelta_meas
    (hasFDerivAt_lpDeltaFn5 hp) (W := id) (P'' := gaussianReal 0 v) (hv_eq ▸ HasLaw.id)

end Papers.arxiv_2512_24367
