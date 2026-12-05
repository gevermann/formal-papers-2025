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
public import Papers.arxiv_2512_24367.LpBallCLTRepair5D
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.StrongLaw

/-!
# Central Limit Theorem on the Boundary $\partial B_p^{n+1}$

Formalization of the boundary case of Theorem `Thm:CLTforlpballs` (`20261026_distance.tex`,
`arXiv:2512.24367v2`, Section 1.1, lines 182–195, and Section 4.1, lines 818–940):

1. Algebraic identification of the squared normalized distance on $\partial B_p^{n+1}$ with
   `lpDeltaFn5 p` evaluated at the 5D empirical mean on the joint high-probability event.
2. Coupling transfer via `TendstoInDistribution.of_asympEquivInDist` (`clt_lpSphere_coupling_aux`)
   and the Schechtman–Zinn cone-measure representation, yielding
   $\sqrt{n+1}(\mathrm{dist}_p(X^{(n+1)}, Y^{(n+1)}) - c_p) \xrightarrow{d}
   \mathcal{N}(0, \sigma_p^2)$ on $\partial B_p^{n+1}$ (`clt_lpSphere_corrected`, where
   `cltVarianceCorrected p` is definitionally `cltVariance p`).

## Main declarations

- `Papers.arxiv_2512_24367.lpNorm_genGaussianVec_eq`.
- `Papers.arxiv_2512_24367.measurable_genGaussianVecPair5`.
- `Papers.arxiv_2512_24367.clt_lpSphere_coupling_aux`,
  `Papers.arxiv_2512_24367.clt_lpSphere_corrected`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 1.1, Theorem `Thm:CLTforlpballs` (lines 182–195) and Section 4.1 (lines 818–940):
    `clt_lpSphere_coupling_aux`, `clt_lpSphere_corrected`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

private lemma normDist_radialProj_sq_eq (p : ℝ) (n : ℕ)
    (G G' : EuclideanSpace ℝ (Fin (n + 1))) (hG : 0 < lpNorm p G) (hG' : 0 < lpNorm p G') :
    (normDist p (n + 1) (radialProj p G) (radialProj p G')) ^ 2 =
      (n + 1 : ℝ) ^ (2 / p - 1) *
        (‖G‖ ^ 2 * (lpNorm p G) ^ (-(2 : ℝ)) + ‖G'‖ ^ 2 * (lpNorm p G') ^ (-(2 : ℝ)) -
          2 * ⟪G, G'⟫_ℝ * (lpNorm p G) ^ (-(1 : ℝ)) * (lpNorm p G') ^ (-(1 : ℝ))) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hinner :
      ‖radialProj p G - radialProj p G'‖ ^ 2 =
        ‖G‖ ^ 2 * (lpNorm p G) ^ (-(2 : ℝ)) + ‖G'‖ ^ 2 * (lpNorm p G') ^ (-(2 : ℝ)) -
          2 * ⟪G, G'⟫_ℝ * (lpNorm p G) ^ (-(1 : ℝ)) * (lpNorm p G') ^ (-(1 : ℝ)) := by
    rw [← real_inner_self_eq_norm_sq, radialProj_def, radialProj_def,
      inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm G' G]
    simp only [conj_trivial, Real.rpow_neg hG.le, Real.rpow_neg hG'.le, Real.rpow_two,
      Real.rpow_one]
    ring
  rw [normDist_def, mul_pow]
  push_cast
  rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ (1 / p - 1 / 2)) 2, ← Real.rpow_mul hn0.le, hinner]
  have hexp : (1 / p - 1 / 2) * (2 : ℕ) = 2 / p - 1 := by push_cast; ring
  rw [hexp]

/-- Factorization of the $l_p^{n+1}$-norm of the prefix vector `(x 0, ..., x n)` into
$(n + 1)^{1/p}$ times the empirical $p$-th root mean. -/
lemma lpNorm_genGaussianVec_eq {p : ℝ} (hp : 0 < p) (n : ℕ) (x : ℕ → ℝ) :
    lpNorm p (WithLp.toLp 2 (fun i : Fin (n + 1) ↦ x i.1)) = (n + 1 : ℝ) ^ (1 / p) *
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |x i| ^ p) ^ (1 / p)) := by
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  rw [lpNorm_def hp]; dsimp only [WithLp.ofLp_toLp]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ |x k| ^ p) (n + 1),
    ← Real.mul_rpow hn0.le (by positivity), mul_inv_cancel_left₀ hn0.ne']

private lemma lpDeltaFn5_at_sampleMean {p : ℝ} (hp : 1 ≤ p) (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (h3 : 1 / 2 < (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1| ^ p)))
    (h4 : 1 / 2 < (((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).2| ^ p)))
    (hd : Real.sqrt (p ^ (2 / p) * momentRatio p 2) <
      normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
        (radialProj p (genGaussianVecSnd n ω))) :
    lpDeltaFn5 p (((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω k)) =
      normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
        (radialProj p (genGaussianVecSnd n ω)) := by
  have hp0 : 0 < p := by linarith
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  let Y := ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω k)
  let G := genGaussianVecFst n ω
  let G' := genGaussianVecSnd n ω
  have hY0 : Y 0 = (n + 1 : ℝ)⁻¹ * ‖G‖ ^ 2 := by
    dsimp only [Y, G]
    rw [genGaussianVecFst_def, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, lpPairVec5_0,
      Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ω k).1 ^ 2) (n + 1)]
  have hY1 : Y 1 = (n + 1 : ℝ)⁻¹ * ‖G'‖ ^ 2 := by
    dsimp only [Y, G']
    rw [genGaussianVecSnd_def, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, lpPairVec5_1,
      Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ω k).2 ^ 2) (n + 1)]
  have hY2 : Y 2 = (n + 1 : ℝ)⁻¹ * ⟪G, G'⟫_ℝ := by
    dsimp only [Y, G, G']
    rw [genGaussianVecFst_def, genGaussianVecSnd_def, PiLp.inner_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, lpPairVec5_2,
      RCLike.inner_apply, conj_trivial]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ω k).2 * (ω k).1) (n + 1)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hY3 : Y 3 = (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1| ^ p := by
    dsimp only [Y]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, lpPairVec5_3]
  have hY4 : Y 4 = (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).2| ^ p := by
    dsimp only [Y]
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, lpPairVec5_4]
  have hG_lp : lpNorm p G = ((n + 1 : ℝ) * Y 3) ^ (1 / p) := by
    dsimp only [G]; rw [genGaussianVecFst_def, lpNorm_def hp0]
    dsimp only [WithLp.ofLp_toLp]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(ω k).1| ^ p) (n + 1), hY3,
      mul_inv_cancel_left₀ hn0.ne']
  have hG'_lp : lpNorm p G' = ((n + 1 : ℝ) * Y 4) ^ (1 / p) := by
    dsimp only [G']; rw [genGaussianVecSnd_def, lpNorm_def hp0]
    dsimp only [WithLp.ofLp_toLp]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(ω k).2| ^ p) (n + 1), hY4,
      mul_inv_cancel_left₀ hn0.ne']
  have hY3_pos : 0 < Y 3 := by linarith
  have hY4_pos : 0 < Y 4 := by linarith
  have hG_pos : 0 < lpNorm p G := by rw [hG_lp]; exact Real.rpow_pos_of_pos (mul_pos hn0 hY3_pos) _
  have hG'_pos : 0 < lpNorm p G' := by
    rw [hG'_lp]; exact Real.rpow_pos_of_pos (mul_pos hn0 hY4_pos) _
  have hrpow_id (y r : ℝ) (hy : 0 < y) :
      (((n + 1 : ℝ) * y) ^ (1 / p)) ^ (-r) = (n + 1 : ℝ) ^ (-(r / p)) * y ^ (-(r / p)) := by
    rw [Real.mul_rpow hn0.le hy.le,
      Real.mul_rpow (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hn0.le, ← Real.rpow_mul hy.le]
    congr 2 <;> ring
  have hn_exp : (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(2 / p)) = 1 := by
    calc
      (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(2 / p))
          = (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (-(2 / p)) := by
        rw [Real.rpow_one]
      _ = (n + 1 : ℝ) ^ (2 / p - 1 + 1 + -(2 / p)) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      _ = 1 := by
        have he : 2 / p - 1 + 1 + -(2 / p) = 0 := by ring
        rw [he, Real.rpow_zero]
  have hn_exp2 : (n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) *
      ((n + 1 : ℝ) ^ (-(1 / p)) * (n + 1 : ℝ) ^ (-(1 / p))) = 1 := by
    have hmul : (n + 1 : ℝ) ^ (-(1 / p)) * (n + 1 : ℝ) ^ (-(1 / p)) = (n + 1 : ℝ) ^ (-(2 / p)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [hmul]; exact hn_exp
  have hnormG : ‖G‖ ^ 2 = (n + 1 : ℝ) * Y 0 := by
    rw [hY0, mul_inv_cancel_left₀ hn0.ne']
  have hnormG' : ‖G'‖ ^ 2 = (n + 1 : ℝ) * Y 1 := by
    rw [hY1, mul_inv_cancel_left₀ hn0.ne']
  have hinnerG : ⟪G, G'⟫_ℝ = (n + 1 : ℝ) * Y 2 := by
    rw [hY2, mul_inv_cancel_left₀ hn0.ne']
  have hQ_eq : lpQuadRaw5 p Y =
      (normDist p (n + 1) (radialProj p G) (radialProj p G')) ^ 2 := by
    rw [normDist_radialProj_sq_eq p n G G' hG_pos hG'_pos, lpQuadRaw5_def]
    rw [hnormG, hnormG', hinnerG, hG_lp, hG'_lp, hrpow_id (Y 3) 2 hY3_pos, hrpow_id (Y 4) 2 hY4_pos,
      hrpow_id (Y 3) 1 hY3_pos, hrpow_id (Y 4) 1 hY4_pos]
    calc
      Y 0 * Y 3 ^ (-(2 / p)) + Y 1 * Y 4 ^ (-(2 / p)) -
          2 * Y 2 * Y 3 ^ (-(1 / p)) * Y 4 ^ (-(1 / p))
          = ((n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-(2 / p))) *
              (Y 0 * Y 3 ^ (-(2 / p)) + Y 1 * Y 4 ^ (-(2 / p))) -
            ((n + 1 : ℝ) ^ (2 / p - 1) * (n + 1 : ℝ) *
              ((n + 1 : ℝ) ^ (-(1 / p)) * (n + 1 : ℝ) ^ (-(1 / p)))) *
              (2 * Y 2 * Y 3 ^ (-(1 / p)) * Y 4 ^ (-(1 / p))) := by
            rw [hn_exp, hn_exp2, one_mul, one_mul]
      _ = (n + 1 : ℝ) ^ (2 / p - 1) *
            ((n + 1 : ℝ) * Y 0 * ((n + 1 : ℝ) ^ (-(2 / p)) * Y 3 ^ (-(2 / p))) +
              (n + 1 : ℝ) * Y 1 * ((n + 1 : ℝ) ^ (-(2 / p)) * Y 4 ^ (-(2 / p))) -
              2 * ((n + 1 : ℝ) * Y 2) * ((n + 1 : ℝ) ^ (-(1 / p)) * Y 3 ^ (-(1 / p))) *
                ((n + 1 : ℝ) ^ (-(1 / p)) * Y 4 ^ (-(1 / p)))) := by ring
  rw [lpDeltaFn5_def, max_eq_left (by linarith : (1 / 2 : ℝ) ≤ Y 3),
    max_eq_left (by linarith : (1 / 2 : ℝ) ≤ Y 4), ← lpQuadRaw5_def, hQ_eq]
  have hd_nn : 0 ≤ normDist p (n + 1) (radialProj p G) (radialProj p G') := by
    rw [normDist_def]; positivity
  have ha_le : p ^ (2 / p) * momentRatio p 2 ≤
      (normDist p (n + 1) (radialProj p G) (radialProj p G')) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hd (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt
      (mul_nonneg (Real.rpow_nonneg hp0.le _) (momentRatio_pos hp (by norm_num)).le)] at hsq
    exact hsq.le
  rw [max_eq_left ha_le, Real.sqrt_sq hd_nn]

private lemma ae_tendsto_normDist_radialProj {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦ normDist p (n + 1)
        (radialProj p (genGaussianVecFst n ω)) (radialProj p (genGaussianVecSnd n ω)))
        atTop (nhds (cltMean p)) := by
  have hp0 : 0 < p := by linarith
  have : IsProbabilityMeasure (genGaussianMeasure p) := isProbabilityMeasure_genGaussianMeasure hp
  let ν := (genGaussianMeasure p).prod (genGaussianMeasure p)
  have h10 : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * (1 : ℝ)) ν :=
    (integrable_pow_genGaussian5 hp 2).mul_prod (integrable_const 1)
  have h11 : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) ν := by
    simpa only [pow_one] using
      (integrable_pow_genGaussian5 hp 1).mul_prod (integrable_pow_genGaussian5 hp 1)
  have h01 : Integrable (fun q : ℝ × ℝ ↦ (1 : ℝ) * q.2 ^ 2) ν :=
    (integrable_const 1).mul_prod (integrable_pow_genGaussian5 hp 2)
  have heq_sq : (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) = fun q : ℝ × ℝ ↦
      (q.1 ^ 2 * (1 : ℝ) - 2 * (q.1 * q.2)) + (1 : ℝ) * q.2 ^ 2 := by
    ext q; rw [sq_abs]; ring
  have hsq_int : Integrable (fun q : ℝ × ℝ ↦ |q.1 - q.2| ^ 2) ν := by
    rw [heq_sq]; exact (h10.sub (h11.const_mul 2)).add h01
  have hsq_mean : ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 2 ∂ν = 2 * p ^ (2 / p) * momentRatio p 2 := by
    have ha := integral_add (h10.sub (h11.const_mul 2)) h01
    have hs := integral_sub h10 (h11.const_mul 2)
    change ∫ q : ℝ × ℝ, |q.1 - q.2| ^ 2 ∂ν = _
    rw [heq_sq]
    change ∫ q : ℝ × ℝ, ((fun q : ℝ × ℝ ↦ q.1 ^ 2 * (1 : ℝ)) -
        fun q : ℝ × ℝ ↦ 2 * (q.1 * q.2)) q + (1 : ℝ) * q.2 ^ 2 ∂ν = _
    rw [ha]
    change ∫ a : ℝ × ℝ, (a.1 ^ 2 * (1 : ℝ) - 2 * (a.1 * a.2)) ∂ν +
        ∫ a : ℝ × ℝ, (1 : ℝ) * a.2 ^ 2 ∂ν = _
    rw [hs, integral_const_mul]
    dsimp only [ν]
    rw [integral_prod_mul (μ := genGaussianMeasure p) (ν := genGaussianMeasure p)
        (fun x ↦ x ^ 2) (fun _ ↦ (1 : ℝ)),
      integral_prod_mul (μ := genGaussianMeasure p) (ν := genGaussianMeasure p)
        (fun x ↦ x) (fun y ↦ y),
      integral_prod_mul (μ := genGaussianMeasure p) (ν := genGaussianMeasure p)
        (fun _ ↦ (1 : ℝ)) (fun y ↦ y ^ 2),
      integral_pow_one_genGaussian5 hp, integral_pow_two_genGaussian5 hp,
      integral_const, probReal_univ, one_smul]
    ring
  have hslln : ∀ᵐ ω ∂genGaussianPairSeqMeasure p,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, |(ω i).1 - (ω i).2| ^ 2)
        atTop (nhds (2 * p ^ (2 / p) * momentRatio p 2)) := by
    rw [genGaussianPairSeqMeasure_def, ← hsq_mean]
    exact TauCeti.Probability.strong_law_ae_infinitePi ν hsq_int
  filter_upwards [ae_tendsto_lpNorm_rpow_fst hp, ae_tendsto_lpNorm_rpow_snd hp,
    ae_tendsto_l2Norm_snd hp, hslln] with ω h1 h2 hl2 hsq
  have h1_inv : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹)
      atTop (nhds 1) := by simpa only [inv_one] using h1.inv₀ one_ne_zero
  have hratio : Tendsto (fun n : ℕ ↦
      lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p)) /
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ p) ^ (1 / p)))
        atTop (nhds 1) := by convert h1.div h2 one_ne_zero using 1; norm_num
    refine hdiv.congr' ?_
    filter_upwards [h2.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n _
    have hn_p : (0 : ℝ) < (n + 1 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    rw [genGaussianVecFst_def, genGaussianVecSnd_def,
      lpNorm_genGaussianVec_eq hp0 n (fun k ↦ (ω k).1),
      lpNorm_genGaussianVec_eq hp0 n (fun k ↦ (ω k).2), mul_div_mul_left _ _ hn_p.ne']
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
        (radialProj p (genGaussianVecSnd n ω)) -
      ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)) *
        ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖) atTop (nhds 0) := by
    have hprod : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
          |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)))
        atTop (nhds (1 * 0 * (p ^ (1 / p) * Real.sqrt (momentRatio p 2)))) :=
      (h1_inv.mul (by simpa only [sub_self, abs_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).abs)).mul hl2
    rw [one_mul, zero_mul] at hprod
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn1
    rw [Real.norm_eq_abs]
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have hG_eq : lpNorm p (genGaussianVecFst n ω) = (n + 1 : ℝ) ^ (1 / p) *
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p)) := by
      rw [genGaussianVecFst_def]; exact lpNorm_genGaussianVec_eq hp0 n fun i ↦ (ω i).1
    have hG_pos : 0 < lpNorm p (genGaussianVecFst n ω) := by
      rw [hG_eq]; exact mul_pos (Real.rpow_pos_of_pos hn0 _) (by linarith)
    have hdiff_v : radialProj p (genGaussianVecFst n ω) - radialProj p (genGaussianVecSnd n ω) =
        (lpNorm p (genGaussianVecFst n ω))⁻¹ •
          (genGaussianVecFst n ω -
            (lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)) •
              genGaussianVecSnd n ω) := by
      rw [radialProj_def, radialProj_def, smul_sub, smul_smul, div_eq_mul_inv,
        inv_mul_cancel_left₀ hG_pos.ne']
    have hn_p : normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
          (radialProj p (genGaussianVecSnd n ω)) =
        ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)) *
          ‖genGaussianVecFst n ω -
            (lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)) •
              genGaussianVecSnd n ω‖ := by
      rw [normDist_def, hdiff_v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le),
        div_eq_mul_inv]; push_cast; ring
    have hc_nn : 0 ≤ (n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω) :=
      div_nonneg (Real.rpow_nonneg hn0.le _) hG_pos.le
    let c := (n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)
    have htri : |normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
          (radialProj p (genGaussianVecSnd n ω)) -
        c * ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖| ≤
        c * |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
          ‖genGaussianVecSnd n ω‖ := by
      rw [hn_p, ← mul_sub, abs_mul, abs_of_nonneg hc_nn, mul_assoc, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left
        (abs_norm_sub_sub_norm_sub_smul_le _ (genGaussianVecFst n ω) (genGaussianVecSnd n ω)) hc_nn
    have hexp : (n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p)) =
        (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn0]; congr 1; ring
    have hnorm2 : ‖genGaussianVecSnd n ω‖ =
        (∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ) := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow, genGaussianVecSnd_def]
      dsimp only [WithLp.ofLp_toLp]; simp_rw [Real.norm_eq_abs]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(ω k).2| ^ 2) (n + 1)]
    have hrhs : c * |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
        ‖genGaussianVecSnd n ω‖ =
        (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
          |1 - lpNorm p (genGaussianVecFst n ω) / lpNorm p (genGaussianVecSnd n ω)| *
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)) := by
      have hc_eq : c =
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
            (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [c]
        rw [hG_eq, div_eq_mul_inv ((n + 1 : ℝ) ^ (1 / p - 1 / 2)), mul_inv_rev,
          ← Real.rpow_neg hn0.le]
        calc
          (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
              ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
                (n + 1 : ℝ) ^ (-(1 / p)))
              = (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
                  ((n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p))) := by ring
          _ = _ := by rw [hexp]
      have hrhs_fac :
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ)) =
          (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i ∈ Finset.range (n + 1), |(ω i).2| ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hn0.le) (by positivity), Real.inv_rpow hn0.le,
          ← Real.rpow_neg hn0.le]
      rw [hc_eq, hnorm2, hrhs_fac]; ring
    exact htri.trans_eq hrhs
  have happrox_lim : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)) *
        ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖) atTop (nhds (cltMean p)) := by
    have hsq_succ : Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1 - (ω i).2| ^ 2)
        atTop (nhds (2 * p ^ (2 / p) * momentRatio p 2)) :=
      (hsq.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hsqrt_sq := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_succ
    have hsqrt_val : Real.sqrt (2 * p ^ (2 / p) * momentRatio p 2) = cltMean p := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le,
        Real.sqrt_eq_rpow (p ^ (2 / p)), ← Real.rpow_mul hp0.le, cltMean_def, momentRatio_def]
      have hexp : (2 / p) * (1 / 2) = 1 / p := by ring
      have harg : (2 + 1) / p = 3 / p := by ring
      rw [hexp, harg]; ring
    rw [hsqrt_val] at hsqrt_sq
    have hprod_eq : Tendsto (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω)) *
          ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖)
        atTop (nhds (1 * cltMean p)) := by
      refine (h1_inv.mul hsqrt_sq).congr fun n ↦ ?_
      have hn0 : (0 : ℝ) < n + 1 := by positivity
      have hexp : (n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p)) =
          (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hn0]; congr 1; ring
      dsimp only [Function.comp_def]
      have hlhs_fac :
          Real.sqrt ((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1 - (ω i).2| ^ 2) =
          (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i ∈ Finset.range (n + 1), |(ω i).1 - (ω i).2| ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (inv_nonneg.mpr hn0.le) (by positivity),
          Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]
      have hrhs_c :
          (n + 1 : ℝ) ^ (1 / p - 1 / 2) / lpNorm p (genGaussianVecFst n ω) =
          (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
            (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [genGaussianVecFst_def, lpNorm_genGaussianVec_eq hp0 n (fun k ↦ (ω k).1),
          div_eq_mul_inv ((n + 1 : ℝ) ^ (1 / p - 1 / 2)), mul_inv_rev, ← Real.rpow_neg hn0.le]
        calc
          (n + 1 : ℝ) ^ (1 / p - 1 / 2) *
              ((((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
                (n + 1 : ℝ) ^ (-(1 / p)))
              = (((n + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), |(ω i).1| ^ p) ^ (1 / p))⁻¹ *
                  ((n + 1 : ℝ) ^ (1 / p - 1 / 2) * (n + 1 : ℝ) ^ (-(1 / p))) := by ring
          _ = _ := by rw [hexp]
      have hrhs_n : ‖genGaussianVecFst n ω - genGaussianVecSnd n ω‖ =
          (∑ i ∈ Finset.range (n + 1), |(ω i).1 - (ω i).2| ^ 2) ^ (1 / 2 : ℝ) := by
        rw [genGaussianVecFst_def, genGaussianVecSnd_def, EuclideanSpace.norm_eq,
          Real.sqrt_eq_rpow]
        simp_rw [PiLp.sub_apply, Real.norm_eq_abs]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(ω k).1 - (ω k).2| ^ 2) (n + 1)]
      rw [hlhs_fac, hrhs_c, hrhs_n]; ring
    rwa [one_mul] at hprod_eq
  have hlim := (hdiff_lim.add happrox_lim).congr fun n ↦ sub_add_cancel _ _
  rwa [zero_add] at hlim

/-- Measurability of the pair `(genGaussianVecFst n ω, genGaussianVecSnd n ω)` on the infinite
product space. -/
lemma measurable_genGaussianVecPair5 (n : ℕ) :
    Measurable (fun ω : ℕ → ℝ × ℝ ↦ (genGaussianVecFst n ω, genGaussianVecSnd n ω)) := by
  have hf : Measurable (genGaussianVecFst n) := by
    rw [show genGaussianVecFst n = fun ω ↦ WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).1) from
      funext (genGaussianVecFst_def n)]
    exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.1))
  have hs : Measurable (genGaussianVecSnd n) := by
    rw [show genGaussianVecSnd n = fun ω ↦ WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (ω i.1).2) from
      funext (genGaussianVecSnd_def n)]
    exact (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
  exact hf.prodMk hs

/-- Coupled boundary CLT for `normDist p (n + 1)` of radially projected $p$-generalized Gaussian
vectors on `genGaussianPairSeqMeasure p`. -/
theorem clt_lpSphere_coupling_aux {p : ℝ} (hp : 1 ≤ p) (μ₀ : ℝ) (hμ₀ : μ₀ = cltMean p)
    (v : ℝ≥0) (hv : (v : ℝ) = cltVarianceCorrected p) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ : ℕ ↦ ℕ → ℝ × ℝ) _ _ _ _ _
      (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦
        Real.sqrt (n + 1 : ℝ) *
          (normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
            (radialProj p (genGaussianVecSnd n ω)) - μ₀))
      atTop (id : ℝ → ℝ) (fun _ : ℕ ↦ genGaussianPairSeqMeasure p)
      (fun _ ↦ isProbabilityMeasure_genGaussianPairSeqMeasure hp)
      (gaussianReal 0 v) (instIsProbabilityMeasureGaussianReal 0 v) := by
  have hp0 : 0 < p := by linarith
  have hm2 : 0 < momentRatio p 2 := momentRatio_pos hp (by norm_num)
  let P := genGaussianPairSeqMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_genGaussianPairSeqMeasure hp
  let X (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
    Real.sqrt (n + 1 : ℝ) *
      (lpDeltaFn5 p (((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), lpPairVec5 p (ω k)) -
        lpDeltaFn5 p (lpCltMeanVec5 p))
  let Y (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
    Real.sqrt (n + 1 : ℝ) *
      (normDist p (n + 1) (radialProj p (genGaussianVecFst n ω))
        (radialProj p (genGaussianVecSnd n ω)) - μ₀)
  have hY_meas (n : ℕ) : Measurable (Y n) := by
    simp_rw [Y, normDist_def]
    exact measurable_const.mul ((measurable_const.mul
      (((measurable_radialProj p (n + 1)).comp
          (measurable_fst.comp (measurable_genGaussianVecPair5 n))).sub
        ((measurable_radialProj p (n + 1)).comp
          (measurable_snd.comp (measurable_genGaussianVecPair5 n)))).norm).sub_const _)
  have hmean_gt : Real.sqrt (p ^ (2 / p) * momentRatio p 2) < cltMean p := by
    have hcm : cltMean p = Real.sqrt 2 * Real.sqrt (p ^ (2 / p) * momentRatio p 2) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hp0.le _), Real.sqrt_eq_rpow (p ^ (2 / p)),
        ← Real.rpow_mul hp0.le, cltMean_def, momentRatio_def]
      have hexp : (2 / p) * (1 / 2) = 1 / p := by ring
      have harg : (2 + 1) / p = 3 / p := by ring
      rw [hexp, harg]; ring
    rw [hcm]
    nlinarith [Real.sqrt_pos.mpr (mul_pos (Real.rpow_pos_of_pos hp0 (2 / p)) hm2),
      show (1 : ℝ) < Real.sqrt 2 by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two]
  have hae_eq : ∀ᵐ ω ∂P, Tendsto (fun n ↦ |X n ω - Y n ω|) atTop (nhds 0) := by
    filter_upwards [ae_tendsto_lpNorm_rpow_fst hp, ae_tendsto_lpNorm_rpow_snd hp,
      ae_tendsto_normDist_radialProj hp] with ω h1 h2 hd
    have h1_p : Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).1| ^ p) atTop (nhds 1) := by
      have hpow := h1.rpow_const (p := p) (Or.inl one_ne_zero)
      rw [Real.one_rpow] at hpow
      refine hpow.congr fun n ↦ ?_
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h2_p : Tendsto (fun n : ℕ ↦
        (n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), |(ω k).2| ^ p) atTop (nhds 1) := by
      have hpow := h2.rpow_const (p := p) (Or.inl one_ne_zero)
      rw [Real.one_rpow] at hpow
      refine hpow.congr fun n ↦ ?_
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1_p.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      h2_p.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hd.eventually (lt_mem_nhds hmean_gt)] with n hn3 hn4 hnd
    dsimp only [X, Y]
    rw [lpDeltaFn5_at_sampleMean hp n ω hn3 hn4 hnd, lpDeltaFn5_at_mean hp, hμ₀, sub_self, abs_zero]
  have hdelta := clt_lpDeltaFn5_aux hp v hv
  exact TendstoInDistribution.of_asympEquivInDist hdelta
    (asympEquivInDist_of_ae_tendsto (fun n ↦ hdelta.forall_aemeasurable n)
      (fun n ↦ (hY_meas n).aemeasurable) hae_eq)
    (fun n ↦ (hY_meas n).aemeasurable)

/-- **Central limit theorem for random distances on $\partial B_p^{n+1}$** (Theorem
`Thm:CLTforlpballs`, `20261026_distance.tex`, `arXiv:2512.24367v2`, Section 1.1, lines 182–195,
and Section 4.1, lines 818–940): for every $1 \le p < \infty$ and independent
$X^{(n+1)}, Y^{(n+1)} \sim \mu_p^{n+1}$,
$$\sqrt{n+1}\bigl(\mathrm{dist}_p(X^{(n+1)}, Y^{(n+1)}) - c_p\bigr) \xrightarrow{d}
\mathcal{N}(0, \sigma_p^2),$$
where `cltVarianceCorrected p` is definitionally `cltVariance p`. -/
theorem clt_lpSphere_corrected {p : ℝ} (hp : 1 ≤ p) :
    @TendstoInDistribution ℕ ℝ ℝ
      (fun n ↦ EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _ _ _
      (fun (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ↦
        Real.sqrt (n + 1 : ℝ) * (normDist p (n + 1) q.1 q.2 - cltMean p))
      atTop id (fun n ↦ (coneMeasure p (n + 1)).prod (coneMeasure p (n + 1)))
      (fun n ↦
        let _ : IsProbabilityMeasure (coneMeasure p (n + 1)) :=
          isProbabilityMeasure_coneMeasure hp (Nat.succ_pos n)
        Measure.prod.instIsProbabilityMeasure _ _)
      (gaussianReal 0 ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩)
      (instIsProbabilityMeasureGaussianReal 0 _) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (coneMeasure p (n + 1)) := fun n ↦
    isProbabilityMeasure_coneMeasure hp (Nat.succ_pos n)
  have : IsProbabilityMeasure
      (gaussianReal 0 ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩) :=
    instIsProbabilityMeasureGaussianReal 0 _
  have : IsProbabilityMeasure (genGaussianPairSeqMeasure p) :=
    isProbabilityMeasure_genGaussianPairSeqMeasure hp
  let f (n : ℕ) (q : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
    Real.sqrt (n + 1 : ℝ) * (normDist p (n + 1) q.1 q.2 - cltMean p)
  have hf_meas (n : ℕ) : Measurable (f n) := by
    simp_rw [f, normDist_def]
    exact measurable_const.mul ((measurable_const.mul
      (continuous_fst.sub continuous_snd).norm.measurable).sub_const _)
  let g (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ :=
    f n (radialProj p (genGaussianVecFst n ω), radialProj p (genGaussianVecSnd n ω))
  have hmap (n : ℕ) :
      ((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map (f n) =
        (genGaussianPairSeqMeasure p).map (g n) := by
    have : IsProbabilityMeasure (genGaussianVecMeasure p (n + 1)) :=
      isProbabilityMeasure_genGaussianVecMeasure hp (n + 1)
    rw [← schechtman_zinn_sphere hp (Nat.succ_pos n),
      Measure.map_prod_map _ _ (measurable_radialProj p (n + 1)) (measurable_radialProj p (n + 1)),
      ← genGaussianPairSeqMeasure_map_vecPair hp n,
      Measure.map_map ((measurable_radialProj p (n + 1)).prodMap (measurable_radialProj p (n + 1)))
        (measurable_genGaussianVecPair5 n),
      Measure.map_map (hf_meas n)
        (((measurable_radialProj p (n + 1)).prodMap (measurable_radialProj p (n + 1))).comp
          (measurable_genGaussianVecPair5 n))]
    rfl
  have hclt := clt_lpSphere_coupling_aux hp (cltMean p) rfl
    ⟨cltVarianceCorrected p, (cltVarianceCorrected_pos hp).le⟩ rfl
  have hseq :
      (fun n ↦ (⟨((coneMeasure p (n + 1)).prod (coneMeasure p (n + 1))).map (f n),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(genGaussianPairSeqMeasure p).map (g n), inferInstance⟩ := by
    ext1 n; exact ProbabilityMeasure.toMeasure_injective (hmap n)
  refine ⟨fun n ↦ (hf_meas n).aemeasurable, aemeasurable_id, ?_⟩
  rw [hseq]
  exact hclt.tendsto

end Papers.arxiv_2512_24367
