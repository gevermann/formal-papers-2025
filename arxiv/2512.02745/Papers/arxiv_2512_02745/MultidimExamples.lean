module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NormalInverseGamma
public import Papers.arxiv_2512_02745.MultidimMomentBound
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Compactness.Compact

/-!
# Multivariate Student-$t$ COS-Admissibility and Heavy-Tailed Sharpness

This module formalizes the multivariate Student-$t$ application from Section 4 Remark 3 of Wang,
Shen, and Fang (`arXiv:2512.02745v1`), together with sharpness of the $p > d$ weighted $L^2$ moment
threshold in Proposition 2 (`\label{prop:moment-d}`):

1. **Integrability, global bound, and $L^2(\mathbb{R}^d)$ membership**: for every location
   $m \in \mathbb{R}^d$, scale matrix $S \in \mathbb{R}^{d \times d}$, and degrees of freedom
   $\nu \in \mathbb{R}$, `TauCeti.Probability.multivariateTPDFReal m S ν` is integrable, attains
   its global maximum at the mean $m$ when $\nu > 0$ and $S \succ 0$, and belongs to
   $L^2(\mathbb{R}^d)$.
2. **Weighted $L^2$ moment finiteness and COS-admissibility**: for $d \ge 1$, $\nu > 0$,
   $S \succ 0$, and $0 \le p < 2\nu + d$,
   $\int_{\mathbb{R}^d} |x|^p f(x)^2\,dx < \infty$, yielding $d$-dimensional COS-admissibility,
   $O(L^{-p})$ cubic tail-energy decay, rectangular truncation convergence as
   $\min_i L_i \to \infty$, and specialization to `ProbabilityTheory.isoStudentTPDFReal`.
3. **Heavy-tailed multidimensional sharpness and concrete $d = 2$ witness**: when
   $0 < \nu \le 1/2$, the classical $p = d + 1$ weighted $L^2$ moment
   $\int_{\mathbb{R}^d} |x|^{d+1} f(x)^2\,dx$ diverges; we exhibit a non-centered, non-isotropic
   bivariate Student-$t(1/2)$ witness that is COS-admissible with $O(L^{-5/2})$ decay while failing
   the $p = 3$ moment condition.

All proofs rely strictly on standard Lean axioms.

## Main declarations

* `integrable_multivariateTPDFReal`, `multivariateTPDFReal_le_at_mean`,
  `memLp_two_multivariateTPDFReal`: $L^1(\mathbb{R}^d)$ integrability, global maximum at $m$, and
  $L^2(\mathbb{R}^d)$ membership of `multivariateTPDFReal m S ν`.
* `integrable_norm_rpow_mul_multivariateTPDFReal_sq`: finiteness of
  $\int_{\mathbb{R}^d} |x|^p f(x)^2\,dx$ for $0 \le p < 2\nu + d$.
* `isCosAdmissible_multivariateTPDFReal`, `cosTailEnergy_multivariateTPDFReal_isBigO`,
  `tendsto_cosTailEnergyRect_multivariateTPDFReal`, `cosTailEnergyRect_multivariateTPDFReal_isBigO`,
  `isCosAdmissible_isoStudentTPDFReal`: COS-admissibility, $O(L^{-p})$ cubic and rectangular tail
  rates, and isotropic specialization.
* `not_integrable_norm_rpow_mul_multivariateTPDFReal_sq_of_le_half`,
  `exists_bivariate_heavyTail_studentT_cosAdmissible`: failure of the $p = d + 1$ moment for
  $0 < \nu \le 1/2$ and a non-diagonal bivariate Student-$t(1/2)$ witness.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 4):
  * Remark 3 (lines 507–509) and Proposition 2 (`\label{prop:moment-d}`, lines 291–314):
    `integrable_multivariateTPDFReal`, `multivariateTPDFReal_le_at_mean`,
    `memLp_two_multivariateTPDFReal`, `integrable_norm_rpow_mul_multivariateTPDFReal_sq`,
    `isCosAdmissible_multivariateTPDFReal`, `cosTailEnergy_multivariateTPDFReal_isBigO`,
    `tendsto_cosTailEnergyRect_multivariateTPDFReal`,
    `cosTailEnergyRect_multivariateTPDFReal_isBigO`, `isCosAdmissible_isoStudentTPDFReal`,
    `not_integrable_norm_rpow_mul_multivariateTPDFReal_sq_of_le_half`,
    `exists_bivariate_heavyTail_studentT_cosAdmissible`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set TauCeti.Probability Topology
open scoped ENNReal Real RealInnerProductSpace

namespace Papers.arxiv_2512_02745

section MultivariateTIntegrability

/-- Every multivariate Student-$t$ density `multivariateTPDFReal m S ν` is integrable over
$\mathbb{R}^d$. -/
theorem integrable_multivariateTPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ν : ℝ) :
    Integrable (TauCeti.Probability.multivariateTPDFReal m S ν) volume := by
  by_cases h : 0 < ν ∧ S.PosDef
  · refine ⟨(measurable_multivariateTPDFReal m S ν).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (multivariateTPDFReal_nonneg m S ν))]
    simp_rw [← multivariateTPDF_eq_ofReal]
    rw [lintegral_multivariateTPDF_eq_one m h.1 h.2]
    exact ENNReal.one_lt_top
  · have hzero : multivariateTPDFReal m S ν = 0 := by
      ext x
      rcases not_and_or.mp h with hν | hS
      · exact multivariateTPDFReal_of_nonpos m S (not_lt.mp hν) x
      · exact multivariateTPDFReal_of_not_posDef m ν hS x
    rw [hzero]
    exact integrable_zero _ _ _

/-- For $\nu > 0$ and positive-definite scale $S$, the multivariate Student-$t$ density attains its
global maximum at the location parameter $m$. -/
theorem multivariateTPDFReal_le_at_mean {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ} (hν : 0 < ν) (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateTPDFReal m S ν x ≤
      TauCeti.Probability.multivariateTPDFReal m S ν m := by
  rw [multivariateTPDFReal_of_posDef m hν hS x, multivariateTPDFReal_of_posDef m hν hS m]
  have hm_eq : (1 : ℝ) + ⟪m - m, S⁻¹.toEuclideanLin (m - m)⟫ / ν = 1 := by
    simp
  rw [hm_eq, Real.one_rpow, mul_one]
  have hq : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
  have hbase : (1 : ℝ) ≤ 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν := by
    linarith [div_nonneg hq hν.le]
  have hrpow :
      (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν) ^ (-((ν + (Fintype.card (Fin d) : ℝ)) / 2)) ≤
        1 := by
    have hexp : -((ν + (Fintype.card (Fin d) : ℝ)) / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hbase hexp
  have hΓ1 : 0 < Real.Gamma ((ν + (Fintype.card (Fin d) : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hdet := hS.det_pos
  exact mul_le_of_le_one_right (by positivity) hrpow

/-- Every multivariate Student-$t$ density `multivariateTPDFReal m S ν` belongs to
$L^2(\mathbb{R}^d)$. -/
theorem memLp_two_multivariateTPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ν : ℝ) :
    MemLp (TauCeti.Probability.multivariateTPDFReal m S ν) 2 volume := by
  by_cases h : 0 < ν ∧ S.PosDef
  · rw [memLp_two_iff_integrable_sq (measurable_multivariateTPDFReal m S ν).aestronglyMeasurable]
    refine ((integrable_multivariateTPDFReal m S ν).const_mul
      (multivariateTPDFReal m S ν m)).mono'
      ((measurable_multivariateTPDFReal m S ν).aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (multivariateTPDFReal_le_at_mean m h.1 h.2 x)
      (multivariateTPDFReal_nonneg m S ν x)
  · have hzero : multivariateTPDFReal m S ν = 0 := by
      ext x
      rcases not_and_or.mp h with hν | hS
      · exact multivariateTPDFReal_of_nonpos m S (not_lt.mp hν) x
      · exact multivariateTPDFReal_of_not_posDef m ν hS x
    rw [hzero]
    exact MemLp.zero

end MultivariateTIntegrability

section WeightedMomentsAndAdmissibility

private lemma exists_pos_mul_norm_sq_le_inner_inv {d : ℕ} (hd : 1 ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_sphere 0 1
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, S⁻¹.toEuclideanLin v⟫ :=
    continuous_id.inner T.continuous
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  have hinner_pos : ∀ {v : EuclideanSpace ℝ (Fin d)}, v ≠ 0 →
      0 < ⟪v, S⁻¹.toEuclideanLin v⟫ := by
    intro v hv
    have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
    have heq : ⟪v, S⁻¹.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ S⁻¹.mulVec v.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm]
    rw [heq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hS.inv).2 hv_lp
  refine ⟨⟪v₀, S⁻¹.toEuclideanLin v₀⟫, hinner_pos hv₀_ne, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hmin : ⟪v₀, S⁻¹.toEuclideanLin v₀⟫ ≤ ⟪u, S⁻¹.toEuclideanLin u⟫ := hv₀_min hu_mem
    have hu_eq : ⟪u, S⁻¹.toEuclideanLin u⟫ = (‖v‖ ^ 2)⁻¹ * ⟪v, S⁻¹.toEuclideanLin v⟫ := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [hu_eq, le_inv_mul_iff₀ (sq_pos_of_pos hvn)] at hmin
    simpa only [mul_comm] using hmin

/-- For $d \ge 1$, $\nu > 0$, positive-definite $S$, and $0 \le p < 2\nu + d$, the weighted $L^2$
moment $\int_{\mathbb{R}^d} |x|^p f(x)^2\,dx$ of the multivariate Student-$t$ density is finite. -/
theorem integrable_norm_rpow_mul_multivariateTPDFReal_sq {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν p : ℝ}
    (hν : 0 < ν) (hS : S.PosDef) (hp0 : 0 ≤ p) (hp : p < 2 * ν + (d : ℝ)) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖x‖ ^ p * (TauCeti.Probability.multivariateTPDFReal m S ν x) ^ 2)
      volume := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_inner_inv hd hS
  let a : ℝ := min 1 (c / ν)
  have ha_pos : 0 < a := lt_min zero_lt_one (div_pos hc_pos hν)
  have ha_le_one : a ≤ 1 := min_le_left _ _
  have ha_le_div : a ≤ c / ν := min_le_right _ _
  let K : ℝ := Real.Gamma ((ν + (d : ℝ)) / 2) /
    (Real.Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * √S.det)
  have hK_nn : 0 ≤ K := by
    have hΓ1 : 0 < Real.Gamma ((ν + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hdet := hS.det_pos
    positivity
  let B : ℝ := 2 * (1 + ‖m‖ ^ 2)
  have hB_pos : 0 < B := by positivity
  let C : ℝ := B ^ (p / 2) * (K ^ 2 * a ^ (-(ν + (d : ℝ))))
  let r : ℝ := 2 * ν + 2 * (d : ℝ) - p
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    rw [finrank_euclideanSpace_fin]
    dsimp [r]
    linarith
  have hdom0 :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖ ^ 2) ^ (-r / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hr
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x - m) volume volume := by
    simpa only [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-m)
  have hdom_sub :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x - m‖ ^ 2) ^ (-r / 2)) volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.addRight (-m)).measurableEmbedding).mpr hdom0
  have hdom :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ C * (1 + ‖x - m‖ ^ 2) ^ (-r / 2)) volume :=
    hdom_sub.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p * (multivariateTPDFReal m S ν x) ^ 2) volume :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0).measurable.mul
      ((measurable_multivariateTPDFReal m S ν).pow_const 2)).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
  have h1m_pos : 0 < 1 + ‖x - m‖ ^ 2 := by positivity
  have hquad_ge : a * (1 + ‖x - m‖ ^ 2) ≤ 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν := by
    have hq_ge : c * ‖x - m‖ ^ 2 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := hc_le (x - m)
    have hdiv : (c / ν) * ‖x - m‖ ^ 2 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hq_ge hν.le
    calc
      a * (1 + ‖x - m‖ ^ 2) = a * 1 + a * ‖x - m‖ ^ 2 := by ring
      _ ≤ 1 + (c / ν) * ‖x - m‖ ^ 2 := by gcongr; linarith
      _ ≤ 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν := by linarith
  have hrpow_pdf :
      (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν) ^ (-(ν + (d : ℝ))) ≤
        a ^ (-(ν + (d : ℝ))) * (1 + ‖x - m‖ ^ 2) ^ (-(ν + (d : ℝ))) := by
    have hexp : -(ν + (d : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos ha_pos h1m_pos) hquad_ge hexp
    rwa [Real.mul_rpow ha_pos.le h1m_pos.le] at hle
  have hpdf_sq :
      (multivariateTPDFReal m S ν x) ^ 2 =
        K ^ 2 * (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν) ^ (-(ν + (d : ℝ))) := by
    rw [multivariateTPDFReal_of_posDef m hν hS x, Fintype.card_fin, mul_pow]
    congr 1
    have hq_nn : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right (x - m)
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hnorm_sq_le : ‖x‖ ^ 2 ≤ B * (1 + ‖x - m‖ ^ 2) := by
    have htri : ‖x‖ ≤ ‖x - m‖ + ‖m‖ := by
      calc
        ‖x‖ = ‖(x - m) + m‖ := by abel_nf
        _ ≤ ‖x - m‖ + ‖m‖ := norm_add_le _ _
    have hsq1 : ‖x‖ ^ 2 ≤ (‖x - m‖ + ‖m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖x - m‖ + ‖m‖) ^ 2 ≤ 2 * ‖x - m‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - m‖ - ‖m‖)]
    have hleB : 2 * ‖x - m‖ ^ 2 + 2 * ‖m‖ ^ 2 ≤ B * (1 + ‖x - m‖ ^ 2) := by
      dsimp [B]
      nlinarith [sq_nonneg ‖x - m‖, sq_nonneg ‖m‖]
    linarith
  have hnorm_rpow_le : ‖x‖ ^ p ≤ B ^ (p / 2) * (1 + ‖x - m‖ ^ 2) ^ (p / 2) := by
    have hpow : (‖x‖ ^ 2) ^ (p / 2) ≤ (B * (1 + ‖x - m‖ ^ 2)) ^ (p / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hnorm_sq_le (by linarith)
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg _),
      Real.mul_rpow hB_pos.le h1m_pos.le] at hpow
    simpa [show (2 : ℝ) * (p / 2) = p by ring] using hpow
  calc
    ‖x‖ ^ p * (multivariateTPDFReal m S ν x) ^ 2
      = ‖x‖ ^ p * (K ^ 2 * (1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν) ^ (-(ν + (d : ℝ)))) := by
          rw [hpdf_sq]
    _ ≤ (B ^ (p / 2) * (1 + ‖x - m‖ ^ 2) ^ (p / 2)) *
          (K ^ 2 * (a ^ (-(ν + (d : ℝ))) * (1 + ‖x - m‖ ^ 2) ^ (-(ν + (d : ℝ))))) := by
        have hq1_nn : 0 ≤ 1 + ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / ν :=
          (mul_pos ha_pos h1m_pos).le.trans hquad_ge
        refine mul_le_mul hnorm_rpow_le (mul_le_mul_of_nonneg_left hrpow_pdf (sq_nonneg K))
          (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg hq1_nn _)) (by positivity)
    _ = C * ((1 + ‖x - m‖ ^ 2) ^ (p / 2) * (1 + ‖x - m‖ ^ 2) ^ (-(ν + (d : ℝ)))) := by
        dsimp [C]
        ring
    _ = C * (1 + ‖x - m‖ ^ 2) ^ (-r / 2) := by
        rw [← Real.rpow_add h1m_pos]
        congr 2
        dsimp [r]
        ring

/-- Every multivariate Student-$t$ density with $d \ge 1$, $\nu > 0$, and positive-definite scale
$S$ is $d$-dimensional COS-admissible. -/
theorem isCosAdmissible_multivariateTPDFReal {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hν : 0 < ν) (hS : S.PosDef) :
    IsCosAdmissible d (TauCeti.Probability.multivariateTPDFReal m S ν) :=
  isCosAdmissible_of_moment hd (p := (d : ℝ) + ν) (by linarith)
    (integrable_multivariateTPDFReal m S ν) (memLp_two_multivariateTPDFReal m S ν)
    (integrable_norm_rpow_mul_multivariateTPDFReal_sq hd m hν hS (by positivity) (by linarith))

/-- Polynomial tail-energy decay rate $B_d(L) = O(L^{-p})$ for the multivariate Student-$t$
density whenever $d \ge 1$, $\nu > 0$, $S \succ 0$, and $d < p < 2\nu + d$. -/
theorem cosTailEnergy_multivariateTPDFReal_isBigO {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν p : ℝ}
    (hν : 0 < ν) (hS : S.PosDef) (hp : (d : ℝ) < p) (hp_lt : p < 2 * ν + (d : ℝ)) :
    cosTailEnergy d (TauCeti.Probability.multivariateTPDFReal m S ν) =O[atTop]
      fun L : ℝ ↦ L ^ (-p) :=
  cosTailEnergy_isBigO_of_moment hd hp (integrable_multivariateTPDFReal m S ν)
    (memLp_two_multivariateTPDFReal m S ν)
    (integrable_norm_rpow_mul_multivariateTPDFReal_sq hd m hν hS
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hp_lt)

/-- Rectangular tail-energy decay rate $O((\min_i L_i)^{-p})$ for the multivariate Student-$t$
density whenever $d < p < 2\nu + d$. -/
theorem cosTailEnergyRect_multivariateTPDFReal_isBigO {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν p : ℝ}
    (hν : 0 < ν) (hS : S.PosDef) (hp : (d : ℝ) < p) (hp_lt : p < 2 * ν + (d : ℝ))
    {ι : Type*} {l : Filter ι} {L : ι → Fin d → ℝ}
    (hL : Tendsto (fun α ↦ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) l atTop) :
    (fun α ↦ cosTailEnergyRect d (TauCeti.Probability.multivariateTPDFReal m S ν) (L α)) =O[l]
      fun α ↦ (Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) ^ (-p) :=
  cosTailEnergyRect_isBigO_of_moment hd hp (integrable_multivariateTPDFReal m S ν)
    (memLp_two_multivariateTPDFReal m S ν)
    (integrable_norm_rpow_mul_multivariateTPDFReal_sq hd m hν hS
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hp_lt)
    hL

/-- Eventual summability and convergence to $0$ of the rectangular tail cosine energy
$B_d(L_1, \dots, L_d)$ for any multivariate Student-$t$ density as $\min_i L_i \to \infty$. -/
theorem tendsto_cosTailEnergyRect_multivariateTPDFReal {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hν : 0 < ν) (hS : S.PosDef)
    {ι : Type*} {l : Filter ι} {L : ι → Fin d → ℝ}
    (hL : Tendsto (fun α ↦ Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (L α)) l atTop) :
    (∀ᶠ α in l,
      SummableCosTailEnergyRect d (TauCeti.Probability.multivariateTPDFReal m S ν) (L α)) ∧
      Tendsto
        (fun α ↦ cosTailEnergyRect d (TauCeti.Probability.multivariateTPDFReal m S ν) (L α))
        l (𝓝 0) :=
  tendsto_cosTailEnergyRect_of_moment hd (p := (d : ℝ) + ν) (by linarith)
    (integrable_multivariateTPDFReal m S ν) (memLp_two_multivariateTPDFReal m S ν)
    (integrable_norm_rpow_mul_multivariateTPDFReal_sq hd m hν hS (by positivity) (by linarith))
    hL

/-- Every isotropic multivariate Student-$t$ density `ProbabilityTheory.isoStudentTPDFReal α β m`
with $d \ge 1$, $\alpha > 0$, and $\beta > 0$ is $d$-dimensional COS-admissible. -/
theorem isCosAdmissible_isoStudentTPDFReal {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (m : EuclideanSpace ℝ (Fin d)) :
    IsCosAdmissible d (ProbabilityTheory.isoStudentTPDFReal α β m) := by
  have heq :
      ProbabilityTheory.isoStudentTPDFReal α β m =
        multivariateTPDFReal m ((β / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α) :=
    funext fun x ↦ ProbabilityTheory.isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ m x
  rw [heq]
  exact isCosAdmissible_multivariateTPDFReal hd m (by positivity)
    (Matrix.PosDef.one.smul (div_pos hβ hα))

end WeightedMomentsAndAdmissibility

section SharpnessAndWitness

private def dyadicOrthantCube (d k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin d, y i ∈ Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))}

private lemma measurableSet_dyadicOrthantCube (d k : ℕ) :
    MeasurableSet (dyadicOrthantCube d k) := by
  have heq :
      dyadicOrthantCube d k =
        ⋂ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹'
          Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    ext y
    simp [dyadicOrthantCube]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma disjoint_dyadicOrthantCube_of_lt {d : ℕ} (hd : 1 ≤ d) {k₁ k₂ : ℕ}
    (hlt : k₁ < k₂) : Disjoint (dyadicOrthantCube d k₁) (dyadicOrthantCube d k₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  let i0 : Fin d := ⟨0, hd⟩
  have h1 := (hy₁ i0).2
  have h2 := (hy₂ i0).1
  have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
  linarith

private lemma pairwise_disjoint_dyadicOrthantCube {d : ℕ} (hd : 1 ≤ d) :
    Pairwise (Disjoint on dyadicOrthantCube d) := by
  intro k₁ k₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact disjoint_dyadicOrthantCube_of_lt hd hlt
  · exact (disjoint_dyadicOrthantCube_of_lt hd hgt).symm

private lemma volume_dyadicOrthantCube (d k : ℕ) :
    volume (dyadicOrthantCube d k) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre :
      dyadicOrthantCube d k =
        e ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Ioc ((2 : ℝ) ^ k : ℝ) ((2 : ℝ) ^ (k + 1) : ℝ)) := by
    ext y
    simp [dyadicOrthantCube, e]
  rw [hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  have hside : ((2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ k) = (2 : ℝ) ^ k := by
    rw [pow_succ]
    ring
  simp only [Real.volume_Ioc, hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) d).symm

/-- Heavy-tailed multidimensional sharpness: for $d \ge 1$, $0 < \nu \le 1/2$, and any
positive-definite scale $S$, the classical $p = d + 1$ weighted $L^2$ moment
$\int_{\mathbb{R}^d} |x|^{d+1} f(x)^2\,dx$ diverges. -/
theorem not_integrable_norm_rpow_mul_multivariateTPDFReal_sq_of_le_half {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hν : 0 < ν) (hν_le : ν ≤ 1 / 2) (hS : S.PosDef) :
    ¬ Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖x‖ ^ ((d : ℝ) + 1) * (TauCeti.Probability.multivariateTPDFReal m S ν x) ^ 2)
        volume := by
  intro hg
  let h : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ‖y + m‖ ^ ((d : ℝ) + 1) * (multivariateTPDFReal m S ν (y + m)) ^ 2
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y + m) volume volume :=
    measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) m
  have hh : Integrable h volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.addRight m).measurableEmbedding).mpr hg
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap
  let M : ℝ := 1 + (‖T‖ * (4 * (d : ℝ))) / ν
  have hM_pos : 0 < M := by positivity
  let K : ℝ := Real.Gamma ((ν + (d : ℝ)) / 2) /
    (Real.Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * √S.det)
  have hK_pos : 0 < K := by
    have hΓ1 : 0 < Real.Gamma ((ν + (d : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hΓ2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hdet := hS.det_pos
    positivity
  let C₂ : ℝ := (1 / 2 : ℝ) ^ ((d : ℝ) + 1) * K ^ 2 * M ^ (-(ν + (d : ℝ)))
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (2 * ‖m‖) (by norm_num : (1 : ℝ) < 2)
  have hcube_ge : ∀ n : ℕ, C₂ ≤ ∫ y in dyadicOrthantCube d (n + k₀), h y := by
    intro n
    let k : ℕ := n + k₀
    have hk_ge : 2 * ‖m‖ ≤ (2 : ℝ) ^ k := by
      have hpow : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k₀ n)
      linarith
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let c_k : ℝ := C₂ * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (1 - 2 * ν))
    have hpt : ∀ y ∈ dyadicOrthantCube d k, c_k ≤ h y := by
      intro y hy
      have hy_norm_ge : (2 : ℝ) ^ k ≤ ‖y‖ := by
        let i0 : Fin d := ⟨0, hd⟩
        have hcoord := (hy i0).1
        have habs : (2 : ℝ) ^ k ≤ |y i0| := by
          rw [abs_of_pos (h2k_pos.trans hcoord)]
          exact hcoord.le
        exact habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i0)
      have hym_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ ‖y + m‖ := by
        have htri : ‖y‖ ≤ ‖y + m‖ + ‖m‖ := by
          calc
            ‖y‖ = ‖(y + m) - m‖ := by abel_nf
            _ ≤ ‖y + m‖ + ‖m‖ := norm_sub_le _ _
        linarith
      have hnorm_pow_ge :
          (1 / 2 : ℝ) ^ ((d : ℝ) + 1) * ((2 : ℝ) ^ k) ^ ((d : ℝ) + 1) ≤
            ‖y + m‖ ^ ((d : ℝ) + 1) := by
        have h1 := Real.rpow_le_rpow (by positivity) hym_ge
          (by positivity : 0 ≤ (d : ℝ) + 1)
        rwa [Real.mul_rpow (by positivity) h2k_pos.le] at h1
      have hy_sq_le : ‖y‖ ^ 2 ≤ 4 * (d : ℝ) * ((2 : ℝ) ^ k) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc
          ∑ i : Fin d, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin d, (2 * (2 : ℝ) ^ k) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi := hy i
              have hi_pos : 0 < y i := h2k_pos.trans hi.1
              have hi_le : y i ≤ 2 * (2 : ℝ) ^ k := by
                have := hi.2
                rwa [pow_succ, mul_comm] at this
              rw [Real.norm_eq_abs, abs_of_pos hi_pos]
              exact pow_le_pow_left₀ hi_pos.le hi_le 2
          _ = 4 * (d : ℝ) * ((2 : ℝ) ^ k) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hinner_le : ⟪y, S⁻¹.toEuclideanLin y⟫ ≤ ‖T‖ * (4 * (d : ℝ) * ((2 : ℝ) ^ k) ^ 2) := by
        have hcs : ⟪y, S⁻¹.toEuclideanLin y⟫ ≤ ‖y‖ * ‖T y‖ := by
          exact (real_inner_le_norm y (T y)).trans (by simp [T])
        have hT : ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
        have h1 : ⟪y, S⁻¹.toEuclideanLin y⟫ ≤ ‖T‖ * ‖y‖ ^ 2 := by
          calc
            ⟪y, S⁻¹.toEuclideanLin y⟫ ≤ ‖y‖ * ‖T y‖ := hcs
            _ ≤ ‖y‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left hT (norm_nonneg y)
            _ = ‖T‖ * ‖y‖ ^ 2 := by ring
        exact h1.trans (mul_le_mul_of_nonneg_left hy_sq_le (norm_nonneg T))
      have hquad_le : 1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν ≤ M * ((2 : ℝ) ^ k) ^ 2 := by
        have h1_le : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := one_le_pow₀ h2k_ge1
        have hdiv :
            ⟪y, S⁻¹.toEuclideanLin y⟫ / ν ≤ (‖T‖ * (4 * (d : ℝ) * ((2 : ℝ) ^ k) ^ 2)) / ν :=
          div_le_div_of_nonneg_right hinner_le hν.le
        calc
          1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν
            ≤ 1 * ((2 : ℝ) ^ k) ^ 2 + (‖T‖ * (4 * (d : ℝ) * ((2 : ℝ) ^ k) ^ 2)) / ν := by
              linarith
          _ = M * ((2 : ℝ) ^ k) ^ 2 := by
              dsimp [M]
              ring
      have hq_nn : 0 ≤ ⟪y, S⁻¹.toEuclideanLin y⟫ :=
        (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_right y
      have hrpow_ge :
          M ^ (-(ν + (d : ℝ))) * ((2 : ℝ) ^ k) ^ (-2 * ν - 2 * (d : ℝ)) ≤
            (1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν) ^ (-(ν + (d : ℝ))) := by
        have hexp : -(ν + (d : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
        have hle := Real.rpow_le_rpow_of_nonpos
          (by positivity : 0 < 1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν) hquad_le hexp
        rw [Real.mul_rpow hM_pos.le (sq_nonneg ((2 : ℝ) ^ k)),
          ← Real.rpow_two ((2 : ℝ) ^ k), ← Real.rpow_mul h2k_pos.le] at hle
        rw [show (2 : ℝ) * -(ν + (d : ℝ)) = -2 * ν - 2 * (d : ℝ) by ring] at hle
        exact hle
      have hpdf_sq :
          (multivariateTPDFReal m S ν (y + m)) ^ 2 =
            K ^ 2 * (1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν) ^ (-(ν + (d : ℝ))) := by
        rw [multivariateTPDFReal_of_posDef m hν hS (y + m), Fintype.card_fin, add_sub_cancel_right,
          mul_pow]
        congr 1
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      have hpow_comb :
          ((2 : ℝ) ^ k) ^ ((d : ℝ) + 1) * ((2 : ℝ) ^ k) ^ (-2 * ν - 2 * (d : ℝ)) =
            ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (1 - 2 * ν)) := by
        rw [← Real.rpow_add h2k_pos]
        congr 1
        ring
      calc
        c_k = ((1 / 2 : ℝ) ^ ((d : ℝ) + 1) * ((2 : ℝ) ^ k) ^ ((d : ℝ) + 1)) *
              (K ^ 2 * (M ^ (-(ν + (d : ℝ))) * ((2 : ℝ) ^ k) ^ (-2 * ν - 2 * (d : ℝ)))) := by
            dsimp [c_k, C₂]
            rw [← hpow_comb]
            ring
        _ ≤ ‖y + m‖ ^ ((d : ℝ) + 1) *
              (K ^ 2 * (1 + ⟪y, S⁻¹.toEuclideanLin y⟫ / ν) ^ (-(ν + (d : ℝ)))) := by
            have hrr_nn : 0 ≤ M ^ (-(ν + (d : ℝ))) * ((2 : ℝ) ^ k) ^ (-2 * ν - 2 * (d : ℝ)) :=
              mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg h2k_pos.le _)
            refine mul_le_mul hnorm_pow_ge (mul_le_mul_of_nonneg_left hrpow_ge (sq_nonneg K))
              (mul_nonneg (sq_nonneg K) hrr_nn) (by positivity)
        _ = h y := by rw [← hpdf_sq]
    have hvol_lt : volume (dyadicOrthantCube d k) < ⊤ := by
      rw [volume_dyadicOrthantCube]
      exact ENNReal.ofReal_lt_top
    have hint_c :
        IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c_k) (dyadicOrthantCube d k) volume :=
      integrableOn_const hvol_lt.ne
    have hmono :=
      setIntegral_mono_on hint_c hh.integrableOn (measurableSet_dyadicOrthantCube d k) hpt
    have hconst_int :
        (∫ _ in dyadicOrthantCube d k, c_k) = C₂ * ((2 : ℝ) ^ k) ^ (1 - 2 * ν) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicOrthantCube,
        ENNReal.toReal_ofReal (by positivity)]
      dsimp [c_k]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) d]
      calc
        ((2 : ℝ) ^ k) ^ (d : ℝ) * (C₂ * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (1 - 2 * ν)))
          = C₂ * (((2 : ℝ) ^ k) ^ (d : ℝ) * ((2 : ℝ) ^ k) ^ (-(d : ℝ) + (1 - 2 * ν))) := by ring
        _ = C₂ * ((2 : ℝ) ^ k) ^ ((d : ℝ) + (-(d : ℝ) + (1 - 2 * ν))) := by
            rw [← Real.rpow_add h2k_pos]
        _ = C₂ * ((2 : ℝ) ^ k) ^ (1 - 2 * ν) := by ring_nf
    have h1_le_pow : 1 ≤ ((2 : ℝ) ^ k) ^ (1 - 2 * ν) :=
      Real.one_le_rpow h2k_ge1 (by linarith)
    have hC_le : C₂ ≤ C₂ * ((2 : ℝ) ^ k) ^ (1 - 2 * ν) :=
      le_mul_of_one_le_right hC₂_pos.le h1_le_pow
    exact hC_le.trans (hconst_int.symm ▸ hmono)
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ dyadicOrthantCube d (n + k₀)) :=
    fun n₁ n₂ hne ↦ pairwise_disjoint_dyadicOrthantCube hd (fun h ↦ hne (Nat.add_right_cancel h))
  have hsum := hasSum_integral_iUnion (fun n : ℕ ↦ measurableSet_dyadicOrthantCube d (n + k₀))
    hdisj hh.integrableOn
  have htend : Tendsto (fun n : ℕ ↦ ∫ y in dyadicOrthantCube d (n + k₀), h y) atTop (𝓝 0) :=
    hsum.summable.tendsto_atTop_zero
  have hle0 : C₂ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hcube_ge)
  linarith

/-- Concrete non-centered, non-isotropic bivariate heavy-tailed witness ($d = 2$, $\nu = 1/2$,
$m = (1, -1)$, $S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$): the density is integrable with
integral $1$, belongs to $L^2(\mathbb{R}^2)$, has finite $p = 5/2$ weighted $L^2$ moment, fails
the $p = d + 1 = 3$ moment condition, is $2$-dimensional COS-admissible, and satisfies
$B_2(L) = O(L^{-5/2})$. -/
theorem exists_bivariate_heavyTail_studentT_cosAdmissible :
    let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.Probability.multivariateTPDFReal m₂ S₂ (1 / 2)
    S₂.PosDef ∧
      S₂ 0 1 ≠ 0 ∧
      m₂ ≠ 0 ∧
      Integrable f volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), f x) = 1 ∧
      MemLp f 2 volume ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (5 / 2 : ℝ) * f x ^ 2) volume ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (3 : ℝ) * f x ^ 2) volume ∧
      IsCosAdmissible 2 f ∧
      cosTailEnergy 2 f =O[atTop] fun L : ℝ ↦ L ^ (-(5 / 2 : ℝ)) := by
  intro m₂ S₂ f
  have hS₂_herm : S₂.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₂]
  have hS₂ : S₂.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS₂_herm fun x hx ↦ ?_
    have hnot0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    have hquad :
        star x ⬝ᵥ S₂.mulVec x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, S₂, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    rcases hnot0 with h0 | h1
    · have h0sq : 0 < x 0 ^ 2 := sq_pos_iff.mpr h0
      linarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
    · have h1sq : 0 < x 1 ^ 2 := sq_pos_iff.mpr h1
      linarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hS₂_off : S₂ 0 1 ≠ 0 := by norm_num [S₂]
  have hm₂_ne : m₂ ≠ 0 := by
    intro h0
    have hc : m₂ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [m₂] at hc
  have hd : 1 ≤ 2 := by norm_num
  have hν : (0 : ℝ) < 1 / 2 := by norm_num
  have h3 : ((2 : ℕ) : ℝ) + 1 = (3 : ℝ) := by norm_num
  refine ⟨hS₂, hS₂_off, hm₂_ne, integrable_multivariateTPDFReal m₂ S₂ (1 / 2),
    integral_multivariateTPDFReal_eq_one m₂ hν hS₂, memLp_two_multivariateTPDFReal m₂ S₂ (1 / 2),
    integrable_norm_rpow_mul_multivariateTPDFReal_sq hd m₂ hν hS₂ (by norm_num) (by norm_num),
    ?_, isCosAdmissible_multivariateTPDFReal hd m₂ hν hS₂,
    cosTailEnergy_multivariateTPDFReal_isBigO hd m₂ hν hS₂ (by norm_num) (by norm_num)⟩
  simpa only [h3] using
    not_integrable_norm_rpow_mul_multivariateTPDFReal_sq_of_le_half hd m₂ hν le_rfl hS₂

end SharpnessAndWitness

end Papers.arxiv_2512_02745
