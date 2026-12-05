module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/


public import Papers.arxiv_2511_11530.ZipfMoments

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Section 2.3: MLE Log-Moment Equation and Uniqueness for the Zipf Distribution

Formalization of the maximum likelihood estimation score / log-moment equation, strict concavity,
unique global optimality, and concrete MLE witnesses of Marta Pérez-Casany, Ariel Duarte-López, and
Jordi Valero, *Exploring the Zipf Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`),
using `TauCeti.Probability.zipfMeasure` as the canonical carrier on `ℕ`.

## Main declarations

- **MLE log-moment equation**:
  - `Papers.arxiv_2511_11530.integrable_log_zipfMeasure`,
    `Papers.arxiv_2511_11530.integral_log_zipfMeasure_pos`,
    `Papers.arxiv_2511_11530.integral_log_zipfMeasure_eq`,
    `Papers.arxiv_2511_11530.integral_log_zipfMeasure_strictAntiOn`,
    `Papers.arxiv_2511_11530.existsUnique_integral_log_zipfMeasure_eq`: integrability,
    positivity, logarithmic zeta-derivative formula, strict antitonicity, and unique root
    existence on `(1, ∞)` for `∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α = c` (`c > 0`).
  - `Papers.arxiv_2511_11530.zipfAvgLogLikelihood`,
    `Papers.arxiv_2511_11530.zipfAvgLogLikelihood_def`,
    `Papers.arxiv_2511_11530.zipfAvgLogLikelihood_eq_mean_log_pmf`,
    `Papers.arxiv_2511_11530.hasDerivAt_zipfAvgLogLikelihood`,
    `Papers.arxiv_2511_11530.deriv_zipfAvgLogLikelihood_eq_zero_iff`,
    `Papers.arxiv_2511_11530.strictConcaveOn_zipfAvgLogLikelihood`,
    `Papers.arxiv_2511_11530.existsUnique_deriv_zipfAvgLogLikelihood_eq_zero`,
    `Papers.arxiv_2511_11530.existsUnique_zipf_mle`: average sample log-likelihood,
    differentiation with respect to `α`, equivalence between the score equation and the log-moment
    equation, strict concavity on `(1, ∞)`, unique MLE score root, and strict global optimality.
- **Concrete MLE witness**:
  - `Papers.arxiv_2511_11530.zipf_mle_unique_root_witness`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`, Section 2
  `\label{section_zipf}`, lines 180–185):
  - MLE log-moment equation (lines 180–185): `integrable_log_zipfMeasure`,
    `integral_log_zipfMeasure_pos`, `integral_log_zipfMeasure_eq`,
    `integral_log_zipfMeasure_strictAntiOn`, `existsUnique_integral_log_zipfMeasure_eq`,
    `zipfAvgLogLikelihood`, `zipfAvgLogLikelihood_eq_mean_log_pmf`,
    `hasDerivAt_zipfAvgLogLikelihood`, `deriv_zipfAvgLogLikelihood_eq_zero_iff`,
    `strictConcaveOn_zipfAvgLogLikelihood`, `existsUnique_deriv_zipfAvgLogLikelihood_eq_zero`,
    `existsUnique_zipf_mle`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11530

/-! ### MLE Log-Moment Equation -/

private lemma rpow_neg_cross_lt {x y α₁ α₂ : ℝ} (hx : 0 < x) (hxy : x < y) (hα : α₁ < α₂) :
    x ^ (-α₁) * y ^ (-α₂) < x ^ (-α₂) * y ^ (-α₁) := by
  have hy : 0 < y := hx.trans hxy
  have h1 : 1 < y / x := (one_lt_div hx).mpr hxy
  have h2 : 1 < (y / x) ^ (α₂ - α₁) := Real.one_lt_rpow h1 (sub_pos.mpr hα)
  rw [Real.div_rpow hy.le hx.le, one_lt_div (Real.rpow_pos_of_pos hx _)] at h2
  have h3 : x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) <
      y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) :=
    mul_lt_mul_of_pos_right h2
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
  have hL : x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) = x ^ (-α₁) * y ^ (-α₂) := by
    calc x ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂))
        = (x ^ (α₂ - α₁) * x ^ (-α₂)) * y ^ (-α₂) := by ring
      _ = x ^ ((α₂ - α₁) + (-α₂)) * y ^ (-α₂) := by rw [← Real.rpow_add hx]
      _ = x ^ (-α₁) * y ^ (-α₂) := by ring_nf
  have hR : y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂)) = x ^ (-α₂) * y ^ (-α₁) := by
    calc y ^ (α₂ - α₁) * (x ^ (-α₂) * y ^ (-α₂))
        = x ^ (-α₂) * (y ^ (α₂ - α₁) * y ^ (-α₂)) := by ring
      _ = x ^ (-α₂) * y ^ ((α₂ - α₁) + (-α₂)) := by rw [← Real.rpow_add hy]
      _ = x ^ (-α₂) * y ^ (-α₁) := by ring_nf
  rwa [hL, hR] at h3

private lemma LSeries_term_logMul_one_eq (α : ℝ) (k : ℕ) :
    LSeries.term (LSeries.logMul 1) (α : ℂ) k =
      ((Real.log (k : ℝ) * (k : ℝ) ^ (-α) : ℝ) : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [LSeries.term_zero]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [LSeries.term_of_ne_zero hk, LSeries.logMul, Pi.one_apply, mul_one,
      ← Complex.natCast_log, div_eq_mul_inv, ← Complex.ofReal_natCast k,
      ← Complex.ofReal_cpow hk_pos.le, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← Real.rpow_neg hk_pos.le]

private lemma summable_log_mul_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable fun k : ℕ ↦ Real.log (k : ℝ) * (k : ℝ) ^ (-α) := by
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (α : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hα
  have hsum : LSeriesSummable (LSeries.logMul 1) (α : ℂ) :=
    LSeriesSummable_logMul_of_lt_re hab
  have hcast : Summable fun k : ℕ ↦ ((Real.log (k : ℝ) * (k : ℝ) ^ (-α) : ℝ) : ℂ) := by
    refine hsum.congr fun k ↦ ?_
    exact LSeries_term_logMul_one_eq α k
  exact Complex.summable_ofReal.mp hcast

/-- For every `1 < α`, `k ↦ Real.log (k : ℝ)` is integrable under `zipfMeasure α`. -/
theorem integrable_log_zipfMeasure {α : ℝ} (hα : 1 < α) :
    Integrable (fun k : ℕ ↦ Real.log (k : ℝ)) (zipfMeasure α) := by
  rw [zipfMeasure_eq_sum_dirac hα, integrable_sum_dirac_iff (zipfWeight_ne_top α)]
  have hsum := (summable_log_mul_rpow_neg hα).div_const (riemannZeta α).re
  refine hsum.congr fun k ↦ ?_
  rw [zipfWeight_toReal hα, zipfWeightReal_def, Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
  ring

/-- For every `1 < α`, the expected logarithm `∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α` is
strictly positive. -/
theorem integral_log_zipfMeasure_pos {α : ℝ} (hα : 1 < α) :
    0 < ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α := by
  have hint := integrable_log_zipfMeasure hα
  rw [integral_countable hint]
  simp only [smul_eq_mul]
  have hsum : Summable fun k : ℕ ↦ (zipfMeasure α).real {k} * Real.log (k : ℝ) := by
    refine (summable_measureReal_mul_norm_of_integrable hint).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
  refine hsum.tsum_pos (fun k ↦ ?_) 2 ?_
  · exact mul_nonneg measureReal_nonneg (Real.log_natCast_nonneg k)
  · exact mul_pos (zipf_pmf_pos hα (by norm_num : 1 ≤ 2))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- For every `1 < α`, `∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α` equals
`-(deriv riemannZeta (α : ℂ)).re / (riemannZeta α).re`. -/
theorem integral_log_zipfMeasure_eq {α : ℝ} (hα : 1 < α) :
    ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α =
      -((deriv riemannZeta (α : ℂ)).re) / (riemannZeta α).re := by
  have hab : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (α : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hα
  have hcongr : LSeries 1 =ᶠ[𝓝 (α : ℂ)] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simpa using hα : 1 < (α : ℂ).re)] with z hz
    exact LSeries_one_eq_riemannZeta hz
  have hderiv : deriv riemannZeta (α : ℂ) = -LSeries (LSeries.logMul 1) (α : ℂ) := by
    rw [← hcongr.deriv_eq, LSeries_deriv hab]
  have hL_eq : LSeries (LSeries.logMul 1) (α : ℂ) =
      ((∑' k : ℕ, Real.log (k : ℝ) * (k : ℝ) ^ (-α) : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr (LSeries_term_logMul_one_eq α)
  have hre : -(deriv riemannZeta (α : ℂ)).re =
      ∑' k : ℕ, Real.log (k : ℝ) * (k : ℝ) ^ (-α) := by
    rw [hderiv, Complex.neg_re, neg_neg, hL_eq, Complex.ofReal_re]
  rw [hre, integral_countable (integrable_log_zipfMeasure hα), ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [smul_eq_mul, zipf_pmf_eq hα k]
    ring

private lemma tsum_measureReal_singleton_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
  have hint : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  have heq : ∫ _ : ℕ, (1 : ℝ) ∂μ = 1 := by simp
  have hsum := summable_measureReal_mul_norm_of_integrable hint
  simp only [norm_one, mul_one] at hsum
  have htsum : ∑' k : ℕ, μ.real {k} = 1 := by
    simpa [integral_countable hint] using heq
  rw [← htsum]
  exact hsum.hasSum

/-- On `(1, ∞)`, `α ↦ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α` is strictly decreasing. -/
theorem integral_log_zipfMeasure_strictAntiOn :
    StrictAntiOn (fun α : ℝ ↦ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) (Set.Ioi 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  have hprob₁ := isProbabilityMeasure_zipf hα₁
  have hprob₂ := isProbabilityMeasure_zipf hα₂
  let p₁ : ℕ → ℝ := fun k ↦ (zipfMeasure α₁).real {k}
  let p₂ : ℕ → ℝ := fun k ↦ (zipfMeasure α₂).real {k}
  let L₁ : ℝ := ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α₁
  let L₂ : ℝ := ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α₂
  have hsetup : ∀ {α : ℝ} (hα : 1 < α),
      Summable (fun k : ℕ ↦ ‖(zipfMeasure α).real {k}‖) ∧
        Summable (fun k : ℕ ↦ ‖(zipfMeasure α).real {k} * Real.log (k : ℝ)‖) ∧
        ∑' k : ℕ, (zipfMeasure α).real {k} = 1 ∧
        ∑' k : ℕ, (zipfMeasure α).real {k} * Real.log (k : ℝ) =
          ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α := by
    intro α hα
    have hprob := isProbabilityMeasure_zipf hα
    have hint := integrable_log_zipfMeasure hα
    have hs : Summable fun k : ℕ ↦ (zipfMeasure α).real {k} * Real.log (k : ℝ) := by
      refine (summable_measureReal_mul_norm_of_integrable hint).congr fun k ↦ ?_
      rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
    refine ⟨(tsum_measureReal_singleton_eq_one (zipfMeasure α)).summable.congr fun k ↦
        (Real.norm_of_nonneg measureReal_nonneg).symm,
      hs.congr fun k ↦ (Real.norm_of_nonneg
        (mul_nonneg measureReal_nonneg (Real.log_natCast_nonneg k))).symm,
      (tsum_measureReal_singleton_eq_one (zipfMeasure α)).tsum_eq, ?_⟩
    rw [integral_countable hint]
    simp only [smul_eq_mul]
  obtain ⟨hnorm_p₁, hnorm_log₁, hp₁_eq, htsum₁⟩ := hsetup hα₁
  obtain ⟨hnorm_p₂, hnorm_log₂, hp₂_eq, htsum₂⟩ := hsetup hα₂
  have hprod₁ : Summable fun q : ℕ × ℕ ↦ (p₁ q.1 * Real.log (q.1 : ℝ)) * p₂ q.2 :=
    summable_mul_of_summable_norm hnorm_log₁ hnorm_p₂
  have hprod₂ : Summable fun q : ℕ × ℕ ↦ p₁ q.1 * (p₂ q.2 * Real.log (q.2 : ℝ)) :=
    summable_mul_of_summable_norm hnorm_p₁ hnorm_log₂
  have hprod₁_eq : ∑' q : ℕ × ℕ, (p₁ q.1 * Real.log (q.1 : ℝ)) * p₂ q.2 = L₁ := by
    rw [← tsum_mul_tsum_of_summable_norm hnorm_log₁ hnorm_p₂, htsum₁, hp₂_eq, mul_one]
  have hprod₂_eq : ∑' q : ℕ × ℕ, p₁ q.1 * (p₂ q.2 * Real.log (q.2 : ℝ)) = L₂ := by
    rw [← tsum_mul_tsum_of_summable_norm hnorm_p₁ hnorm_log₂, hp₁_eq, htsum₂, one_mul]
  let e := Equiv.prodComm ℕ ℕ
  have hprod₁_swap : Summable fun q : ℕ × ℕ ↦ (p₁ q.2 * Real.log (q.2 : ℝ)) * p₂ q.1 :=
    e.summable_iff.mp hprod₁
  have hprod₂_swap : Summable fun q : ℕ × ℕ ↦ p₁ q.2 * (p₂ q.1 * Real.log (q.1 : ℝ)) :=
    e.summable_iff.mp hprod₂
  have hprod₁_swap_eq : ∑' q : ℕ × ℕ, (p₁ q.2 * Real.log (q.2 : ℝ)) * p₂ q.1 = L₁ :=
    (e.tsum_eq _).trans hprod₁_eq
  have hprod₂_swap_eq : ∑' q : ℕ × ℕ, p₁ q.2 * (p₂ q.1 * Real.log (q.1 : ℝ)) = L₂ :=
    (e.tsum_eq _).trans hprod₂_eq
  let g : ℕ × ℕ → ℝ := fun q ↦
    (p₁ q.1 * p₂ q.2 - p₁ q.2 * p₂ q.1) * (Real.log (q.1 : ℝ) - Real.log (q.2 : ℝ))
  have hg_congr : ∀ q : ℕ × ℕ,
      ((p₁ q.1 * Real.log (q.1 : ℝ)) * p₂ q.2 - p₁ q.1 * (p₂ q.2 * Real.log (q.2 : ℝ))) +
        ((p₁ q.2 * Real.log (q.2 : ℝ)) * p₂ q.1 - p₁ q.2 * (p₂ q.1 * Real.log (q.1 : ℝ))) =
      g q := fun q ↦ by dsimp only [g]; ring
  have hg_sum : Summable g :=
    ((hprod₁.sub hprod₂).add (hprod₁_swap.sub hprod₂_swap)).congr hg_congr
  have hg_tsum : ∑' q : ℕ × ℕ, g q = (L₁ - L₂) + (L₁ - L₂) := by
    rw [← tsum_congr hg_congr, (hprod₁.sub hprod₂).tsum_add (hprod₁_swap.sub hprod₂_swap),
      hprod₁.tsum_sub hprod₂, hprod₁_swap.tsum_sub hprod₂_swap, hprod₁_eq, hprod₂_eq,
      hprod₁_swap_eq, hprod₂_swap_eq]
  have hcross_pos : ∀ {a b : ℕ}, 1 ≤ a → a < b → 0 < p₁ b * p₂ a - p₁ a * p₂ b := by
    intro a b ha hab
    dsimp only [p₁, p₂]
    rw [zipf_pmf_eq hα₁ b, zipf_pmf_eq hα₂ a, zipf_pmf_eq hα₁ a, zipf_pmf_eq hα₂ b]
    have hlt_rpow := rpow_neg_cross_lt (by exact_mod_cast ha : (0 : ℝ) < a)
      (by exact_mod_cast hab : (a : ℝ) < b) hlt
    have hdiff : ((b : ℝ) ^ (-α₁) / (riemannZeta α₁).re) * ((a : ℝ) ^ (-α₂) / (riemannZeta α₂).re) -
        ((a : ℝ) ^ (-α₁) / (riemannZeta α₁).re) * ((b : ℝ) ^ (-α₂) / (riemannZeta α₂).re) =
        ((a : ℝ) ^ (-α₂) * (b : ℝ) ^ (-α₁) - (a : ℝ) ^ (-α₁) * (b : ℝ) ^ (-α₂)) /
          ((riemannZeta α₁).re * (riemannZeta α₂).re) := by ring
    rw [hdiff]
    exact div_pos (sub_pos.mpr hlt_rpow)
      (mul_pos (riemannZeta_re_pos_of_one_lt hα₁) (riemannZeta_re_pos_of_one_lt hα₂))
  have hg_nonneg : ∀ q : ℕ × ℕ, 0 ≤ g q := by
    rintro ⟨k, j⟩
    dsimp only [g]
    rcases eq_or_ne k 0 with rfl | hk; · simp [p₁, p₂, zipf_pmf_zero]
    rcases eq_or_ne j 0 with rfl | hj; · simp [p₁, p₂, zipf_pmf_zero]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact (mul_pos (hcross_pos hj1 hjk)
        (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hj1) (by exact_mod_cast hjk)))).le
    · simp
    · exact (mul_pos_of_neg_of_neg (by linarith [hcross_pos hk1 hkj])
        (sub_neg.mpr (Real.log_lt_log (by exact_mod_cast hk1) (by exact_mod_cast hkj)))).le
  have hg_21 : 0 < g (2, 1) := by
    dsimp only [g]
    exact mul_pos (hcross_pos (by norm_num : 1 ≤ 1) (by norm_num : 1 < 2))
      (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  have hpos := hg_sum.tsum_pos hg_nonneg (2, 1) hg_21
  change L₂ < L₁
  linarith

/-- Average sample log-likelihood of a finite sample `x : Fin n → ℕ` under the Zipf model with
exponent `α`: `-α * ((n : ℝ)⁻¹ * ∑ i, Real.log (x i : ℝ)) - Real.log (riemannZeta α).re`. -/
def zipfAvgLogLikelihood {n : ℕ} (x : Fin n → ℕ) (α : ℝ) : ℝ :=
  -α * ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ)) - Real.log (riemannZeta α).re

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfAvgLogLikelihood`. -/
theorem zipfAvgLogLikelihood_def {n : ℕ} (x : Fin n → ℕ) (α : ℝ) :
    zipfAvgLogLikelihood x α =
      -α * ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ)) - Real.log (riemannZeta α).re :=
  rfl

/-- On positive-integer samples (`1 ≤ n` and `∀ i, 1 ≤ x i`), `zipfAvgLogLikelihood x α` equals
the sample mean `(n : ℝ)⁻¹ * ∑ i, Real.log ((zipfMeasure α).real {x i})`. -/
theorem zipfAvgLogLikelihood_eq_mean_log_pmf {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℕ)
    (hx : ∀ i : Fin n, 1 ≤ x i) {α : ℝ} (hα : 1 < α) :
    zipfAvgLogLikelihood x α = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log ((zipfMeasure α).real {x i}) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hsum : ∑ i : Fin n, Real.log ((zipfMeasure α).real {x i}) =
      -α * (∑ i : Fin n, Real.log (x i : ℝ)) - (n : ℝ) * Real.log (riemannZeta α).re := by
    simp_rw [zipf_log_pmf_eq hα (hx _), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, zipfAvgLogLikelihood_def]
  field_simp [hn_ne]

/-- For `1 < α`, `zipfAvgLogLikelihood x` has derivative
`∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α - (n : ℝ)⁻¹ * ∑ i, Real.log (x i : ℝ)` at `α`. -/
theorem hasDerivAt_zipfAvgLogLikelihood {n : ℕ} (x : Fin n → ℕ) {α : ℝ} (hα : 1 < α) :
    HasDerivAt (zipfAvgLogLikelihood x)
      (∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α - (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ))
      α := by
  have hζ_diff : HasDerivAt riemannZeta (deriv riemannZeta (α : ℂ)) (α : ℂ) :=
    (differentiableAt_riemannZeta (by exact_mod_cast hα.ne')).hasDerivAt
  have hζ_re : HasDerivAt (fun t : ℝ ↦ (riemannZeta t).re)
      (deriv riemannZeta (α : ℂ)).re α := by
    have hf := (Complex.reCLM.hasFDerivAt.comp α
      ((hζ_diff.hasFDerivAt.restrictScalars ℝ).comp α Complex.ofRealCLM.hasFDerivAt)).hasDerivAt
    simpa [Function.comp_def] using hf
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (riemannZeta t).re)
      ((deriv riemannZeta (α : ℂ)).re / (riemannZeta α).re) α :=
    hζ_re.log (riemannZeta_re_pos_of_one_lt hα).ne'
  let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ)
  have hlin : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) α := by
    simpa [c] using ((hasDerivAt_id α).neg).mul_const c
  have htot := hlin.sub hlog
  refine htot.congr_deriv ?_
  rw [integral_log_zipfMeasure_eq hα]
  simp only [c]
  ring

/-- MLE score equation: for `1 < α`, the derivative of `zipfAvgLogLikelihood x` vanishes at `α` if
and only if `∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α` equals the sample log-mean
`(n : ℝ)⁻¹ * ∑ i, Real.log (x i : ℝ)`. -/
theorem deriv_zipfAvgLogLikelihood_eq_zero_iff {n : ℕ} (x : Fin n → ℕ) {α : ℝ} (hα : 1 < α) :
    deriv (zipfAvgLogLikelihood x) α = 0 ↔
      ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ) := by
  rw [(hasDerivAt_zipfAvgLogLikelihood x hα).deriv, sub_eq_zero]

/-- Strict concavity of the average sample log-likelihood `zipfAvgLogLikelihood x` on `(1, ∞)`. -/
theorem strictConcaveOn_zipfAvgLogLikelihood {n : ℕ} (x : Fin n → ℕ) :
    StrictConcaveOn ℝ (Set.Ioi (1 : ℝ)) (zipfAvgLogLikelihood x) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (1 : ℝ)) ?_ ?_
  · intro α hα
    exact (hasDerivAt_zipfAvgLogLikelihood x hα).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro α₁ hα₁ α₂ hα₂ hlt
    rw [(hasDerivAt_zipfAvgLogLikelihood x hα₁).deriv,
      (hasDerivAt_zipfAvgLogLikelihood x hα₂).deriv]
    exact sub_lt_sub_right (integral_log_zipfMeasure_strictAntiOn hα₁ hα₂ hlt) _

private lemma continuousOn_integral_log_zipfMeasure :
    ContinuousOn (fun α : ℝ ↦ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α) (Set.Ioi 1) := by
  have hdiff : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun z hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (deriv riemannZeta) ({(1 : ℂ)}ᶜ) :=
    (hdiff.analyticOnNhd isOpen_compl_singleton).deriv
  have hmaps : Set.MapsTo (fun α : ℝ ↦ (α : ℂ)) (Set.Ioi 1) ({(1 : ℂ)}ᶜ) := by
    intro α hα h1
    rw [Set.mem_Ioi] at hα
    simp only [Set.mem_singleton_iff] at h1
    have hre : α = 1 := by exact_mod_cast congrArg Complex.re h1
    linarith
  have hnum : ContinuousOn (fun α : ℝ ↦ -((deriv riemannZeta (α : ℂ)).re)) (Set.Ioi 1) :=
    (Complex.continuous_re.comp_continuousOn
      (han.continuousOn.comp Complex.continuous_ofReal.continuousOn hmaps)).neg
  have hden : ContinuousOn (fun α : ℝ ↦ (riemannZeta (α : ℂ)).re) (Set.Ioi 1) :=
    Complex.continuous_re.comp_continuousOn
      ((hdiff.continuousOn).comp Complex.continuous_ofReal.continuousOn hmaps)
  refine (hnum.div hden fun α hα ↦ (riemannZeta_re_pos_of_one_lt hα).ne').congr ?_
  intro α hα
  exact integral_log_zipfMeasure_eq hα

private lemma exists_integral_log_zipfMeasure_lt {c : ℝ} (hc : 0 < c) :
    ∃ α₂ : ℝ, 1 < α₂ ∧ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α₂ < c := by
  have hsum2 : Summable fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  set S : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have htend_arg : Tendsto (fun α : ℝ ↦ Real.log 2 * -(α - 3)) atTop atBot :=
    Tendsto.const_mul_atBot (Real.log_pos (by norm_num))
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -3))))
  have htend_base : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (-(α - 3))) atTop (𝓝 0) := by
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.tendsto_exp_atBot.comp htend_arg
  have htend : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (-(α - 3)) * S) atTop (𝓝 0) := by
    simpa using htend_base.mul_const S
  obtain ⟨A, hA⟩ := (htend.eventually_lt_const hc).exists_forall_of_atTop
  let α₂ : ℝ := max A 3
  have hα₂_ge3 : 3 ≤ α₂ := le_max_right A 3
  have hα₂_gt1 : 1 < α₂ := by linarith
  refine ⟨α₂, hα₂_gt1, ?_⟩
  have hint := integrable_log_zipfMeasure hα₂_gt1
  rw [integral_countable hint]
  simp only [smul_eq_mul]
  have hsum_lhs : Summable fun k : ℕ ↦ (zipfMeasure α₂).real {k} * Real.log (k : ℝ) := by
    refine (summable_measureReal_mul_norm_of_integrable hint).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
  have hle_term : ∀ k : ℕ,
      (zipfMeasure α₂).real {k} * Real.log (k : ℝ) ≤
        ((2 : ℝ) ^ (-(α₂ - 3))) * (k : ℝ) ^ (-2 : ℝ) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [Nat.cast_one, Real.log_one, mul_zero]
        positivity
      · have hk2 : 2 ≤ k := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hζ_ge1 : 1 ≤ (riemannZeta α₂).re := (one_lt_riemannZeta_re_of_one_lt hα₂_gt1).le
        rw [zipf_pmf_eq hα₂_gt1 k]
        calc ((k : ℝ) ^ (-α₂) / (riemannZeta α₂).re) * Real.log (k : ℝ)
            ≤ (k : ℝ) ^ (-α₂) * Real.log (k : ℝ) :=
              mul_le_mul_of_nonneg_right
                (div_le_self (Real.rpow_nonneg hk_pos.le _) hζ_ge1)
                (Real.log_natCast_nonneg k)
          _ ≤ (k : ℝ) ^ (-α₂) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.log_le_self hk_pos.le)
                (Real.rpow_nonneg hk_pos.le _)
          _ = (k : ℝ) ^ (-(α₂ - 3)) * (k : ℝ) ^ (-2 : ℝ) := by
              rw [← Real.rpow_add_one hk_pos.ne', ← Real.rpow_add hk_pos]
              ring_nf
          _ ≤ (2 : ℝ) ^ (-(α₂ - 3)) * (k : ℝ) ^ (-2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk_pos.le _)
              exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hk2)
                (by linarith)
  calc ∑' k : ℕ, (zipfMeasure α₂).real {k} * Real.log (k : ℝ)
      ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(α₂ - 3))) * (k : ℝ) ^ (-2 : ℝ) :=
        hsum_lhs.tsum_le_tsum hle_term (hsum2.mul_left _)
    _ = (2 : ℝ) ^ (-(α₂ - 3)) * S := tsum_mul_left
    _ < c := hA α₂ (le_max_left A 3)

private lemma exists_lt_integral_log_zipfMeasure (c : ℝ) :
    ∃ α₁ : ℝ, 1 < α₁ ∧ c < ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α₁ := by
  obtain ⟨M₀, hM₀⟩ :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * c)
      |>.exists_forall_of_atTop
  let M : ℕ := max M₀ 2
  have hM2 : 2 ≤ M := le_max_right M₀ 2
  have hlogM : 2 * c < Real.log (M : ℝ) := hM₀ M (le_max_left M₀ 2)
  have hlogM_pos : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  obtain ⟨N, hN⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (2 * ((M : ℝ) - 1))).exists_forall_of_atTop
  let φ : ℝ → ℝ := fun α ↦ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) ^ (-α)
  have hφ_cont : Continuous φ := by
    have hrec : ∀ m : ℕ,
        Continuous fun α : ℝ ↦ ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) ^ (-α) := by
      intro m
      induction m with
      | zero => simpa using continuous_const
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((Real.continuous_const_rpow).comp continuous_neg)
    exact hrec N
  have hφ1 : 2 * ((M : ℝ) - 1) < φ 1 := by
    have h1 := hN N le_rfl
    refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Real.rpow_neg_one, one_div]
    push_cast
    rfl
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hφ_cont).mem_nhds hφ1)
  let α₁ : ℝ := 1 + δ / 2
  have hα₁ : 1 < α₁ := by dsimp only [α₁]; linarith
  have hφα₁ : 2 * ((M : ℝ) - 1) < φ α₁ := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp only [α₁]; linarith)]
    dsimp only [α₁]
    linarith
  refine ⟨α₁, hα₁, ?_⟩
  have hs := hasSum_zipf_kernel hα₁
  have hφ_le_ζ : φ α₁ ≤ (riemannZeta α₁).re := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range N) fun i _ ↦ Real.rpow_nonneg (by positivity) _
  have hζ_gt : 2 * ((M : ℝ) - 1) < (riemannZeta α₁).re := hφα₁.trans_le hφ_le_ζ
  have hζ_pos : 0 < (riemannZeta α₁).re := riemannZeta_re_pos_of_one_lt hα₁
  have hsplit := hs.summable.sum_add_tsum_compl (s := Finset.range (M - 1))
  rw [hs.tsum_eq] at hsplit
  have hhead_le : ∑ i ∈ Finset.range (M - 1), ((i + 1 : ℕ) : ℝ) ^ (-α₁) ≤ (M : ℝ) - 1 := by
    calc ∑ i ∈ Finset.range (M - 1), ((i + 1 : ℕ) : ℝ) ^ (-α₁)
        ≤ ∑ _i ∈ Finset.range (M - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos i) (by linarith)
      _ = ((M - 1 : ℕ) : ℝ) := by simp
      _ = (M : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_of_lt hM2), Nat.cast_one]
  have htail_ge : (riemannZeta α₁).re - ((M : ℝ) - 1) ≤
      ∑' i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ, (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁) := by
    linarith
  have hint := integrable_log_zipfMeasure hα₁
  rw [integral_countable hint]
  simp only [smul_eq_mul]
  have hsum_lhs : Summable fun k : ℕ ↦ (zipfMeasure α₁).real {k} * Real.log (k : ℝ) := by
    refine (summable_measureReal_mul_norm_of_integrable hint).congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg k)]
  have hnum_eq : ∑' k : ℕ, (zipfMeasure α₁).real {k} * Real.log (k : ℝ) =
      (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log ((i + 1 : ℕ) : ℝ)) /
        (riemannZeta α₁).re := by
    rw [hsum_lhs.tsum_eq_zero_add, ← tsum_div_const]
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, zero_add]
    refine tsum_congr fun i ↦ ?_
    rw [zipf_pmf_eq hα₁ (i + 1)]
    ring
  have hsum_num : Summable fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log ((i + 1 : ℕ) : ℝ) :=
    ((summable_nat_add_iff 1).2 (summable_log_mul_rpow_neg hα₁)).congr fun i ↦ mul_comm _ _
  have hnum_split := hsum_num.sum_add_tsum_compl (s := Finset.range (M - 1))
  have hhead_nn : 0 ≤ ∑ i ∈ Finset.range (M - 1),
      ((i + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log ((i + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_natCast_nonneg (i + 1))
  have htail_sum_base : Summable fun i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ ↦
      (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁) :=
    hs.summable.subtype _
  have htail_sum_num : Summable fun i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ ↦
      (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log (((i : ℕ) + 1 : ℕ) : ℝ) :=
    hsum_num.subtype _
  have htail_ge_log : (∑' i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ,
      (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁)) * Real.log (M : ℝ) ≤
      ∑' i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ,
        (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log (((i : ℕ) + 1 : ℕ) : ℝ) := by
    rw [← tsum_mul_right]
    refine (htail_sum_base.mul_right _).tsum_le_tsum (fun i ↦ ?_) htail_sum_num
    have hi : ¬ (i : ℕ) < M - 1 := by simpa using i.2
    have hMi : M ≤ (i : ℕ) + 1 := by omega
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hMi)
  have hnum_ge : ((riemannZeta α₁).re - ((M : ℝ) - 1)) * Real.log (M : ℝ) ≤
      ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log ((i + 1 : ℕ) : ℝ) := by
    calc ((riemannZeta α₁).re - ((M : ℝ) - 1)) * Real.log (M : ℝ)
        ≤ (∑' i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ,
            (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁)) * Real.log (M : ℝ) :=
          mul_le_mul_of_nonneg_right htail_ge hlogM_pos.le
      _ ≤ ∑' i : ↥(Finset.range (M - 1) : Set ℕ)ᶜ,
            (((i : ℕ) + 1 : ℕ) : ℝ) ^ (-α₁) * Real.log (((i : ℕ) + 1 : ℕ) : ℝ) :=
          htail_ge_log
      _ ≤ _ := by linarith
  rw [hnum_eq, lt_div_iff₀ hζ_pos]
  have hM_sub_nn : 0 ≤ (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    linarith
  nlinarith

/-- Existence and uniqueness of the MLE log-moment root on `(1, ∞)`: for every `c > 0`, there
exists a unique `1 < α` such that `∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α = c`. -/
theorem existsUnique_integral_log_zipfMeasure_eq {c : ℝ} (hc : 0 < c) :
    ∃! α : ℝ, 1 < α ∧ ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α = c := by
  obtain ⟨α₁, hα₁, hgt⟩ := exists_lt_integral_log_zipfMeasure c
  obtain ⟨α₂, hα₂, hlt⟩ := exists_integral_log_zipfMeasure_lt hc
  have hα₁₂ : α₁ < α₂ :=
    (integral_log_zipfMeasure_strictAntiOn.lt_iff_gt hα₂ hα₁).mp (hlt.trans hgt)
  have hsub : Set.Icc α₁ α₂ ⊆ Set.Ioi (1 : ℝ) :=
    (Set.Icc_subset_Ioi_iff hα₁₂.le).mpr hα₁
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hα₁₂.le
    (continuousOn_integral_log_zipfMeasure.mono hsub) ⟨hlt.le, hgt.le⟩
  have hα : 1 < α := hα₁.trans_le hα_mem.1
  refine ⟨α, ⟨hα, hα_eq⟩, ?_⟩
  rintro β ⟨hβ, hβ_eq⟩
  exact integral_log_zipfMeasure_strictAntiOn.injOn hβ hα (hβ_eq.trans hα_eq.symm)

/-- Existence and uniqueness of the MLE root on `(1, ∞)`: whenever the sample log-mean
`(n : ℝ)⁻¹ * ∑ i, Real.log (x i : ℝ)` is strictly positive, there exists a unique `1 < α`
solving `deriv (zipfAvgLogLikelihood x) α = 0`. -/
theorem existsUnique_deriv_zipfAvgLogLikelihood_eq_zero {n : ℕ} (x : Fin n → ℕ)
    (hx : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ)) :
    ∃! α : ℝ, 1 < α ∧ deriv (zipfAvgLogLikelihood x) α = 0 := by
  obtain ⟨α, ⟨hα, hα_eq⟩, huniq⟩ := existsUnique_integral_log_zipfMeasure_eq hx
  refine ⟨α, ⟨hα, (deriv_zipfAvgLogLikelihood_eq_zero_iff x hα).mpr hα_eq⟩, ?_⟩
  rintro β ⟨hβ, hβ_deriv⟩
  exact huniq β ⟨hβ, (deriv_zipfAvgLogLikelihood_eq_zero_iff x hβ).mp hβ_deriv⟩


/-- Existence, uniqueness, and strict global optimality of the MLE on `(1, ∞)` for any
positive-integer sample `x : Fin n → ℕ` with at least one entry `≥ 2`. -/
theorem existsUnique_zipf_mle {n : ℕ} (x : Fin n → ℕ)
    (hx_pos : ∀ i : Fin n, 1 ≤ x i) (hx_two : ∃ i : Fin n, 2 ≤ x i) :
    ∃! α : ℝ, 1 < α ∧ deriv (zipfAvgLogLikelihood x) α = 0 ∧
      ∀ β : ℝ, 1 < β → β ≠ α →
        zipfAvgLogLikelihood x β < zipfAvgLogLikelihood x α := by
  obtain ⟨i₀, hi₀⟩ := hx_two
  have hn_pos : 0 < n := i₀.pos
  have hlog_nn : ∀ i : Fin n, 0 ≤ Real.log (x i : ℝ) := fun i ↦
    Real.log_nonneg (by exact_mod_cast hx_pos i)
  have hlog_i₀ : 0 < Real.log (x i₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < x i₀))
  have hsum_pos : 0 < ∑ i : Fin n, Real.log (x i : ℝ) :=
    lt_of_lt_of_le hlog_i₀
      (Finset.single_le_sum (fun i _ ↦ hlog_nn i) (Finset.mem_univ i₀))
  have hmean_pos : 0 < (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ) :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn_pos)) hsum_pos
  obtain ⟨α, ⟨hα, hderiv⟩, huniq⟩ := existsUnique_deriv_zipfAvgLogLikelihood_eq_zero x hmean_pos
  have hα_mean : ∫ k : ℕ, Real.log (k : ℝ) ∂zipfMeasure α =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (x i : ℝ) :=
    (deriv_zipfAvgLogLikelihood_eq_zero_iff x hα).mp hderiv
  refine ⟨α, ⟨hα, hderiv, fun β hβ hne ↦ ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hne with hβα | hαβ
    · have hcont : ContinuousOn (zipfAvgLogLikelihood x) (Set.Icc β α) := fun t ht ↦
        (hasDerivAt_zipfAvgLogLikelihood x (hβ.trans_le ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (zipfAvgLogLikelihood x) (Set.Ioo β α) := fun t ht ↦
        (hasDerivAt_zipfAvgLogLikelihood x (hβ.trans ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hc_slope⟩ :=
        exists_deriv_eq_slope (zipfAvgLogLikelihood x) hβα hcont hdiff
      have hc1 : 1 < c := hβ.trans hc.1
      have hderiv_c_pos : 0 < deriv (zipfAvgLogLikelihood x) c := by
        rw [(hasDerivAt_zipfAvgLogLikelihood x hc1).deriv, ← hα_mean, sub_pos]
        exact integral_log_zipfMeasure_strictAntiOn hc1 hα hc.2
      rw [hc_slope, lt_div_iff₀ (sub_pos.mpr hβα), zero_mul] at hderiv_c_pos
      linarith
    · have hcont : ContinuousOn (zipfAvgLogLikelihood x) (Set.Icc α β) := fun t ht ↦
        (hasDerivAt_zipfAvgLogLikelihood x (hα.trans_le ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (zipfAvgLogLikelihood x) (Set.Ioo α β) := fun t ht ↦
        (hasDerivAt_zipfAvgLogLikelihood x (hα.trans ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hc_slope⟩ :=
        exists_deriv_eq_slope (zipfAvgLogLikelihood x) hαβ hcont hdiff
      have hc1 : 1 < c := hα.trans hc.1
      have hderiv_c_neg : deriv (zipfAvgLogLikelihood x) c < 0 := by
        rw [(hasDerivAt_zipfAvgLogLikelihood x hc1).deriv, ← hα_mean, sub_neg]
        exact integral_log_zipfMeasure_strictAntiOn hα hc1 hc.1
      rw [hc_slope, div_lt_iff₀ (sub_pos.mpr hαβ), zero_mul] at hderiv_c_neg
      linarith
  · rintro β ⟨hβ, hβ_deriv, _⟩
    exact huniq β ⟨hβ, hβ_deriv⟩

/-- Concrete MLE non-vacuity witness on the sample `x = ![1, 2]`: the sample log-mean equals
`(1 / 2) * Real.log 2 > 0`, `zipfAvgLogLikelihood x` is strictly concave on `(1, ∞)`, and there
exists a unique `1 < α` solving the MLE score equation `deriv (zipfAvgLogLikelihood x) α = 0`. -/
theorem zipf_mle_unique_root_witness :
    let x : Fin 2 → ℕ := ![1, 2]
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log (x i : ℝ) = (1 / 2 : ℝ) * Real.log 2 ∧
      0 < (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log (x i : ℝ) ∧
      StrictConcaveOn ℝ (Set.Ioi (1 : ℝ)) (zipfAvgLogLikelihood x) ∧
      ∃! α : ℝ, 1 < α ∧ deriv (zipfAvgLogLikelihood x) α = 0 := by
  dsimp only
  have hmean : (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log ((![1, 2] : Fin 2 → ℕ) i : ℝ) =
      (1 / 2 : ℝ) * Real.log 2 := by
    rw [Fin.sum_univ_two]
    simp [one_div]
  have hpos : 0 < (2 : ℝ)⁻¹ * ∑ i : Fin 2, Real.log ((![1, 2] : Fin 2 → ℕ) i : ℝ) := by
    rw [hmean]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨hmean, hpos, strictConcaveOn_zipfAvgLogLikelihood ![1, 2],
    existsUnique_deriv_zipfAvgLogLikelihood_eq_zero ![1, 2] hpos⟩

end Papers.arxiv_2511_11530

end
