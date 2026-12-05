module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moongyu Jeon, Sangwoo Shin, Dongjae Jeon,
   Albert No, "Information-Theoretic Discrete Diffusion", arXiv:2510.24088 (v1),
   https://arxiv.org/abs/2510.24088v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24088.DiscreteDiffusion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise and Marginal I-MDSE Relations and NLL Decompositions

This module formalizes the Pointwise and Marginal Information–Minimum Denoising Score Entropy
(I-MDSE) derivative identities and the finite-horizon and asymptotic negative log-likelihood (NLL)
decompositions (Section 3.1 and Appendix C.1 of *Information-Theoretic Discrete Diffusion*,
`arXiv:2510.24088v1`).

## Main declarations

* `Papers.arxiv_2510_24088.continuousOn_klDiv_pCond_pMarg`,
  `Papers.arxiv_2510_24088.tendsto_klDiv_pCond_pMarg_zero_of_tendsto_stationary`: endpoint
  continuity and stationary-limit vanishing of `D_KL(p_{t|0}(·|x₀) ‖ p_t)` proved directly from
  `PMF` trajectory continuity and `p_{T|0} → π`.
* `Papers.arxiv_2510_24088.pointwise_iMDSE`, `Papers.arxiv_2510_24088.marginal_iMDSE`:
  pointwise and marginal I-MDSE differential identities (`thm:I-MDSE`).
* `Papers.arxiv_2510_24088.intervalIntegrable_pointwiseMDSE`,
  `Papers.arxiv_2510_24088.nll_decomposition_iMDSE_finite`,
  `Papers.arxiv_2510_24088.integrableOn_Ioi_pointwiseMDSE`,
  `Papers.arxiv_2510_24088.nll_decomposition_iMDSE_infinite_Ioi`,
  `Papers.arxiv_2510_24088.nll_decomposition_iMDSE_infinite`: finite-horizon and full-horizon
  NLL decompositions via I-MDSE (`thm:NLL decomposition I-MDSE`).

## Source correspondence

* Section 3.1 (`subsec:I-MDSE`, Theorems `thm:I-MDSE` and `thm:NLL decomposition I-MDSE`) and
  Appendix C.1 (`pf:thm:I-MDSE`) in `main.tex`.

## Formalization Notes

* None.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2510_24088

section ConeContinuityAndLimits

private lemma pmf_toReal_le_one {X : Type*} (p : PMF X) (x : X) : (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

private lemma mul_log_div_bounds_of_cone {a b c : ℝ} (hc : 0 < c) (ha0 : 0 ≤ a)
    (hcab : c * a ≤ b) (hb1 : b ≤ 1) :
    a * Real.log a ≤ a * Real.log (a / b) ∧ a * Real.log (a / b) ≤ a * Real.log (1 / c) := by
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · simp
  · have hbpos : 0 < b := lt_of_lt_of_le (mul_pos hc hapos) hcab
    have hlow_div : a ≤ a / b := le_div_self hapos.le hbpos hb1
    have hhigh_div : a / b ≤ 1 / c := (div_le_div_iff₀ hbpos hc).mpr (by linarith)
    refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hapos hlow_div) hapos.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hapos hbpos) hhigh_div) hapos.le⟩

private lemma tendsto_mul_log_div_of_cone {α : Type*} {l : Filter α} {a b : α → ℝ}
    {a₀ b₀ c : ℝ} (hc : 0 < c)
    (hcone : ∀ᶠ t in l, 0 ≤ a t ∧ c * a t ≤ b t ∧ b t ≤ 1)
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hcone0 : 0 ≤ a₀ ∧ c * a₀ ≤ b₀) :
    Tendsto (fun t ↦ a t * Real.log (a t / b t)) l (𝓝 (a₀ * Real.log (a₀ / b₀))) := by
  rcases eq_or_lt_of_le (le_trans (mul_nonneg hc.le hcone0.1) hcone0.2) with hb0 | hbpos
  · have hb₀_eq : b₀ = 0 := hb0.symm
    have ha₀_eq : a₀ = 0 := by nlinarith [hcone0.1, hcone0.2]
    subst ha₀_eq hb₀_eq
    simp only [zero_div, Real.log_zero, mul_zero]
    have hlow : Tendsto (fun t ↦ a t * Real.log (a t)) l (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp ha
    have hhigh : Tendsto (fun t ↦ a t * Real.log (1 / c)) l (𝓝 0) := by
      simpa using ha.mul_const (Real.log (1 / c))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [hcone] with t ht
      exact (mul_log_div_bounds_of_cone hc ht.1 ht.2.1 ht.2.2).1
    · filter_upwards [hcone] with t ht
      exact (mul_log_div_bounds_of_cone hc ht.1 ht.2.1 ht.2.2).2
  · have hev_b : ∀ᶠ t in l, 0 < b t := hb.eventually (lt_mem_nhds hbpos)
    have hsplit : ∀ {u v : ℝ}, v ≠ 0 → u * Real.log (u / v) = u * Real.log u - u * Real.log v := by
      intro u v hv
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu hv]
        ring
    have hmul_log : Tendsto (fun t ↦ a t * Real.log (a t)) l (𝓝 (a₀ * Real.log a₀)) := by
      simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto a₀).comp ha
    have hlog_b : Tendsto (fun t ↦ Real.log (b t)) l (𝓝 (Real.log b₀)) := by
      simpa [Function.comp_def] using (Real.continuousAt_log hbpos.ne').tendsto.comp hb
    have hlim : Tendsto (fun t ↦ a t * Real.log (a t) - a t * Real.log (b t)) l
        (𝓝 (a₀ * Real.log a₀ - a₀ * Real.log b₀)) :=
      hmul_log.sub (ha.mul hlog_b)
    rw [hsplit hbpos.ne']
    refine hlim.congr' ?_
    filter_upwards [hev_b] with t ht
    exact (hsplit ht.ne').symm

/-- Exact finite-sum formula for `(klDiv (pCond x₀ t) (pMarg p₀ pCond t)).toReal` valid at all
times `t` (including boundary/degenerate times) whenever `0 < (p₀ x₀).toReal`. -/
theorem klDiv_pCond_pMarg_eq_sum {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p₀ : PMF X) (pCond : X → ℝ → PMF X) {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal) (t : ℝ) :
    (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal =
      ∑ x : X, (pCond x₀ t x).toReal *
        Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) := by
  refine klDiv_pmf_toReal (pCond x₀ t) (pMarg p₀ pCond t) fun x hmx ↦ ?_
  have hle := mul_pCond_le_pMarg p₀ pCond t x₀ x
  rw [hmx] at hle
  nlinarith [ENNReal.toReal_nonneg (a := pCond x₀ t x)]

/-- `ContinuousWithinAt` of `t ↦ D_KL(p_{t|0}(·|x₀) ‖ p_t)` from trajectory continuity of
`pCond` (requiring no strict positivity at the boundary point `t₀`). -/
theorem continuousWithinAt_klDiv_pCond_pMarg {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p₀ : PMF X) (pCond : X → ℝ → PMF X) {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    {s : Set ℝ} {t₀ : ℝ}
    (hcont : ∀ x₀' x : X, ContinuousWithinAt (fun t ↦ (pCond x₀' t x).toReal) s t₀) :
    ContinuousWithinAt
      (fun t ↦ (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal) s t₀ := by
  have : Fintype X := Fintype.ofFinite X
  have hfun : (fun t ↦ (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal) =
      fun t ↦ ∑ x : X, (pCond x₀ t x).toReal *
        Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) := by
    ext t
    exact klDiv_pCond_pMarg_eq_sum p₀ pCond hx₀ t
  rw [hfun]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  have hb_cont : ContinuousWithinAt (fun t ↦ (pMarg p₀ pCond t x).toReal) s t₀ := by
    have hpm : (fun t ↦ (pMarg p₀ pCond t x).toReal) =
        fun t ↦ ∑ x₀' : X, (p₀ x₀').toReal * (pCond x₀' t x).toReal := by
      ext t; exact pMarg_apply p₀ pCond t x
    rw [hpm]
    exact tendsto_finsetSum Finset.univ fun x₀' _ ↦ (hcont x₀' x).const_mul (p₀ x₀').toReal
  refine tendsto_mul_log_div_of_cone hx₀ ?_ (hcont x₀ x) hb_cont
    ⟨ENNReal.toReal_nonneg, mul_pCond_le_pMarg p₀ pCond t₀ x₀ x⟩
  exact Filter.Eventually.of_forall fun t ↦
    ⟨ENNReal.toReal_nonneg, mul_pCond_le_pMarg p₀ pCond t x₀ x,
      pmf_toReal_le_one (pMarg p₀ pCond t) x⟩

/-- `ContinuousOn` of `t ↦ D_KL(p_{t|0}(·|x₀) ‖ p_t)` on any set `s` where the transition
probabilities `t ↦ (pCond x₀' t x).toReal` are continuous. -/
theorem continuousOn_klDiv_pCond_pMarg {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p₀ : PMF X) (pCond : X → ℝ → PMF X) {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    {s : Set ℝ}
    (hcont : ∀ x₀' x : X, ContinuousOn (fun t ↦ (pCond x₀' t x).toReal) s) :
    ContinuousOn
      (fun t ↦ (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal) s :=
  fun t₀ ht₀ ↦ continuousWithinAt_klDiv_pCond_pMarg p₀ pCond hx₀ (fun x₀' x ↦ hcont x₀' x t₀ ht₀)

/-- If `p_{T|0}(x | x₀') → π(x)` as `T → ∞` for every initial state `x₀'` and target state `x`
(meaning `p_T → π` for any initial distribution `p₀`, even when `π` has zero-probability states),
then `D_KL(p_{T|0}(·|x₀) ‖ p_T) → 0` as `T → ∞`. -/
theorem tendsto_klDiv_pCond_pMarg_zero_of_tendsto_stationary {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p₀ π : PMF X) (pCond : X → ℝ → PMF X) {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    (hπ : ∀ x₀' x : X, Tendsto (fun T ↦ (pCond x₀' T x).toReal) atTop (𝓝 (π x).toReal)) :
    Tendsto (fun T ↦ (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal)
      atTop (𝓝 0) := by
  have : Fintype X := Fintype.ofFinite X
  have hfun : (fun T ↦ (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal) =
      fun T ↦ ∑ x : X, (pCond x₀ T x).toReal *
        Real.log ((pCond x₀ T x).toReal / (pMarg p₀ pCond T x).toReal) := by
    ext T
    exact klDiv_pCond_pMarg_eq_sum p₀ pCond hx₀ T
  rw [hfun]
  have hsum0 : (0 : ℝ) = ∑ x : X,
      (π x).toReal * Real.log ((π x).toReal / (π x).toReal) := by
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hπx : (π x).toReal = 0
    · simp [hπx]
    · simp [div_self hπx]
  rw [hsum0]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  have hb_tendsto : Tendsto (fun T ↦ (pMarg p₀ pCond T x).toReal) atTop (𝓝 (π x).toReal) := by
    have hpm : (fun T ↦ (pMarg p₀ pCond T x).toReal) =
        fun T ↦ ∑ x₀' : X, (p₀ x₀').toReal * (pCond x₀' T x).toReal := by
      ext T; exact pMarg_apply p₀ pCond T x
    have hp₀_sum : ∑ x₀' : X, (p₀ x₀').toReal * (π x).toReal = (π x).toReal := by
      rw [← Finset.sum_mul]
      have hts : ∑ x₀' : X, p₀ x₀' = 1 := by simpa [tsum_fintype] using p₀.tsum_coe
      have h1 : ∑ x₀' : X, (p₀ x₀').toReal = 1 := by
        rw [← ENNReal.toReal_sum fun x₀' _ ↦ p₀.apply_ne_top x₀', hts, ENNReal.toReal_one]
      rw [h1, one_mul]
    rw [hpm, ← hp₀_sum]
    exact tendsto_finsetSum Finset.univ fun x₀' _ ↦ (hπ x₀' x).const_mul (p₀ x₀').toReal
  have hc_le_one : (p₀ x₀).toReal ≤ 1 := pmf_toReal_le_one p₀ x₀
  refine tendsto_mul_log_div_of_cone hx₀ ?_ (hπ x₀ x) hb_tendsto
    ⟨ENNReal.toReal_nonneg, by nlinarith [ENNReal.toReal_nonneg (a := π x)]⟩
  exact Filter.Eventually.of_forall fun T ↦
    ⟨ENNReal.toReal_nonneg, mul_pCond_le_pMarg p₀ pCond T x₀ x,
      pmf_toReal_le_one (pMarg p₀ pCond T) x⟩

end ConeContinuityAndLimits

section IMDSERelationsAndNLL

private lemma sum_erase_comm {X : Type*} [Fintype X] [DecidableEq X] (f : X → X → ℝ) :
    (∑ y : X, ∑ x ∈ Finset.univ.erase y, f x y) =
      ∑ x : X, ∑ y ∈ Finset.univ.erase x, f x y := by
  have h1 : ∀ y : X, (∑ x ∈ Finset.univ.erase y, f x y) =
      (∑ x : X, f x y) - f y y := fun y ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ f x y) (Finset.mem_univ y)]
    ring
  have h2 : ∀ x : X, (∑ y ∈ Finset.univ.erase x, f x y) =
      (∑ y : X, f x y) - f x x := fun x ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ f x y) (Finset.mem_univ x)]
    ring
  simp_rw [h1, h2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- **Pointwise I-MDSE Identity**:
`\frac{d}{dt} D_KL(p_{t|0}(·|x₀) ‖ p_t) = -mdse(x₀, t)`. -/
theorem pointwise_iMDSE {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (x₀ : X) (t : ℝ)
    (hpos : ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ x₀' x : X, HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
      (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t)
    (hx₀ : 0 < (p₀ x₀).toReal) :
    HasDerivAt (fun τ ↦ (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
      (- pointwiseMDSE Q p₀ pCond x₀ t) t := by
  have hp : ∀ x : X, 0 < (pMarg p₀ pCond t x).toReal := pMarg_pos_of_cond_pos p₀ pCond t hpos
  have hc_pos : ∀ x : X, 0 < (pCond x₀ t x).toReal := fun x ↦ hpos x₀ x hx₀
  have hpm_deriv : ∀ x : X, HasDerivAt (fun τ ↦ (pMarg p₀ pCond τ x).toReal)
      (∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal) t :=
    fun x ↦ hasDerivAt_pMarg_of_forward Q p₀ pCond t x (fun x₀' ↦ hderiv x₀' x)
  have hsum_c : (∑ x : X, ∑ y : X, Q t x y * (pCond x₀ t y).toReal) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Finset.sum_mul, (isCTMCGenerator_iff.mp hQ).2 t y, zero_mul]
  have hterm_deriv : ∀ x : X, HasDerivAt
      (fun τ ↦ (pCond x₀ τ x).toReal *
        Real.log ((pCond x₀ τ x).toReal / (pMarg p₀ pCond τ x).toReal))
      ((∑ y : X, Q t x y * (pCond x₀ t y).toReal) *
        Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) +
        (∑ y : X, Q t x y * (pCond x₀ t y).toReal) -
        ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
          (∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal)) t := by
    intro x
    have hdiv : HasDerivAt (fun τ ↦ (pCond x₀ τ x).toReal / (pMarg p₀ pCond τ x).toReal)
        (((∑ y : X, Q t x y * (pCond x₀ t y).toReal) * (pMarg p₀ pCond t x).toReal -
          (pCond x₀ t x).toReal * (∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal)) /
          ((pMarg p₀ pCond t x).toReal) ^ 2) t :=
      (hderiv x₀ x).div (hpm_deriv x) (hp x).ne'
    have hlog := hdiv.log (div_pos (hc_pos x) (hp x)).ne'
    have hmul := (hderiv x₀ x).mul hlog
    convert hmul using 1
    have hc := (hc_pos x).ne'
    have hm := (hp x).ne'
    field_simp
    ring
  have htot := HasDerivAt.fun_sum (u := (Finset.univ : Finset X)) fun x _ ↦ hterm_deriv x
  have hderiv_eq : (∑ x : X,
      ((∑ y : X, Q t x y * (pCond x₀ t y).toReal) *
        Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) +
        (∑ y : X, Q t x y * (pCond x₀ t y).toReal) -
        ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
          (∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal))) =
      - pointwiseMDSE Q p₀ pCond x₀ t := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_c, add_zero]
    have hfirst : (∑ x : X, (∑ y : X, Q t x y * (pCond x₀ t y).toReal) *
        Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal)) =
        ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pCond x₀ t y).toReal *
          (Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) -
            Real.log ((pCond x₀ t y).toReal / (pMarg p₀ pCond t y).toReal)) := by
      calc
        ∑ x : X, (∑ y : X, Q t x y * (pCond x₀ t y).toReal) *
            Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal)
            = ∑ y : X, (pCond x₀ t y).toReal *
                ∑ x : X, Q t x y *
                  Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = ∑ y : X, (pCond x₀ t y).toReal *
                ∑ x ∈ Finset.univ.erase y, Q t x y *
                  (Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) -
                    Real.log ((pCond x₀ t y).toReal / (pMarg p₀ pCond t y).toReal)) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
                isCTMCGenerator_diag hQ t y]
              simp_rw [neg_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
              ring
        _ = ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pCond x₀ t y).toReal *
              (Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) -
                Real.log ((pCond x₀ t y).toReal / (pMarg p₀ pCond t y).toReal)) := by
              simp_rw [Finset.mul_sum]
              rw [sum_erase_comm]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
              ring
    have hsecond : (∑ x : X, ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
        ∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal) =
        ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y *
          ((pCond x₀ t x).toReal * ((pMarg p₀ pCond t y).toReal / (pMarg p₀ pCond t x).toReal) -
            (pCond x₀ t y).toReal) := by
      have hsub_diag : ∀ x : X, ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
          ∑ y : X, Q t x y * (pMarg p₀ pCond t y).toReal =
          ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
            (Q t x x * (pMarg p₀ pCond t x).toReal +
              ∑ y ∈ Finset.univ.erase x, Q t x y * (pMarg p₀ pCond t y).toReal) := fun x ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp_rw [hsub_diag]
      have hdiag_swap : (∑ x : X, ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
          (Q t x x * (pMarg p₀ pCond t x).toReal)) =
          - ∑ x : X, ∑ y ∈ Finset.univ.erase x, Q t x y * (pCond x₀ t y).toReal := by
        have hpt : ∀ x : X, ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) *
            (Q t x x * (pMarg p₀ pCond t x).toReal) = (pCond x₀ t x).toReal * Q t x x := by
          intro x
          have := (hp x).ne'
          field_simp
        simp_rw [hpt, isCTMCGenerator_diag hQ t, mul_neg, Finset.sum_neg_distrib]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [sum_erase_comm]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      simp_rw [mul_add, Finset.sum_add_distrib, hdiag_swap]
      rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hfirst, hsecond, ← Finset.sum_sub_distrib, pointwiseMDSE_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pointwiseDSE_def, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [optimalScore_def, klPotential_def]
    have hcx := (hc_pos x).ne'
    have hcy := (hc_pos y).ne'
    have hmx := (hp x).ne'
    have hmy := (hp y).ne'
    have hlog1 : Real.log ((pCond x₀ t x).toReal / (pMarg p₀ pCond t x).toReal) -
        Real.log ((pCond x₀ t y).toReal / (pMarg p₀ pCond t y).toReal) =
        Real.log ((pMarg p₀ pCond t y).toReal / (pMarg p₀ pCond t x).toReal) -
          Real.log ((pCond x₀ t y).toReal / (pCond x₀ t x).toReal) := by
      rw [Real.log_div hcx hmx, Real.log_div hcy hmy, Real.log_div hmy hmx, Real.log_div hcy hcx]
      ring
    rw [hlog1]
    field_simp
    ring
  rw [hderiv_eq] at htot
  have heq_fn : (fun τ ↦ (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal) =
      fun τ ↦ ∑ x : X, (pCond x₀ τ x).toReal *
        Real.log ((pCond x₀ τ x).toReal / (pMarg p₀ pCond τ x).toReal) := by
    ext τ
    exact klDiv_pCond_pMarg_eq_sum p₀ pCond hx₀ τ
  rwa [heq_fn]

/-- **Marginal I-MDSE Identity**:
`\frac{d}{dt} I(x₀; x_t) = -mdse(t)`. -/
theorem marginal_iMDSE {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (t : ℝ)
    (hpos : ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ x₀' x : X, HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
      (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t) :
    HasDerivAt (fun τ ↦ (mutualInfo (jointDist p₀ pCond τ).toMeasure).toReal)
      (- marginalMDSE Q p₀ pCond t) t := by
  have hfun : (fun τ ↦ (mutualInfo (jointDist p₀ pCond τ).toMeasure).toReal) =
      fun τ ↦ ∑ x₀ : X, (p₀ x₀).toReal *
        (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal := by
    ext τ
    rw [jointDist_def, mutualInfo_jointPMF_toReal p₀ (fun x₀ ↦ pCond x₀ τ)]
    refine Finset.sum_congr rfl fun x₀ _ ↦ by rw [← pMarg_def]
  rw [hfun]
  have hsum : HasDerivAt
      (fun τ ↦ ∑ x₀ : X, (p₀ x₀).toReal *
        (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
      (∑ x₀ : X, (p₀ x₀).toReal * (- pointwiseMDSE Q p₀ pCond x₀ t)) t := by
    refine HasDerivAt.fun_sum (u := (Finset.univ : Finset X)) fun x₀ _ ↦ ?_
    by_cases hx₀ : (p₀ x₀).toReal = 0
    · simp only [hx₀, zero_mul]
      exact hasDerivAt_const t 0
    · have hx₀_pos : 0 < (p₀ x₀).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx₀)
      exact (pointwise_iMDSE hQ p₀ pCond x₀ t hpos hderiv hx₀_pos).const_mul (p₀ x₀).toReal
  have hrhs : (∑ x₀ : X, (p₀ x₀).toReal * (- pointwiseMDSE Q p₀ pCond x₀ t)) =
      - marginalMDSE Q p₀ pCond t := by
    rw [marginalMDSE_def]
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  exact hrhs ▸ hsum

/-- At `t = 0`, if `pCond x₀ 0 = PMF.pure x₀`, then `D_KL(p_{0|0}(·|x₀) ‖ p₀) = -log p₀(x₀)`. -/
theorem klDiv_pCond_pMarg_zero {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    (h0 : ∀ x₀, pCond x₀ 0 = PMF.pure x₀)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal) :
    (klDiv (pCond x₀ 0).toMeasure (pMarg p₀ pCond 0).toMeasure).toReal =
      - Real.log (p₀ x₀).toReal := by
  classical
  have : Fintype X := Fintype.ofFinite X
  rw [h0 x₀, pMarg_zero p₀ pCond h0]
  have hdom : ∀ x : X, (p₀ x).toReal = 0 → (PMF.pure x₀ x).toReal = 0 := fun x hx ↦ by
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      exact (hx₀.ne' hx).elim
    · simp [PMF.pure_apply, hxx₀]
  rw [klDiv_pmf_toReal (PMF.pure x₀) p₀ hdom]
  have hterm : ∀ x : X,
      (PMF.pure x₀ x).toReal * Real.log ((PMF.pure x₀ x).toReal / (p₀ x).toReal) =
      if x = x₀ then - Real.log (p₀ x₀).toReal else 0 := fun x ↦ by
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      simp [PMF.pure_apply, Real.log_inv]
    · simp [PMF.pure_apply, hxx₀]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ x₀]
  simp

/-- `pointwiseMDSE` is automatically `IntervalIntegrable` on `[0, T]` (including across any
logarithmic singularity at `t = 0`) under the forward CTMC ODE and endpoint continuity of
`pCond`. -/
theorem intervalIntegrable_pointwiseMDSE {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal) {T : ℝ} (hT : 0 ≤ T)
    (hcont_p : ∀ x₀' x : X, ContinuousOn (fun t ↦ (pCond x₀' t x).toReal) (Set.Icc 0 T))
    (hpos : ∀ t ∈ Set.Ioo 0 T, ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∀ x₀' x : X,
      HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
        (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t) :
    IntervalIntegrable (pointwiseMDSE Q p₀ pCond x₀) volume 0 T := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hcont_g : ContinuousOn
      (fun t ↦ - (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal)
      (Set.Icc 0 T) :=
    (continuousOn_klDiv_pCond_pMarg p₀ pCond hx₀ hcont_p).neg
  have hderiv_g : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun τ ↦ - (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
        (pointwiseMDSE Q p₀ pCond x₀ t) t := fun t ht ↦ by
    have hd := (pointwise_iMDSE hQ p₀ pCond x₀ t (hpos t ht) (hderiv t ht) hx₀).neg
    rw [neg_neg] at hd
    exact hd
  have hnn : ∀ t ∈ Set.Ioo 0 T, 0 ≤ pointwiseMDSE Q p₀ pCond x₀ t := fun t ht ↦
    pointwiseMDSE_nonneg hQ p₀ pCond x₀ t (pMarg_pos_of_cond_pos p₀ pCond t (hpos t ht))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hcont_g hderiv_g hnn)

/-- **Finite-Horizon NLL Decomposition via I-MDSE**:
`-log p₀(x₀) = ∫₀^T mdse(x₀, t) dt + D_KL(p_{T|0}(·|x₀) ‖ p_T)`. -/
theorem nll_decomposition_iMDSE_finite {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ : PMF X) (pCond : X → ℝ → PMF X)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    {T : ℝ} (hT : 0 ≤ T)
    (h0 : ∀ x₀', pCond x₀' 0 = PMF.pure x₀')
    (hcont_p : ∀ x₀' x : X, ContinuousOn (fun t ↦ (pCond x₀' t x).toReal) (Set.Icc 0 T))
    (hpos : ∀ t ∈ Set.Ioo 0 T, ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∀ x₀' x : X,
      HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
        (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t) :
    - Real.log (p₀ x₀).toReal =
      (∫ t in (0 : ℝ)..T, pointwiseMDSE Q p₀ pCond x₀ t) +
        (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal := by
  have hcont_g : ContinuousOn
      (fun t ↦ - (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal)
      (Set.Icc 0 T) :=
    (continuousOn_klDiv_pCond_pMarg p₀ pCond hx₀ hcont_p).neg
  have hderiv_g : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun τ ↦ - (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
        (pointwiseMDSE Q p₀ pCond x₀ t) t := fun t ht ↦ by
    have hd := (pointwise_iMDSE hQ p₀ pCond x₀ t (hpos t ht) (hderiv t ht) hx₀).neg
    rw [neg_neg] at hd
    exact hd
  have hnn : ∀ t ∈ Set.Ioo 0 T, 0 ≤ pointwiseMDSE Q p₀ pCond x₀ t := fun t ht ↦
    pointwiseMDSE_nonneg hQ p₀ pCond x₀ t (pMarg_pos_of_cond_pos p₀ pCond t (hpos t ht))
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    hT hcont_g hderiv_g hnn
  rw [klDiv_pCond_pMarg_zero p₀ pCond h0 hx₀] at hftc
  linarith

/-- `pointwiseMDSE` is Lebesgue-integrable over `(0, ∞)` whenever `p_{T|0} → π` as `T → ∞`. -/
theorem integrableOn_Ioi_pointwiseMDSE {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ π : PMF X) (pCond : X → ℝ → PMF X)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    (hcont0 : ∀ x₀' x : X, ContinuousWithinAt (fun t ↦ (pCond x₀' t x).toReal) (Set.Ici 0) 0)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X,
      HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
        (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t)
    (hπ : ∀ x₀' x : X, Tendsto (fun T ↦ (pCond x₀' T x).toReal) atTop (𝓝 (π x).toReal)) :
    IntegrableOn (pointwiseMDSE Q p₀ pCond x₀) (Set.Ioi 0) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hcont_g : ContinuousWithinAt
      (fun t ↦ - (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal)
      (Set.Ici 0) 0 :=
    (continuousWithinAt_klDiv_pCond_pMarg p₀ pCond hx₀ hcont0).neg
  have hderiv_g : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun τ ↦ - (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
        (pointwiseMDSE Q p₀ pCond x₀ t) t := fun t ht ↦ by
    have hd := (pointwise_iMDSE hQ p₀ pCond x₀ t (hpos t ht) (hderiv t ht) hx₀).neg
    rw [neg_neg] at hd
    exact hd
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ pointwiseMDSE Q p₀ pCond x₀ t := fun t ht ↦
    pointwiseMDSE_nonneg hQ p₀ pCond x₀ t (pMarg_pos_of_cond_pos p₀ pCond t (hpos t ht))
  have hlim_g : Tendsto
      (fun T ↦ - (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal)
      atTop (𝓝 0) := by
    simpa using (tendsto_klDiv_pCond_pMarg_zero_of_tendsto_stationary p₀ π pCond hx₀ hπ).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont_g hderiv_g hnn hlim_g

/-- **Full-Horizon NLL Decomposition via I-MDSE (Bochner Integral Form)**:
assuming `p_{T|0} → π` as `T → ∞` (so `p_T → π` for any initial distribution `p₀`),
`-log p₀(x₀) = ∫_{t ∈ (0, ∞)} mdse(x₀, t) dt`. -/
theorem nll_decomposition_iMDSE_infinite_Ioi {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ π : PMF X) (pCond : X → ℝ → PMF X)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    (h0 : ∀ x₀', pCond x₀' 0 = PMF.pure x₀')
    (hcont0 : ∀ x₀' x : X, ContinuousWithinAt (fun t ↦ (pCond x₀' t x).toReal) (Set.Ici 0) 0)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X,
      HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
        (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t)
    (hπ : ∀ x₀' x : X, Tendsto (fun T ↦ (pCond x₀' T x).toReal) atTop (𝓝 (π x).toReal)) :
    - Real.log (p₀ x₀).toReal = ∫ t in Set.Ioi (0 : ℝ), pointwiseMDSE Q p₀ pCond x₀ t := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hcont_g : ContinuousWithinAt
      (fun t ↦ - (klDiv (pCond x₀ t).toMeasure (pMarg p₀ pCond t).toMeasure).toReal)
      (Set.Ici 0) 0 :=
    (continuousWithinAt_klDiv_pCond_pMarg p₀ pCond hx₀ hcont0).neg
  have hderiv_g : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun τ ↦ - (klDiv (pCond x₀ τ).toMeasure (pMarg p₀ pCond τ).toMeasure).toReal)
        (pointwiseMDSE Q p₀ pCond x₀ t) t := fun t ht ↦ by
    have hd := (pointwise_iMDSE hQ p₀ pCond x₀ t (hpos t ht) (hderiv t ht) hx₀).neg
    rw [neg_neg] at hd
    exact hd
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ pointwiseMDSE Q p₀ pCond x₀ t := fun t ht ↦
    pointwiseMDSE_nonneg hQ p₀ pCond x₀ t (pMarg_pos_of_cond_pos p₀ pCond t (hpos t ht))
  have hlim_g : Tendsto
      (fun T ↦ - (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal)
      atTop (𝓝 0) := by
    simpa using (tendsto_klDiv_pCond_pMarg_zero_of_tendsto_stationary p₀ π pCond hx₀ hπ).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg hcont_g hderiv_g hnn hlim_g
  rw [klDiv_pCond_pMarg_zero p₀ pCond h0 hx₀] at hint
  linarith

/-- **Asymptotic NLL Decomposition via I-MDSE (`T → ∞` Limit Form)**:
assuming `p_{T|0} → π` as `T → ∞` (so `p_T → π` for any initial distribution `p₀`),
`∫₀^T mdse(x₀, t) dt → -log p₀(x₀)` as `T → ∞`. -/
theorem nll_decomposition_iMDSE_infinite {X : Type*} [Fintype X] [DecidableEq X]
    {Q : ℝ → X → X → ℝ} (hQ : IsCTMCGenerator Q) (p₀ π : PMF X) (pCond : X → ℝ → PMF X)
    {x₀ : X} (hx₀ : 0 < (p₀ x₀).toReal)
    (h0 : ∀ x₀', pCond x₀' 0 = PMF.pure x₀')
    (hcont0 : ∀ x₀' x : X, ContinuousWithinAt (fun t ↦ (pCond x₀' t x).toReal) (Set.Ici 0) 0)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X, 0 < (p₀ x₀').toReal → 0 < (pCond x₀' t x).toReal)
    (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ x₀' x : X,
      HasDerivAt (fun τ ↦ (pCond x₀' τ x).toReal)
        (∑ y : X, Q t x y * (pCond x₀' t y).toReal) t)
    (hπ : ∀ x₀' x : X, Tendsto (fun T ↦ (pCond x₀' T x).toReal) atTop (𝓝 (π x).toReal)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, pointwiseMDSE Q p₀ pCond x₀ t)
      atTop (𝓝 (- Real.log (p₀ x₀).toReal)) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have hcont_ici : ∀ x₀' x : X, ContinuousOn (fun t ↦ (pCond x₀' t x).toReal) (Set.Ici 0) := by
    intro x₀' x t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
    · exact hcont0 x₀' x
    · exact (hderiv t htpos x₀' x).continuousAt.continuousWithinAt
  have hfin : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, pointwiseMDSE Q p₀ pCond x₀ t) =
        - Real.log (p₀ x₀).toReal -
          (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal := by
    intro T hT
    have hsub := nll_decomposition_iMDSE_finite hQ p₀ pCond hx₀ hT h0
      (fun x₀' x ↦ (hcont_ici x₀' x).mono Set.Icc_subset_Ici_self)
      (fun t ht ↦ hpos t ht.1) (fun t ht ↦ hderiv t ht.1)
    linarith
  have hlim := tendsto_klDiv_pCond_pMarg_zero_of_tendsto_stationary p₀ π pCond hx₀ hπ
  have hlim_sub : Tendsto (fun T : ℝ ↦ - Real.log (p₀ x₀).toReal -
      (klDiv (pCond x₀ T).toMeasure (pMarg p₀ pCond T).toMeasure).toReal)
      atTop (𝓝 (- Real.log (p₀ x₀).toReal - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at hlim_sub
  refine hlim_sub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (hfin T hT).symm

end IMDSERelationsAndNLL

end Papers.arxiv_2510_24088
