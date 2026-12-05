module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2501_09199.Defs
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Cauchy.HomologyFormula
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.JordanCurve.Interval

/-!
# Contour Integral Lower Estimate and Bernstein Ellipse Optimization

Formalization of the potential-theoretic contour lower estimate for iterated derivatives of
polynomials with real zeros in `[-1, 1]`, together with its specialization to Bernstein level
contours for the arcsine equilibrium measure.

## Main declarations

* `logPotential_realIteratedDerivMeasure`, `logPotential_realIteratedDerivMeasure_zero`
* `tendsto_inv_mul_log_choose`
* `contourSet`, `contourLength`, `normalizedIteratedDeriv_eval_eq_contourIntegral`
* `logPotential_realIteratedDerivMeasure_ge_of_mem_jordanInside`,
  `lowerEstimate_of_interior`, `lowerEstimate_on_deltaSet`, `lowerEstimate_qe_deltaSet`
* `bernsteinCurve`, `jordanStrictlyEncloses_deltaSet_bernstein`,
  `sq_sub_one_mul_one_sub_sq_le_norm_sub_sq_on_bernstein`
* `lowerEstimate_arcsine_on_deltaSet`, `lowerEstimate_arcsine`

## Source correspondence

Formalizes `Lemma \ref{lem_lowerestimate}` (`\eqref{eq:estimate}`) and
`Lemma \ref{lem_lowerestimateArcsin}` (`\eqref{eq:newbound}`) of
`main.tex` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Logarithmic potential of polynomial zero-counting measures -/

private lemma rootSet_normalizedIteratedDeriv_subset_ofReal_deltaSet {Q : ℂ[X]}
    (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet) (k : ℕ) :
    (Q.normalizedIteratedDeriv k).rootSet ℂ ⊆ Complex.ofReal '' deltaSet := by
  have hconv_img : Convex ℝ (Complex.ofReal '' deltaSet) := by
    rw [deltaSet_def]
    change Convex ℝ (Complex.ofRealCLM '' Set.Icc (-1 : ℝ) 1)
    exact (convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
  exact (Polynomial.rootSet_normalizedIteratedDeriv_subset_convexHull Q k).trans
    (convexHull_min hroots hconv_img)

private lemma norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma log_multiset_prod {s : Multiset ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Real.log_mul ha hprod, ih hs']

/-- Logarithmic potential of `realIteratedDerivMeasure Q k` off `[-1, 1]`. -/
theorem logPotential_realIteratedDerivMeasure {Q : ℂ[X]} (hdeg : 0 < Q.natDegree) {k : ℕ}
    (hk : k ≤ Q.natDegree) (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' deltaSet) :
    logPotential (realIteratedDerivMeasure Q k) ζ =
      -(Q.natDegree : ℝ)⁻¹ *
        Real.log (‖(Q.normalizedIteratedDeriv k).eval ζ‖ / ‖Q.leadingCoeff‖) := by
  set P := Q.normalizedIteratedDeriv k
  have hQ : Q ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hP : P ≠ 0 := Polynomial.normalizedIteratedDeriv_ne_zero hQ hk
  have hlead : P.leadingCoeff = Q.leadingCoeff :=
    Polynomial.leadingCoeff_normalizedIteratedDeriv hk
  have heval : P.eval ζ = Q.leadingCoeff * (P.roots.map fun a ↦ ζ - a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [eval_mul, eval_C, hlead, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ ↦ by simp
  have hnorm : ‖P.eval ζ‖ = ‖Q.leadingCoeff‖ * (P.roots.map fun a ↦ ‖ζ - a‖).prod := by
    rw [heval, norm_mul, norm_multiset_prod, Multiset.map_map]
    rfl
  have hlc_pos : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQ)
  have hdiv : ‖P.eval ζ‖ / ‖Q.leadingCoeff‖ = (P.roots.map fun a ↦ ‖ζ - a‖).prod := by
    rw [hnorm, mul_div_cancel_left₀ _ hlc_pos.ne']
  have hP_roots := rootSet_normalizedIteratedDeriv_subset_ofReal_deltaSet hroots k
  have hne : ∀ x ∈ P.roots.map (fun a ↦ ‖ζ - a‖), x ≠ 0 := by
    rintro x hx
    rw [Multiset.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun heq ↦ hζ (heq ▸ hP_roots ((mem_rootSet_of_ne hP).mpr (isRoot_of_mem_roots ha)))
  have hlog : Real.log (‖P.eval ζ‖ / ‖Q.leadingCoeff‖) =
      (P.roots.map fun a ↦ Real.log ‖ζ - a‖).sum := by
    rw [hdiv, log_multiset_prod hne, Multiset.map_map]
    rfl
  have hmap_int : logPotential (realIteratedDerivMeasure Q k) ζ =
      ∫ z : ℂ, -Real.log ‖ζ - z‖ ∂((realIteratedDerivMeasure Q k).map Complex.ofReal) := by
    rw [logPotential_def, integral_map Complex.measurable_ofReal.aemeasurable
      (by fun_prop : Measurable fun z : ℂ ↦ -Real.log ‖ζ - z‖).aestronglyMeasurable]
  rw [hmap_int, realIteratedDerivMeasure_map_ofReal hroots k,
    Polynomial.empiricalIteratedDerivMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    Polynomial.integral_zeroCountingMeasure, hlog]
  have hneg : (P.roots.map fun z ↦ -Real.log ‖ζ - z‖).sum =
      -(P.roots.map fun a ↦ Real.log ‖ζ - a‖).sum := by
    rw [← Multiset.sum_map_neg]
  rw [hneg]
  ring

/-- Logarithmic potential of `realIteratedDerivMeasure Q 0` off `[-1, 1]`. -/
theorem logPotential_realIteratedDerivMeasure_zero {Q : ℂ[X]} (hdeg : 0 < Q.natDegree)
    (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {z : ℂ} (hz : z ∉ Complex.ofReal '' deltaSet) :
    logPotential (realIteratedDerivMeasure Q 0) z =
      -(Q.natDegree : ℝ)⁻¹ * Real.log (‖Q.eval z‖ / ‖Q.leadingCoeff‖) := by
  simpa using logPotential_realIteratedDerivMeasure hdeg (Nat.zero_le _) hroots hz

/-- Logarithmic potential of `realIteratedDerivMeasure Q 0` off `[-1, 1]` when `Q` is monic. -/
theorem logPotential_realIteratedDerivMeasure_zero_of_monic {Q : ℂ[X]} (hdeg : 0 < Q.natDegree)
    (hmon : Q.Monic) (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {z : ℂ} (hz : z ∉ Complex.ofReal '' deltaSet) :
    logPotential (realIteratedDerivMeasure Q 0) z = -(Q.natDegree : ℝ)⁻¹ * Real.log ‖Q.eval z‖ := by
  rw [logPotential_realIteratedDerivMeasure_zero hdeg hroots hz, hmon.leadingCoeff, norm_one,
    div_one]

/-! ### Part 2: Binomial entropy limit via Stirling's formula -/

private lemma le_log_factorial (m : ℕ) :
    (m : ℝ) * Real.log m - m ≤ Real.log (Nat.factorial m : ℝ) := by
  rcases m with _ | m
  · simp
  have h1 : 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have h2 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  linarith [Stirling.le_log_factorial_stirling (Nat.succ_ne_zero m),
    Real.log_nonneg h1, Real.log_nonneg h2]

private lemma log_factorial_le (m : ℕ) :
    Real.log (Nat.factorial m : ℝ) ≤
      (m : ℝ) * Real.log m - m + Real.log (m + 1 : ℝ) / 2 + 1 := by
  rcases m with _ | m
  · simp
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  have hanti : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_pos.2 two_pos).ne',
      Real.log_exp, Real.log_sqrt zero_le_two]
  have hf := Stirling.log_stirlingSeq_formula (m + 1)
  have hlog2m : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log (m + 1 : ℕ) :=
    Real.log_mul two_ne_zero hm_pos.ne'
  have hloge : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log (m + 1 : ℕ) - 1 := by
    rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) + 1 : ℝ) :=
    Real.log_le_log hm_pos (by linarith)
  rw [hf, hlog2m, hloge, h1] at hanti
  push_cast at hanti hlog_le ⊢
  linarith

private lemma mul_log_nat_eq (m n : ℕ) (hn : 0 < n) :
    (m : ℝ) * Real.log m =
      n * (((m : ℝ) / n) * Real.log ((m : ℝ) / n) + ((m : ℝ) / n) * Real.log n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.log_div hm_pos.ne' hn_pos.ne']
  field_simp [hn_pos.ne']
  ring

private lemma inv_mul_log_choose_bounds {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    -cConst ((k : ℝ) / n) - (Real.log (n + 1 : ℝ) + 2) / n ≤
        (n : ℝ)⁻¹ * Real.log (n.choose k : ℝ) ∧
      (n : ℝ)⁻¹ * Real.log (n.choose k : ℝ) ≤
        -cConst ((k : ℝ) / n) + (Real.log (n + 1 : ℝ) / 2 + 1) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hchoose_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.2 (Nat.choose_pos hk)
  have hk_fac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hnk_fac_pos : (0 : ℝ) < Nat.factorial (n - k) :=
    Nat.cast_pos.2 (Nat.factorial_pos (n - k))
  have hprod : ((n.choose k : ℝ) * (Nat.factorial k : ℝ)) * (Nat.factorial (n - k) : ℝ) =
      (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hlog_choose : Real.log (n.choose k : ℝ) =
      Real.log (Nat.factorial n : ℝ) - Real.log (Nat.factorial k : ℝ) -
        Real.log (Nat.factorial (n - k) : ℝ) := by
    have h := congrArg Real.log hprod
    rw [Real.log_mul (mul_pos hchoose_pos hk_fac_pos).ne' hnk_fac_pos.ne',
      Real.log_mul hchoose_pos.ne' hk_fac_pos.ne'] at h
    linarith
  have hq : ((n - k : ℕ) : ℝ) / n = 1 - (k : ℝ) / n := by
    rw [Nat.cast_sub hk]; field_simp [hn_pos.ne']
  have hmain :
      (k : ℝ) * Real.log k - k + ((n - k : ℕ) : ℝ) * Real.log (n - k : ℕ) - (n - k : ℕ) =
        (n : ℝ) * (cConst ((k : ℝ) / n) + Real.log n - 1) := by
    rw [mul_log_nat_eq k n hn, mul_log_nat_eq (n - k) n hn, hq, cConst_def, Nat.cast_sub hk]
    ring
  have hmain_n : (n : ℝ) * Real.log n - n = (n : ℝ) * (Real.log n - 1) := by ring
  have hk_log : Real.log ((k : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hnk_log : Real.log (((n - k : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1)
  have hlo_num : -(n : ℝ) * cConst ((k : ℝ) / n) - (Real.log (n + 1 : ℝ) + 2) ≤
      Real.log (n.choose k : ℝ) := by
    linarith [hlog_choose, le_log_factorial n, log_factorial_le k, log_factorial_le (n - k),
      hmain, hmain_n, hk_log, hnk_log]
  have hhi_num : Real.log (n.choose k : ℝ) ≤
      -(n : ℝ) * cConst ((k : ℝ) / n) + (Real.log (n + 1 : ℝ) / 2 + 1) := by
    linarith [hlog_choose, log_factorial_le n, le_log_factorial k, le_log_factorial (n - k),
      hmain, hmain_n]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo_num (inv_nonneg.mpr hn_pos.le)
    rwa [show (n : ℝ)⁻¹ * (-(n : ℝ) * cConst ((k : ℝ) / n) - (Real.log (n + 1 : ℝ) + 2)) =
        -cConst ((k : ℝ) / n) - (Real.log (n + 1 : ℝ) + 2) / n by
      field_simp [hn_pos.ne']] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hhi_num (inv_nonneg.mpr hn_pos.le)
    rwa [show (n : ℝ)⁻¹ * (-(n : ℝ) * cConst ((k : ℝ) / n) + (Real.log (n + 1 : ℝ) / 2 + 1)) =
        -cConst ((k : ℝ) / n) + (Real.log (n + 1 : ℝ) / 2 + 1) / n by
      field_simp [hn_pos.ne']] at hmul

/-- **Binomial entropy limit via Stirling's formula**: if `k n / n → t`, then
`n⁻¹ * log (n.choose (k n)) → -cConst t`. -/
theorem tendsto_inv_mul_log_choose {k : ℕ → ℕ} {t : ℝ}
    (hk_le : ∀ᶠ n in atTop, k n ≤ n)
    (hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n.choose (k n) : ℝ)) atTop (𝓝 (-cConst t)) := by
  have hc_cont : Continuous cConst := by
    have hc : cConst = fun x ↦ x * Real.log x + (1 - x) * Real.log (1 - x) := funext cConst_def
    rw [hc]
    exact Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hc_tend : Tendsto (fun n : ℕ ↦ -cConst ((k n : ℝ) / n)) atTop (𝓝 (-cConst t)) :=
    (hc_cont.neg.continuousAt.tendsto).comp hk_lim
  have hinv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / n) =ᶠ[atTop] fun n : ℕ ↦ 1 + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_tend
    exact hsum.congr' heq.symm
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have heq :
        (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n)) =
          fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n := by
      ext n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    simpa [heq] using hlog_div.mul hratio
  have herr1 : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) + 2) / n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv_tend
    simpa [add_div] using hlog_n.add h2
  have herr2 : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / 2 + 1) / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := by
      simpa [one_div] using hinv_tend
    have hhalf : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) / n) / 2) atTop (𝓝 0) := by
      simpa using hlog_n.div_const 2
    simpa [add_div, div_div, mul_comm] using hhalf.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hc_tend.sub herr1) (by simpa using hc_tend.add herr2) ?_ ?_
  · filter_upwards [hk_le, eventually_ge_atTop 1] with n hk hn
    exact (inv_mul_log_choose_bounds hn hk).1
  · filter_upwards [hk_le, eventually_ge_atTop 1] with n hk hn
    exact (inv_mul_log_choose_bounds hn hk).2

/-! ### Part 3: Contour integral representation and general lower estimate -/

/-- Image `γ '' [a, b]` of a contour parametrization. -/
def contourSet (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ := γ '' Set.Icc a b

/-- Definitional unfolding of `contourSet`. -/
theorem contourSet_def (γ : ℝ → ℂ) (a b : ℝ) : contourSet γ a b = γ '' Set.Icc a b := by rfl

/-- Membership characterization for `contourSet`. -/
@[simp]
theorem mem_contourSet_iff {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} :
    z ∈ contourSet γ a b ↔ ∃ t ∈ Set.Icc a b, γ t = z := by rfl

/-- Euclidean arclength integral `∫ s in a..b, ‖deriv γ s‖` of a contour. -/
noncomputable def contourLength (γ : ℝ → ℂ) (a b : ℝ) : ℝ := ∫ s in a..b, ‖deriv γ s‖

/-- Definitional unfolding of `contourLength`. -/
theorem contourLength_def (γ : ℝ → ℂ) (a b : ℝ) :
    contourLength γ a b = ∫ s in a..b, ‖deriv γ s‖ := by rfl

/-- A closed piecewise-`C¹` curve injective on `[a, b)` traces a planar Jordan curve. -/
theorem isJordanCurve_contourSet {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b)) :
    IsJordanCurve (contourSet γ a b) := by
  rw [contourSet_def]
  exact TauCeti.isJordanCurve_image_Icc hab (by simpa [Set.uIcc_of_le hab.le] using hγ.continuousOn)
    hclosed hinj

/-- Compactness of `contourSet γ a b` for a piecewise-`C¹` Jordan contour. -/
theorem isCompact_contourSet {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b)) :
    IsCompact (contourSet γ a b) :=
  (isJordanCurve_contourSet hab hγ hclosed hinj).isCompact

/-- Nonemptiness of `contourSet γ a b` whenever `a ≤ b`. -/
theorem nonempty_contourSet {a b : ℝ} (hab : a ≤ b) (γ : ℝ → ℂ) :
    (contourSet γ a b).Nonempty := by
  rw [contourSet_def]
  exact ⟨γ a, a, ⟨le_rfl, hab⟩, rfl⟩

private lemma integral_deriv_eq_sub_of_isPiecewiseC1On {γ : ℝ → ℂ} {a b c d : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (hsub : Set.Icc c d ⊆ Set.uIcc a b) (hcd : c ≤ d) :
    ∫ t in c..d, deriv γ t = γ d - γ c := by
  obtain ⟨p, -, hC1⟩ := hγ.exists_breakpoints
  refine Icc_induction_of_disjoint_Ioo (p := p)
    (Q := fun u v ↦ ∫ t in u..v, deriv γ t = γ v - γ u) (fun u v huv huv_sub hdisj ↦ ?_)
    (fun u m v hum hmv huv_sub h1 h2 ↦ ?_) hcd hsub
  · rcases huv.eq_or_lt with rfl | hlt
    · simp
    have hγ_sub := hγ.mono (by rw [Set.uIcc_of_le huv]; exact huv_sub)
    have hdiff : ∀ t ∈ Set.uIoo u v, DifferentiableAt ℝ γ t := fun t ht ↦ by
      rw [Set.uIoo_of_le hlt.le] at ht
      exact ((hC1 u v huv_sub hdisj).differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_deriv_eq_sub_uIoo hγ_sub.continuousOn hdiff
      hγ_sub.intervalIntegrable_deriv
  · have h1int : IntervalIntegrable (deriv γ) volume u m :=
      (hγ.mono (Set.uIcc_subset_uIcc (huv_sub ⟨le_rfl, hum.trans hmv⟩)
        (huv_sub ⟨hum, hmv⟩))).intervalIntegrable_deriv
    have h2int : IntervalIntegrable (deriv γ) volume m v :=
      (hγ.mono (Set.uIcc_subset_uIcc (huv_sub ⟨hum, hmv⟩)
        (huv_sub ⟨hum.trans hmv, le_rfl⟩))).intervalIntegrable_deriv
    rw [← intervalIntegral.integral_add_adjacent_intervals h1int h2int, h1, h2]
    ring

/-- Strict positivity of `contourLength` for an injective piecewise-`C¹` curve on `[a, b)`. -/
theorem contourLength_pos {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hinj : Set.InjOn γ (Set.Ico a b)) :
    0 < contourLength γ a b := by
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hne : γ m ≠ γ a := fun heq ↦
    ham.ne (hinj ⟨le_rfl, hab⟩ ⟨ham.le, hmb⟩ heq.symm)
  have hpos_norm : 0 < ‖γ m - γ a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hint_ftc : ∫ t in a..m, deriv γ t = γ m - γ a :=
    integral_deriv_eq_sub_of_isPiecewiseC1On hγ
      (by rw [Set.uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right hmb.le) ham.le
  have hle_m : ‖γ m - γ a‖ ≤ ∫ t in a..m, ‖deriv γ t‖ := by
    rw [← hint_ftc]
    exact intervalIntegral.norm_integral_le_integral_norm ham.le
  have hint_full : IntervalIntegrable (fun t ↦ ‖deriv γ t‖) volume a b :=
    hγ.intervalIntegrable_deriv.norm
  have hle_b : ∫ t in a..m, ‖deriv γ t‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
    have h1 := hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le ham.le hmb.le))
    have h2 := hint_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ham.le hmb.le)
      Set.right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnonneg : 0 ≤ ∫ t in m..b, ‖deriv γ t‖ :=
      intervalIntegral.integral_nonneg hmb.le fun _ _ ↦ norm_nonneg _
    linarith
  rw [contourLength_def]
  linarith

/-- On `jordanInside (contourSet γ a b)`, the winding number has unit modulus. -/
theorem norm_windingNumber_eq_one_of_mem_jordanInside {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ}
    (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    {ζ : ℂ} (hζ : ζ ∈ jordanInside (contourSet γ a b)) :
    ‖TauCeti.Contour.windingNumber γ a b ζ‖ = 1 := by
  have hζ' : ζ ∈ filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b) := by
    simpa [Set.uIcc_of_le hab.le, jordanInside_def, contourSet_def] using hζ
  rw [hγ.absolutelyContinuousOnInterval.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
    hab hclosed hinj hζ', Complex.norm_intCast, ← Int.cast_abs,
    hγ.absolutelyContinuousOnInterval.abs_jordanSign_eq_one hab hclosed hinj, Int.cast_one]

/-- Cauchy integral representation for `Q.normalizedIteratedDeriv k` inside a piecewise-`C¹`
Jordan contour. -/
theorem normalizedIteratedDeriv_eval_eq_contourIntegral {Q : ℂ[X]} {k : ℕ} (hk : k ≤ Q.natDegree)
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ a b) (hclosed : γ a = γ b)
    (hinj : Set.InjOn γ (Set.Ico a b)) {ζ : ℂ} (hζ : ζ ∈ jordanInside (contourSet γ a b)) :
    (Q.normalizedIteratedDeriv k).eval ζ =
      ((Q.natDegree.choose k : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber γ a b ζ))⁻¹ *
        ∫ s in a..b, deriv γ s * (Q.eval (γ s) / (γ s - ζ) ^ (k + 1)) := by
  have hoff : ∀ s ∈ Set.uIcc a b, γ s ≠ ζ := fun s hs heq ↦ by
    rw [Set.uIcc_of_le hab.le] at hs
    exact (mem_jordanInside_iff.mp hζ).2 ((mem_contourSet_iff).mpr ⟨s, hs, heq⟩)
  have hcif := TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous
    (f := fun w ↦ Q.eval w) (U := Set.univ) isOpen_univ Q.differentiable.differentiableOn
    hγ (fun _ _ ↦ trivial) hclosed
    (TauCeti.Contour.isNullHomologous_iff.mpr fun _ hw ↦ False.elim (hw trivial)) hoff k
  simp only [smul_eq_mul] at hcif
  have hcomb : ((Q.natDegree - k).factorial : ℂ) / (Q.natDegree.factorial : ℂ) *
      ((Q.natDegree.choose k : ℂ) * (k.factorial : ℂ)) = 1 := by
    have hnat : ((Q.natDegree.choose k : ℂ) * (k.factorial : ℂ)) *
        ((Q.natDegree - k).factorial : ℂ) = (Q.natDegree.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have hfac_ne : (Q.natDegree.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((Q.natDegree - k).factorial : ℂ) / (Q.natDegree.factorial : ℂ) *
          ((Q.natDegree.choose k : ℂ) * (k.factorial : ℂ))
        = (((Q.natDegree.choose k : ℂ) * (k.factorial : ℂ)) *
            ((Q.natDegree - k).factorial : ℂ)) / (Q.natDegree.factorial : ℂ) := by ring
      _ = 1 := by rw [hnat, div_self hfac_ne]
  have hcomb' : ((Q.natDegree - k).factorial : ℂ) / (Q.natDegree.factorial : ℂ) =
      ((Q.natDegree.choose k : ℂ) * (k.factorial : ℂ))⁻¹ :=
    eq_inv_of_mul_eq_one_left hcomb
  rw [Polynomial.eval_normalizedIteratedDeriv, hcomb']
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hw1 := norm_windingNumber_eq_one_of_mem_jordanInside hab hγ hclosed hinj hζ
  have hw : TauCeti.Contour.windingNumber γ a b ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw1; norm_num at hw1
  rw [hcif]
  have hkne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hchne : (Q.natDegree.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  field_simp [h2pi, hw, hkne, hchne]

private lemma csInf_eq_of_isMinOn {S : Set ℂ} {f : ℂ → ℝ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ S) (hmin : IsMinOn f S z₀) :
    sInf (f '' S) = f z₀ :=
  le_antisymm (csInf_le ⟨f z₀, by rintro _ ⟨z, hz, rfl⟩; exact hmin hz⟩ ⟨z₀, hz₀, rfl⟩)
    (le_csInf ⟨f z₀, z₀, hz₀, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmin hz))

private lemma continuousOn_logPotential_add_mul_log {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) {S : Set ℂ} (hdisj : Disjoint S (Complex.ofReal '' deltaSet))
    (c : ℝ) {w : ℂ} (hw : w ∉ S) :
    ContinuousOn (fun z : ℂ ↦ logPotential μ z + c * Real.log ‖z - w‖) S := by
  have hμ' : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
  have hdisj' : S ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
    rw [← deltaSet_def]; exact hdisj.subset_compl_right
  have hlog : ContinuousOn (fun z : ℂ ↦ Real.log ‖z - w‖) S := fun z hz ↦
    (((continuousAt_id.sub continuousAt_const).norm).log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq : z = w ↦ hw (heq ▸ hz)))).continuousWithinAt
  exact ((continuousOn_logPotential_compl_Icc hμ').mono hdisj').add (continuousOn_const.mul hlog)

private lemma tendsto_sInf_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {S : Set ℂ} (hS : IsCompact S) (hSne : S.Nonempty)
    {f : ι → ℂ → ℝ} {g : ℂ → ℝ} (htend : TendstoUniformlyOn f g l S)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) S) (hg : ContinuousOn g S) :
    Tendsto (fun i ↦ sInf (f i '' S)) l (𝓝 (sInf (g '' S))) := by
  rw [Metric.tendstoUniformlyOn_iff] at htend
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z₀, _, hg_min⟩ := hS.exists_isMinOn hSne hg
  have hg_bdd : BddBelow (g '' S) := ⟨g z₀, by rintro _ ⟨z, hz, rfl⟩; exact hg_min hz⟩
  filter_upwards [htend (ε / 2) (half_pos hε), hf] with i hi hfi
  obtain ⟨w₀, _, hfi_min⟩ := hS.exists_isMinOn hSne hfi
  have hfi_bdd : BddBelow (f i '' S) := ⟨f i w₀, by rintro _ ⟨z, hz, rfl⟩; exact hfi_min hz⟩
  have hsInf_lo : sInf (g '' S) - ε / 2 ≤ sInf (f i '' S) := by
    refine le_csInf (hSne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hdist : |g z - f i z| < ε / 2 := by simpa [Real.dist_eq] using hi z hz
    linarith [csInf_le hg_bdd ⟨z, hz, rfl⟩, (abs_lt.mp hdist).2]
  have hsInf_hi : sInf (f i '' S) ≤ sInf (g '' S) + ε / 2 := by
    have hle : sInf (f i '' S) - ε / 2 ≤ sInf (g '' S) := by
      refine le_csInf (hSne.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hdist : |g z - f i z| < ε / 2 := by simpa [Real.dist_eq] using hi z hz
      linarith [csInf_le hfi_bdd ⟨z, hz, rfl⟩, (abs_lt.mp hdist).1]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Finite-degree interior lower estimate on `logPotential (realIteratedDerivMeasure Q k) ζ` from
Cauchy's integral formula along any piecewise-`C¹` Jordan contour strictly enclosing `[-1, 1]`. -/
theorem logPotential_realIteratedDerivMeasure_ge_of_mem_jordanInside
    {Q : ℂ[X]} (hdeg : 0 < Q.natDegree) {k : ℕ} (hk : k ≤ Q.natDegree)
    (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    (hencl : JordanStrictlyEncloses (Complex.ofReal '' deltaSet) (contourSet γ a b))
    {ζ : ℂ} (hζ : ζ ∈ jordanInside (contourSet γ a b) \ Complex.ofReal '' deltaSet) :
    (Q.natDegree : ℝ)⁻¹ * Real.log (Q.natDegree.choose k : ℝ) +
      (Q.natDegree : ℝ)⁻¹ * Real.log (2 * Real.pi) -
      (Q.natDegree : ℝ)⁻¹ * Real.log (contourLength γ a b) +
      sInf ((fun z : ℂ ↦ logPotential (realIteratedDerivMeasure Q 0) z +
        (((k + 1 : ℕ) : ℝ) / Q.natDegree) * Real.log ‖z - ζ‖) '' contourSet γ a b) ≤
      logPotential (realIteratedDerivMeasure Q k) ζ := by
  have hQ : Q ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hdisj : Disjoint (contourSet γ a b) (Complex.ofReal '' deltaSet) :=
    (jordanStrictlyEncloses_iff_jordanEncloses_and_disjoint.mp hencl).2.symm
  have hζ_notC : ζ ∉ contourSet γ a b := (mem_jordanInside_iff.mp hζ.1).2
  have hf_cont := continuousOn_logPotential_add_mul_log
    (realIteratedDerivMeasure_compl_deltaSet_eq_zero hroots 0) hdisj
    (((k + 1 : ℕ) : ℝ) / Q.natDegree) hζ_notC
  let f : ℂ → ℝ := fun z ↦ logPotential (realIteratedDerivMeasure Q 0) z +
    (((k + 1 : ℕ) : ℝ) / Q.natDegree) * Real.log ‖z - ζ‖
  obtain ⟨z₀, hz₀, hz₀_min⟩ :=
    (isCompact_contourSet hab hγ hclosed hinj).exists_isMinOn (nonempty_contourSet hab.le γ) hf_cont
  have hsInf_eq : sInf (f '' contourSet γ a b) = f z₀ := csInf_eq_of_isMinOn hz₀ hz₀_min
  let c : ℝ := ‖Q.leadingCoeff‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hQ)
  let M : ℝ := c * Real.exp (-(Q.natDegree : ℝ) * f z₀)
  have hM_bound : ∀ z ∈ contourSet γ a b, ‖Q.eval z / (z - ζ) ^ (k + 1)‖ ≤ M := by
    intro z hz
    have hz_not : z ∉ Complex.ofReal '' deltaSet := Disjoint.notMem_of_mem_left hdisj hz
    have hzn : z - ζ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hζ_notC (heq ▸ hz)
    have hz_norm_pos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr hzn
    by_cases hQz : Q.eval z = 0
    · simp only [hQz, zero_div, norm_zero]; exact (mul_pos hc_pos (Real.exp_pos _)).le
    · have hQz_pos : 0 < ‖Q.eval z‖ := norm_pos_iff.mpr hQz
      have hpot0' : Real.log (‖Q.eval z‖ / c) =
          -(Q.natDegree : ℝ) * logPotential (realIteratedDerivMeasure Q 0) z := by
        have hn0 : (Q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
        rw [logPotential_realIteratedDerivMeasure_zero hdeg hroots hz_not]
        change Real.log (‖Q.eval z‖ / c) =
          -(Q.natDegree : ℝ) * (-(Q.natDegree : ℝ)⁻¹ * Real.log (‖Q.eval z‖ / c))
        field_simp [hn0]
      have hlog_eq :
          Real.log (‖Q.eval z‖ / (c * ‖z - ζ‖ ^ (k + 1))) = -(Q.natDegree : ℝ) * f z := by
        rw [Real.log_div hQz_pos.ne' (mul_pos hc_pos (pow_pos hz_norm_pos _)).ne',
          Real.log_mul hc_pos.ne' (pow_pos hz_norm_pos _).ne', Real.log_pow,
          show Real.log ‖Q.eval z‖ - (Real.log c + (k + 1 : ℕ) * Real.log ‖z - ζ‖) =
            (Real.log ‖Q.eval z‖ - Real.log c) - (k + 1 : ℕ) * Real.log ‖z - ζ‖ by ring,
          ← Real.log_div hQz_pos.ne' hc_pos.ne', hpot0']
        dsimp only [f]
        have hn0 : (Q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
        field_simp [hn0]
        ring
      have hdiv_le :
          ‖Q.eval z‖ / (c * ‖z - ζ‖ ^ (k + 1)) ≤ Real.exp (-(Q.natDegree : ℝ) * f z₀) := by
        rw [← Real.exp_log (div_pos hQz_pos (mul_pos hc_pos (pow_pos hz_norm_pos _))), hlog_eq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hz₀_min hz)
          (neg_nonpos.mpr (Nat.cast_nonneg _)))
      rw [norm_div, norm_pow]
      calc ‖Q.eval z‖ / ‖z - ζ‖ ^ (k + 1) =
            c * (‖Q.eval z‖ / (c * ‖z - ζ‖ ^ (k + 1))) := by field_simp [hc_pos.ne']
        _ ≤ M := mul_le_mul_of_nonneg_left hdiv_le hc_pos.le
  have hcif := normalizedIteratedDeriv_eval_eq_contourIntegral hk hab hγ hclosed hinj hζ.1
  have hint_norm : ‖∫ s in a..b, deriv γ s * (Q.eval (γ s) / (γ s - ζ) ^ (k + 1))‖ ≤
      contourLength γ a b * M := by
    have hcont_g : ContinuousOn (fun z : ℂ ↦ Q.eval z / (z - ζ) ^ (k + 1)) (contourSet γ a b) :=
      Q.differentiable.continuous.continuousOn.div
        ((continuous_id.sub continuous_const).pow _).continuousOn
        fun z hz heq ↦ hζ_notC ((sub_eq_zero.mp (eq_zero_of_pow_eq_zero heq)) ▸ hz)
    have hint_lhs := (TauCeti.IsPiecewiseC1On.intervalIntegrable_deriv_smul_comp hγ
      (by simpa [Set.uIcc_of_le hab.le, contourSet_def] using hcont_g)).norm
    simp only [smul_eq_mul] at hint_lhs
    calc ‖∫ s in a..b, deriv γ s * (Q.eval (γ s) / (γ s - ζ) ^ (k + 1))‖
        ≤ ∫ s in a..b, ‖deriv γ s * (Q.eval (γ s) / (γ s - ζ) ^ (k + 1))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab.le
      _ ≤ ∫ s in a..b, ‖deriv γ s‖ * M :=
          intervalIntegral.integral_mono_on hab.le hint_lhs
            (hγ.intervalIntegrable_deriv.norm.mul_const M) fun s hs ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hM_bound (γ s) ⟨s, hs, rfl⟩) (norm_nonneg _)
      _ = contourLength γ a b * M := by rw [intervalIntegral.integral_mul_const, contourLength_def]
  have hw1 := norm_windingNumber_eq_one_of_mem_jordanInside hab hγ hclosed hinj hζ.1
  have hfac_norm : ‖((Q.natDegree.choose k : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.windingNumber γ a b ζ))⁻¹‖ =
      ((Q.natDegree.choose k : ℝ) * (2 * Real.pi))⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, hw1, mul_one]
  have heval_le : ‖(Q.normalizedIteratedDeriv k).eval ζ‖ / c ≤
      ((Q.natDegree.choose k : ℝ) * (2 * Real.pi))⁻¹ * contourLength γ a b *
        Real.exp (-(Q.natDegree : ℝ) * f z₀) := by
    have hnorm_cif : ‖(Q.normalizedIteratedDeriv k).eval ζ‖ ≤
        ((Q.natDegree.choose k : ℝ) * (2 * Real.pi))⁻¹ * (contourLength γ a b * M) := by
      rw [hcif, norm_mul, hfac_norm]
      exact mul_le_mul_of_nonneg_left hint_norm (by positivity)
    calc ‖(Q.normalizedIteratedDeriv k).eval ζ‖ / c
        ≤ (((Q.natDegree.choose k : ℝ) * (2 * Real.pi))⁻¹ * (contourLength γ a b * M)) / c :=
          div_le_div_of_nonneg_right hnorm_cif hc_pos.le
      _ = ((Q.natDegree.choose k : ℝ) * (2 * Real.pi))⁻¹ * contourLength γ a b *
            Real.exp (-(Q.natDegree : ℝ) * f z₀) := by
          dsimp only [M]; field_simp [hc_pos.ne']
  have heval_ne : (Q.normalizedIteratedDeriv k).eval ζ ≠ 0 := fun heq ↦
    hζ.2 (rootSet_normalizedIteratedDeriv_subset_ofReal_deltaSet hroots k
      ((mem_rootSet_of_ne (Polynomial.normalizedIteratedDeriv_ne_zero hQ hk)).mpr heq))
  have heval_pos : 0 < ‖(Q.normalizedIteratedDeriv k).eval ζ‖ / c :=
    div_pos (norm_pos_iff.mpr heval_ne) hc_pos
  have hL_pos : 0 < contourLength γ a b := contourLength_pos hab hγ hinj
  have hch_pos : (0 : ℝ) < Q.natDegree.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hlog_le := Real.log_le_log heval_pos heval_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (inv_pos.mpr (mul_pos hch_pos (by positivity))).ne' hL_pos.ne',
    Real.log_inv, Real.log_mul hch_pos.ne' (by positivity), Real.log_exp] at hlog_le
  rw [hsInf_eq, logPotential_realIteratedDerivMeasure hdeg hk hroots hζ.2]
  have hmul := mul_le_mul_of_nonpos_left hlog_le
    (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg Q.natDegree)))
  have hn0 : (Q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  refine le_trans (le_of_eq ?_) hmul
  field_simp [hn0]
  ring

private lemma finiteMeasure_compl_deltaSet_eq_zero_of_tendsto
    {μs : ℕ → Measure ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    [∀ n, IsFiniteMeasure (μs n)]
    (hμs : ∀ᶠ n in atTop, μs n deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun n ↦ ⟨μs n, inferInstance⟩) atTop
      (𝓝 ⟨μ, inferInstance⟩)) :
    μ deltaSetᶜ = 0 := by
  let f : ℝ → ℝ := fun x ↦ min 1 (max 0 (|x| - 1))
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, by fun_prop⟩ 1 fun x y ↦ by
    have hx0 : 0 ≤ f x := le_min zero_le_one (le_max_left _ _)
    have hx1 : f x ≤ 1 := min_le_left _ _
    have hy0 : 0 ≤ f y := le_min zero_le_one (le_max_left _ _)
    have hy1 : f y ≤ 1 := min_le_left _ _
    change |f x - f y| ≤ 1
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hint_ev : ∀ᶠ n in atTop, ∫ x, φ x ∂(μs n) = 0 := by
    filter_upwards [hμs] with n hn
    refine integral_eq_zero_of_ae ?_
    filter_upwards [mem_ae_iff.mpr hn] with x hx
    have habs : |x| - 1 ≤ 0 := by linarith [abs_le.mpr ((mem_deltaSet_iff x).mp hx)]
    simp [φ, f, max_eq_left habs]
  have hint_lim : ∫ x, φ x ∂μ = 0 := tendsto_nhds_unique
    ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp htend) φ)
    (tendsto_const_nhds.congr' (hint_ev.mono fun _ h ↦ h.symm))
  have hae0 : (φ : ℝ → ℝ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ le_min zero_le_one (le_max_left _ _))
      (φ.integrable μ)).mp hint_lim
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0)
  rw [Set.mem_compl_iff, mem_deltaSet_iff, not_and_or, not_le, not_le] at hx
  have h1 : 1 < |x| := by
    rcases hx with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
    · exact lt_of_lt_of_le h (le_abs_self x)
  exact (lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr h1))).ne'

private lemma tendstoUniformlyOn_logPotential_zero {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {μ₀ : Measure ℝ} (hμ₀ : IsMassSupported 1 μ₀ deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨μ₀, hμ₀.isFiniteMeasure⟩))
    {K : Set ℂ} (hK : IsCompact K) (hdisj : Disjoint K (Complex.ofReal '' deltaSet)) :
    TendstoUniformlyOn (fun n z ↦ logPotential (realIteratedDerivMeasure (Q n) 0) z)
      (logPotential μ₀) atTop K := by
  have hμ₀_m := (isMassSupported_iff _ _ _).mp hμ₀
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by rw [hμ₀_m.2.2.1]; simp⟩
  let μ₀Prob : ProbabilityMeasure ℝ := ⟨μ₀, hμ₀_prob⟩
  let σProb : ℕ → ProbabilityMeasure ℝ := fun n ↦
    if hn : 0 < (Q n).natDegree then
      ⟨realIteratedDerivMeasure (Q n) 0, ⟨by
        have hr := realIteratedDerivMeasure_univ hn (Nat.zero_le _)
        rw [Nat.sub_zero, div_self (Nat.cast_ne_zero.mpr hn.ne'), measureReal_def] at hr
        rw [← ENNReal.ofReal_toReal (measure_ne_top (realIteratedDerivMeasure (Q n) 0) Set.univ),
          hr, ENNReal.ofReal_one]⟩⟩
    else ⟨Measure.dirac 0, inferInstance⟩
  have hev_eq : ∀ᶠ n in atTop, (σProb n : Measure ℝ) = realIteratedDerivMeasure (Q n) 0 := by
    filter_upwards [hdeg, eventually_ge_atTop 1] with n hdn hn
    have hpos : 0 < (Q n).natDegree := by omega
    simp [σProb, hpos]
  have htend_prob : Tendsto σProb atTop (𝓝 μ₀Prob) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hφ := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hσ₀) φ
    simp only [FiniteMeasure.toMeasure_mk] at hφ
    exact hφ.congr' (hev_eq.mono fun n hn ↦ by dsimp; rw [hn])
  have hsupp_s : ∀ᶠ n in atTop, (σProb n : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    filter_upwards [hev_eq] with n hn
    rw [hn, ← deltaSet_def]
    exact realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots n) 0
  have hsupp_0 : (μ₀Prob : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [← deltaSet_def]; exact hμ₀_m.2.2.2
  have hdisj' : Disjoint K (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := by rwa [← deltaSet_def]
  refine (MeasureTheory.tendstoUniformlyOn_logPotential htend_prob hsupp_s hsupp_0 hK hdisj').congr
    ?_
  filter_upwards [hev_eq] with n hn z _
  rw [hn]

private lemma tendsto_logPotential_of_tendsto_finiteMeasure
    {νs : ℕ → Measure ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] [∀ n, IsFiniteMeasure (νs n)]
    (hνs_supp : ∀ n, νs n deltaSetᶜ = 0) (hν_supp : ν deltaSetᶜ = 0)
    (hν : Tendsto (β := FiniteMeasure ℝ) (fun n ↦ ⟨νs n, inferInstance⟩) atTop
      (𝓝 ⟨ν, inferInstance⟩))
    {ζ : ℂ} (hζ : ζ ∉ Complex.ofReal '' deltaSet) :
    Tendsto (fun n ↦ logPotential (νs n) ζ) atTop (𝓝 (logPotential ν ζ)) := by
  have h0_mem : (0 : ℂ) ∈ Complex.ofReal '' deltaSet :=
    ⟨0, (mem_deltaSet_iff 0).mpr ⟨by norm_num, by norm_num⟩, rfl⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_deltaSet.image Complex.continuous_ofReal).exists_isMinOn
    (f := fun z : ℂ ↦ ‖z - ζ‖) ⟨0, h0_mem⟩ (continuous_id.sub continuous_const).norm.continuousOn
  have hδ_pos : 0 < ‖x₀ - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hζ (heq ▸ hx₀))
  let f : ℝ → ℝ := fun x ↦
    -Real.log ‖ζ - ((Set.projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) : ℂ)‖
  have hf_cont : Continuous f := by
    refine Continuous.neg (Continuous.log ?_ ?_)
    · exact (continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_projIcc))).norm
    · intro x
      have hx : ((Set.projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) : ℂ) ∈ Complex.ofReal '' deltaSet :=
        ⟨_, (mem_deltaSet_iff _).mpr (Set.projIcc (-1 : ℝ) 1 (by norm_num) x).2, rfl⟩
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ hζ (heq ▸ hx))
  let B : ℝ := max |Real.log ‖x₀ - ζ‖| |Real.log (‖ζ‖ + 1)|
  have hf_bd : ∀ x : ℝ, |f x| ≤ B := fun x ↦ by
    set u : ℝ := (Set.projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ)
    have hu : u ∈ Set.Icc (-1 : ℝ) 1 := (Set.projIcc (-1 : ℝ) 1 (by norm_num) x).2
    have hlo : ‖x₀ - ζ‖ ≤ ‖ζ - (u : ℂ)‖ := by
      rw [norm_sub_rev ζ (u : ℂ)]
      exact hmin ⟨u, (mem_deltaSet_iff u).mpr hu, rfl⟩
    have hhi : ‖ζ - (u : ℂ)‖ ≤ ‖ζ‖ + 1 := by
      have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hu
      linarith [norm_sub_le ζ (u : ℂ)]
    change |-Real.log ‖ζ - (u : ℂ)‖| ≤ B
    rw [abs_neg, abs_le]
    exact ⟨by linarith [Real.log_le_log hδ_pos hlo, neg_abs_le (Real.log ‖x₀ - ζ‖),
        le_max_left |Real.log ‖x₀ - ζ‖| |Real.log (‖ζ‖ + 1)|],
      by linarith [Real.log_le_log (hδ_pos.trans_le hlo) hhi,
        le_abs_self (Real.log (‖ζ‖ + 1)),
        le_max_right |Real.log ‖x₀ - ζ‖| |Real.log (‖ζ‖ + 1)|]⟩
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ (2 * B) fun x y ↦ by
    rw [Real.dist_eq]; change |f x - f y| ≤ 2 * B
    linarith [abs_sub (f x) (f y), hf_bd x, hf_bd y]
  have hint_eq (η : Measure ℝ) (hη : η deltaSetᶜ = 0) : ∫ x, φ x ∂η = logPotential η ζ := by
    rw [logPotential_def]
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.mpr hη] with x hx
    change -Real.log ‖ζ - ((Set.projIcc (-1 : ℝ) 1 (by norm_num) x : ℝ) : ℂ)‖ = _
    rw [Set.projIcc_of_mem (by norm_num) ((mem_deltaSet_iff x).mp hx)]
  have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν) φ
  simp only [FiniteMeasure.toMeasure_mk] at ht
  rw [hint_eq ν hν_supp] at ht
  exact ht.congr' (Eventually.of_forall fun n ↦ hint_eq (νs n) (hνs_supp n))

/-- **Interior contour lower estimate**: for any `ζ` inside the Jordan contour `γ` and off
`[-1, 1]`, `logPotential ν ζ ≥ -cConst t + min_{z ∈ Γ} (logPotential μ₀ z + t * log ‖z - ζ‖)`. -/
theorem lowerEstimate_of_interior {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {μ₀ : Measure ℝ} (hμ₀ : IsMassSupported 1 μ₀ deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨μ₀, hμ₀.isFiniteMeasure⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t))
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q (s n)) (k (s n)), inferInstance⟩)
      atTop (𝓝 ⟨ν, inferInstance⟩))
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    (hencl : JordanStrictlyEncloses (Complex.ofReal '' deltaSet) (contourSet γ a b))
    {ζ : ℂ} (hζ : ζ ∈ jordanInside (contourSet γ a b) \ Complex.ofReal '' deltaSet) :
    -cConst t +
        sInf ((fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - ζ‖) '' contourSet γ a b) ≤
      logPotential ν ζ := by
  have hK : IsCompact (contourSet γ a b) := isCompact_contourSet hab hγ hclosed hinj
  have hKne : (contourSet γ a b).Nonempty := nonempty_contourSet hab.le γ
  have hdisj : Disjoint (contourSet γ a b) (Complex.ofReal '' deltaSet) :=
    (jordanStrictlyEncloses_iff_jordanEncloses_and_disjoint.mp hencl).2.symm
  have hζ_notC : ζ ∉ contourSet γ a b := (mem_jordanInside_iff.mp hζ.1).2
  have hk_le : ∀ᶠ n in atTop, k n ≤ n := by
    filter_upwards [hk.eventually (gt_mem_nhds ht.2), eventually_ge_atTop 1] with n hlt hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact Nat.le_of_lt (Nat.cast_lt.mp ((div_lt_one hnpos).mp hlt))
  have hinv_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hchoose := (tendsto_inv_mul_log_choose hk_le hk).comp hs.tendsto_atTop
  have h2pi0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (2 * Real.pi)) atTop (𝓝 0) := by
    simpa using hinv_tend.mul_const (Real.log (2 * Real.pi))
  have h2pi : Tendsto (fun n : ℕ ↦ ((s n : ℝ)⁻¹ * Real.log (2 * Real.pi))) atTop (𝓝 0) :=
    h2pi0.comp hs.tendsto_atTop
  have hlen0 :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (contourLength γ a b)) atTop (𝓝 0) := by
    simpa using hinv_tend.mul_const (Real.log (contourLength γ a b))
  have hlen :
      Tendsto (fun n : ℕ ↦ ((s n : ℝ)⁻¹ * Real.log (contourLength γ a b))) atTop (𝓝 0) :=
    hlen0.comp hs.tendsto_atTop
  have hcont_log : ContinuousOn (fun z : ℂ ↦ Real.log ‖z - ζ‖) (contourSet γ a b) := fun z hz ↦
    (((continuousAt_id.sub continuousAt_const).norm).log (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun heq : z = ζ ↦ hζ_notC (heq ▸ hz)))).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont_log
  have hk1 : Tendsto (fun n : ℕ ↦ ((k n + 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
    have heq : (fun n : ℕ ↦ ((k n + 1 : ℕ) : ℝ) / n) =ᶠ[atTop]
        fun n : ℕ ↦ (k n : ℝ) / n + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn0]
    have hadd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n + (n : ℝ)⁻¹) atTop (𝓝 t) := by
      simpa using hk.add hinv_tend
    exact hadd.congr' heq.symm
  have hU_pot := tendstoUniformlyOn_logPotential_zero hdeg hroots hμ₀ hσ₀ hK hdisj
  have hU_sec : TendstoUniformlyOn
      (fun n (z : ℂ) ↦ (((k n + 1 : ℕ) : ℝ) / n) * Real.log ‖z - ζ‖)
      (fun z ↦ t * Real.log ‖z - ζ‖) atTop (contourSet γ a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C : ℝ := max B 1
    have hC : 0 < C := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hk1 (ε / C) (div_pos hε hC)] with n hn z hz
    rw [Real.dist_eq, show t * Real.log ‖z - ζ‖ - (((k n + 1 : ℕ) : ℝ) / n) * Real.log ‖z - ζ‖ =
      (t - ((k n + 1 : ℕ) : ℝ) / n) * Real.log ‖z - ζ‖ by ring, abs_mul]
    have hdist : |t - ((k n + 1 : ℕ) : ℝ) / n| < ε / C := by
      rw [abs_sub_comm]; simpa [Real.dist_eq] using hn
    have hBz : |Real.log ‖z - ζ‖| ≤ B := by simpa [Real.norm_eq_abs] using hB z hz
    calc |t - ((k n + 1 : ℕ) : ℝ) / n| * |Real.log ‖z - ζ‖|
        ≤ |t - ((k n + 1 : ℕ) : ℝ) / n| * C :=
          mul_le_mul_of_nonneg_left (hBz.trans (le_max_left B 1)) (abs_nonneg _)
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hdist hC
      _ = ε := div_mul_cancel₀ ε hC.ne'
  have hU_sum : TendstoUniformlyOn
      (fun n (z : ℂ) ↦ logPotential (realIteratedDerivMeasure (Q (s n)) 0) z +
        (((k (s n) + 1 : ℕ) : ℝ) / s n) * Real.log ‖z - ζ‖)
      (fun z ↦ logPotential μ₀ z + t * Real.log ‖z - ζ‖) atTop (contourSet γ a b) :=
    fun u hu ↦ hs.tendsto_atTop ((hU_pot.add hU_sec) u hu)
  have : IsFiniteMeasure μ₀ := hμ₀.isFiniteMeasure
  have hcont_lim := continuousOn_logPotential_add_mul_log
    ((isMassSupported_iff _ _ _).mp hμ₀).2.2.2 hdisj t hζ_notC
  have hcont_seq : ∀ᶠ n in atTop, ContinuousOn
      (fun z : ℂ ↦ logPotential (realIteratedDerivMeasure (Q (s n)) 0) z +
        (((k (s n) + 1 : ℕ) : ℝ) / s n) * Real.log ‖z - ζ‖) (contourSet γ a b) :=
    Eventually.of_forall fun n ↦ continuousOn_logPotential_add_mul_log
      (realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s n)) 0) hdisj
      (((k (s n) + 1 : ℕ) : ℝ) / s n) hζ_notC
  have hsInf_tend := tendsto_sInf_of_tendstoUniformlyOn hK hKne hU_sum hcont_seq hcont_lim
  have hLHS_tend : Tendsto (fun n : ℕ ↦
      (s n : ℝ)⁻¹ * Real.log ((s n).choose (k (s n)) : ℝ) +
        (s n : ℝ)⁻¹ * Real.log (2 * Real.pi) -
        (s n : ℝ)⁻¹ * Real.log (contourLength γ a b) +
        sInf ((fun z : ℂ ↦ logPotential (realIteratedDerivMeasure (Q (s n)) 0) z +
          (((k (s n) + 1 : ℕ) : ℝ) / s n) * Real.log ‖z - ζ‖) '' contourSet γ a b))
      atTop (𝓝 (-cConst t +
        sInf ((fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - ζ‖) '' contourSet γ a b))) := by
    simpa using (((hchoose.add h2pi).sub hlen).add hsInf_tend)
  have hν_supp : ν deltaSetᶜ = 0 := finiteMeasure_compl_deltaSet_eq_zero_of_tendsto
    (Eventually.of_forall fun n ↦ realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s n)) _)
    hν
  have hRHS_tend := tendsto_logPotential_of_tendsto_finiteMeasure
    (fun n ↦ realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s n)) _) hν_supp hν hζ.2
  refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend ?_
  filter_upwards [hs.tendsto_atTop.eventually hdeg, hs.tendsto_atTop.eventually hk_le,
    hs.tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hdn hkn hpos
  have hgt : 0 < (Q (s n)).natDegree := by omega
  have hle' : k (s n) ≤ (Q (s n)).natDegree := by omega
  simpa [hdn] using logPotential_realIteratedDerivMeasure_ge_of_mem_jordanInside hgt hle'
    (hroots (s n)) hab hγ hclosed hinj hencl hζ

private lemma abs_log_sub_log_le_div {x y δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / δ := by
  have hle {u v : ℝ} (hu : δ ≤ u) (huv : u ≤ v) : Real.log v - Real.log u ≤ (v - u) / δ := by
    have hup : 0 < u := hδ.trans_le hu
    have hvp : 0 < v := hup.trans_le huv
    calc Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hvp.ne' hup.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
      _ = (v - u) / u := by field_simp [hup.ne']
      _ ≤ (v - u) / δ := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hδ hu
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hδ.trans_le hx) hxy)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hle hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hle hy hyx

/-- **General contour lower estimate on `[-1, 1]`**: for every `ζ ∈ [-1, 1]`,
`extLogPotential ν (ζ : ℂ) ≥ -cConst t + min_{z ∈ Γ} (logPotential μ₀ z + t * log ‖z - ζ‖)`. -/
theorem lowerEstimate_on_deltaSet {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {μ₀ : Measure ℝ} (hμ₀ : IsMassSupported 1 μ₀ deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨μ₀, hμ₀.isFiniteMeasure⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t))
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q (s n)) (k (s n)), inferInstance⟩)
      atTop (𝓝 ⟨ν, inferInstance⟩))
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    (hencl : JordanStrictlyEncloses (Complex.ofReal '' deltaSet) (contourSet γ a b))
    {ζ : ℝ} (hζ : ζ ∈ deltaSet) :
    ((-cConst t +
        sInf ((fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - (ζ : ℂ)‖) '' contourSet γ a b) :
          ℝ) : EReal) ≤
      extLogPotential ν (ζ : ℂ) := by
  by_cases htop : extLogPotential ν (ζ : ℂ) = ⊤
  · rw [htop]; exact le_top
  have hν_supp : ν deltaSetᶜ = 0 := finiteMeasure_compl_deltaSet_eq_zero_of_tendsto
    (Eventually.of_forall fun n ↦ realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s n)) _)
    hν
  obtain ⟨hnoatom, hint, heq⟩ := extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet
    hν_supp (lt_top_iff_ne_top.mpr htop)
  rw [heq, EReal.coe_le_coe_iff]
  let w : ℕ → ℂ := fun m ↦ (ζ : ℂ) + (((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)
  have hw_tend : Tendsto w atTop (𝓝 (ζ : ℂ)) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun m : ℕ ↦ (((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).mul_const Complex.I
    simpa [w] using (tendsto_const_nhds (x := (ζ : ℂ))).add h0
  have hJ : IsJordanCurve (contourSet γ a b) := isJordanCurve_contourSet hab hγ hclosed hinj
  have hw_in : ∀ᶠ m in atTop, w m ∈ jordanInside (contourSet γ a b) :=
    hw_tend.eventually (hJ.isOpen_jordanInside.mem_nhds
      (jordanStrictlyEncloses_iff.mp hencl ⟨ζ, hζ, rfl⟩))
  have hw_not : ∀ m : ℕ, w m ∉ Complex.ofReal '' deltaSet := fun m ⟨x, _, hxm⟩ ↦ by
    have him : (w m).im = ((m : ℝ) + 1)⁻¹ := by
      simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    have him0 : (w m).im = 0 := by rw [← hxm, Complex.ofReal_im]
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hw_pot : ∀ m : ℕ, logPotential ν (w m) ≤ logPotential ν (ζ : ℂ) := fun m ↦ by
    have hw_not' : w m ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := by
      rw [← deltaSet_def]; exact hw_not m
    have hν_supp' : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rwa [← deltaSet_def]
    have hint_m := integrable_neg_log_norm_sub_of_notMem_Icc hν_supp' hw_not'
    rw [logPotential_def, logPotential_def]
    refine integral_mono_ae hint_m hint ?_
    filter_upwards [hnoatom] with r hr
    have hr_pos : 0 < ‖(ζ : ℂ) - (r : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
    have hsq_le : ‖(ζ : ℂ) - (r : ℂ)‖ ^ 2 ≤ ‖w m - (r : ℂ)‖ ^ 2 := by
      have h1 : ‖(ζ : ℂ) - (r : ℂ)‖ ^ 2 = (ζ - r) ^ 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h2 : ‖w m - (r : ℂ)‖ ^ 2 = (ζ - r) ^ 2 + (((m : ℝ) + 1)⁻¹) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [w, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
          add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one]
        ring
      rw [h1, h2]; linarith [sq_nonneg (((m : ℝ) + 1)⁻¹)]
    have hnorm_le : ‖(ζ : ℂ) - (r : ℂ)‖ ≤ ‖w m - (r : ℂ)‖ := by
      nlinarith [norm_nonneg ((ζ : ℂ) - (r : ℂ)), norm_nonneg (w m - (r : ℂ))]
    exact neg_le_neg (Real.log_le_log hr_pos hnorm_le)
  have hK : IsCompact (contourSet γ a b) := hJ.isCompact
  have hKne : (contourSet γ a b).Nonempty := nonempty_contourSet hab.le γ
  have hdisj : Disjoint (contourSet γ a b) (Complex.ofReal '' deltaSet) :=
    (jordanStrictlyEncloses_iff_jordanEncloses_and_disjoint.mp hencl).2.symm
  have hζ_not : (ζ : ℂ) ∉ contourSet γ a b := fun h ↦
    Disjoint.notMem_of_mem_left hdisj h ⟨ζ, hζ, rfl⟩
  obtain ⟨z₀, hz₀, hz₀_min⟩ := hK.exists_isMinOn (f := fun z : ℂ ↦ ‖z - (ζ : ℂ)‖) hKne
    (continuous_id.sub continuous_const).norm.continuousOn
  have hδ : 0 < ‖z₀ - (ζ : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hζ_not (heq ▸ hz₀))
  let δ : ℝ := ‖z₀ - (ζ : ℂ)‖
  have hU : TendstoUniformlyOn
      (fun m (z : ℂ) ↦ logPotential μ₀ z + t * Real.log ‖z - w m‖)
      (fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - (ζ : ℂ)‖) atTop (contourSet γ a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let C : ℝ := (|t| + 1) / (δ / 2)
    have hC : 0 < C := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hw_tend (min (δ / 2) (ε / C))
      (lt_min (half_pos hδ) (div_pos hε hC))] with m hm z hz
    have hdist_w : ‖w m - (ζ : ℂ)‖ < min (δ / 2) (ε / C) := by simpa [Complex.dist_eq] using hm
    have hw_half : ‖w m - (ζ : ℂ)‖ < δ / 2 := hdist_w.trans_le (min_le_left _ _)
    have hw_eps : ‖w m - (ζ : ℂ)‖ < ε / C := hdist_w.trans_le (min_le_right _ _)
    have hmin_z : δ ≤ ‖z - (ζ : ℂ)‖ := hz₀_min hz
    have hlo1 : δ / 2 ≤ ‖z - (ζ : ℂ)‖ := by linarith
    have hlo2 : δ / 2 ≤ ‖z - w m‖ := by
      have htri : ‖z - (ζ : ℂ)‖ ≤ ‖z - w m‖ + ‖w m - (ζ : ℂ)‖ := by
        calc ‖z - (ζ : ℂ)‖ = ‖(z - w m) + (w m - (ζ : ℂ))‖ := by ring_nf
          _ ≤ ‖z - w m‖ + ‖w m - (ζ : ℂ)‖ := norm_add_le _ _
      linarith
    have hlog_diff : |Real.log ‖z - (ζ : ℂ)‖ - Real.log ‖z - w m‖| ≤
        ‖w m - (ζ : ℂ)‖ / (δ / 2) := by
      have htri : |‖z - (ζ : ℂ)‖ - ‖z - w m‖| ≤ ‖w m - (ζ : ℂ)‖ := by
        simpa [sub_sub_sub_cancel_left, norm_neg] using
          abs_norm_sub_norm_le (z - (ζ : ℂ)) (z - w m)
      exact (abs_log_sub_log_le_div (half_pos hδ) hlo1 hlo2).trans
        (div_le_div_of_nonneg_right htri (half_pos hδ).le)
    rw [Real.dist_eq, show (logPotential μ₀ z + t * Real.log ‖z - (ζ : ℂ)‖) -
        (logPotential μ₀ z + t * Real.log ‖z - w m‖) =
        t * (Real.log ‖z - (ζ : ℂ)‖ - Real.log ‖z - w m‖) by ring, abs_mul]
    calc |t| * |Real.log ‖z - (ζ : ℂ)‖ - Real.log ‖z - w m‖|
        ≤ (|t| + 1) * (‖w m - (ζ : ℂ)‖ / (δ / 2)) := by
          gcongr; linarith [abs_nonneg t]
      _ = C * ‖w m - (ζ : ℂ)‖ := by dsimp [C]; ring
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hw_eps hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  have : IsFiniteMeasure μ₀ := hμ₀.isFiniteMeasure
  have hμ₀_supp := ((isMassSupported_iff _ _ _).mp hμ₀).2.2.2
  have hcont_lim := continuousOn_logPotential_add_mul_log hμ₀_supp hdisj t hζ_not
  have hcont_seq : ∀ᶠ m in atTop, ContinuousOn
      (fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - w m‖) (contourSet γ a b) := by
    filter_upwards [hw_in] with m hm
    exact continuousOn_logPotential_add_mul_log hμ₀_supp hdisj t (mem_jordanInside_iff.mp hm).2
  have hsInf_tend := tendsto_sInf_of_tendstoUniformlyOn hK hKne hU hcont_seq hcont_lim
  refine le_of_tendsto (tendsto_const_nhds.add hsInf_tend) ?_
  filter_upwards [hw_in] with m hm
  exact (lowerEstimate_of_interior hdeg hroots hμ₀ hσ₀ ht hk hs hν hab hγ hclosed hinj hencl
    ⟨hm, hw_not m⟩).trans (hw_pot m)

/-- Quasi-everywhere form of `lowerEstimate_on_deltaSet`. -/
theorem lowerEstimate_qe_deltaSet {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    {μ₀ : Measure ℝ} (hμ₀ : IsMassSupported 1 μ₀ deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨μ₀, hμ₀.isFiniteMeasure⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t))
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q (s n)) (k (s n)), inferInstance⟩)
      atTop (𝓝 ⟨ν, inferInstance⟩))
    {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1On γ a b)
    (hclosed : γ a = γ b) (hinj : Set.InjOn γ (Set.Ico a b))
    (hencl : JordanStrictlyEncloses (Complex.ofReal '' deltaSet) (contourSet γ a b)) :
    ∃ E : Set ℝ, IsZeroCapacity E ∧ ∀ ζ ∈ deltaSet \ E,
      ((-cConst t +
          sInf ((fun z : ℂ ↦ logPotential μ₀ z + t * Real.log ‖z - (ζ : ℂ)‖) ''
            contourSet γ a b) : ℝ) : EReal) ≤
        extLogPotential ν (ζ : ℂ) :=
  ⟨∅, isZeroCapacity_empty, fun _ hζ ↦
    lowerEstimate_on_deltaSet hdeg hroots hμ₀ hσ₀ ht hk hs hν hab hγ hclosed hinj hencl hζ.1⟩

/-! ### Part 4: Bernstein ellipse `Γ_A` and `lem_lowerestimateArcsin` -/

/-- Standard parametrization of the Bernstein ellipse boundary `∂ℰ_ρ`. -/
noncomputable def bernsteinCurve (ρ θ : ℝ) : ℂ := Complex.joukowsky (circleMap 0 ρ θ)

/-- Definitional unfolding of `bernsteinCurve`. -/
theorem bernsteinCurve_def (ρ θ : ℝ) :
    bernsteinCurve ρ θ = Complex.joukowsky (circleMap 0 ρ θ) := by rfl

/-- Evaluation of `bernsteinCurve` in Cartesian coordinates. -/
@[simp]
theorem bernsteinCurve_apply (ρ θ : ℝ) :
    bernsteinCurve ρ θ =
      ((Complex.bernsteinSemiMajor ρ * Real.cos θ : ℝ) : ℂ) +
        ((Complex.bernsteinSemiMinor ρ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [bernsteinCurve_def, Complex.joukowsky_circleMap_eq]

/-- `bernsteinCurve ρ` is piecewise `C¹` on `[0, 2π]`. -/
theorem isPiecewiseC1On_bernsteinCurve (ρ : ℝ) :
    IsPiecewiseC1On (bernsteinCurve ρ) 0 (2 * Real.pi) := by
  refine IsPiecewiseC1On.of_contDiffOn ?_
  have heq : bernsteinCurve ρ = fun θ : ℝ ↦
      Complex.ofRealCLM (Complex.bernsteinSemiMajor ρ * Real.cos θ) +
        Complex.ofRealCLM (Complex.bernsteinSemiMinor ρ * Real.sin θ) * Complex.I := by
    ext θ; exact bernsteinCurve_apply ρ θ
  rw [heq]
  have h1 : ContDiff ℝ 1 fun θ : ℝ ↦
      Complex.ofRealCLM (Complex.bernsteinSemiMajor ρ * Real.cos θ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_cos)
  have h2 : ContDiff ℝ 1 fun θ : ℝ ↦
      Complex.ofRealCLM (Complex.bernsteinSemiMinor ρ * Real.sin θ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_sin)).mul contDiff_const
  exact (h1.add h2).contDiffOn

/-- `bernsteinCurve ρ` is closed on `[0, 2π]`. -/
theorem bernsteinCurve_zero_eq_two_pi (ρ : ℝ) :
    bernsteinCurve ρ 0 = bernsteinCurve ρ (2 * Real.pi) := by
  simp [Real.cos_two_pi, Real.sin_two_pi]

/-- For `1 < ρ`, `bernsteinCurve ρ` is injective on `[0, 2π)`. -/
theorem injOn_bernsteinCurve {ρ : ℝ} (hρ : 1 < ρ) :
    Set.InjOn (bernsteinCurve ρ) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have ha : 0 < Complex.bernsteinSemiMajor ρ :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hb : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
  have hre : Complex.bernsteinSemiMajor ρ * Real.cos θ₁ =
      Complex.bernsteinSemiMajor ρ * Real.cos θ₂ := by
    have h := congrArg Complex.re heq
    simp only [bernsteinCurve_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero] at h
    exact h
  have him : Complex.bernsteinSemiMinor ρ * Real.sin θ₁ =
      Complex.bernsteinSemiMinor ρ * Real.sin θ₂ := by
    have h := congrArg Complex.im heq
    simp only [bernsteinCurve_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero] at h
    exact h
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ ha.ne' hre
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hb.ne' him
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hnR : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
    have hmul : ((θ₁ : ℂ) - θ₂ - n * (2 * Real.pi)) * Complex.I = 0 := by linear_combination hn
    have hzero := (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre0 := congrArg Complex.re hzero
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, Complex.intCast_im, zero_mul,
      sub_zero, Complex.zero_re] at hre0
    linarith
  have hlt1 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
  have hlt2 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
  have hn1 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
  have hn2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hn_int : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast hn1
    have : n < (1 : ℤ) := by exact_mod_cast hn2
    omega
  rw [hnR, hn_int, Int.cast_zero, zero_mul, add_zero]

/-- For `0 < ρ`, the image of `bernsteinCurve ρ` on `[0, 2π]` equals
`Complex.bernsteinEllipseBoundary ρ`. -/
theorem image_bernsteinCurve {ρ : ℝ} (hρ : 0 < ρ) :
    bernsteinCurve ρ '' Set.Icc 0 (2 * Real.pi) = Complex.bernsteinEllipseBoundary ρ := by
  ext z
  rw [Complex.mem_bernsteinEllipseBoundary_iff_exists_joukowsky]
  constructor
  · rintro ⟨θ, _, rfl⟩
    refine ⟨circleMap 0 ρ θ, ?_, rfl⟩
    simp [abs_of_pos hρ]
  · rintro ⟨w, hw, rfl⟩
    let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
    have harg := Complex.arg_mem_Ioc w
    have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
      dsimp only [θ]
      split_ifs with h
      · exact ⟨h, harg.2.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [harg.1], by linarith⟩
    refine ⟨θ, hθ_mem, ?_⟩
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((w.arg : ℂ) * Complex.I) := by
      dsimp only [θ]
      split_ifs
      · rfl
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hcm : circleMap 0 ρ θ = w := by
      simp only [circleMap, zero_add]
      rw [hexp, ← hw, Complex.norm_mul_exp_arg_mul_I]
    rw [bernsteinCurve_def, hcm]

/-- For `1 < ρ`, the Jordan inside of `Complex.bernsteinEllipseBoundary ρ` is
`Complex.bernsteinEllipse ρ`. -/
theorem jordanInside_bernsteinEllipseBoundary {ρ : ℝ} (hρ : 1 < ρ) :
    jordanInside (Complex.bernsteinEllipseBoundary ρ) = Complex.bernsteinEllipse ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hC : IsJordanCurve (Complex.bernsteinEllipseBoundary ρ) := by
    rw [← image_bernsteinCurve hρ0, ← contourSet_def]
    exact isJordanCurve_contourSet (by positivity) (isPiecewiseC1On_bernsteinCurve ρ)
      (bernsteinCurve_zero_eq_two_pi ρ) (injOn_bernsteinCurve hρ)
  have hfr : frontier (Complex.bernsteinEllipse ρ) = Complex.bernsteinEllipseBoundary ρ :=
    Complex.frontier_bernsteinEllipse hρ
  have hbdd : Bornology.IsBounded (Complex.bernsteinEllipse ρ) := by
    let a := Complex.bernsteinSemiMajor ρ
    let b := Complex.bernsteinSemiMinor ρ
    have ha : 0 < a := Complex.bernsteinSemiMajor_pos hρ0
    have hb : 0 < b := Complex.bernsteinSemiMinor_pos hρ
    refine (Metric.isBounded_closedBall (α := ℂ) (x := 0) (r := a + b)).subset fun w hw ↦ ?_
    rw [Complex.mem_bernsteinEllipse_iff hρ] at hw
    have h1 : (w.re / a) ^ 2 ≤ 1 := by linarith [sq_nonneg (w.im / b)]
    have h2 : (w.im / b) ^ 2 ≤ 1 := by linarith [sq_nonneg (w.re / a)]
    have hre : |w.re| ≤ a := by
      have habs : |w.re / a| ≤ 1 :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using h1) zero_le_one)
      rwa [abs_div, abs_of_pos ha, div_le_one ha] at habs
    have him : |w.im| ≤ b := by
      have habs : |w.im / b| ≤ 1 :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using h2) zero_le_one)
      rwa [abs_div, abs_of_pos hb, div_le_one hb] at habs
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hre him)
  have heq := TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded (hfr ▸ hC)
    (Complex.isOpen_bernsteinEllipse hρ) hbdd
  rw [hfr, ← jordanInside_def] at heq
  exact heq.symm

/-- For `1 < ρ`, `Complex.bernsteinEllipseBoundary ρ` strictly encloses `[-1, 1]`. -/
theorem jordanStrictlyEncloses_deltaSet_bernstein {ρ : ℝ} (hρ : 1 < ρ) :
    JordanStrictlyEncloses (Complex.ofReal '' deltaSet) (Complex.bernsteinEllipseBoundary ρ) := by
  rw [jordanStrictlyEncloses_iff, jordanInside_bernsteinEllipseBoundary hρ, deltaSet_def]
  exact Complex.ofReal_Icc_subset_bernsteinEllipse hρ

private lemma one_lt_add_sqrt_sq_sub_one {A : ℝ} (hA : 1 < A) :
    1 < A + Real.sqrt (A ^ 2 - 1) := by
  linarith [Real.sqrt_nonneg (A ^ 2 - 1)]

/-- For `1 < A`, the semi-major axis of `bernsteinEllipseBoundary (A + √(A² - 1))` is `A`. -/
theorem bernsteinSemiMajor_add_sqrt {A : ℝ} (hA : 1 < A) :
    Complex.bernsteinSemiMajor (A + Real.sqrt (A ^ 2 - 1)) = A := by
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hinv : (A + Real.sqrt (A ^ 2 - 1))⁻¹ = A - Real.sqrt (A ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  rw [Complex.bernsteinSemiMajor_def, hinv]; ring

/-- For `1 < A`, the semi-minor axis of `bernsteinEllipseBoundary (A + √(A² - 1))` is
`√(A² - 1)`. -/
theorem bernsteinSemiMinor_add_sqrt {A : ℝ} (hA : 1 < A) :
    Complex.bernsteinSemiMinor (A + Real.sqrt (A ^ 2 - 1)) = Real.sqrt (A ^ 2 - 1) := by
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hinv : (A + Real.sqrt (A ^ 2 - 1))⁻¹ = A - Real.sqrt (A ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  rw [Complex.bernsteinSemiMinor_def, hinv]; ring

/-- Exact completing-the-square distance lower bound from any `ζ : ℝ` to
`Γ_A = Complex.bernsteinEllipseBoundary (A + √(A² - 1))`. -/
theorem sq_sub_one_mul_one_sub_sq_le_norm_sub_sq_on_bernstein {A : ℝ} (hA : 1 < A) (ζ : ℝ)
    {z : ℂ} (hz : z ∈ Complex.bernsteinEllipseBoundary (A + Real.sqrt (A ^ 2 - 1))) :
    (A ^ 2 - 1) * (1 - ζ ^ 2) ≤ ‖z - (ζ : ℂ)‖ ^ 2 := by
  have hρ : 1 < A + Real.sqrt (A ^ 2 - 1) := one_lt_add_sqrt_sq_sub_one hA
  rw [Complex.mem_bernsteinEllipseBoundary_iff hρ, bernsteinSemiMajor_add_sqrt hA,
    bernsteinSemiMinor_add_sqrt hA] at hz
  have hsq : Real.sqrt (A ^ 2 - 1) ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hA2 : 0 < A ^ 2 - 1 := by nlinarith
  have hA0 : A ≠ 0 := by linarith
  have him : z.im ^ 2 = (A ^ 2 - 1) * (1 - (z.re / A) ^ 2) := by
    have hz' : z.re ^ 2 / A ^ 2 + z.im ^ 2 / (A ^ 2 - 1) = 1 := by
      simpa [div_pow, hsq] using hz
    field_simp [hA0, hA2.ne'] at hz' ⊢; linarith
  have hnorm : ‖z - (ζ : ℂ)‖ ^ 2 = (z.re - ζ) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  have hid : (z.re - ζ) ^ 2 + (A ^ 2 - 1) * (1 - (z.re / A) ^ 2) - (A ^ 2 - 1) * (1 - ζ ^ 2) =
      (z.re / A - ζ * A) ^ 2 := by field_simp [hA0]; ring
  rw [hnorm, him]; linarith [sq_nonneg (z.re / A - ζ * A)]

/-- `equilibriumArcsineMeasure` belongs to `IsMassSupported 1 · deltaSet`. -/
theorem isMassSupported_equilibriumArcsineMeasure :
    IsMassSupported 1 equilibriumArcsineMeasure deltaSet :=
  (isMassSupported_iff _ _ _).mpr ⟨zero_le_one, inferInstance, by simp,
    by rw [deltaSet_def]; exact equilibriumArcsineMeasure_compl_Icc⟩

private lemma valueMExpr_eq_arcsine_opt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    valueMExpr t =
      -cConst t + Real.log 2 -
        Real.log ((Real.sqrt (1 - t ^ 2))⁻¹ + Real.sqrt (((Real.sqrt (1 - t ^ 2))⁻¹) ^ 2 - 1)) +
        (t / 2) * Real.log (((Real.sqrt (1 - t ^ 2))⁻¹) ^ 2 - 1) := by
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hA2_sub : (s⁻¹) ^ 2 - 1 = (t / s) ^ 2 := by field_simp [hs_pos.ne']; linarith
  have hsqrt_A : Real.sqrt ((s⁻¹) ^ 2 - 1) = t / s := by
    rw [hA2_sub, Real.sqrt_sq (div_nonneg ht0.le hs_pos.le)]
  have hρ_eq : s⁻¹ + Real.sqrt ((s⁻¹) ^ 2 - 1) = (1 + t) / s := by
    rw [hsqrt_A]; field_simp [hs_pos.ne']
  have hlog_s : Real.log s = (Real.log (1 + t) + Real.log (1 - t)) / 2 := by
    have hs2' : s ^ 2 = (1 + t) * (1 - t) := by linarith
    have hmul := congrArg Real.log hs2'
    rw [Real.log_pow, Real.log_mul h1pt.ne' h1mt.ne'] at hmul
    norm_num at hmul; linarith
  have hlog_ρ : Real.log (s⁻¹ + Real.sqrt ((s⁻¹) ^ 2 - 1)) = Real.log (1 + t) - Real.log s := by
    rw [hρ_eq, Real.log_div h1pt.ne' hs_pos.ne']
  have hlog_A2 : Real.log ((s⁻¹) ^ 2 - 1) = 2 * (Real.log t - Real.log s) := by
    rw [hA2_sub, Real.log_pow, Real.log_div ht0.ne' hs_pos.ne']; norm_num
  rw [valueMExpr_def, cConst_def]
  change Real.log 2 - (1 + t) / 2 * Real.log (1 + t) - (1 - t) / 2 * Real.log (1 - t) =
    -(t * Real.log t + (1 - t) * Real.log (1 - t)) + Real.log 2 -
      Real.log (s⁻¹ + Real.sqrt ((s⁻¹) ^ 2 - 1)) + t / 2 * Real.log ((s⁻¹) ^ 2 - 1)
  rw [hlog_ρ, hlog_A2, hlog_s]; ring

/-- **Arcsine lower estimate everywhere on `[-1, 1]`**: for every `x ∈ [-1, 1]`,
`valueMExpr t ≤ extLogPotential ν (x : ℂ) + phiField t x`. -/
theorem lowerEstimate_arcsine_on_deltaSet {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨equilibriumArcsineMeasure, inferInstance⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t))
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q (s n)) (k (s n)), inferInstance⟩)
      atTop (𝓝 ⟨ν, inferInstance⟩))
    {x : ℝ} (hx : x ∈ deltaSet) :
    ((valueMExpr t : ℝ) : EReal) ≤ extLogPotential ν (x : ℂ) + phiField t x := by
  have hν_supp : ν deltaSetᶜ = 0 := finiteMeasure_compl_deltaSet_eq_zero_of_tendsto
    (Eventually.of_forall fun n ↦ realIteratedDerivMeasure_compl_deltaSet_eq_zero (hroots (s n)) _)
    hν
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [phiField_zero, add_zero, valueMExpr_zero]
    have hbound : ∀ m : ℕ,
        ((Real.log 2 - Real.log (1 + ((m : ℝ) + 1)⁻¹) : ℝ) : EReal) ≤
          extLogPotential ν (x : ℂ) := fun m ↦ by
      let ρ : ℝ := 1 + ((m : ℝ) + 1)⁻¹
      have hρ : 1 < ρ := by dsimp [ρ]; linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
      have hest := lowerEstimate_on_deltaSet hdeg hroots isMassSupported_equilibriumArcsineMeasure
        hσ₀ ht hk hs hν (by positivity : (0 : ℝ) < 2 * Real.pi)
        (isPiecewiseC1On_bernsteinCurve ρ) (bernsteinCurve_zero_eq_two_pi ρ)
        (injOn_bernsteinCurve hρ)
        (by rw [contourSet_def, image_bernsteinCurve (zero_lt_one.trans hρ)]
            exact jordanStrictlyEncloses_deltaSet_bernstein hρ) hx
      rw [contourSet_def, image_bernsteinCurve (zero_lt_one.trans hρ), cConst_zero, neg_zero,
        zero_add] at hest
      have himg : (fun z : ℂ ↦ logPotential equilibriumArcsineMeasure z +
          0 * Real.log ‖z - (x : ℂ)‖) '' Complex.bernsteinEllipseBoundary ρ =
          {Real.log 2 - Real.log ρ} := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simp [logPotential_equilibriumArcsineMeasure_on_boundary hρ.le hz]
        · intro hy; rw [Set.mem_singleton_iff] at hy
          obtain ⟨z, hz⟩ := Complex.nonempty_bernsteinEllipseBoundary (zero_lt_one.trans hρ)
          exact ⟨z, hz, by simp [logPotential_equilibriumArcsineMeasure_on_boundary hρ.le hz, hy]⟩
      rwa [himg, csInf_singleton] at hest
    have htend_log : Tendsto (fun m : ℕ ↦ Real.log 2 - Real.log (1 + ((m : ℝ) + 1)⁻¹))
        atTop (𝓝 (Real.log 2)) := by
      have hinv : Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hlog1 : Tendsto (fun m : ℕ ↦ Real.log (1 + ((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
      simpa using (tendsto_const_nhds (x := Real.log 2)).sub hlog1
    by_cases htop : extLogPotential ν (x : ℂ) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨_, _, heq⟩ := extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet
        hν_supp (lt_top_iff_ne_top.mpr htop)
      rw [heq, EReal.coe_le_coe_iff]
      refine le_of_tendsto htend_log (Eventually.of_forall fun m ↦ ?_)
      have hm := hbound m
      rwa [heq, EReal.coe_le_coe_iff] at hm
  · by_cases hxIoo : x ∈ Set.Ioo (-1 : ℝ) 1
    · let A : ℝ := (Real.sqrt (1 - t ^ 2))⁻¹
      have hs2 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
      have hs_lt : Real.sqrt (1 - t ^ 2) < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith [ht0]
      have hA : 1 < A := (one_lt_inv₀ (Real.sqrt_pos.mpr hs2)).mpr hs_lt
      let ρ : ℝ := A + Real.sqrt (A ^ 2 - 1)
      have hρ : 1 < ρ := one_lt_add_sqrt_sq_sub_one hA
      have hest := lowerEstimate_on_deltaSet hdeg hroots isMassSupported_equilibriumArcsineMeasure
        hσ₀ ht hk hs hν (by positivity : (0 : ℝ) < 2 * Real.pi)
        (isPiecewiseC1On_bernsteinCurve ρ) (bernsteinCurve_zero_eq_two_pi ρ)
        (injOn_bernsteinCurve hρ)
        (by rw [contourSet_def, image_bernsteinCurve (zero_lt_one.trans hρ)]
            exact jordanStrictlyEncloses_deltaSet_bernstein hρ) hx
      rw [contourSet_def, image_bernsteinCurve (zero_lt_one.trans hρ)] at hest
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hxIoo.1, hxIoo.2]
      have hA2 : 0 < A ^ 2 - 1 := by nlinarith
      have hsInf_lb :
          Real.log 2 - Real.log ρ + (t / 2) * Real.log (A ^ 2 - 1) -
            (t / 2) * Real.log (1 / |x ^ 2 - 1|) ≤
            sInf ((fun z : ℂ ↦ logPotential equilibriumArcsineMeasure z +
              t * Real.log ‖z - (x : ℂ)‖) '' Complex.bernsteinEllipseBoundary ρ) := by
        have hphi_eq : (t / 2) * Real.log (1 / |x ^ 2 - 1|) = -(t / 2) * Real.log (1 - x ^ 2) := by
          rw [abs_sub_comm, abs_of_pos h1mx2, one_div, Real.log_inv]; ring
        refine le_csInf ((Complex.nonempty_bernsteinEllipseBoundary (zero_lt_one.trans hρ)).image _)
          ?_
        rintro _ ⟨z, hz, rfl⟩
        have hsq := sq_sub_one_mul_one_sub_sq_le_norm_sub_sq_on_bernstein hA x hz
        have hlog_sq := Real.log_le_log (mul_pos hA2 h1mx2) hsq
        rw [Real.log_mul hA2.ne' h1mx2.ne', Real.log_pow] at hlog_sq
        norm_num at hlog_sq
        have hmul_t := mul_le_mul_of_nonneg_left hlog_sq (half_pos ht0).le
        dsimp only
        rw [logPotential_equilibriumArcsineMeasure_on_boundary hρ.le hz, hphi_eq]
        linarith
      rw [phiField_of_mem_Ioo hxIoo]
      have hcoe_le : ((valueMExpr t : ℝ) : EReal) ≤
          ((-cConst t + sInf ((fun z : ℂ ↦ logPotential equilibriumArcsineMeasure z +
            t * Real.log ‖z - (x : ℂ)‖) '' Complex.bernsteinEllipseBoundary ρ) : ℝ) : EReal) +
            (((t / 2) * Real.log (1 / |x ^ 2 - 1|) : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, valueMExpr_eq_arcsine_opt ht0 ht.2]
        linarith
      exact hcoe_le.trans (add_le_add hest le_rfl)
    · have hx1 : 1 ≤ |x| := by by_contra hlt; push Not at hlt; exact hxIoo (abs_lt.mp hlt)
      rw [phiField_of_one_le_abs ht0 hx1,
        EReal.add_top_of_ne_bot (bot_lt_extLogPotential_of_compact isCompact_deltaSet hν_supp
          (x : ℂ)).ne']
      exact le_top

/-- **Quasi-everywhere arcsine lower estimate**: there exists a zero-capacity set `E` (in fact
`E = ∅`) such that `(valueMExpr t : EReal) ≤ extLogPotential ν (x : ℂ) + phiField t x` for all
`x ∈ [-1, 1] \ E`. -/
theorem lowerEstimate_arcsine {Q : ℕ → ℂ[X]}
    (hdeg : ∀ᶠ n in atTop, (Q n).natDegree = n)
    (hroots : ∀ n, (Q n).rootSet ℂ ⊆ Complex.ofReal '' deltaSet)
    (hσ₀ : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q n) 0, inferInstance⟩)
      atTop (𝓝 ⟨equilibriumArcsineMeasure, inferInstance⟩))
    {k : ℕ → ℕ} {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hk : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 t))
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : Tendsto (β := FiniteMeasure ℝ)
      (fun n ↦ ⟨realIteratedDerivMeasure (Q (s n)) (k (s n)), inferInstance⟩)
      atTop (𝓝 ⟨ν, inferInstance⟩)) :
    ∃ E : Set ℝ, IsZeroCapacity E ∧ ∀ x ∈ deltaSet \ E,
      ((valueMExpr t : ℝ) : EReal) ≤ extLogPotential ν (x : ℂ) + phiField t x :=
  ⟨∅, isZeroCapacity_empty, fun _ hx ↦
    lowerEstimate_arcsine_on_deltaSet hdeg hroots hσ₀ ht hk hs hν hx.1⟩

end Papers.arxiv_2501_09199
