module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei
   Xu, Xiang Zhang, "$α$-leakage Interpretation of Rényi Capacity", arXiv:2510.06622 (v1),
   https://arxiv.org/abs/2510.06622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06622.Decompositions

/-!
# $\delta$-Approximation of $\alpha$-Leakage and Exponential Tail Bounds

This module formalizes the moment generating function identities and exponential Chebyshev tail
bounds for $Y$- and $XY$-elementary leakage from Ding, Farokhi, Guo, Xu, and Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`), proved under
standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2510_06622.optElemInfoGain`: optimal $XY$-elementary leakage
  $\iota_{P_{\hat{X}|Y}^* \| P_X}(x, y) = \log(P_{\hat{X}|Y}^*(x|y) / P_X(x))$.
* `Papers.arxiv_2510_06622.optElemInfoGain_eq_log_ratio`: explicit ratio representation in terms
  of the Bayes posterior $P_{X|Y}$ and prior $P_X$.
* `Papers.arxiv_2510_06622.exp_sibsonMutualInfo_eq_expect_Y`,
  `Papers.arxiv_2510_06622.exp_sibsonMutualInfo_eq_expect_XY`: moment generating function
  identities expressing $\exp(\frac{\alpha - 1}{\alpha} I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}))$
  as the $P_Y$-expectation of $\exp(\frac{\alpha - 1}{\alpha} D_\alpha(P_{X|Y=y} \| P_X))$ and
  the $P_X \otimes P_{Y|X}$-expectation of
  $\exp(\frac{\alpha - 1}{\alpha} \iota_{P_{\hat{X}|Y}^* \| P_X}(X, Y))$.
* `Papers.arxiv_2510_06622.pmfProb`, `Papers.arxiv_2510_06622.pmfProb_eq_toMeasure_toReal`,
  `Papers.arxiv_2510_06622.pmfProb_gt_le_exp_expect`: finite-alphabet event probability bridged
  to `PMF.toMeasure` and the exponential Chebyshev (Chernoff) tail inequality.
* `Papers.arxiv_2510_06622.tailBound_Y_elemLeakage`,
  `Papers.arxiv_2510_06622.tailBound_XY_elemLeakage`,
  `Papers.arxiv_2510_06622.toMeasure_tailBound_Y_elemLeakage`,
  `Papers.arxiv_2510_06622.toMeasure_tailBound_XY_elemLeakage`: exponential tail bounds on $Y$-
  and $XY$-elementary leakage for all $\alpha > 1$.
* `Papers.arxiv_2510_06622.delta_approx_alphaLeakage_of_exp_le`,
  `Papers.arxiv_2510_06622.delta_approx_alphaLeakage_of_sibson_le`: sufficient exponential and
  logarithmic conditions for $\delta$-approximation of $\epsilon$-upper bounded $\alpha$-leakage.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y Ω : Type*}

/-! ### Optimal $XY$-elementary leakage $\iota_{P_{\hat{X}|Y}^* \| P_X}(x, y)$ -/

/-- Optimal $XY$-elementary leakage $\iota_{P_{\hat{X}|Y}^* \| P_X}(x, y) =
\log(P_{\hat{X}|Y}^*(x|y) / P_X(x))$ incurred by the optimal adversary decision
$P_{\hat{X}|Y}^*$ at joint outcome `(x, y)`. -/
def optElemInfoGain [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) : ℝ :=
  elemInfoGain (optDecisionPMF α p W y) p x

/-- Definitional unfolding of `optElemInfoGain`. -/
theorem optElemInfoGain_def [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y)
    (x : X) (y : Y) :
    optElemInfoGain α p W x y = elemInfoGain (optDecisionPMF α p W y) p x := by rfl

/-- Explicit posterior-ratio formula for the optimal $XY$-elementary leakage: for $\alpha > 0$
and $x \in \mathrm{supp}(P_X)$,
$$\iota_{P_{\hat{X}|Y}^* \| P_X}(x, y) =
  \log \frac{P_{X|Y}^\alpha(x|y) / P_X^\alpha(x)}{
    \sum_{x' \in \mathcal{X}} P_{X|Y}^\alpha(x'|y) / P_X^{\alpha - 1}(x')}.$$ -/
theorem optElemInfoGain_eq_log_ratio [Fintype X] {α : ℝ} (hα : 0 < α) (p : PMF X)
    (W : DiscreteChannel X Y) {x : X} (hx : x ∈ suppFinset p) (y : Y) :
    optElemInfoGain α p W x y =
      Real.log (((posteriorPMF p W y x).toReal ^ α / (p x).toReal ^ α) /
        ∑ x' : X, (posteriorPMF p W y x').toReal ^ α / (p x').toReal ^ (α - 1)) := by
  have hp_pos : 0 < (p x).toReal := mem_suppFinset_iff.1 hx
  rw [optElemInfoGain_def, elemInfoGain_apply, toReal_optDecisionPMF_apply hα p W y x]
  congr 1
  rw [div_right_comm]
  congr 1
  rw [div_div]
  have hpow : (p x).toReal ^ (α - 1) * (p x).toReal = (p x).toReal ^ α := by
    nth_rw 2 [← Real.rpow_one (p x).toReal]
    rw [← Real.rpow_add hp_pos, sub_add_cancel]
  rw [hpow]

/-! ### Moment generating function identities for $Y$- and $XY$-elementary leakage -/

/-- Moment generating function identity for $Y$-elementary leakage: for all $\alpha > 0$ with
$\alpha \ne 1$,
$$\exp\left(\frac{\alpha - 1}{\alpha} I_\alpha^{\mathrm{S}}(P_X, P_{Y|X})\right) =
  \mathbb{E}_{P_Y}\left[\exp\left(\frac{\alpha - 1}{\alpha}
    D_\alpha(P_{X|Y=y} \| P_X)\right)\right].$$ -/
theorem exp_sibsonMutualInfo_eq_expect_Y [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    Real.exp (((α - 1) / α) * pmfSibsonMutualInfo α p W) =
      pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) * pmfRenyiDiv α (posteriorPMF p W y) p)) := by
  rw [pmfSibsonMutualInfo_eq_fMean_pmfRenyiDiv hα₀ hα₁ p W]
  set E := pmfExpect (channelOutputPMF p W)
    (fun y ↦ Real.exp (((α - 1) / α) * pmfRenyiDiv α (posteriorPMF p W y) p))
  have hE_pos : 0 < E := pmfExpect_pos (channelOutputPMF p W) fun _ _ ↦ Real.exp_pos _
  have hcancel : ((α - 1) / α) * ((α / (α - 1)) * Real.log E) = Real.log E := by
    field_simp [hα₀.ne', sub_ne_zero.2 hα₁]
  rw [hcancel, Real.exp_log hE_pos]

private lemma channelOutputPMF_ne_zero_of_mul_ne_zero {p : PMF X}
    {W : DiscreteChannel X Y} {x : X} {y : Y} (hxy : p x * W x y ≠ 0) :
    channelOutputPMF p W y ≠ 0 := by
  intro hy0
  rw [channelOutputPMF_def, PMF.bind_apply] at hy0
  exact hxy ((tsum_eq_zero_iff.1 hy0) x)

private lemma optDecisionPMF_ne_zero_of_mul_ne_zero [Fintype X] (α : ℝ) {p : PMF X}
    {W : DiscreteChannel X Y} {x : X} {y : Y} (hxy : p x * W x y ≠ 0) :
    optDecisionPMF α p W y x ≠ 0 := by
  have hy : channelOutputPMF p W y ≠ 0 := channelOutputPMF_ne_zero_of_mul_ne_zero hxy
  have hpost : posteriorPMF p W y x ≠ 0 := by
    rw [posteriorPMF_apply_of_ne_zero hy]
    exact ENNReal.div_ne_zero.2 ⟨hxy, PMF.apply_ne_top _ y⟩
  have hmem : x ∈ (optDecisionPMF α p W y).support := by
    rw [support_optDecisionPMF]
    exact (PMF.mem_support_iff _ _).2 hpost
  exact (PMF.mem_support_iff _ _).1 hmem

/-- Moment generating function identity for $XY$-elementary leakage: for all $\alpha > 0$ with
$\alpha \ne 1$,
$$\exp\left(\frac{\alpha - 1}{\alpha} I_\alpha^{\mathrm{S}}(P_X, P_{Y|X})\right) =
  \mathbb{E}_{P_X \otimes P_{Y|X}}\left[\exp\left(\frac{\alpha - 1}{\alpha}
    \iota_{P_{\hat{X}|Y}^* \| P_X}(X, Y)\right)\right].$$ -/
theorem exp_sibsonMutualInfo_eq_expect_XY [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≠ 1) (p : PMF X) (W : DiscreteChannel X Y) :
    Real.exp (((α - 1) / α) * pmfSibsonMutualInfo α p W) =
      pmfExpect (channelJointPMF p W)
        (fun z ↦ Real.exp (((α - 1) / α) * optElemInfoGain α p W z.1 z.2)) := by
  rw [exp_sibsonMutualInfo_eq_expect_Y hα₀ hα₁ p W]
  have hY :
      pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) * pmfRenyiDiv α (posteriorPMF p W y) p)) =
      pmfExpect (channelOutputPMF p W)
        (fun y ↦ Real.exp (((α - 1) / α) *
          condFMeanDiv α (optDecisionPMF α p W y) p (posteriorPMF p W y))) := by
    rw [pmfExpect_def, pmfExpect_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [condFMeanDiv_optDecisionPMF hα₀.le p W y]
  rw [hY, expect_exp_condFMeanDiv_posteriorPMF_eq_sum hα₀ hα₁ p W (optDecisionPMF α p W)
    (fun y _ ↦ by rw [support_optDecisionPMF]), pmfExpect_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [channelJointPMF_apply]
  by_cases hxy : p x * W x y = 0
  · have htr0 : (W x y).toReal * (p x).toReal = 0 := by
      rw [mul_comm, ← ENNReal.toReal_mul, hxy, ENNReal.toReal_zero]
    simp [hxy, htr0]
  · have hpx : p x ≠ 0 := left_ne_zero_of_mul hxy
    have hopt : optDecisionPMF α p W y x ≠ 0 := optDecisionPMF_ne_zero_of_mul_ne_zero α hxy
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hopt_pos : 0 < (optDecisionPMF α p W y x).toReal :=
      ENNReal.toReal_pos hopt ((optDecisionPMF α p W y).apply_ne_top x)
    have hratio_pos : 0 < (optDecisionPMF α p W y x).toReal / (p x).toReal :=
      div_pos hopt_pos hp_pos
    rw [optElemInfoGain_def, elemInfoGain_apply, ENNReal.toReal_mul, mul_comm (p x).toReal,
      Real.rpow_def_of_pos hratio_pos, mul_comm ((α - 1) / α)]

/-! ### Finite-alphabet event probability and exponential Chebyshev inequality -/

/-- Event probability $\Pr_{p}(P) = \sum_{\omega : P(\omega)} p(\omega)$ under a finite-alphabet
probability mass function `p : PMF Ω`. -/
def pmfProb [Fintype Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ∑ ω ∈ Finset.univ.filter P, (p ω).toReal

/-- Definitional unfolding of `pmfProb`. -/
theorem pmfProb_def [Fintype Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    pmfProb p P = ∑ ω ∈ Finset.univ.filter P, (p ω).toReal := by rfl

/-- Pointwise evaluation of `pmfProb` as a filtered finite sum. -/
@[simp, grind =]
theorem pmfProb_apply [Fintype Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    pmfProb p P = ∑ ω ∈ Finset.univ.filter P, (p ω).toReal := by rfl

/-- Non-negativity of `pmfProb p P`. -/
theorem pmfProb_nonneg [Fintype Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    0 ≤ pmfProb p P :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `pmfProb p P ≤ 1`. -/
theorem pmfProb_le_one [Fintype Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    pmfProb p P ≤ 1 := by
  rw [pmfProb_def, ← sum_toReal_pmf p]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Bridge from `pmfProb` to the canonical `PMF.toMeasure` probability measure:
`pmfProb p P = (p.toMeasure {ω | P ω}).toReal`. -/
theorem pmfProb_eq_toMeasure_toReal [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    pmfProb p P = (p.toMeasure {ω | P ω}).toReal := by
  have hset : ({ω : Ω | P ω} : Set Ω) = ((Finset.univ.filter P : Finset Ω) : Set Ω) := by
    ext ω
    simp
  rw [pmfProb_def, hset, ← sum_measure_singleton, ENNReal.toReal_sum fun ω _ ↦
    measure_ne_top p.toMeasure {ω}]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω)]

/-- `ℝ≥0∞`-valued bridge `p.toMeasure {ω | P ω} = ENNReal.ofReal (pmfProb p P)`. -/
theorem toMeasure_setOf_eq_ofReal_pmfProb [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (P : Ω → Prop) [DecidablePred P] :
    p.toMeasure {ω | P ω} = ENNReal.ofReal (pmfProb p P) := by
  rw [pmfProb_eq_toMeasure_toReal, ENNReal.ofReal_toReal (measure_ne_top p.toMeasure _)]

/-- **Exponential Chebyshev (Chernoff) inequality** for a finite-alphabet probability mass
function: for any $t > 0$, `f : Ω → ℝ`, and threshold $\epsilon \in \mathbb{R}$,
$$\Pr_p(f(\omega) > \epsilon) \le e^{-t \epsilon} \, \mathbb{E}_p[e^{t f(\omega)}].$$ -/
theorem pmfProb_gt_le_exp_expect [Fintype Ω] (p : PMF Ω) {t : ℝ} (ht : 0 < t)
    (f : Ω → ℝ) (ε : ℝ) [DecidablePred (fun ω ↦ ε < f ω)] :
    pmfProb p (fun ω ↦ ε < f ω) ≤
      Real.exp (-t * ε) * pmfExpect p (fun ω ↦ Real.exp (t * f ω)) := by
  calc
    pmfProb p (fun ω ↦ ε < f ω)
        = ∑ ω ∈ Finset.univ.filter (fun ω ↦ ε < f ω), (p ω).toReal * 1 := by
          simp
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ ε < f ω),
          (p ω).toReal * Real.exp (t * (f ω - ε)) := by
        refine Finset.sum_le_sum fun ω hω ↦ ?_
        have hlt : ε < f ω := (Finset.mem_filter.1 hω).2
        have hnn : 0 ≤ t * (f ω - ε) := mul_nonneg ht.le (sub_nonneg.2 hlt.le)
        exact mul_le_mul_of_nonneg_left (Real.one_le_exp hnn) ENNReal.toReal_nonneg
    _ ≤ ∑ ω : Ω, (p ω).toReal * Real.exp (t * (f ω - ε)) :=
        Finset.sum_le_univ_sum_of_nonneg fun ω ↦
          mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    _ = Real.exp (-t * ε) * pmfExpect p (fun ω ↦ Real.exp (t * f ω)) := by
        rw [pmfExpect_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        have hmul : t * (f ω - ε) = -t * ε + t * f ω := by ring
        rw [hmul, Real.exp_add]
        ring

/-! ### Exponential tail bounds on $Y$- and $XY$-elementary leakage -/

/-- **Tail bound on $Y$-elementary leakage**: for all $\alpha > 1$ and $\epsilon \in \mathbb{R}$,
$$\Pr_{P_Y}\big(D_\alpha(P_{X|Y=y} \| P_X) > \epsilon\big) \le
  \exp\left(\frac{\alpha - 1}{\alpha} \big(I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) - \epsilon\big)
  \right).$$ -/
theorem tailBound_Y_elemLeakage [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) (ε : ℝ)
    [DecidablePred (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p)] :
    pmfProb (channelOutputPMF p W) (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p) ≤
      Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : α ≠ 1 := ne_of_gt hα
  have ht : 0 < (α - 1) / α := div_pos (sub_pos.2 hα) hα₀
  have hcheb := pmfProb_gt_le_exp_expect (channelOutputPMF p W) ht
    (fun y ↦ pmfRenyiDiv α (posteriorPMF p W y) p) ε
  rw [← exp_sibsonMutualInfo_eq_expect_Y hα₀ hα₁ p W, ← Real.exp_add] at hcheb
  have hexp :
      -((α - 1) / α) * ε + ((α - 1) / α) * pmfSibsonMutualInfo α p W =
        ((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε) := by
    ring
  rw [hexp] at hcheb
  exact hcheb

/-- **Tail bound on $XY$-elementary leakage**: for all $\alpha > 1$ and $\epsilon \in \mathbb{R}$,
$$\Pr_{P_X \otimes P_{Y|X}}\big(\iota_{P_{\hat{X}|Y}^* \| P_X}(X, Y) > \epsilon\big) \le
  \exp\left(\frac{\alpha - 1}{\alpha} \big(I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) - \epsilon\big)
  \right).$$ -/
theorem tailBound_XY_elemLeakage [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) (ε : ℝ)
    [DecidablePred (fun z : X × Y ↦ ε < optElemInfoGain α p W z.1 z.2)] :
    pmfProb (channelJointPMF p W) (fun z ↦ ε < optElemInfoGain α p W z.1 z.2) ≤
      Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : α ≠ 1 := ne_of_gt hα
  have ht : 0 < (α - 1) / α := div_pos (sub_pos.2 hα) hα₀
  have hcheb := pmfProb_gt_le_exp_expect (channelJointPMF p W) ht
    (fun z : X × Y ↦ optElemInfoGain α p W z.1 z.2) ε
  rw [← exp_sibsonMutualInfo_eq_expect_XY hα₀ hα₁ p W, ← Real.exp_add] at hcheb
  have hexp :
      -((α - 1) / α) * ε + ((α - 1) / α) * pmfSibsonMutualInfo α p W =
        ((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε) := by
    ring
  rw [hexp] at hcheb
  exact hcheb

/-- Measure-valued (`ℝ≥0∞`) tail bound on $Y$-elementary leakage for all $\alpha > 1$ and
$\epsilon \in \mathbb{R}$. -/
theorem toMeasure_tailBound_Y_elemLeakage [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {α : ℝ} (hα : 1 < α) (p : PMF X) (W : DiscreteChannel X Y) (ε : ℝ) :
    (channelOutputPMF p W).toMeasure {y : Y | ε < pmfRenyiDiv α (posteriorPMF p W y) p} ≤
      ENNReal.ofReal (Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε))) := by
  classical
  rw [toMeasure_setOf_eq_ofReal_pmfProb]
  exact ENNReal.ofReal_le_ofReal (tailBound_Y_elemLeakage hα p W ε)

/-- Measure-valued (`ℝ≥0∞`) tail bound on $XY$-elementary leakage for all $\alpha > 1$ and
$\epsilon \in \mathbb{R}$. -/
theorem toMeasure_tailBound_XY_elemLeakage [Fintype X] [Fintype Y]
    [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    {α : ℝ} (hα : 1 < α) (p : PMF X) (W : DiscreteChannel X Y) (ε : ℝ) :
    (channelJointPMF p W).toMeasure {z : X × Y | ε < optElemInfoGain α p W z.1 z.2} ≤
      ENNReal.ofReal (Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε))) := by
  classical
  rw [toMeasure_setOf_eq_ofReal_pmfProb]
  exact ENNReal.ofReal_le_ofReal (tailBound_XY_elemLeakage hα p W ε)

/-! ### Sufficient conditions for $\delta$-approximation of $\epsilon$-bounded $\alpha$-leakage -/

/-- Equivalence between the exponential $\delta$-approximation condition and its logarithmic form
in terms of Sibson mutual information for $\alpha > 1$ and $\delta < 1$. -/
theorem exp_sibsonMutualInfo_sub_le_iff [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) {ε δ : ℝ} (hδ : δ < 1) :
    Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) ≤ 1 - δ ↔
      pmfSibsonMutualInfo α p W ≤ ε + (α / (α - 1)) * Real.log (1 - δ) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  have ht : 0 < (α - 1) / α := div_pos hsub hα₀
  have hδ_pos : 0 < 1 - δ := sub_pos.2 hδ
  rw [← Real.log_le_log_iff (Real.exp_pos _) hδ_pos, Real.log_exp]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (div_pos hα₀ hsub).le
    have hcancel : (α / (α - 1)) * (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) =
        pmfSibsonMutualInfo α p W - ε := by
      field_simp [hα₀.ne', hsub.ne']
    rw [hcancel] at hmul
    linarith
  · intro h
    have hsub_le : pmfSibsonMutualInfo α p W - ε ≤ (α / (α - 1)) * Real.log (1 - δ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_le ht.le
    have hcancel : ((α - 1) / α) * ((α / (α - 1)) * Real.log (1 - δ)) = Real.log (1 - δ) := by
      field_simp [hα₀.ne', hsub.ne']
    simpa [hcancel] using hmul

/-- **Sufficient exponential condition for $\delta$-approximation of $\epsilon$-upper bounded
$\alpha$-leakage**: for any $\alpha > 1$ and $\epsilon, \delta \in \mathbb{R}$, if
$$\exp\left(\frac{\alpha - 1}{\alpha} \big(I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) - \epsilon\big)
  \right) \le 1 - \delta,$$
then both the $Y$- and $XY$-elementary leakage tail probabilities exceed $\epsilon$ with
probability at most $1 - \delta$. -/
theorem delta_approx_alphaLeakage_of_exp_le [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) {ε δ : ℝ}
    [DecidablePred (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p)]
    [DecidablePred (fun z : X × Y ↦ ε < optElemInfoGain α p W z.1 z.2)]
    (h : Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) ≤ 1 - δ) :
    pmfProb (channelOutputPMF p W) (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p) ≤ 1 - δ ∧
      pmfProb (channelJointPMF p W) (fun z ↦ ε < optElemInfoGain α p W z.1 z.2) ≤ 1 - δ :=
  ⟨(tailBound_Y_elemLeakage hα p W ε).trans h, (tailBound_XY_elemLeakage hα p W ε).trans h⟩

/-- **Logarithmic sufficient condition for $\delta$-approximation of $\epsilon$-upper bounded
$\alpha$-leakage**: for any $\alpha > 1$, $\epsilon \in \mathbb{R}$, and $\delta < 1$, if
$$I_\alpha^{\mathrm{S}}(P_X, P_{Y|X}) \le \epsilon + \frac{\alpha}{\alpha - 1} \log(1 - \delta),$$
then both the $Y$- and $XY$-elementary leakage tail probabilities are at most $1 - \delta$. -/
theorem delta_approx_alphaLeakage_of_sibson_le [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) {ε δ : ℝ} (hδ : δ < 1)
    [DecidablePred (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p)]
    [DecidablePred (fun z : X × Y ↦ ε < optElemInfoGain α p W z.1 z.2)]
    (h : pmfSibsonMutualInfo α p W ≤ ε + (α / (α - 1)) * Real.log (1 - δ)) :
    pmfProb (channelOutputPMF p W) (fun y ↦ ε < pmfRenyiDiv α (posteriorPMF p W y) p) ≤ 1 - δ ∧
      pmfProb (channelJointPMF p W) (fun z ↦ ε < optElemInfoGain α p W z.1 z.2) ≤ 1 - δ :=
  delta_approx_alphaLeakage_of_exp_le hα p W
    ((exp_sibsonMutualInfo_sub_le_iff hα p W hδ).2 h)

/-- Measure-valued (`ℝ≥0∞`) sufficient condition for $\delta$-approximation of $\epsilon$-upper
bounded $\alpha$-leakage for all $\alpha > 1$ and $\epsilon, \delta \in \mathbb{R}$. -/
theorem toMeasure_delta_approx_alphaLeakage_of_exp_le [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace (X × Y)] [MeasurableSingletonClass (X × Y)]
    {α : ℝ} (hα : 1 < α) (p : PMF X) (W : DiscreteChannel X Y) {ε δ : ℝ}
    (h : Real.exp (((α - 1) / α) * (pmfSibsonMutualInfo α p W - ε)) ≤ 1 - δ) :
    (channelOutputPMF p W).toMeasure {y : Y | ε < pmfRenyiDiv α (posteriorPMF p W y) p} ≤
        ENNReal.ofReal (1 - δ) ∧
      (channelJointPMF p W).toMeasure {z : X × Y | ε < optElemInfoGain α p W z.1 z.2} ≤
        ENNReal.ofReal (1 - δ) :=
  ⟨(toMeasure_tailBound_Y_elemLeakage hα p W ε).trans (ENNReal.ofReal_le_ofReal h),
    (toMeasure_tailBound_XY_elemLeakage hα p W ε).trans (ENNReal.ofReal_le_ofReal h)⟩

end Papers.arxiv_2510_06622
